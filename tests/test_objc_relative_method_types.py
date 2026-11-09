import unittest

from DyldExtractor.objc.objc_structs import objc_method_list_t


class RelativeMethodTypeTests(unittest.TestCase):
	def _methodList(self, flags):
		methodList = objc_method_list_t()
		methodList.entsizeAndFlags = flags | 12
		return methodList

	def test_legacy_relative_type_is_field_relative(self):
		methodList = self._methodList(
			objc_method_list_t.RELATIVE_METHOD_FLAG
		)

		self.assertFalse(methodList.usesRelativeTypeStrings())
		self.assertEqual(
			methodList.resolveRelativeTypeAddress(0x1000, 0x30, 0x8000),
			0x1034,
		)

	def test_shared_cache_relative_type_uses_string_base(self):
		methodList = self._methodList(
			objc_method_list_t.RELATIVE_METHOD_FLAG
			| objc_method_list_t.RELATIVE_METHODS_SELECTORS_ARE_DIRECT_FLAG
			| objc_method_list_t.RELATIVE_METHODS_TYPES_ARE_RELATIVE_FLAG
		)

		self.assertTrue(methodList.usesRelativeTypeStrings())
		self.assertEqual(
			methodList.getExtractedEntsizeAndFlags(),
			objc_method_list_t.RELATIVE_METHOD_FLAG | 12,
		)
		self.assertTrue(methodList.usesRelativeTypeStrings())
		self.assertEqual(
			methodList.resolveRelativeTypeAddress(0x1000, 0x30, 0x8000),
			0x8030,
		)


if __name__ == "__main__":
	unittest.main()
