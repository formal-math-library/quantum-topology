import Canon.DerivedGeometry.SmoothVarieties
import Canon.Lemmas.LanglandsStatement.LatticeAmbientSmooth

/-!
# Products of smooth separated schemes of finite type

They are smooth, separated and of finite type.

## Main results

* `SatakeTheory.OpenWindow.smoothSeparatedFiniteType_prod`
-/

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry LanglandsStatement

namespace SatakeTheory.OpenWindow

/-- Products of smooth separated schemes of finite type over a field are such. -/
theorem smoothSeparatedFiniteType_prod {k : Type u} [Field k]
    {Y Z : Over (Spec (CommRingCat.of k))} (hY : smoothSeparatedFiniteType k Y)
    (hZ : smoothSeparatedFiniteType k Z) : smoothSeparatedFiniteType k (Y ⨯ Z) := by
  have := isMultiplicative_smooth.{u}
  have h₁ := isClosedUnderFiniteProducts_overObj (S := Spec (CommRingCat.of k)) @Smooth.{u}
  have h₂ := isClosedUnderFiniteProducts_overObj (S := Spec (CommRingCat.of k)) @IsSeparated.{u}
  have h₃ := isClosedUnderFiniteProducts_overObj (S := Spec (CommRingCat.of k)) @QuasiCompact.{u}
  exact ⟨ObjectProperty.prop_prod (MorphismProperty.overObj @Smooth.{u}) Y Z hY.1 hZ.1,
    ObjectProperty.prop_prod (MorphismProperty.overObj @IsSeparated.{u}) Y Z hY.2.1 hZ.2.1,
    ObjectProperty.prop_prod (MorphismProperty.overObj @QuasiCompact.{u}) Y Z hY.2.2 hZ.2.2⟩

end SatakeTheory.OpenWindow
