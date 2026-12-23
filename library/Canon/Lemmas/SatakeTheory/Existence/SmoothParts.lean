import Canon.DerivedGeometry.SmoothVarieties

/-!
# Open parts of smooth schemes

Open subschemes of smooth separated schemes of finite type over a field are such.

## Main result

* `SatakeTheory.smoothSeparatedFiniteType_of_isOpenImmersion`
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry

namespace SatakeTheory

/-- Open parts of smooth separated schemes of finite type over a field are such. -/
theorem smoothSeparatedFiniteType_of_isOpenImmersion {k : Type u} [Field k]
    {W Z : Over (Spec (CommRingCat.of k))} (hZ : smoothSeparatedFiniteType k Z) (j : W ⟶ Z)
    [IsOpenImmersion j.left] : smoothSeparatedFiniteType k W := by
  obtain ⟨_, _, _⟩ := hZ
  have := LocallyOfFiniteType.isLocallyNoetherian Z.hom
  change Smooth W.hom ∧ IsSeparated W.hom ∧ QuasiCompact W.hom
  rw [← Over.w j]
  exact ⟨inferInstance, inferInstance, inferInstance⟩

end SatakeTheory
