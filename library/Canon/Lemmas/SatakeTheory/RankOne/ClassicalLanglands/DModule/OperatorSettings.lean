import Canon.DerivedGeometry.DifferentialOperatorSheaf

/-!
# Pullback of functions between opens

For a morphism `f : Y ⟶ Y'` of schemes over `k` and opens `U` of `Y` and `V` of `Y'` with
`U ⊆ f⁻¹(V)`, functions on `V` pull back to functions on `U`, compatibly with restriction.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace DerivedGeometry

namespace SatakeTheory.RankOne.ClassicalLanglands

variable {k : Type u} [CommRing k] {Y Y' : Over (Spec (CommRingCat.of k))}

attribute [local instance] sectionsAlgebra

/-- Functions on `V ⊆ Y'` as functions on an open `U ⊆ f⁻¹V`. -/
def pullbackSections (f : Y ⟶ Y') {U : Y.left.Opens} {V : Y'.left.Opens} (h : U ≤ f.left ⁻¹ᵁ V) :
    Γ(Y'.left, V) →ₐ[k] Γ(Y.left, U) where
  __ := (f.left.appLE V U h).hom
  commutes' c := by
    have e : Y'.hom.appLE ⊤ V (le_top.trans_eq Y'.hom.preimage_top.symm) ≫ f.left.appLE V U h =
        Y.hom.appLE ⊤ U (le_top.trans_eq Y.hom.preimage_top.symm) := by
      rw [Scheme.Hom.appLE_comp_appLE]
      simp only [Over.w f]
    change (((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
      Y'.hom.appLE ⊤ V _) ≫ f.left.appLE V U h).hom c = _
    rw [Category.assoc, e]
    rfl

lemma pullbackSections_restrict (f : Y ⟶ Y') {U : Y.left.Opens} {V V' : Y'.left.Opens}
    (h : U ≤ f.left ⁻¹ᵁ V') (hV : V' ≤ V) (a : Γ(Y'.left, V)) :
    pullbackSections f (h.trans ((Opens.map f.left.base).map (homOfLE hV)).le) a =
      pullbackSections f h (restrictSections Y' hV a) :=
  (ConcreteCategory.congr_hom (Scheme.Hom.map_appLE f.left h (homOfLE hV).op) a).symm

lemma restrict_pullbackSections (f : Y ⟶ Y') {U U' : Y.left.Opens} {V : Y'.left.Opens}
    (h : U ≤ f.left ⁻¹ᵁ V) (hU : U' ≤ U) (a : Γ(Y'.left, V)) :
    restrictSections Y hU (pullbackSections f h a) = pullbackSections f (hU.trans h) a :=
  ConcreteCategory.congr_hom (Scheme.Hom.appLE_map f.left h (homOfLE hU).op) a

end SatakeTheory.RankOne.ClassicalLanglands
