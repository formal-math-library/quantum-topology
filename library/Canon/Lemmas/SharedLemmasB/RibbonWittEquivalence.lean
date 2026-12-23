/-
Witt equivalence of modular categories, with and without their twists.
-/
import Canon.DefectTQFT.Walls.WittEquivalence
import Canon.Lemmas.DefectTQFT.Walls.GaussObstruction
import Canon.Lemmas.DefectTQFT.Walls.LocalModular
import Canon.Lemmas.DefectTQFT.Walls.SemionTwists
import Canon.Lemmas.TensorCat.WittGroup.ClassGroup

/-!
# Witt equivalence with and without twists

Two modular categories `C` and `D` are Witt equivalent when `C ⊠ D^rev` is the Drinfeld centre of a
fusion category: as a braided category (`TensorCat.IsWittRelated`, which is
`TensorCat.IsWittEquivalent`), or as a ribbon category, for a spherical fusion category
(`DefectTQFT.IsRibbonWittEquivalent`).

## Main results

* `SharedLemmasB.isWittEquivalent_of_isRibbonWittEquivalent`: the second relation implies the first.
* `SharedLemmasB.isWittEquivalent_and_not_isRibbonWittEquivalent`: not conversely, as one braided
  category may have two twists.
-/

universe v

open CategoryTheory MonoidalCategory TensorCat DefectTQFT

namespace SharedLemmasB

variable {k : Type v} [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {D : Type (v + 1)} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] [RightRigidCategory D] {θ' : 𝟭 D ≅ 𝟭 D}

/-- Modular categories that are Witt equivalent with their twists are so without them: the product
`C ⊠ D^rev` is a Drinfeld centre. -/
theorem isWittRelated_of_isRibbonWittEquivalent (h : IsRibbonWittEquivalent k θ θ') :
    IsWittRelated k C D := by
  obtain ⟨hC, hD, S, _, _, _, _, _, _, hS, P, L, G, _, hI, hG, hb, -⟩ := h
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := S)
  have := IsMultitensor.monoidalLinear (k := k) (C := S)
  obtain rfl := hI.preadditive_eq
  obtain rfl := hI.linear_eq
  exact ⟨hC.1.1, hD.1.1, Walls.hasTrivialMugerCenter_of_isModular hC,
    Walls.hasTrivialMugerCenter_of_isModular hD, DrinfeldCenter S, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, G, inferInstance, hG, hb, S, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    IsBraidedEquivalent.refl k _⟩

/-- **Witt equivalence with twists**: modular categories that are Witt equivalent with their twists
are Witt equivalent braided fusion categories. -/
theorem isWittEquivalent_of_isRibbonWittEquivalent (h : IsRibbonWittEquivalent k θ θ') :
    IsWittEquivalent k C D := by
  have h' := isWittRelated_of_isRibbonWittEquivalent h
  exact NondegenerateBraidedFusionCat.wittClass_eq_iff_isWittEquivalent.1
    ((NondegenerateBraidedFusionCat.wittClass_eq_iff_isWittRelated
      (C := ⟨C, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, h'.1,
        h'.2.2.1⟩)
      (D := ⟨D, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, h'.2.1,
        h'.2.2.2.1⟩)).2 h')

/-- The two twists of the semion belong to one braided category, which is Witt equivalent to itself,
but the modular categories are not Witt equivalent. -/
theorem isWittEquivalent_and_not_isRibbonWittEquivalent :
    IsWittEquivalent ℂ SemionTwists.Semion SemionTwists.Semion ∧
      ¬ IsRibbonWittEquivalent ℂ SemionTwists.theta SemionTwists.flipped := by
  let S : NondegenerateBraidedFusionCat.{0, 0} ℂ :=
    ⟨SemionTwists.Semion, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      SemionTwists.isModular_theta.1.1,
      Walls.hasTrivialMugerCenter_of_isModular SemionTwists.isModular_theta⟩
  refine ⟨NondegenerateBraidedFusionCat.wittClass_eq_iff_isWittEquivalent.1 (Eq.refl S.wittClass),
    ?_⟩
  rintro ⟨hC, hD, S, _, _, _, _, _, _, hS, P, L, G, _, hI, hG, hb, ht⟩
  exact SemionTwists.gaussSum_mul_ne (Walls.gaussSum_mul_eq_of_center hC.1 hD.1 P L hI G hG hb ht)

end SharedLemmasB
