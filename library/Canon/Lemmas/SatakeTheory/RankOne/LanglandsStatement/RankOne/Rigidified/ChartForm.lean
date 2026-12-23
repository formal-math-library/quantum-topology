import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Rigidified.ChartGenerator

/-!
# The forms of charts on the neighbourhood times a scheme

The form of a chart with coordinate `t` is `t ∘ p₂ - t ∘ p₁` on the product of the first
neighbourhood of the diagonal of `X` with `S`. It generates the functions vanishing on the
diagonal, and the difference of the two inverse images of a function is the form times the
derivative of the function along `∂/∂t`.

## Main definitions

* `ClassicalLanglands.chartForm`: the form of a chart.

## Main results

* `ClassicalLanglands.exists_chartDerivative`: its properties.
* `ClassicalLanglands.chartForm_eq_mul`: forms of two charts.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite
  TopologicalSpace DerivedGeometry AlgebraicGeometry.Scheme.diagonalNeighbourhood
open SatakeTheory.RankOne.AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst (le_firstDiag_preimage)

namespace SatakeTheory.RankOne.ClassicalLanglands

open _root_.ClassicalLanglands

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] {X S : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {U : X.left.Opens}

/-- The second projection sees the points of the first. -/
theorem preimage_firstFst_whisker (W : (X ⊗ S).left.Opens) :
    (firstSnd X ▷ S).left ⁻¹ᵁ W ≤ (firstFst X ▷ S).left ⁻¹ᵁ W := by
  intro x hx
  obtain ⟨y, rfl⟩ := (surjective_firstDiag_whisker (X := X) (S := S)).surj x
  have h : (firstDiag X ▷ S).left ≫ (firstFst X ▷ S).left =
      (firstDiag X ▷ S).left ≫ (firstSnd X ▷ S).left := by
    rw [← Over.comp_left, ← Over.comp_left, SchemeTorsor.firstDiag_whisker_fst,
      SchemeTorsor.firstDiag_whisker_snd]
  change (firstFst X ▷ S).left ((firstDiag X ▷ S).left y) ∈ W
  rw [← Scheme.Hom.comp_apply, h, Scheme.Hom.comp_apply]
  exact hx

/-- **The form of a chart**: the difference of the two inverse images of the coordinate. -/
def chartForm (c : CoordinateSystem k Γ(X.left, U) (Fin 1)) {W : (X ⊗ S).left.Opens}
    (hW : W ≤ (SemiCartesianMonoidalCategory.fst X S).left ⁻¹ᵁ U) :
    Γ((firstOver X ⊗ S).left, (firstFst X ▷ S).left ⁻¹ᵁ W) :=
  pullSection (firstSnd X ▷ S) (preimage_firstSnd_whisker W)
      (pullSection (SemiCartesianMonoidalCategory.fst X S) hW (c.coord 0)) -
    pullSection (firstFst X ▷ S) le_rfl (pullSection (SemiCartesianMonoidalCategory.fst X S) hW
      (c.coord 0))

/-- The forms restrict to forms. -/
theorem map_chartForm (c : CoordinateSystem k Γ(X.left, U) (Fin 1))
    {W W' : (X ⊗ S).left.Opens} (hW : W ≤ (SemiCartesianMonoidalCategory.fst X S).left ⁻¹ᵁ U)
    (i : W' ≤ W) :
    (firstOver X ⊗ S).left.presheaf.map
        (homOfLE ((firstFst X ▷ S).left.preimage_mono i)).op (chartForm c hW) =
      chartForm c (i.trans hW) := by
  have e : ∀ (q : firstOver X ⊗ S ⟶ X ⊗ S)
      (h₁ : (firstFst X ▷ S).left ⁻¹ᵁ W ≤ q.left ⁻¹ᵁ W)
      (h₂ : (firstFst X ▷ S).left ⁻¹ᵁ W' ≤ q.left ⁻¹ᵁ W'),
      (firstOver X ⊗ S).left.presheaf.map (homOfLE ((firstFst X ▷ S).left.preimage_mono i)).op
          (pullSection q h₁ (pullSection (SemiCartesianMonoidalCategory.fst X S) hW (c.coord 0))) =
        pullSection q h₂ (pullSection (SemiCartesianMonoidalCategory.fst X S) (i.trans hW)
          (c.coord 0)) := fun q h₁ h₂ => by
    rw [InvariantFrame.map_pullSection, ← InvariantFrame.map_pullSection
      (SemiCartesianMonoidalCategory.fst X S) hW i]
    exact (ConcreteCategory.congr_hom (Scheme.Hom.map_appLE q.left h₂ (homOfLE i).op) _).symm
  rw [chartForm, chartForm, map_sub, e _ _ (preimage_firstSnd_whisker W'), e _ _ le_rfl]

variable [CharZero k] (hU : IsAffineOpen U) (c : CoordinateSystem k Γ(X.left, U) (Fin 1))

variable (S) in
/-- **The properties of the form of a chart.** -/
theorem exists_chartDerivative :
    ∃ D : ∀ W : (X ⊗ S).left.Opens, W ≤ (SemiCartesianMonoidalCategory.fst X S).left ⁻¹ᵁ U →
        Γ((X ⊗ S).left, W) →+ Γ((X ⊗ S).left, W),
      IsLiftedAlong (coordinateField hU c le_rfl 0) D ∧
      ∀ (W : (X ⊗ S).left.Opens) (hW : W ≤ (SemiCartesianMonoidalCategory.fst X S).left ⁻¹ᵁ U),
        chartForm c hW * chartForm c hW = 0 ∧
        pullSection (firstDiag X ▷ S) (le_firstDiag_preimage W) (chartForm c hW) = 0 ∧
        (Function.Bijective fun z : Γ((X ⊗ S).left, W) × Γ((X ⊗ S).left, W) =>
          pullSection (firstFst X ▷ S) le_rfl z.1 +
            pullSection (firstFst X ▷ S) le_rfl z.2 * chartForm c hW) ∧
        ∀ r, pullSection (firstSnd X ▷ S) (preimage_firstSnd_whisker W) r -
            pullSection (firstFst X ▷ S) le_rfl r =
          pullSection (firstFst X ▷ S) le_rfl (D W hW r) * chartForm c hW := by
  obtain ⟨g, D, hsq, -, hbij, hD, hsub⟩ := exists_chartGenerator S hU c
  have hg : ∀ (W : (X ⊗ S).left.Opens) (hW : W ≤ (SemiCartesianMonoidalCategory.fst X S).left ⁻¹ᵁ
    U), chartForm c hW =
      (firstOver X ⊗ S).left.presheaf.map
        (homOfLE ((firstFst X ▷ S).left.preimage_mono hW)).op g := fun W hW => by
    have ht : D W hW (pullSection (SemiCartesianMonoidalCategory.fst X S) hW (c.coord 0)) = 1 := by
      refine (hD.apply_fst le_rfl hW (c.coord 0)).trans ?_
      rw [coe_coordinateField, differentialFrameOn_op_apply, CoordinateSystem.deriv_coord,
        if_pos rfl, map_one]
    rw [chartForm, hsub W hW, ht, map_one, one_mul]
  refine ⟨D, hD, fun W hW => ⟨?_, ?_, ?_, fun r => (hsub W hW r).trans (by rw [hg W hW])⟩⟩
  · rw [hg W hW, ← map_mul, hsq, map_zero]
  · rw [chartForm, map_sub, pullSection_section SchemeTorsor.firstDiag_whisker_snd,
      pullSection_section SchemeTorsor.firstDiag_whisker_fst, sub_self]
  · simp only [hg W hW]
    exact hbij W hW

include hU in
/-- Multiples of the form by functions of the base determine the functions. -/
theorem pullSection_mul_chartForm_injective {W : (X ⊗ S).left.Opens}
    (hW : W ≤ (SemiCartesianMonoidalCategory.fst X S).left ⁻¹ᵁ U) {a b : Γ((X ⊗ S).left, W)}
    (h : pullSection (firstFst X ▷ S) le_rfl a * chartForm c hW =
      pullSection (firstFst X ▷ S) le_rfl b * chartForm c hW) : a = b := by
  obtain ⟨D, -, hprop⟩ := exists_chartDerivative S hU c
  refine congrArg Prod.snd ((hprop W hW).2.2.1.1 (a₁ := ((0 : _), a)) (a₂ := ((0 : _), b)) ?_)
  dsimp only
  rw [map_zero, zero_add, zero_add, h]

/-- **The forms of two charts differ by the derivative of the one coordinate along the other.** -/
theorem chartForm_eq_mul {U' : X.left.Opens} (c' : CoordinateSystem k Γ(X.left, U') (Fin 1))
    {V : X.left.Opens} (hV : V ≤ U) (hV' : V ≤ U') {W : (X ⊗ S).left.Opens}
    (hW : W ≤ (SemiCartesianMonoidalCategory.fst X S).left ⁻¹ᵁ V) :
    chartForm c' (hW.trans ((SemiCartesianMonoidalCategory.fst X S).left.preimage_mono hV')) =
      pullSection (firstFst X ▷ S) le_rfl (pullSection (SemiCartesianMonoidalCategory.fst X S) hW
          (vectorFieldApply (coordinateField hU c hV 0) (coordinateOn c' hV' 0))) *
        chartForm c (hW.trans ((SemiCartesianMonoidalCategory.fst X S).left.preimage_mono hV)) := by
  obtain ⟨D, hD, hprop⟩ := exists_chartDerivative S hU c
  rw [chartForm, ← InvariantFrame.pullSection_restrictSections
    (SemiCartesianMonoidalCategory.fst X S) hV' hW (c'.coord 0),
    (hprop W _).2.2.2, hD.apply_fst hV hW]
  rfl

end SatakeTheory.RankOne.ClassicalLanglands

end
