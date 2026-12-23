/-
Smaller spaces of residual fields are BV subbundles with an acyclic complement.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.AcyclicFibre
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.EmbeddedReduction
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.ResidualDifferential

/-!
# Smaller spaces of residual fields as BV subbundles

A matrix exhibits a smaller space of residual fields inside a larger one exactly if it makes the
smaller one a BV subbundle of the larger one, which is then the odd symplectic product of the image
and an acyclic complement, that is, a hedgehog fibration over the smaller one.

## Main definitions

* `QuantisationTheory.BVBFV.HaveSameClasses`: residual fields of two spaces in the same classes.

## Main results

* `QuantisationTheory.BVBFV.isResidualReduction_iff_isBVSubbundle`
-/

open scoped Manifold ContDiff Classical Matrix
open Module BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type}

/-- The residual fields `v` of `W` and `x` of `W'` are in the **same classes**: when the forms for
which they stand are closed, they are cohomologous. -/
def HaveSameClasses (W W' : ResidualSpace P) (v : Bool × ι × W.Res → ℝ)
    (x : Bool × ι × W'.Res → ℝ) : Prop :=
  ∀ (q : ℕ) (i : ι),
    (∀ α α' : P.closedA q, α.1 = formA W q (fun r => v (true, i, r)) →
      α'.1 = formA W' q (fun t => x (true, i, t)) → P.classA q α = P.classA q α') ∧
    ∀ β β' : P.closedB q, β.1 = formB W q (fun r => v (false, i, r)) →
      β'.1 = formB W' q (fun t => x (false, i, t)) → P.classB q β = P.classB q β'

variable [Fintype ι] {W W' : ResidualSpace P} {M : Bool → W'.Res → W.Res → ℝ}

/-- The fibration undoes the zero section. -/
theorem fibration_zeroSection_self (hM : IsResidualReduction W W' M) (g : ℤ)
    (x : residualPart W' ι g) : fibration hM.1 g (zeroSection hM.1 g x) = x :=
  apply_adjoint isOddSymplectic_residualForm (b := residualForm W ι) (Φ := zeroSection hM.1)
    (fun _ _ x y => (coordinatePairing_vecMul hM x.1 y.1).1)
    (fun _ _ => residualForm_zeroSection hM.1) g x

/-- A space of residual fields is the product of the image of a smaller one and of the fibre. -/
theorem isSymplecticProduct_zeroSection (hM : IsResidualReduction W W' M) :
    IsSymplecticProduct (residualForm W ι) (fun g => LinearMap.range (zeroSection (ι := ι) hM.1 g))
      fun g => LinearMap.ker (fibration (ι := ι) hM.1 g) := by
  refine ⟨fun g => ?_, ?_⟩
  · have h := fibration_zeroSection_self (ι := ι) hM g
    refine IsCompl.of_le ?_ fun v _ => Submodule.mem_sup.2 ⟨_, ⟨fibration hM.1 g v, rfl⟩,
      v - zeroSection hM.1 g (fibration hM.1 g v), ?_, add_sub_cancel _ _⟩
    · rintro _ ⟨⟨x, rfl⟩, hx⟩
      rw [Submodule.mem_bot, ← h x, LinearMap.mem_ker.1 hx, map_zero]
    · rw [LinearMap.mem_ker, map_sub, h, sub_self]
  · rintro g h _ ⟨x, rfl⟩ c hc
    rw [residualForm_zeroSection, LinearMap.mem_ker.1 hc, map_zero]

/-- The zero section keeps the classes of closed fields. -/
theorem haveSameClasses_zeroSection (hM : IsResidualReduction W W' M) {g : ℤ}
    (x : residualPart W' ι g) : HaveSameClasses W W' (zeroSection hM.1 g x).1 x.1 := by
  intro q i
  refine ⟨fun α α' hα hα' => ?_, fun β β' hβ hβ' => ?_⟩
  · refine hM.2.2.2.2.1 q (fun t => if W'.deg t = q then x.1 (true, i, t) else 0) α' α
      (fun t ht => if_neg ht) fun y w => ⟨?_, ?_⟩
    · rw [hα', formA_apply]
      refine Finset.sum_congr rfl fun t _ => ?_
      split_ifs with ht
      · rfl
      · exact (mul_eq_zero_of_right _ (wedgeValue_singleton_of_ne ht _ w)).trans
          (mul_eq_zero_of_right _ (wedgeValue_singleton_of_ne ht _ w)).symm
    · rw [hα, formA_apply]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hr : W.deg r = q
      · refine congrArg (· * _) ((vecMul_reductionMatrix_apply x.1 true i r).trans
          (Finset.sum_congr rfl fun t _ => ?_))
        split_ifs with ht
        · rfl
        · rw [hM.1 true t r (hr.trans_ne (Ne.symm ht)), mul_zero, mul_zero]
      · exact (mul_eq_zero_of_right _ (wedgeValue_singleton_of_ne hr _ w)).trans
          (mul_eq_zero_of_right _ (wedgeValue_singleton_of_ne hr _ w)).symm
  · refine hM.2.2.2.2.2 q (fun t => if n + 1 - W'.deg t = q then x.1 (false, i, t) else 0) β' β
      (fun t ht => if_neg ht) fun y w => ⟨?_, ?_⟩
    · rw [hβ', formB_apply]
      refine Finset.sum_congr rfl fun t _ => ?_
      split_ifs with ht
      · rfl
      · exact (mul_eq_zero_of_right _ (wedgeValue_singleton_of_ne ht _ w)).trans
          (mul_eq_zero_of_right _ (wedgeValue_singleton_of_ne ht _ w)).symm
    · rw [hβ, formB_apply]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hr : n + 1 - W.deg r = q
      · refine congrArg (· * _) ((vecMul_reductionMatrix_apply x.1 false i r).trans
          (Finset.sum_congr rfl fun t _ => ?_))
        split_ifs with ht
        · rfl
        · rw [hM.1 false t r fun e => ht (e ▸ hr), mul_zero, mul_zero]
      · exact (mul_eq_zero_of_right _ (wedgeValue_singleton_of_ne hr _ w)).trans
          (mul_eq_zero_of_right _ (wedgeValue_singleton_of_ne hr _ w)).symm

/-- **A smaller space of residual fields is a BV subbundle with an acyclic complement.**  `M`
exhibits `W'` inside `W` if and only if the map `Φ` that it gives makes `W'` a BV subbundle of `W`,
and `W` is the odd symplectic product of the image of `Φ` and an acyclic complement `C`, that is, a
hedgehog fibration `π` over `W'` with section `Φ` and fibre `C`; here `Φ` commutes with the
differentials and keeps the classes of closed fields. -/
theorem isResidualReduction_iff_isBVSubbundle [Nonempty ι] :
    IsResidualReduction W W' M ↔
      ∃ (Φ : ∀ g, residualPart W' ι g →ₗ[ℝ] residualPart W ι g)
        (C : ∀ g, Submodule ℝ (residualPart W ι g))
        (π : ∀ g, residualPart W ι g →ₗ[ℝ] residualPart W' ι g),
        (∀ g x, (Φ g x).1 = x.1 ᵥ* reductionMatrix W W' ι M) ∧
        IsBVSubbundle (residualForm W ι) (residualForm W' ι) Φ ∧
        IsSymplecticProduct (residualForm W ι) (fun g => LinearMap.range (Φ g)) C ∧
        IsAcyclic (fieldDifferential W ι) C ∧
        IsHedgehog (residualForm W ι) (residualForm W' ι) π ∧
        (∀ g, LinearMap.ker (π g) = C g) ∧ (∀ g x, π g (Φ g x) = x) ∧
        ∀ g x, fieldDifferential W ι g (Φ g x) = Φ (g - 1) (fieldDifferential W' ι g x) ∧
          HaveSameClasses W W' (Φ g x).1 x.1 := by
  refine ⟨fun hM => ⟨zeroSection hM.1, _, fibration hM.1, fun _ _ => rfl,
    isBVSubbundle_of_apply_eq isOddSymplectic_residualForm
      (fun _ _ x y => (coordinatePairing_vecMul hM x.1 y.1).1)
      fun _ _ => residualForm_zeroSection hM.1,
    isSymplecticProduct_zeroSection hM, isAcyclic_ker_fibration hM, isHedgehog_fibration hM,
    fun _ => rfl, fibration_zeroSection_self hM, fun g x =>
      ⟨zeroSection_fieldDifferential hM g x, haveSameClasses_zeroSection hM x⟩⟩, ?_⟩
  rintro ⟨Φ, C, π, hΦ, hsub, -, -, -, -, -, hd⟩
  refine isResidualReduction_of_vecMul (ι := ι) (fun g x hx => ?_) (fun g h x hx y hy => ?_)
    (fun g x hx => ?_) fun q i x hx => ?_
  · exact hΦ g ⟨x, hx⟩ ▸ (Φ g ⟨x, hx⟩).2
  · rw [← hΦ g ⟨x, hx⟩, ← hΦ h ⟨y, hy⟩]
    exact hsub.1 g h ⟨x, hx⟩ ⟨y, hy⟩
  · rw [← hΦ g ⟨x, hx⟩]
    exact (congrArg Subtype.val (hd g ⟨x, hx⟩).1).trans (hΦ _ _)
  · rw [← hΦ _ ⟨x, hx⟩]
    exact ((hd _ ⟨x, hx⟩).2 q i).1

end QuantisationTheory.BVBFV
