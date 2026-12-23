/-
The operator of a combination of external products of closed forms has finite rank.
-/
import Canon.Lemmas.Manifold.LocalCohomology.ProductPeriods
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularPrimitive.DiagonalIdentity

/-!
# Kernels of finite rank

The operator of the product of a closed form at the first point and a closed form at the second
pairs with the second and puts the first in its place.  An exact kernel gives no function under
the integral over the slices.

## Main results

* `QuantisationTheory.BVBFV.RegularPrimitive.exists_finiteRank`: the operator of a combination of
  external products of closed forms.
* `QuantisationTheory.BVBFV.RegularPrimitive.kernelValue_one_exact`: an exact kernel on one.
* `QuantisationTheory.BVBFV.RegularPrimitive.kernelValue_one_apply`: a smooth kernel on one.

This file contains lemmas and auxiliary definitions only.
-/

open Module Set Function Manifold
open scoped Manifold ContDiff
open _root_.BVBFV (PowerVector)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.RegularPrimitive

variable {n : ℕ} {N : Type} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]

/-- A closed form on the whole manifold is smooth. -/
theorem isSmoothForm_of_mem_cocyclesOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ}
    {ζ : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ}
    (h : ζ ∈ LocalCohomology.cocyclesOn (I := I) LocalCohomology.unrestricted univ k) :
    IsSmoothForm I ζ :=
  isSmoothForm_of_forall_contDiffWithinAt fun x => (h.1 x (mem_univ x)).1

variable [T2Space N] [CompactSpace N] (oN : Manifold.Orientation (𝓡 n) N)

/-- **The pairing through an external product** is the product of the pairings. -/
theorem pairValue_externalWedge (hn : n ≠ 0) {i j p q : ℕ} (hij : i + j = n) (hpq : p + q = n)
    {A : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin i]→L[ℝ] ℝ} (hA : IsSmoothForm (𝓡 n) A)
    {B : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin j]→L[ℝ] ℝ} (hB : IsSmoothForm (𝓡 n) B)
    {β : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin p]→L[ℝ] ℝ} (hβ : IsSmoothForm (𝓡 n) β)
    {α : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ} (hα : IsSmoothForm (𝓡 n) α) :
    pairValue oN (pairReading (LocalCohomology.externalWedge A B)) β α =
      formPairing oN β A * formPairing oN B α := by
  set A' := pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) (Prod.fst : N × N → N) A
  set B' := pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) (Prod.snd : N × N → N) B
  set α' := pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) (Prod.snd : N × N → N) α
  set β' := pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) (Prod.fst : N × N → N) β
  have hK : IsSmoothForm ((𝓡 n).prod (𝓡 n)) (LocalCohomology.externalWedge A B) :=
    WedgeAlgebra.isSmoothForm_wedgeForms (hA.pullback contMDiff_fst) (hB.pullback contMDiff_snd)
  rw [pairValue_pairReading oN hn hK hβ hα (by omega)]
  have e : Manifold.wedgeForms β' (Manifold.wedgeForms (Manifold.wedgeForms A' B') α') =
      LocalCohomology.castForm (by omega)
        (Manifold.wedgeForms (Manifold.wedgeForms β' A') (Manifold.wedgeForms B' α')) := by
    rw [LocalCohomology.wedgeForms_assoc A' B' α', LocalCohomology.wedgeForms_castForm_right,
      LocalCohomology.wedgeForms_assoc β' A' (Manifold.wedgeForms B' α'),
      LocalCohomology.castForm_castForm]
  show Manifold.integral _ _ (Manifold.wedgeForms β' (Manifold.wedgeForms
    (Manifold.wedgeForms A' B') α')) = _
  rw [e, LocalCohomology.integral_castForm, ← WedgeAlgebra.pullback_wedgeForms,
    ← WedgeAlgebra.pullback_wedgeForms]
  by_cases h : p + i = n
  · exact WedgeAlgebra.integral_wedgeForms_fst_snd oN oN
      (h.trans finrank_euclideanSpace_fin.symm)
      ((show j + q = n by omega).trans finrank_euclideanSpace_fin.symm)
      (WedgeAlgebra.isSmoothForm_wedgeForms hβ hA).continuousInCharts
      (WedgeAlgebra.isSmoothForm_wedgeForms hB hα).continuousInCharts
  · rw [formPairing_of_degree_ne oN h, zero_mul]
    have hfr : p + i + (j + q) =
        finrank ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) := by
      rw [finrank_prod, finrank_euclideanSpace_fin]
      omega
    have h0 : Manifold.wedgeForms (pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) (Prod.fst : N × N → N)
        (Manifold.wedgeForms β A)) (pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) (Prod.snd : N × N → N)
        (Manifold.wedgeForms B α)) = 0 := by
      rcases lt_or_gt_of_ne h with hl | hl
      · rw [form_eq_zero_of_gt (show n < j + q by omega) (Manifold.wedgeForms B α), pullback_zero]
        rw [← zero_smul ℝ (0 : (x : N × N) → TangentSpace ((𝓡 n).prod (𝓡 n)) x
          [⋀^Fin (j + q)]→L[ℝ] ℝ), LocalCohomology.wedgeForms_smul_right, zero_smul]
      · rw [form_eq_zero_of_gt hl (Manifold.wedgeForms β A), pullback_zero,
          LocalCohomology.wedgeForms_zero_left]
    rw [h0, ← zero_smul ℝ (0 : (x : N × N) → TangentSpace ((𝓡 n).prod (𝓡 n)) x
        [⋀^Fin (p + i + (j + q))]→L[ℝ] ℝ), LocalCohomology.integral_smul_form _ _ _ hfr, zero_mul]

variable {d : ℕ} {N : Type} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin (d + 1))) N]
  [IsManifold (𝓡 (d + 1)) ∞ N] [T2Space N] [CompactSpace N]
  (oN : Manifold.Orientation (𝓡 (d + 1)) N)

/-- On degree `q` the operator of `T` pairs with finitely many closed forms and puts closed forms
in their place. -/
def HasFiniteRank (T : (x : N × N) → TangentSpace ((𝓡 (d + 1)).prod (𝓡 (d + 1))) x
    [⋀^Fin (d + 1)]→L[ℝ] ℝ) (q : ℕ) : Prop :=
  ∃ (k : ℕ) (a : Fin k → (y : N) → TangentSpace (𝓡 (d + 1)) y [⋀^Fin q]→L[ℝ] ℝ)
    (b : Fin k → (y : N) → TangentSpace (𝓡 (d + 1)) y [⋀^Fin (d + 1 - q)]→L[ℝ] ℝ),
    (∀ i, IsSmoothForm (𝓡 (d + 1)) (a i) ∧ extDeriv (𝓡 (d + 1)) (a i) = 0) ∧
    (∀ i, IsSmoothForm (𝓡 (d + 1)) (b i) ∧ extDeriv (𝓡 (d + 1)) (b i) = 0) ∧
    ∀ α : (y : N) → TangentSpace (𝓡 (d + 1)) y [⋀^Fin q]→L[ℝ] ℝ, IsSmoothForm (𝓡 (d + 1)) α →
      kernelValue oN (pairReading T) q α = ∑ i, formPairing oN (b i) α • a i

/-- **The operator of a combination of external products of closed forms has finite rank.** -/
theorem exists_finiteRank {S : (x : N × N) → TangentSpace ((𝓡 (d + 1)).prod (𝓡 (d + 1))) x
      [⋀^Fin (d + 1)]→L[ℝ] ℝ}
    (hS : S ∈ LocalCohomology.externalSpan (univ : Set N) (d + 1)) (q : ℕ) :
    HasFiniteRank oN S q := by
  rcases le_or_gt q (d + 1) with hq | hq
  swap
  · exact ⟨0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun α _ => (form_eq_zero_of_gt hq _).trans (form_eq_zero_of_gt hq _).symm⟩
  suffices h : IsSmoothForm ((𝓡 (d + 1)).prod (𝓡 (d + 1))) S ∧ HasFiniteRank oN S q from h.2
  induction hS using Submodule.span_induction with
  | mem T hT =>
    obtain ⟨i, j, hij, A, B, hA, hB, rfl⟩ := hT
    have hA' := isSmoothForm_of_mem_cocyclesOn hA
    have hB' := isSmoothForm_of_mem_cocyclesOn hB
    have hK : IsSmoothForm ((𝓡 (d + 1)).prod (𝓡 (d + 1))) (LocalCohomology.externalWedge A B) :=
      WedgeAlgebra.isSmoothForm_wedgeForms (hA'.pullback contMDiff_fst)
        (hB'.pullback contMDiff_snd)
    have hKc : IsSmoothForm ((𝓡 (d + 1)).prod (𝓡 (d + 1)))
        (LocalCohomology.castForm hij (LocalCohomology.externalWedge A B)) := by
      have : ∀ {l l' : ℕ} (e : l = l')
          {F : (x : N × N) → TangentSpace ((𝓡 (d + 1)).prod (𝓡 (d + 1))) x [⋀^Fin l]→L[ℝ] ℝ},
          IsSmoothForm ((𝓡 (d + 1)).prod (𝓡 (d + 1))) F → IsSmoothForm
            ((𝓡 (d + 1)).prod (𝓡 (d + 1))) (LocalCohomology.castForm e F) := fun e _ hF => by
        subst e
        exact hF
      exact this hij hK
    have hpair : ∀ {p : ℕ} (κ : (y : N) → TangentSpace (𝓡 (d + 1)) y [⋀^Fin p]→L[ℝ] ℝ),
        IsSmoothForm (𝓡 (d + 1)) κ → p + q = d + 1 →
        ∀ α : (y : N) → TangentSpace (𝓡 (d + 1)) y [⋀^Fin q]→L[ℝ] ℝ,
          IsSmoothForm (𝓡 (d + 1)) α →
          formPairing oN κ (kernelValue oN (pairReading
            (LocalCohomology.castForm hij (LocalCohomology.externalWedge A B))) q α) =
            formPairing oN κ A * formPairing oN B α := fun κ hκ hp α hα => by
      rw [← pairValue_eq_formPairing oN (show d + 1 + q - (d + 1) = q by omega),
        ← pairValue_externalWedge oN (Nat.succ_ne_zero d) hij hp hA' hB' hκ hα]
      clear hκ hα hKc
      revert hij
      generalize d + 1 = l at *
      rintro rfl
      rfl
    refine ⟨hKc, ?_⟩
    by_cases hi : i = q
    · subst hi
      have hj : j = d + 1 - i := by omega
      subst hj
      refine ⟨1, fun _ => A, fun _ => B, fun _ => ⟨hA', funext fun y => hA.2 y (mem_univ y)⟩,
        fun _ => ⟨hB', funext fun y => hB.2 y (mem_univ y)⟩, fun α hα => ?_⟩
      rw [Fin.sum_univ_one, ← sub_eq_zero]
      have hT := isSmoothForm_kernelValue oN (isLogForm_pairReading hKc) hα i
      refine eq_zero_of_forall_integral_wedge_eq_zero oN (show d + 1 - i + i = d + 1 by omega)
        (hT.sub (hA'.const_smul _)) fun κ hκ => ?_
      show formPairing oN κ _ = 0
      rw [formPairing_sub oN hκ hT (hA'.const_smul _), formPairing_smul oN _ hκ hA',
        hpair κ hκ (by omega) α hα]
      ring
    · refine ⟨0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
        fun α hα => ?_⟩
      rw [Finset.univ_eq_empty, Finset.sum_empty]
      refine eq_zero_of_forall_integral_wedge_eq_zero oN (show d + 1 - q + q = d + 1 by omega)
        (isSmoothForm_kernelValue oN (isLogForm_pairReading hKc) hα q) fun κ hκ => ?_
      show formPairing oN κ _ = 0
      rw [hpair κ hκ (by omega) α hα, formPairing_of_degree_ne oN
        (show d + 1 - q + i ≠ d + 1 by omega), zero_mul]
  | zero =>
    refine ⟨isSmoothForm_zero, 0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun α hα => ?_⟩
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    have h0 : pairReading (0 : (x : N × N) → TangentSpace ((𝓡 (d + 1)).prod (𝓡 (d + 1))) x
        [⋀^Fin (d + 1)]→L[ℝ] ℝ) = 0 :=
      funext fun y => ContinuousAlternatingMap.ext fun _ => rfl
    rw [h0]
    have h := kernelValue_add_smul_kernel oN (d := d + 1) isLogForm_zero isLogForm_zero hα 1 q
    rwa [one_smul, one_smul, add_zero, eq_comm, add_eq_left] at h
  | add T T' _ _ hT hT' =>
    obtain ⟨hs, k, a, b, ha, hb, h⟩ := hT
    obtain ⟨hs', k', a', b', ha', hb', h'⟩ := hT'
    refine ⟨hs.add hs', k + k', Fin.append a a', Fin.append b b', fun i => ?_, fun i => ?_,
      fun α hα => ?_⟩
    · induction i using Fin.addCases with
      | left i => rw [Fin.append_left]; exact ha i
      | right i => rw [Fin.append_right]; exact ha' i
    · induction i using Fin.addCases with
      | left i => rw [Fin.append_left]; exact hb i
      | right i => rw [Fin.append_right]; exact hb' i
    · rw [show pairReading (T + T') = pairReading T + (1 : ℝ) • pairReading T' by
          rw [one_smul]; exact funext fun y => ContinuousAlternatingMap.ext fun _ => rfl,
        kernelValue_add_smul_kernel oN (isLogForm_pairReading hs) (isLogForm_pairReading hs') hα,
        one_smul, Fin.sum_univ_add, h α hα, h' α hα]
      simp only [Fin.append_left, Fin.append_right]
  | smul c T _ hT =>
    obtain ⟨hs, k, a, b, ha, hb, h⟩ := hT
    refine ⟨hs.const_smul c, k, fun i => c • a i, b, fun i => ⟨(ha i).1.const_smul c, ?_⟩, hb,
      fun α hα => ?_⟩
    · rw [Manifold.extDeriv_smul, (ha i).2, smul_zero]
    · rw [show pairReading (c • T) = pairReading T + (c - 1) • pairReading T by
          rw [sub_smul, one_smul, add_sub_cancel]
          exact funext fun y => ContinuousAlternatingMap.ext fun _ => rfl,
        kernelValue_add_smul_kernel oN (isLogForm_pairReading hs) (isLogForm_pairReading hs) hα,
        sub_smul, one_smul, add_sub_cancel, h α hα, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

/-- **An exact kernel on one.** -/
theorem kernelValue_one_exact
    {T : (x : N × N) → TangentSpace ((𝓡 (d + 1)).prod (𝓡 (d + 1))) x [⋀^Fin d]→L[ℝ] ℝ}
    (hT : IsSmoothForm ((𝓡 (d + 1)).prod (𝓡 (d + 1))) T) :
    kernelValue oN (pairReading (extDeriv ((𝓡 (d + 1)).prod (𝓡 (d + 1))) T)) 0
      (functionForm (𝓡 (d + 1)) fun _ => 1) = 0 := by
  set one := functionForm (𝓡 (d + 1)) fun _ : N => (1 : ℝ)
  have hone : IsSmoothForm (𝓡 (d + 1)) one := isSmoothForm_functionForm contMDiff_const
  have hd1 : extDeriv (𝓡 (d + 1)) one = 0 := extDeriv_constOfIsEmpty_const (1 : ℝ)
  refine eq_zero_of_forall_integral_wedge_eq_zero oN (Nat.add_zero (d + 1))
    (isSmoothForm_kernelValue oN (isLogForm_pairReading hT.extDeriv) hone 0) fun κ hκ => ?_
  show formPairing oN κ _ = 0
  rw [← pairValue_eq_formPairing oN (show d + 1 + 0 - (d + 1) = 0 by omega)]
  have h := pairValue_pairReading_stokes oN (Nat.succ_ne_zero d) hT hκ hone (by omega)
  rw [form_eq_zero_of_gt (Nat.lt_succ_self _) (extDeriv (𝓡 (d + 1)) κ), hd1] at h
  have h1 : pairValue oN (pairReading T)
      (0 : (y : N) → TangentSpace (𝓡 (d + 1)) y [⋀^Fin (d + 1 + 1)]→L[ℝ] ℝ) one = 0 :=
    formPairing_zero_left oN _
  have h2 : pairValue oN (pairReading T) κ
      (0 : (y : N) → TangentSpace (𝓡 (d + 1)) y [⋀^Fin (0 + 1)]→L[ℝ] ℝ) = 0 := by
    rw [pairValue, kernelValue_zero_form oN (isLogForm_pairReading hT),
      formPairing_zero_right oN hκ]
  rw [h1, h2, mul_zero, zero_add, add_zero] at h
  exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ (by norm_num))

/-- **A smooth kernel on one** is the integral over the slice. -/
theorem kernelValue_one_apply
    {K : (x : N × N) → TangentSpace ((𝓡 (d + 1)).prod (𝓡 (d + 1))) x [⋀^Fin (d + 1)]→L[ℝ] ℝ}
    (hK : IsSmoothForm ((𝓡 (d + 1)).prod (𝓡 (d + 1))) K) (y : N) :
    kernelValue oN (pairReading K) 0 (functionForm (𝓡 (d + 1)) fun _ => 1) y ![] =
      Manifold.integral (𝓡 (d + 1)) oN (fun z => (K (y, z)).compContinuousLinearMap
        (show EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ]
            TangentSpace ((𝓡 (d + 1)).prod (𝓡 (d + 1))) (y, z) from
          ContinuousLinearMap.inr ℝ _ _)) := by
  have h : 0 + finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = d + 1 + 0 := by
    rw [finrank_euclideanSpace_fin, Nat.zero_add, Nat.add_zero]
  rw [kernelValue_pairReading_apply oN (Nat.succ_ne_zero d) hK
    (isSmoothForm_functionForm contMDiff_const) h y ![]]
  refine Eq.trans ?_ (LocalCohomology.integral_castForm oN
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d + 1)).symm _)
  refine congrArg _ (funext fun z => ContinuousAlternatingMap.ext fun w => ?_)
  rw [LocalCohomology.castForm_apply, sliceRight_apply]
  refine (congrArg (fun F : (EuclideanSpace ℝ (Fin (d + 1)) × EuclideanSpace ℝ (Fin (d + 1)))
      [⋀^Fin (d + 1 + 0)]→L[ℝ] ℝ => F (elimVectors h ![] w)) (wedgeAt_degree_zero_right
    (E := EuclideanSpace ℝ (Fin (d + 1)) × EuclideanSpace ℝ (Fin (d + 1))) _ _)).trans ?_
  refine Eq.trans (one_mul _) (congrArg (K (y, z)) (funext fun i => ?_))
  rw [elimVectors, show (ContinuousAlternatingMap.appendSlots h).symm i =
    Sum.inr (finCongr finrank_euclideanSpace_fin.symm i) from
      (Equiv.symm_apply_eq _).2 (Fin.ext (Nat.zero_add _).symm)]
  rfl

end QuantisationTheory.BVBFV.RegularPrimitive

end
