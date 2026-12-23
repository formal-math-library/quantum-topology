/-
A homotopy from the identity to a projection of finite rank exists on every union of components.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularPrimitive.FiniteRank
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularPrimitive.Parametrix
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularPrimitive.SideHomotopy

/-!
# Existence of a homotopy with a kernel

The smooth derivative of the parametrix is a combination of external products of closed forms and
an exact form, which is taken off the parametrix.  The operator of the new parametrix then is a
homotopy from the multiplication by a locally constant function without zeros to an operator of
finite rank; dividing by the function on the part gives the homotopy.

## Main results

* `QuantisationTheory.BVBFV.RegularPrimitive.exists_sideHomotopy`: the homotopy.
-/

open Module Set Function Manifold
open scoped Manifold ContDiff
open _root_.BVBFV (PowerVector sideForms)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.RegularPrimitive

variable {m : ℕ} {N : Type} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) N]
  [IsManifold (𝓡 (m + 1)) ∞ N] [T2Space N] [CompactSpace N]

omit [IsManifold (𝓡 (m + 1)) ∞ N] [T2Space N] [CompactSpace N] in
/-- A locally constant function is smooth. -/
theorem contMDiff_of_isLocallyConstant {f : N → ℝ} (hf : IsLocallyConstant f) :
    ContMDiff (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ f := fun y =>
  (contMDiffAt_const (c := f y)).congr_of_eventuallyEq (hf.eventually_eq y)

omit [T2Space N] [CompactSpace N] in
/-- A locally constant function commutes with the differential. -/
theorem extDeriv_locallyConstant_smul {f : N → ℝ} (hf : IsLocallyConstant f) {q : ℕ}
    (X : (y : N) → TangentSpace (𝓡 (m + 1)) y [⋀^Fin q]→L[ℝ] ℝ) :
    extDeriv (𝓡 (m + 1)) (fun y => f y • X y) = fun y => f y • extDeriv (𝓡 (m + 1)) X y := by
  funext y
  rw [extDeriv_congr_of_eventuallyEq (η' := f y • X)
    ((hf.eventually_eq y).mono fun z hz => congrArg (· • X z) hz), Manifold.extDeriv_smul]
  rfl

/-- Division of the identity by the factor, in degree zero. -/
theorem divided_identity_zero {W : Type*} [AddCommGroup W] [Module ℝ W] {κ : Type*} [Fintype κ]
    {c r : ℝ} {Y w α : W} {I : κ → ℝ} {a : κ → W} (h : c • Y = w + ∑ i, I i • a i)
    (hw : r • w = α) : c • r • Y = α - ∑ i, I i • (-1 : ℝ) • r • a i := by
  rw [smul_comm, h, smul_add, hw, Finset.smul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  exact congrArg (α + ·) (Finset.sum_congr rfl fun i _ => by module)

/-- Division of the identity by the factor, in positive degree. -/
theorem divided_identity_succ {W : Type*} [AddCommGroup W] [Module ℝ W] {κ : Type*} [Fintype κ]
    {c t s r : ℝ} {X Y w α : W} {I : κ → ℝ} {a : κ → W} (hts : c * t = s)
    (h : s • (X + c • Y) = w + s • ∑ i, I i • a i) (hw : r • w = α) :
    (c * t) • r • X + (c * s) • r • Y = α - ∑ i, I i • (-s) • r • a i := by
  have e : (c * t) • r • X + (c * s) • r • Y = r • (s • (X + c • Y)) := by
    rw [hts]
    module
  rw [e, h, smul_add, hw, Finset.smul_sum, Finset.smul_sum, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  exact congrArg (α + ·) (Finset.sum_congr rfl fun i _ => by module)

/-- **Existence.** On a union of components of a closed oriented manifold some kernel makes a
homotopy from the identity to a projection of finite rank. -/
theorem exists_sideHomotopy (oN : Manifold.Orientation (𝓡 (m + 1)) N) {s : Set N}
    (hs : IsClopen s) : Nonempty (SideHomotopy oN s) := by
  classical
  obtain ⟨η, D, hη, hD, hdD, hdη, hne⟩ := exists_parametrixKernel oN
  have hcD : D ∈ LocalCohomology.cocyclesOn (I := (𝓡 (m + 1)).prod (𝓡 (m + 1)))
      LocalCohomology.unrestricted univ (m + 1) :=
    ⟨fun x _ => ⟨hD.contDiffWithinAt x, trivial⟩, fun x _ => congrFun hdD x⟩
  obtain ⟨S, hS, μ, hμ', hμS⟩ :=
    LocalCohomology.exists_externalSpan_sub_mem_coboundariesOn oN oN hcD
  have hμ : IsSmoothForm ((𝓡 (m + 1)).prod (𝓡 (m + 1))) μ :=
    isSmoothForm_of_forall_contDiffWithinAt fun x => (hμ' x (mem_univ x)).1
  have hScl := LocalCohomology.externalSpan_le_cocyclesOn isOpen_univ (m + 1) hS
  rw [univ_prod_univ] at hScl
  have hSs := isSmoothForm_of_mem_cocyclesOn hScl
  have hdS : extDeriv ((𝓡 (m + 1)).prod (𝓡 (m + 1))) S = 0 :=
    funext fun x => hScl.2 x (mem_univ x)
  have hdμ : extDeriv ((𝓡 (m + 1)).prod (𝓡 (m + 1))) μ = D - S :=
    funext fun x => hμS x (mem_univ x)
  set η' := η + (-1 : ℝ) • μ
  have hη' : IsLogForm (pairReading η') := by
    rw [show pairReading η' = pairReading η + (-1 : ℝ) • pairReading μ from
      funext fun y => ContinuousAlternatingMap.ext fun _ => rfl]
    exact hη.add ((isLogForm_pairReading hμ).smul _)
  have hdη' : ∀ x : N × N, x.1 ≠ x.2 →
      extDeriv ((𝓡 (m + 1)).prod (𝓡 (m + 1))) η' x = S x := fun x hx => by
    rw [extDeriv_add_apply ((contDiffWithinAt_of_isLogForm hη hx).differentiableWithinAt (by simp))
      ((hμ.const_smul _).differentiableWithinAt x), Manifold.extDeriv_smul, hdμ, hdη x hx]
    show D x + (-1 : ℝ) • (D x - S x) = S x
    module
  obtain ⟨φ, -, hφc, hφ, hzero, hsucc⟩ := exists_diagonalFactor oN hη' hSs hdS hdη'
  set one := functionForm (𝓡 (m + 1)) fun _ : N => (1 : ℝ)
  have hone : IsSmoothForm (𝓡 (m + 1)) one := isSmoothForm_functionForm contMDiff_const
  have hφ0 : ∀ y, φ y ≠ 0 := fun y => by
    rw [hφ y, neg_ne_zero]
    have e := kernelValue_add_smul_kernel oN (isLogForm_pairReading hSs)
      (isLogForm_pairReading hμ.extDeriv) hone 1 0
    rw [kernelValue_one_exact oN hμ, smul_zero, add_zero,
      show pairReading S + (1 : ℝ) • pairReading (extDeriv ((𝓡 (m + 1)).prod (𝓡 (m + 1))) μ) =
        pairReading D from by
          rw [one_smul, hdμ]
          refine funext fun y => ContinuousAlternatingMap.ext fun v => ?_
          show S (y 0, y 1) _ + (D (y 0, y 1) _ - S (y 0, y 1) _) = D (y 0, y 1) _
          abel] at e
    rw [← e, kernelValue_one_apply oN hD y]
    exact hne y
  set ψ : N → ℝ := fun y => if y ∈ s then (φ y)⁻¹ else 0
  have hψc : IsLocallyConstant ψ := (IsLocallyConstant.iff_eventually_eq ψ).2 fun y => by
    by_cases hy : y ∈ s
    · filter_upwards [hs.isOpen.mem_nhds hy, hφc.eventually_eq y] with z hz hzφ
      simp only [ψ, if_pos hz, if_pos hy, hzφ]
    · filter_upwards [hs.compl.isOpen.mem_nhds hy] with z hz
      simp only [ψ, if_neg hy, if_neg (show z ∉ s from hz)]
  have hψ := contMDiff_of_isLocallyConstant (m := m) hψc
  choose k a b ha hb hT using exists_finiteRank oN hS
  set σ : ℕ → ℝ := fun q => -(-1 : ℝ) ^ ((m + 1) * q)
  have hkv : ∀ (q r : ℕ) (α : (y : N) → TangentSpace (𝓡 (m + 1)) y [⋀^Fin q]→L[ℝ] ℝ),
      kernelValue oN (fun y => ψ (y 0) • pairReading η' y) r α =
        fun x => ψ x • kernelValue oN (pairReading η') r α x :=
    fun q r α => kernelValue_fun_fst_smul oN ψ r (pairReading η') α
  have hfix : ∀ (q : ℕ), ∀ α ∈ sideForms (m + 1) N s q, (fun x => ψ x • φ x • α x) = α := by
    intro q α hα
    funext x
    by_cases hx : x ∈ s
    · simp only [ψ, if_pos hx, smul_smul, inv_mul_cancel₀ (hφ0 x), one_smul]
    · rw [hα.2 x hx, smul_zero, smul_zero]
  refine ⟨{
    kernel := fun y => ψ (y 0) • pairReading η' y
    isLogForm_kernel := isLogForm_pairFun_smul hη' (hψ.comp contMDiff_fst)
    coeff := (-1 : ℝ) ^ (m + 1)
    rank := k
    left := fun q i => ⟨σ q • fun x => ψ x • a q i x,
      ((ha q i).1.fun_smul hψ).const_smul _, fun x hx => by
        show σ q • ψ x • a q i x = 0
        simp only [ψ, if_neg hx, zero_smul, smul_zero]⟩
    right := b
    isSmoothForm_right := fun q i => (hb q i).1
    extDeriv_left := fun q i => by
      show extDeriv (𝓡 (m + 1)) (σ q • fun x => ψ x • a q i x) = 0
      rw [Manifold.extDeriv_smul, extDeriv_locallyConstant_smul hψc, (ha q i).2]
      funext x
      show σ q • ψ x • (0 : TangentSpace (𝓡 (m + 1)) x [⋀^Fin (q + 1)]→L[ℝ] ℝ) = 0
      rw [smul_zero, smul_zero]
    extDeriv_right := fun q i => (hb q i).2
    kernelValue_mem := fun q α hα => by
      rw [hkv]
      exact ⟨(isSmoothForm_kernelValue oN hη' hα.1 q).fun_smul hψ, fun x hx => by
        simp only [ψ, if_neg hx, zero_smul]⟩
    homotopy_zero := fun α hα => ?_
    homotopy_succ := fun q α hα => ?_ }⟩
  · funext x
    rw [hkv]
    simp only [Pi.smul_apply, Pi.sub_apply, Finset.sum_apply]
    have h := congrFun (hzero α hα.1) x
    simp only [hT 0 α hα.1, Pi.smul_apply, Pi.add_apply, Finset.sum_apply] at h
    have hw := congrFun (hfix 0 α hα) x
    simp only [σ, Nat.mul_zero, pow_zero]
    exact divided_identity_zero h hw
  · funext x
    rw [hkv, hkv, extDeriv_locallyConstant_smul hψc]
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Finset.sum_apply]
    have h := congrFun (hsucc q α hα.1) x
    simp only [hT (q + 1) α hα.1, Pi.smul_apply, Pi.add_apply, Finset.sum_apply] at h
    have hw := congrFun (hfix (q + 1) α hα) x
    have hts : (-1 : ℝ) ^ (m + 1) * (-1) ^ ((m + 1) * q) = (-1) ^ ((m + 1) * (q + 1)) := by
      rw [Nat.mul_succ, pow_add _ ((m + 1) * q), mul_comm]
    simp only [σ]
    exact divided_identity_succ hts h hw

end QuantisationTheory.BVBFV.RegularPrimitive

end
