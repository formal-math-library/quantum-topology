/-
Small displacements along a cone-locus.
-/
import Canon.Lemmas.Manifold.GermExtension
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Small displacements along a cone-locus

A smooth displacement depending on a time, compactly supported in the other variables and zero at
time zero, is at small times small and half-Lipschitz in the displaced variable.  A smooth motion
which starts at the identity, cut off, is such a displacement.

## Main results

* `Topology.Conical.eventually_small_lipschitz`.
* `Topology.Conical.exists_cutoff_motion`.
-/

open Set Filter
open scoped NNReal Topology

noncomputable section

namespace Topology.Conical

variable {P F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- At small times a smooth displacement which is zero at time zero, and zero outside a compact
set at all times, is small and half-Lipschitz in its last variable. -/
theorem eventually_small_lipschitz {f : ℝ × (P × F) → F} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    {C : Set (P × F)} (hC : IsCompact C) (hout : ∀ t, ∀ z ∉ C, f (t, z) = 0)
    (h0 : ∀ z, f (0, z) = 0) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ t in 𝓝 (0 : ℝ),
      (∀ p, LipschitzWith (1 / 2) fun q => f (t, (p, q))) ∧ ∀ z, ‖f (t, z)‖ ≤ η := by
  set J := (ContinuousLinearMap.inr ℝ ℝ (P × F)).comp (ContinuousLinearMap.inr ℝ P F)
  let D : ℝ × (P × F) → F →L[ℝ] F := fun x => (fderiv ℝ f x).comp J
  have hD : Continuous D := (hf.continuous_fderiv (by simp)).clm_comp continuous_const
  have hslice : ∀ (t : ℝ) (p : P) (q : F),
      HasFDerivAt (fun q' => f (t, (p, q'))) (D (t, (p, q))) q := fun t p q => by
    have h : HasFDerivAt (fun q' : F => (t, (p, q'))) J q :=
      (hasFDerivAt_prodMk_right t (p, q)).comp q (hasFDerivAt_prodMk_right p q)
    exact ((hf.differentiable (by simp)) (t, (p, q))).hasFDerivAt.comp q h
  have hD0 : ∀ z, D (0, z) = 0 := fun z =>
    (hslice 0 z.1 z.2).unique ((hasFDerivAt_const (0 : F) z.2).congr_of_eventuallyEq
      (Eventually.of_forall fun q => h0 (z.1, q)))
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ z ∈ C, ‖D (t, z)‖ ≤ 1 / 2 ∧ ‖f (t, z)‖ ≤ η := by
    refine hC.eventually_forall_of_forall_eventually fun z _ => ?_
    refine ((hD.norm.tendsto' (0, z) 0 (by simp [hD0])).eventually
      (eventually_le_nhds (by norm_num))).and
      ((hf.continuous.norm.tendsto' (0, z) 0 (by simp [h0])).eventually (eventually_le_nhds hη))
  filter_upwards [hev] with t ht
  refine ⟨fun p => lipschitzWith_of_nnnorm_fderiv_le (𝕜 := ℝ)
    (fun q => (hslice t p q).differentiableAt) fun q => ?_, fun z => ?_⟩
  · rw [(hslice t p q).fderiv, ← NNReal.coe_le_coe, coe_nnnorm]
    by_cases hz : (p, q) ∈ C
    · simpa using (ht _ hz).1
    · rw [(hslice t p q).unique ((hasFDerivAt_const (0 : F) q).congr_of_eventuallyEq ?_)]
      · simp
      · filter_upwards [(hC.isClosed.isOpen_compl.preimage
          (continuous_const.prodMk continuous_id)).mem_nhds hz] with q' hq'
        exact hout t _ hq'
  · by_cases hz : z ∈ C
    · exact (ht z hz).2
    · rw [hout t z hz, norm_zero]
      exact hη.le

variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ F]

/-- A motion which starts at the identity, cut off: the displacement is smooth everywhere, is
that of the motion near a given compact set, vanishes outside the domain and at time zero. -/
theorem exists_cutoff_motion {u : (ℝ × P) × F → F} {O : Set ((ℝ × P) × F)} (hO : IsOpen O)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) u O) (hu0 : ∀ x ∈ O, x.1.1 = 0 → u x = x.2)
    {K : Set ((ℝ × P) × F)} (hK : IsCompact K) (hKO : K ⊆ O) :
    ∃ v : (ℝ × P) × F → F, ContDiff ℝ (⊤ : ℕ∞) v ∧ (∀ x ∈ K, x.2 + v x = u x) ∧
      (∀ x ∉ O, v x = 0) ∧ ∀ p q, v ((0, p), q) = 0 := by
  obtain ⟨χ, hχ, -, hχ1, C, hC, hCO, hχ0⟩ := Manifold.exists_contDiff_eq_one_near hK hO hKO
  refine ⟨fun x => χ x • (u x - x.2), contDiff_iff_contDiffAt.2 fun x => ?_, fun x hx => ?_,
    fun x hx => ?_, fun p q => ?_⟩
  · by_cases hx : x ∈ C
    · exact hχ.contDiffAt.smul
        ((hu.contDiffAt (hO.mem_nhds (hCO hx))).sub contDiff_snd.contDiffAt)
    · refine (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
      filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hx] with y hy
      simp [hχ0 y hy]
  · simp [hχ1.self_of_nhdsSet x hx]
  · simp [hχ0 x fun h => hx (hCO h)]
  · by_cases hx : ((0, p), q) ∈ C
    · simp [hu0 _ (hCO hx) rfl]
    · simp [hχ0 _ hx]

end Topology.Conical
