/-
The largest functions of a smooth family.
-/
import Canon.Lemmas.Manifold.Largest.Growth
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# Smooth families of functions

## Main results

* `Manifold.growsAt_iff`: a smooth function grows along the vectors with positive derivative.
* `Manifold.isIndependentAt_iff`: the largest functions of a smooth family are independent if and
  only if their derivatives are affinely independent.
-/

open Set Filter Topology
open scoped Manifold ContDiff NNReal

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {x : M}

theorem _root_.ContMDiffAt.isLipschitzAt {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : M → G} (hF : ContMDiffAt I 𝓘(ℝ, G) 1 F x) (hx : x ∈ I.interior M) :
    IsLipschitzAt I F x := by
  have := (contMDiffAt_iff.1 hF).2.contDiffAt (range_mem_nhds_isInteriorPoint hx)
  exact this.exists_lipschitzOnWith

/-- The derivative of a function along a vector and its growth. -/
theorem growsAt_iff {f : M → ℝ} {L : E →L[ℝ] ℝ}
    (hf : HasStrictFDerivAt (f ∘ (extChartAt I x).symm) L (extChartAt I x x)) {u : E} :
    GrowsAt I f x u ↔ 0 < L u := by
  refine ⟨fun ⟨κ, hκ, h⟩ => hκ.trans_le ?_, fun h => ⟨L u / 2, half_pos h, ?_⟩⟩
  · refine ge_of_tendsto (HasDerivAt.tendsto_slope_zero_right
      (HasFDerivAt.hasLineDerivAt hf.hasFDerivAt u)) ?_
    filter_upwards [h.curry.self_of_nhds, self_mem_nhdsWithin] with h hh (h0 : 0 < h)
    rw [smul_eq_mul, ← div_eq_inv_mul, le_div_iff₀ h0]
    simpa using hh
  · have := eventually_le_sub_comp (p₀ := (0 : ℝ)) (z₀ := extChartAt I x x) (u := u) (g := id)
      (Φ := fun p : ℝ × E => (f ∘ (extChartAt I x).symm) p.2)
      (A := L.comp (ContinuousLinearMap.snd ℝ ℝ E)) (κ := L u)
      (Eventually.of_forall fun q => by simp [mul_comm]) (half_lt_self h)
      (hf.comp (f := Prod.snd) ((0 : ℝ), extChartAt I x x) hasStrictFDerivAt_snd) univ_mem
      (LipschitzWith.id.lipschitzOnWith)
    exact this.curry.self_of_nhds

private theorem sum_eq_sum_subtype {ι V : Type*} [Fintype ι] [AddCommMonoid V] {p : ι → Prop}
    [DecidablePred p] {f : ι → V} (hf : ∀ i, f i ≠ 0 → p i) : ∑ i, f i = ∑ i : {i // p i}, f i := by
  rw [← Finset.sum_filter_of_ne fun i _ => hf i]
  exact Finset.sum_subtype _ (by simp) f

variable {N : ℕ} {F : M → Fin N → ℝ}

/-- **Smooth families**: the largest functions are independent if their derivatives are affinely
independent. -/
theorem isIndependentAt_iff (hF : ContMDiffAt I 𝓘(ℝ, Fin N → ℝ) 1 F x) (hx : x ∈ I.interior M) :
    IsIndependentAt I F x ↔ AffineIndependent ℝ (P := E →L[ℝ] ℝ)
      fun i : {i // ∀ j, F x j ≤ F x i} => mfderiv I 𝓘(ℝ, ℝ) (fun y => F y i) x := by
  classical
  let D (i : Fin N) : E →L[ℝ] ℝ := mfderiv I 𝓘(ℝ, ℝ) (fun y => F y i) x
  have hd (i : Fin N) : HasStrictFDerivAt ((fun y => F y i) ∘ (extChartAt I x).symm) (D i)
      (extChartAt I x x) := by
    have hi : ContMDiffAt I 𝓘(ℝ, ℝ) 1 (fun y => F y i) x := contMDiffAt_pi_space.1 hF i
    have hr := range_mem_nhds_isInteriorPoint hx
    simp only [D]
    rw [(hi.mdifferentiableAt (by simp)).mfderiv, fderivWithin_of_mem_nhds hr]
    exact ((contMDiffAt_iff.1 hi).2.contDiffAt hr).hasStrictFDerivAt (by simp)
  have hsum (c : Fin N → ℝ) : HasStrictFDerivAt ((fun y => ∑ i, c i * F y i) ∘
      (extChartAt I x).symm) (∑ i, c i • D i) (extChartAt I x x) :=
    HasStrictFDerivAt.fun_sum fun i _ => (hd i).const_mul (c i)
  change _ ↔ AffineIndependent ℝ fun i : {i // ∀ j, F x j ≤ F x i} => D i
  rw [affineIndependent_iff_of_fintype]
  refine ⟨fun h w hw hs i => ?_, fun h c hc hc0 hm => ?_⟩
  · rw [Finset.univ.weightedVSub_eq_linear_combination hw] at hs
    by_contra hi
    let c : Fin N → ℝ := fun i => if hi : ∀ j, F x j ≤ F x i then w ⟨i, hi⟩ else 0
    have hci (i : {i // ∀ j, F x j ≤ F x i}) : c i = w i := dif_pos i.2
    have hc (i) (h : c i ≠ 0) : ∀ j, F x j ≤ F x i := by
      by_contra h'
      exact h (dif_neg h')
    obtain ⟨u, hu⟩ := h c (fun h => hi (by rw [← hci, h]; rfl))
      (by rw [sum_eq_sum_subtype hc]; simpa only [hci] using hw) hc
    rw [growsAt_iff (hsum c),
      sum_eq_sum_subtype fun i hi => hc i fun h => hi (by rw [h, zero_smul])] at hu
    simp only [hci] at hu
    rw [hs] at hu
    exact hu.ne rfl
  · obtain ⟨u, hu⟩ : ∃ u, (∑ i, c i • D i) u ≠ 0 := by
      by_contra! h0
      refine hc (funext fun i => by_contra fun hi => hi (h (fun i => c i) ?_ ?_ ⟨i, hm i hi⟩))
      · rwa [← sum_eq_sum_subtype hm]
      · rw [Finset.univ.weightedVSub_eq_linear_combination (by rwa [← sum_eq_sum_subtype hm]),
          ← sum_eq_sum_subtype (f := fun i => c i • D i) fun i hi => hm i fun h => hi (by
            rw [h, zero_smul])]
        exact ContinuousLinearMap.ext h0
    rcases hu.lt_or_gt with hu | hu
    · exact ⟨-u, (growsAt_iff (hsum c)).2 (by rw [map_neg]; exact neg_pos.2 hu)⟩
    · exact ⟨u, (growsAt_iff (hsum c)).2 hu⟩

end Manifold
