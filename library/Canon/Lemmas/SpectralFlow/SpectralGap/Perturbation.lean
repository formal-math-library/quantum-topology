/-
Small bounded perturbations of operators in a gap and shifts without kernel.
-/
import Canon.Lemmas.SpectralFlow.SpectralGap.Congruence
import Canon.Lemmas.SpectralFlow.SpectralGap.Fredholm
import Mathlib.Topology.Bases

/-!
# Perturbations in a gap

A bounded symmetric perturbation of norm below the gap keeps a smaller gap.  Along the multiples
of a positive bounded symmetric term a symmetric operator is injective but for countably many
factors: kernels for different factors are orthogonal for the term, so in a separable space there
are only countably many.

## Main results

* `SpectralFlow.GapResolvent.add_comp`: the smaller gap.
* `SpectralFlow.GapResolvent.segmentFlow_shift`: the flow along a segment with a shifted start.
* `SpectralFlow.countable_setOf_not_injective_add_smul`: the countable set.
-/

open Set Module Topology AffineMap
open scoped RealInnerProductSpace

noncomputable section

namespace SpectralFlow

variable {X 𝓗 : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] {j T : X →L[ℝ] 𝓗} {g : ℝ}

/-- **A perturbation smaller than the gap keeps a gap.** -/
theorem GapResolvent.add_comp [CompleteSpace X] [CompleteSpace 𝓗] (h : GapResolvent j T g)
    (hg : 0 < g) (P : 𝓗 →L[ℝ] 𝓗) (hP : ∀ v w, ⟪P v, w⟫ = ⟪v, P w⟫) :
    GapResolvent j (T + P ∘L j) (g - ‖P‖) := by
  refine of_semiFredholm h.injective (fun a b => ?_) (weakRegular_add_comp P hP (h.weakRegular hg))
    fun μ hμ => ?_
  · simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, inner_add_left, inner_add_right,
      h.symm, hP]
  · have he : T + P ∘L j - μ • j = T + (P - μ • ContinuousLinearMap.id ℝ 𝓗) ∘L j := by
      ext a
      simp
      abel
    rw [he]
    refine h.semiFredholm_add_comp _ ((norm_sub_le _ _).trans_lt ?_)
    rw [norm_smul, Real.norm_eq_abs]
    calc ‖P‖ + |μ| * ‖ContinuousLinearMap.id ℝ 𝓗‖ ≤ ‖P‖ + |μ| * 1 := by
          gcongr
          exact ContinuousLinearMap.norm_id_le
      _ < g := by linarith

/-- A scaling by at most one of a small map is small. -/
private theorem norm_smul_le_of_mem_Icc {P : 𝓗 →L[ℝ] 𝓗} {b a : ℝ} (hP : ‖P‖ ≤ b)
    (ha : a ∈ Icc (0 : ℝ) 1) : ‖a • P‖ ≤ b := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha.1]
  exact (mul_le_of_le_one_left (norm_nonneg P) ha.2).trans hP

/-- **A shift of the start of a segment** by at most half the gap keeps half the gap, and the
flow is the sum of that along the shift and that from the shifted start. -/
theorem GapResolvent.segmentFlow_shift [CompleteSpace X] [CompleteSpace 𝓗] {T' : X →L[ℝ] 𝓗}
    (hg : 0 < g) (h : ∀ s ∈ Icc (0 : ℝ) 1, GapResolvent j (lineMap T T' s) g) {P : 𝓗 →L[ℝ] 𝓗}
    (hP : ∀ v w, ⟪P v, w⟫ = ⟪v, P w⟫) (hPg : ‖P‖ ≤ g / 2) :
    (∀ s ∈ Icc (0 : ℝ) 1, GapResolvent j (lineMap (T + P ∘L j) T' s) (g / 2)) ∧
      (∀ a ∈ Icc (0 : ℝ) 1, GapResolvent j (T + a • (P ∘L j)) (g / 2)) ∧
      segmentFlow j (lineMap T T') (0 : ℝ) 1 =
        segmentFlow j (fun a : ℝ => T + a • (P ∘L j)) 0 1 +
          segmentFlow j (lineMap (T + P ∘L j) T') (0 : ℝ) 1 := by
  set S : ℝ × ℝ → X →L[ℝ] 𝓗 := fun p => lineMap T T' p.2 + p.1 • (P ∘L j) with hS
  set C : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1
  have hgap : ∀ p ∈ C, GapResolvent j (S p) (g / 2) := fun p hp => by
    have hsymm : ∀ v w, ⟪(p.1 • P) v, w⟫ = ⟪v, (p.1 • P) w⟫ := fun v w => by
      simp [real_inner_smul_left, real_inner_smul_right, hP]
    have := ((h p.2 hp.2).add_comp hg _ hsymm).mono
      (g' := g / 2) (by linarith [norm_smul_le_of_mem_Icc hPg hp.1])
    rwa [ContinuousLinearMap.smul_comp] at this
  have hc : Continuous S :=
    (lineMap_continuous.comp continuous_snd).add (continuous_fst.smul continuous_const)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have e1 : ∀ a, S (a, 0) = T + a • (P ∘L j) := fun a => by simp [hS]
  have e2 : ∀ s, S (1 - s, s) = lineMap (T + P ∘L j) T' s := fun s => by
    simp only [hS, lineMap_apply_module]
    module
  refine ⟨fun s hs => e2 s ▸ hgap _ ⟨⟨by linarith [hs.2], by linarith [hs.1]⟩, hs⟩,
    fun a ha => e1 a ▸ hgap _ ⟨ha, h0⟩, ?_⟩
  have f1 : segmentFlow j S (0, 0) (1, 0) = segmentFlow j (fun a : ℝ => T + a • (P ∘L j)) 0 1 :=
    segmentFlow_congr _ fun t => by
      rw [show lineMap ((0 : ℝ), (0 : ℝ)) ((1 : ℝ), (0 : ℝ)) t = (t, (0 : ℝ)) by
        simp [lineMap_apply_module], e1, lineMap_apply_ring', sub_zero, mul_one, add_zero]
  have f2 : segmentFlow j S (1, 0) (0, 1) = segmentFlow j (lineMap (T + P ∘L j) T') (0 : ℝ) 1 :=
    segmentFlow_congr _ fun t => by
      rw [show lineMap ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ)) t = (1 - t, t) by
        simp [lineMap_apply_module], e2]
      simp [lineMap_apply_ring']
  have f3 : segmentFlow j S (0, 0) (0, 1) = segmentFlow j (lineMap T T') (0 : ℝ) 1 :=
    segmentFlow_congr _ fun t => by simp [hS, lineMap_apply_module]
  rw [← f1, ← f2, ← f3]
  exact (GapResolvent.segmentFlow_add ((convex_Icc (0 : ℝ) 1).prod (convex_Icc 0 1))
    hc.continuousOn (half_pos hg) hgap (show ((0 : ℝ), (0 : ℝ)) ∈ C from ⟨h0, h0⟩)
    (show ((1 : ℝ), (0 : ℝ)) ∈ C from ⟨h1, h0⟩) (show ((0 : ℝ), (1 : ℝ)) ∈ C from ⟨h0, h1⟩)).symm

/-- **Countably many multiples of a positive term make a kernel.** -/
theorem countable_setOf_not_injective_add_smul [TopologicalSpace.SeparableSpace 𝓗]
    (hj : Function.Injective j) (hT : ∀ a b, ⟪T a, j b⟫ = ⟪j a, T b⟫) {Q : 𝓗 →L[ℝ] 𝓗}
    (hQ : ∀ v w, ⟪Q v, w⟫ = ⟪v, Q w⟫) (hpos : ∀ v, v ≠ 0 → 0 < ⟪Q v, v⟫) :
    {ε : ℝ | ¬ Function.Injective (T + ε • (Q ∘L j))}.Countable := by
  set S := {ε : ℝ | ¬ Function.Injective (T + ε • (Q ∘L j))}
  have hex : ∀ ε ∈ S, ∃ a, j a ≠ 0 ∧ T a + ε • Q (j a) = 0 ∧ ⟪Q (j a), j a⟫ = 1 := fun ε hε => by
    obtain ⟨a, ha, ha0⟩ : ∃ a, (T + ε • (Q ∘L j)) a = 0 ∧ a ≠ 0 := by
      by_contra hne
      push Not at hne
      exact hε ((injective_iff_map_eq_zero _).2 hne)
    have hja : j a ≠ 0 := fun h => ha0 (hj (h.trans (map_zero j).symm))
    have hc : 0 < (Real.sqrt ⟪Q (j a), j a⟫)⁻¹ := inv_pos.2 (Real.sqrt_pos.2 (hpos _ hja))
    refine ⟨(Real.sqrt ⟪Q (j a), j a⟫)⁻¹ • a, ?_, ?_, ?_⟩
    · rw [map_smul]
      exact smul_ne_zero hc.ne' hja
    · simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply] at ha
      simp only [map_smul, smul_comm ε, ← smul_add, ha, smul_zero]
    · rw [map_smul, map_smul, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← mul_inv,
        Real.mul_self_sqrt (hpos _ hja).le, inv_mul_cancel₀ (hpos _ hja).ne']
  choose! a ha using hex
  set C : ℝ := Real.sqrt (2 / (‖Q‖ + 1))
  have hC : 0 < C := Real.sqrt_pos.2 (by positivity)
  have hsep : ∀ ε ∈ S, ∀ δ ∈ S, ε ≠ δ → C ≤ dist (j (a ε)) (j (a δ)) := fun ε hε δ hδ hne => by
    obtain ⟨-, h1, n1⟩ := ha ε hε
    obtain ⟨-, h2, n2⟩ := ha δ hδ
    have h0 : ⟪Q (j (a ε)), j (a δ)⟫ = 0 := by
      have e := hT (a ε) (a δ)
      rw [eq_neg_of_add_eq_zero_left h1, eq_neg_of_add_eq_zero_left h2, inner_neg_left,
        inner_neg_right, real_inner_smul_left, real_inner_smul_right, hQ] at e
      rw [hQ]
      exact (mul_eq_mul_right_iff.1 (neg_inj.1 e)).resolve_left hne
    set v := j (a ε) - j (a δ)
    have hv : ⟪Q v, v⟫ = 2 := by
      simp only [v, map_sub, inner_sub_left, inner_sub_right, n1, n2, h0]
      rw [show ⟪Q (j (a δ)), j (a ε)⟫ = 0 by rw [hQ, real_inner_comm, h0]]
      norm_num
    have hb : (2 : ℝ) ≤ (‖Q‖ + 1) * ‖v‖ ^ 2 := by
      rw [← hv]
      refine (real_inner_le_norm _ _).trans ?_
      nlinarith [Q.le_opNorm v, norm_nonneg v, norm_nonneg Q]
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg v)]
    exact Real.sqrt_le_sqrt ((div_le_iff₀' (by positivity)).2 hb)
  refine Set.PairwiseDisjoint.countable_of_isOpen (s := fun ε => Metric.ball (j (a ε)) (C / 2))
    (fun ε hε δ hδ hne => Metric.ball_disjoint_ball (by linarith [hsep ε hε δ hδ hne]))
    (fun _ _ => Metric.isOpen_ball) fun _ _ => Metric.nonempty_ball.2 (half_pos hC)

end SpectralFlow

end
