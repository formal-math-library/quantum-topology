/-
Uniform bounds on the values of families of two-forms on unit vectors.
-/
import Canon.Lemmas.Manifold.SmoothFormTopology.Complete
import Canon.Lemmas.Manifold.SpincFour.Weitzenbock.SpinorBound

/-!
# Bounds on perturbations

The bound on the spinor of a monopole needs a bound `K` on the values of the perturbation on pairs
of unit vectors.  Such a bound exists, uniformly, for families of two-forms with locally bounded
readings in charts, in particular along convergent sequences for the smooth topology.

## Main results

* `Manifold.SpincStructureFour.exists_forall_abs_apply_le`: families with bounded readings.
* `Manifold.SpincStructureFour.exists_forall_abs_apply_le_of_tendsto`: convergent sequences.
-/

open Bundle Module Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

set_option synthInstance.maxHeartbeats 80000
set_option maxSynthPendingDepth 3

namespace Manifold.SpincStructureFour

/-- The model space. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {M : Type} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 4) ∞ E4 (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M}

/-- A two-form whose values on the pairs of an orthonormal basis are at most `C` is at most `16 C`
on pairs of unit vectors. -/
private theorem abs_apply_le_of_orthonormal {x : M}
    (β : TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ) {B : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) x)}
    (hB : ∀ a b, g.inner x (B a) (B b) = if a = b then 1 else 0) {C : ℝ}
    (hC : ∀ a b, |β ![B a, B b]| ≤ C) {u v : TangentSpace (𝓡 4) x}
    (hu : g.inner x u u = 1) (hv : g.inner x v v = 1) : |β ![u, v]| ≤ 16 * C := by
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 4) x) := ⟨g.toRiemannianMetric⟩
  let e := B.toOrthonormalBasis (orthonormal_iff_ite.2 hB)
  have he : ∀ a, e a = B a := fun a => by simp [e]
  let m := β.toAlternatingMap.toMultilinearMap
  have hl : ∀ p q, m.toLinearMap ![0, q] 0 p = β ![p, q] := fun p q =>
    congrArg β (funext fun t => by fin_cases t <;> rfl)
  have hr : ∀ p q, m.toLinearMap ![p, 0] 1 q = β ![p, q] := fun p q =>
    congrArg β (funext fun t => by fin_cases t <;> rfl)
  have hco : ∀ w, g.inner x w w = 1 → ∀ a, |inner ℝ (e a) w| ≤ 1 := fun w hw a => by
    have hn : ‖w‖ = 1 := by
      rw [norm_eq_sqrt_real_inner, show inner ℝ w w = g.inner x w w from rfl, hw, Real.sqrt_one]
    calc |inner ℝ (e a) w| ≤ ‖e a‖ * ‖w‖ := abs_real_inner_le_norm _ _
      _ = 1 := by rw [e.norm_eq_one a, hn, mul_one]
  have hexp : β ![u, v] = ∑ a, ∑ b, inner ℝ (e a) u * inner ℝ (e b) v * β ![B a, B b] := by
    rw [← hl u v]
    conv_lhs => rw [← e.sum_repr' u]
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul, hl, ← hr]
    conv_lhs => rw [← e.sum_repr' v]
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_smul, hr, he, he]
    simp only [smul_eq_mul]
    ring
  rw [hexp]
  calc |∑ a, ∑ b, inner ℝ (e a) u * inner ℝ (e b) v * β ![B a, B b]|
      ≤ ∑ _a : Fin 4, ∑ _b : Fin 4, C :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => by
            rw [abs_mul, abs_mul]
            calc |inner ℝ (e a) u| * |inner ℝ (e b) v| * |β ![B a, B b]|
                ≤ 1 * 1 * C := mul_le_mul (mul_le_mul (hco u hu a) (hco v hv b) (abs_nonneg _)
                  zero_le_one) (hC a b) (abs_nonneg _) (by norm_num)
              _ = C := by ring))
    _ = 16 * C := by simp; ring

/-- **Families of two-forms with locally bounded readings in charts are uniformly bounded on pairs
of unit vectors.** -/
theorem exists_forall_abs_apply_le [CompactSpace M] (S : SpincStructureFour g o) {ι : Type*}
    {η : ι → (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : ∀ (x₀ : M) (K : Set E4), IsCompact K → K ⊆ (extChartAt (𝓡 4) x₀).target →
      ∃ C, ∀ n, ∀ z ∈ K, ‖formInChartB (𝓡 4) x₀ (η n) z‖ ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n x u v, g.inner x u u = 1 → g.inner x v v = 1 →
      |η n x ![u, v]| ≤ K := by
  have hch : ∀ p : M, ∃ C : OrthonormalChart S, C.center = p ∧
      chartAt E4 p p ∈ C.domain := fun p => by
    obtain ⟨C, -, h1, h2⟩ := OrthonormalChart.exists_mem S (S.mem_baseSet_at p)
      (mem_chart_source E4 p)
    exact ⟨C, h1, h2⟩
  choose C hcen hmem using hch
  choose r hr hball using fun p =>
    Metric.nhds_basis_closedBall.mem_iff.1 ((C p).isOpen.mem_nhds (hmem p))
  choose b hb using fun p => hη p _ (isCompact_closedBall (chartAt E4 p p) (r p)) fun z hz => by
    have h := (OrthonormalChart.mem_target (hball p hz))
    rw [hcen p] at h
    simpa using h
  choose f hf using fun (p : M) (a : Fin 4) =>
    (isCompact_closedBall (chartAt E4 p p) (r p)).exists_bound_of_continuousOn
      (((C p).contDiffOn_frame a).continuousOn.mono (hball p))
  have hU : ∀ p : M, (chartAt E4 p).source ∩
      chartAt E4 p ⁻¹' Metric.ball (chartAt E4 p p) (r p) ∈ 𝓝 p := fun p =>
    ((chartAt E4 p).isOpen_inter_preimage Metric.isOpen_ball).mem_nhds
      ⟨mem_chart_source _ p, Metric.mem_ball_self (hr p)⟩
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover _ fun p _ => hU p
  let L : M → ℝ := fun p => 16 * (|b p| * (∑ a, |f p a|) ^ 2)
  have hL : ∀ p, 0 ≤ L p := fun p => by positivity
  refine ⟨∑ p ∈ t, L p, Finset.sum_nonneg fun p _ => hL p, fun n x u v hu hv => ?_⟩
  obtain ⟨p, hpt, hxs, hxb⟩ := mem_iUnion₂.1 (ht (mem_univ x))
  set z := chartAt E4 p x with hzdef
  have hzb : z ∈ Metric.closedBall (chartAt E4 p p) (r p) := Metric.ball_subset_closedBall hxb
  have hz : z ∈ (C p).domain := hball p hzb
  have hpoint : (C p).point z = x := by
    rw [OrthonormalChart.point, hcen p]
    exact (chartAt E4 p).left_inv hxs
  refine le_trans ?_ (Finset.single_le_sum (fun q _ => hL q) hpt)
  suffices key : ∀ u v, g.inner ((C p).point z) u u = 1 → g.inner ((C p).point z) v v = 1 →
      |η n ((C p).point z) ![u, v]| ≤ L p by
    rw [hpoint] at key
    exact key u v hu hv
  intro u v hu hv
  refine abs_apply_le_of_orthonormal (η n _) (OrthonormalChart.inner_tangentBasis hz) (fun a c => ?_)
    hu hv
  simp only [OrthonormalChart.tangentBasis_apply]
  have hval : η n ((C p).point z) ![(C p).tangent a z, (C p).tangent c z] =
      formInChartB (𝓡 4) (C p).center (η n) z ![(C p).frame a z, (C p).frame c z] :=
    congrArg (η n ((C p).point z)) (funext fun k => by fin_cases k <;> rfl)
  rw [hval, hcen p, ← Real.norm_eq_abs]
  refine ((formInChartB (𝓡 4) p (η n) z).le_opNorm _).trans ?_
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hle : ∀ e, ‖(C p).frame e z‖ ≤ ∑ a, |f p a| := fun e =>
    ((hf p e z hzb).trans (le_abs_self _)).trans
      (Finset.single_le_sum (fun q _ => abs_nonneg (f p q)) (Finset.mem_univ e))
  rw [sq]
  exact mul_le_mul ((hb p n z hzb).trans (le_abs_self _))
    (mul_le_mul (hle a) (hle c) (norm_nonneg _) (Finset.sum_nonneg fun q _ => abs_nonneg _))
    (by positivity) (abs_nonneg _)

/-- Smooth two-forms converging in the smooth topology are uniformly bounded on pairs of unit
vectors. -/
theorem exists_forall_abs_apply_le_of_tendsto [CompactSpace M] (S : SpincStructureFour g o)
    {η : ℕ → (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ}
    {η₀ : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : ∀ n, IsSmoothForm (𝓡 4) (η n)) (hη₀ : IsSmoothForm (𝓡 4) η₀)
    (h : Tendsto η atTop (@nhds _ (smoothFormTopology (𝓡 4) M ℝ 2) η₀)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n x u v, g.inner x u u = 1 → g.inner x v v = 1 →
      |η n x ![u, v]| ≤ K := by
  refine exists_forall_abs_apply_le S fun x₀ K hK hKs => ?_
  obtain ⟨C₀, hC₀⟩ := hK.exists_bound_of_continuousOn ((hη₀ x₀).continuousOn.mono hKs)
  choose c hc using fun n => hK.exists_bound_of_continuousOn ((hη n x₀).continuousOn.mono hKs)
  have h0 := SmoothForms.tendsto_nhds_iff.1 h x₀ 0 K hK hKs
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (SmoothForms.tendstoUniformlyOn_deriv_iff.1 h0 1 one_pos)
  refine ⟨C₀ + 1 + ∑ n ∈ Finset.range N, |c n|, fun n z hz => ?_⟩
  have hsum : 0 ≤ ∑ n ∈ Finset.range N, |c n| := Finset.sum_nonneg fun q _ => abs_nonneg _
  have hC₀0 : 0 ≤ C₀ := (norm_nonneg _).trans (hC₀ z hz)
  by_cases hn : N ≤ n
  · have hd := hN n hn z hz
    rw [dist_eq_norm', SmoothForms.chartDeriv, SmoothForms.chartDeriv,
      iteratedFDerivWithin_zero_eq_comp, iteratedFDerivWithin_zero_eq_comp, Function.comp_apply,
      Function.comp_apply, ← map_sub, LinearIsometryEquiv.norm_map] at hd
    have := norm_sub_norm_le (formInChartB (𝓡 4) x₀ (η n) z) (formInChartB (𝓡 4) x₀ η₀ z)
    linarith [hC₀ z hz]
  · have := (hc n z hz).trans ((le_abs_self _).trans
      (Finset.single_le_sum (fun q _ => abs_nonneg (c q))
        (Finset.mem_range.2 (not_le.1 hn))))
    linarith

end Manifold.SpincStructureFour
