/-
Balls grow backwards in time at the rate given by a local bound on the Ricci tensor.
-/
import Canon.Lemmas.RicciFlow.Setting
import Canon.Lemmas.Riemannian.CompactComplete
import Canon.Lemmas.Riemannian.PositiveRicci.GlobalScalars
import Canon.Lemmas.Riemannian.Surgery.DistanceDistortion
import Canon.Riemannian.Ball

/-!
# Balls backwards in time

On a flow of metrics on a closed manifold let `Ric ≤ (n - 1) C` in the balls of radius `ρ` about a
point `x`.  A ball of radius `d` about `x` at the final time lies in the ball of radius
`d + 2 (n - 1) (C r + 1 / r) (t - s)` at the time `s`, as long as that radius stays `r` away from
`ρ`.

* `Riemannian.IsRicciFlowOn.exists_derivSq_zero_le`: the curvature of such a flow is bounded.
* `Riemannian.IsRicciFlowOn.mem_ball_add`: the growth of one distance, from local bounds.
* `Riemannian.IsRicciFlowOn.ball_subset_ball_add`: the inclusion of the balls.

Route: distance distortion, with the Ricci bound near the far end propagated by continuity.
-/

open Bundle Set Filter
open scoped Manifold ContDiff Topology ENNReal

set_option maxSynthPendingDepth 3

namespace Riemannian.IsRicciFlowOn

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)} {s t : ℝ}

omit [T2Space M] in
/-- On a closed interval the curvature of a flow on a closed manifold is bounded. -/
theorem exists_derivSq_zero_le (hg : IsRicciFlowOn g (Icc s t)) :
    ∃ B, ∀ u ∈ Icc s t, ∀ z, Global.derivSq (g u) 0 z ≤ B := by
  obtain ⟨B, hB⟩ := ((isCompact_Icc (a := s) (b := t)).prod (isCompact_univ (X := M))).bddAbove_image
    (hg.continuousOn_derivSq 0)
  exact ⟨B, fun u hu z => hB ⟨(u, z), ⟨hu, mem_univ z⟩, rfl⟩⟩

/-- **Distances grow backwards at most at the rate of distance distortion.** A bound of the Ricci
tensor is needed within `r` of the two points, and only while they are less than `ρ - r` apart. -/
theorem mem_ball_add (hn : 1 ≤ n) (hg : IsRicciFlowOn g (Icc s t)) (hst : s ≤ t) {x y : M}
    {C r d ρ : ℝ} (hC : 0 ≤ C) (hr : 0 < r)
    (hd : d + 2 * (n - 1) * (C * r + r⁻¹) * (t - s) + r ≤ ρ)
    (hy : y ∈ ball (g t) x d)
    (hRic : ∀ u ∈ Icc s t, y ∈ ball (g u) x (ρ - r) → ∀ z,
      (letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨(g u).toRiemannianMetric⟩
      Manifold.riemannianEDist (𝓡 n) x z ≤ ENNReal.ofReal r ∨
        Manifold.riemannianEDist (𝓡 n) y z ≤ ENNReal.ofReal r) → ∀ v,
      ricciTensor (g u) z v v ≤ (n - 1) * C * (g u).inner z v v) :
    y ∈ ball (g s) x (d + 2 * (n - 1) * (C * r + r⁻¹) * (t - s)) := by
  obtain ⟨B, hB⟩ := hg.exists_derivSq_zero_le
  set e : ℝ → M → M → ℝ≥0∞ := fun u a b =>
    letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨(g u).toRiemannianMetric⟩
    Manifold.riemannianEDist (𝓡 n) a b
  set c := 2 * ((n : ℝ) - 1) * (C * r + r⁻¹)
  have hn1 : (0 : ℝ) ≤ n - 1 := sub_nonneg.2 (by exact_mod_cast hn)
  have hc : 0 ≤ c := by positivity
  have hyt : e t x y < ENNReal.ofReal d := hy
  have hd0 : 0 < d := ENNReal.ofReal_pos.1 (pos_of_gt hyt)
  have htI : t ∈ Icc s t := right_mem_Icc.2 hst
  set κ := (n : ℝ) * √B
  have hfin : ∀ u ∈ Icc s t, e u x y ≠ ⊤ := fun u hu => ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hyt.ne_top)
    (hg.riemannianEDist_le_exp_mul hB htI hu x y)
  set D : ℝ → ℝ := fun u => (e u x y).toReal
  have hcomp : ∀ u ∈ Icc s t, ∀ w ∈ Icc s t, D w ≤ Real.exp (κ * |w - u|) * D u :=
    fun u hu w hw => by
      rw [← ENNReal.toReal_ofReal (Real.exp_pos (κ * |w - u|)).le, ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin u hu))
        (hg.riemannianEDist_le_exp_mul hB hu hw x y)
  have hcont : ContinuousOn D (Icc s t) := by
    intro u hu
    have hexp : ∀ q : ℝ, Tendsto (fun w => Real.exp (q * |w - u|) * D u) (𝓝[Icc s t] u)
        (𝓝 (D u)) := fun q => by
      have h1 : Continuous fun w => Real.exp (q * |w - u|) * D u := by fun_prop
      simpa using (h1.tendsto u).mono_left (nhdsWithin_le_nhds (s := Icc s t))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hexp (-κ)) (hexp κ) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with w hw
      rw [neg_mul, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), abs_sub_comm]
      exact hcomp w hw u hu
    · filter_upwards [self_mem_nhdsWithin] with w hw
      exact hcomp u hu w hw
  set φ : ℝ → ℝ := fun u => D u + c * u
  set S := Icc s t ∩ φ ⁻¹' Iic (φ t)
  have hS : IsClosed S := (hcont.add (by fun_prop)).preimage_isClosed_of_isClosed isClosed_Icc
    isClosed_Iic
  have hSb : BddBelow S := bddBelow_Icc.mono inter_subset_left
  have hm : sInf S ∈ S := hS.csInf_mem ⟨t, htI, le_refl (φ t)⟩ hSb
  set m := sInf S
  have hDt : D t < d := (ENNReal.toReal_lt_toReal hyt.ne_top ENNReal.ofReal_ne_top).2 hyt
    |>.trans_eq (ENNReal.toReal_ofReal hd0.le)
  have hms : m = s := by
    by_contra hne
    have hlt : s < m := lt_of_le_of_ne hm.1.1 (Ne.symm hne)
    have hDm : D m < ρ - r := by
      have h1 : D m + c * m ≤ D t + c * t := hm.2
      nlinarith [mul_le_mul_of_nonneg_left hlt.le hc]
    obtain ⟨δ, hδ, hev⟩ := Metric.mem_nhdsWithin_iff.1
      ((hcont m hm.1).preimage_mem_nhdsWithin (Iio_mem_nhds hDm))
    set w := max s (m - δ / 2)
    have hwm : w < m := max_lt hlt (by linarith)
    have hwI : Icc w m ⊆ Icc s t := Icc_subset_Icc (le_max_left _ _) hm.1.2
    have hnear : ∀ u ∈ Icc w m, D u < ρ - r := fun u hu => hev ⟨by
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hu.2)]
      linarith [hu.1, le_max_right s (m - δ / 2)], hwI hu⟩
    have hrρ : r < ρ := by
      linarith [mul_nonneg hc (sub_nonneg.2 hst)]
    have hle := (hg.mono hwI ordConnected_Icc (nontrivial_of_lt (left_mem_Icc.2 hwm.le)
      (right_mem_Icc.2 hwm.le) hwm)).riemannianEDist_le_add hn
      (fun u _ => IsComplete.of_compactSpace (g u)) (fun u hu => hB u (hwI hu)) hwm.le
      (x := x) (y := y) hC hr fun u hu z hz v => hRic u (hwI hu) (by
        show e u x y < ENNReal.ofReal (ρ - r)
        rw [← ENNReal.ofReal_toReal (hfin u (hwI hu))]
        exact (ENNReal.ofReal_lt_ofReal_iff (sub_pos.2 hrρ)).2 (hnear u hu)) z hz v
    have hwS : w ∈ S := by
      refine ⟨hwI (left_mem_Icc.2 hwm.le), ?_⟩
      have h2 : D w ≤ D m + c * (m - w) := by
        have h3 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin m hm.1,
          ENNReal.ofReal_ne_top⟩) hle
        rwa [ENNReal.toReal_add (hfin m hm.1) ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal (mul_nonneg hc (sub_nonneg.2 hwm.le))] at h3
      have h1 : D m + c * m ≤ D t + c * t := hm.2
      show D w + c * w ≤ D t + c * t
      linarith
    exact absurd (csInf_le hSb hwS) (not_le.2 hwm)
  have h1 : D s + c * s ≤ D t + c * t := hms ▸ hm.2
  show e s x y < ENNReal.ofReal _
  rw [← ENNReal.ofReal_toReal (hfin s (left_mem_Icc.2 hst))]
  exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [mul_nonneg hc (sub_nonneg.2 hst)])).2
    (by show D s < _; linarith)

/-- **Balls grow backwards at most at the rate of distance distortion.** -/
theorem ball_subset_ball_add (hn : 1 ≤ n) (hg : IsRicciFlowOn g (Icc s t)) (hst : s ≤ t) {x : M}
    {C r d ρ : ℝ} (hC : 0 ≤ C) (hr : 0 < r)
    (hd : d + 2 * (n - 1) * (C * r + r⁻¹) * (t - s) + r ≤ ρ)
    (hRic : ∀ u ∈ Icc s t, ∀ z ∈ ball (g u) x ρ, ∀ v,
      ricciTensor (g u) z v v ≤ (n - 1) * C * (g u).inner z v v) :
    ball (g t) x d ⊆ ball (g s) x (d + 2 * (n - 1) * (C * r + r⁻¹) * (t - s)) := fun y hy => by
  refine hg.mem_ball_add hn hst hC hr hd hy fun u hu hyu z hz v => hRic u hu z ?_ v
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨(g u).toRiemannianMetric⟩
  have hρ : r < ρ := sub_pos.1 (ENNReal.ofReal_pos.1 (pos_of_gt hyu))
  show Manifold.riemannianEDist (𝓡 n) x z < ENNReal.ofReal ρ
  rcases hz with hz | hz
  · exact hz.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (hr.trans hρ)).2 hρ)
  · calc Manifold.riemannianEDist (𝓡 n) x z
        ≤ Manifold.riemannianEDist (𝓡 n) x y + Manifold.riemannianEDist (𝓡 n) y z :=
          Manifold.riemannianEDist_triangle
      _ < ENNReal.ofReal (ρ - r) + ENNReal.ofReal r :=
          ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hz) hyu hz
      _ = ENNReal.ofReal ρ := by
          rw [← ENNReal.ofReal_add (sub_nonneg.2 hρ.le) hr.le, sub_add_cancel]

end Riemannian.IsRicciFlowOn
