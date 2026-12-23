/-
The boundary of the common part at a surgery, seen from before it.
-/
import Canon.Lemmas.Riemannian.Geometrisation.LocalControl.CapControl
import Canon.Lemmas.Riemannian.Surgery.Existence.PathControl

/-!
# The boundary of the common part at a surgery

A surgery carries the part `old.source` of the new manifold isometrically onto the part
`old.target` of the old one.  A boundary point of `old.target` is a limit of points that come to
new points, so it has their scalar curvature, of the order of `h⁻²`; and a point of the common part
near such a boundary point is at bounded distance from the tip of a cap, at the scale `h`.

* `Riemannian.Surgery.IsSurgery.exists_new_of_mem_closure`: boundary points and new points.
* `Riemannian.Surgery.IsSurgery.riemannianEDist_symm_le`: paths in the common part.
* `Riemannian.Surgery.IsSurgery.exists_cap_near_boundary`: near the boundary is near a cap.
-/

open scoped Manifold ContDiff Topology
open Bundle Set Filter

noncomputable section

set_option maxSynthPendingDepth 5

namespace Riemannian.Surgery

open Coord (Space)

universe u

variable {P : SurgeryParams} {A B : Stage.{u}}
  {old : OpenPartialHomeomorph B.space.carrier A.space.carrier}

/-- **A boundary point of the common part has the curvature of a new point.** -/
theorem IsSurgery.exists_new_of_mem_closure (h : IsSurgery P A B old) {q : A.space.carrier}
    (hq : q ∈ closure old.target) (hqt : q ∉ old.target) :
    ∃ p ∉ old.source, Global.scal (B.metric B.start) p = Global.scal (A.metric A.finish) q := by
  have : (𝓝[old.target] q).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hq
  obtain ⟨p, hp⟩ := exists_clusterPt_of_compactSpace (Filter.map old.symm (𝓝[old.target] q))
  refine ⟨p, fun hps => hqt ?_, ?_⟩
  · have h1 : Tendsto old (Filter.map old.symm (𝓝[old.target] q)) (𝓝 q) := by
      refine tendsto_map'_iff.2 ((tendsto_id.mono_left nhdsWithin_le_nhds).congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact (old.right_inv hz).symm
    have h2 := eq_of_nhds_neBot (hp.map (old.continuousAt hps) h1)
    exact h2 ▸ old.map_source hps
  · have hc : Continuous (Global.scal (A.metric A.finish)) :=
      (Global.contMDiff_scal _).continuous
    have h1 : Tendsto (Global.scal (B.metric B.start))
        (Filter.map old.symm (𝓝[old.target] q)) (𝓝 (Global.scal (A.metric A.finish) q)) := by
      refine tendsto_map'_iff.2 (((hc.tendsto q).mono_left nhdsWithin_le_nhds).congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with z hz
      rw [Function.comp_apply, Global.scal_comp_eq h.contMDiffOn_old h.isometry
        (old.map_target hz), old.right_inv hz]
    exact eq_of_nhds_neBot (hp.map (Global.contMDiff_scal _).continuous.continuousAt h1)

/-- A path in the common part bounds the new distance of the ends by its old length. -/
theorem IsSurgery.riemannianEDist_symm_le (h : IsSurgery P A B old) {γ : ℝ → A.space.carrier}
    {a b : ℝ} (hab : a ≤ b) (hγ : ContMDiffOn 𝓘(ℝ) (𝓡 3) 1 γ (Icc a b))
    (hmem : MapsTo γ (Icc a b) old.target) :
    (letI : RiemannianBundle (fun x : B.space.carrier => TangentSpace (𝓡 3) x) :=
        ⟨(B.metric B.start).toRiemannianMetric⟩;
      Manifold.riemannianEDist (𝓡 3) (old.symm (γ a)) (old.symm (γ b))) ≤
      (letI : RiemannianBundle (fun x : A.space.carrier => TangentSpace (𝓡 3) x) :=
        ⟨(A.metric A.finish).toRiemannianMetric⟩;
      Manifold.pathELength (𝓡 3) γ a b) := by
  let _ : RiemannianBundle (fun x : B.space.carrier => TangentSpace (𝓡 3) x) :=
    ⟨(B.metric B.start).toRiemannianMetric⟩
  let _ : RiemannianBundle (fun x : A.space.carrier => TangentSpace (𝓡 3) x) :=
    ⟨(A.metric A.finish).toRiemannianMetric⟩
  have hσ : ContMDiffOn 𝓘(ℝ) (𝓡 3) 1 (old.symm ∘ γ) (Icc a b) :=
    (h.contMDiffOn_old_symm.of_le (WithTop.coe_le_coe.2 le_top)).comp hγ hmem
  refine (Manifold.riemannianEDist_le_pathELength hσ rfl rfl hab).trans (le_of_eq ?_)
  rw [← pathELength_comp (h := A.metric A.finish) h.contMDiffOn_old h.isometry hσ
    fun t ht => old.map_target (hmem ht)]
  exact Manifold.pathELength_congr fun t ht => old.right_inv (hmem ht)

/-- **Near the boundary is near a cap.** At a surgery of small quality let a point of the common
part have, before the surgery, a boundary point of the common part at distance less than `L/√Q₀`,
with scalar curvature at most `Λ Q₀` there.  Then it lies in a cap, within a bounded coordinate
radius. -/
theorem IsSurgery.exists_cap_near_boundary (Λ L : ℝ) :
    ∃ δ₀ > 0, ∃ L' : ℝ, ∀ {P : SurgeryParams}, 0 < P.δ → P.δ ≤ δ₀ → 0 < P.h →
      ∀ {A B : Stage.{u}} {old : OpenPartialHomeomorph B.space.carrier A.space.carrier},
        IsSurgery P A B old → ∀ {x : B.space.carrier} {q : A.space.carrier} {Q₀ : ℝ}, 0 < Q₀ →
          q ∈ closure old.target → q ∉ old.target →
          Global.scal (A.metric A.finish) q ≤ Λ * Q₀ →
          q ∈ Riemannian.ball (A.metric A.finish) (old x) (L / √Q₀) →
          ∃ (Q : ℝ) (ψ : Space 3 → B.space.carrier) (z : Space 3),
            (P.h ^ 2)⁻¹ / 2 ≤ Q ∧ Q ≤ 2 * (P.h ^ 2)⁻¹ ∧
            IsSurgeryCap (B.metric B.start) P.δ Q ψ ∧ ‖z‖ ≤ L' ∧ ψ z = x := by
  obtain ⟨δ₁, hδ₁, c, hc, hcap⟩ := exists_le_scal_surgeryCap.{u} 1
  set k := 8 * (|Λ| + 1) / c with hk
  set R := 2 * |L| * √k + 1 with hR
  have hR0 : 0 < R := by positivity
  refine ⟨min (min δ₁ 1) (1 / (R + 1)), by positivity, 2 * Real.exp R,
    fun {P} hδ hδle hh {A B old} h {x q Q₀} hQ₀ hq hqt hscal hdist => ?_⟩
  have hδ1 : P.δ ≤ 1 := hδle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδ' : P.δ ≤ δ₁ := hδle.trans ((min_le_left _ _).trans (min_le_left _ _))
  obtain ⟨p, hps, hp⟩ := h.exists_new_of_mem_closure hq hqt
  obtain ⟨Q, ψ, -, hQ1, -, hψ, ⟨u, hu, rfl⟩, -⟩ := h.exists_cap p hps
  have hH : 0 < (P.h ^ 2)⁻¹ := inv_pos.2 (pow_pos hh 2)
  have hQ : 0 < Q := (half_pos hH).trans_le hQ1
  have hscal' : c * Q ≤ (|Λ| + 1) * Q₀ :=
    ((hcap _ hψ hδ hδ' hQ u hu).trans (hp.trans_le hscal)).trans
      (mul_le_mul_of_nonneg_right (by linarith [le_abs_self Λ]) hQ₀.le)
  -- a new point near `x`
  set ρ := L / √Q₀ with hρ
  have hρ0 : 0 < ρ := ENNReal.ofReal_pos.1 (pos_of_gt hdist)
  let _ : RiemannianBundle (fun x : B.space.carrier => TangentSpace (𝓡 3) x) :=
    ⟨(B.metric B.start).toRiemannianMetric⟩
  obtain ⟨y, hy, hys⟩ : ∃ y : B.space.carrier,
      Manifold.riemannianEDist (𝓡 3) x y ≤ ENNReal.ofReal ρ ∧ y ∉ old.source := by
    by_contra hne
    push Not at hne
    obtain ⟨q', hq', rfl⟩ := exists_preimage_of_riemannianEDist_lt (g := B.metric B.start)
      (h := A.metric A.finish) (Φ := old) (p := x) (R := ENNReal.ofReal ρ) (z := q)
      h.contMDiffOn_old one_pos
      (fun y hy v => by
        rw [one_pow, one_mul, Global.comapForm_apply]
        exact (h.isometry y hy v v).ge)
      (isCompact_setOf_riemannianEDist_le (B.metric B.start) (IsComplete.of_compactSpace _) x ρ)
      (fun y hy => hne y hy) (fun y hy => le_of_lt hy)
      (by rw [ENNReal.ofReal_one, one_mul]; exact hdist)
    exact hqt (old.map_source (hne q' hq'.le))
  obtain ⟨Q₂, ψ₂, -, hQ₂1, hQ₂2, hψ₂, ⟨u₂, hu₂, rfl⟩, -⟩ := h.exists_cap y hys
  have hQ₂ : 0 < Q₂ := (half_pos hH).trans_le hQ₂1
  have hsize : 2 * Real.exp R < Real.exp P.δ⁻¹ := by
    have h1 : R + 1 ≤ P.δ⁻¹ := by
      rw [le_inv_comm₀ (by positivity) hδ, inv_eq_one_div]
      exact hδle.trans (min_le_right _ _)
    refine lt_of_lt_of_le ?_ (Real.exp_le_exp.2 h1)
    rw [Real.exp_add R 1, mul_comm (Real.exp R)]
    exact mul_lt_mul_of_pos_right (by linarith [Real.exp_one_gt_d9]) (Real.exp_pos R)
  have hrR : 2 * ρ * √(2 * Q₂) ≤ R := by
    have h1 : 2 * Q₂ ≤ k * Q₀ := by
      rw [hk, div_mul_eq_mul_div, le_div_iff₀ hc]
      nlinarith [mul_le_mul_of_nonneg_left hQ₂2 hc.le, mul_le_mul_of_nonneg_left hQ1 hc.le]
    have h2 : √(2 * Q₂) / √Q₀ ≤ √k := by
      rw [div_le_iff₀ (Real.sqrt_pos.2 hQ₀), ← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt h1
    calc 2 * ρ * √(2 * Q₂) = 2 * L * (√(2 * Q₂) / √Q₀) := by rw [hρ]; ring
      _ ≤ 2 * |L| * √k := mul_le_mul (mul_le_mul_of_nonneg_left (le_abs_self L) two_pos.le) h2
          (by positivity) (by positivity)
      _ ≤ R := by rw [hR]; linarith
  obtain ⟨z, hz, hzx⟩ := exists_cap_point hψ₂ hδ hδ1 hQ₂ hR0 hsize hrR
    (mem_closedBall_zero_iff.1 hu₂) (z := x) (by
      show Manifold.riemannianEDist (𝓡 3) (ψ₂ u₂) x < ENNReal.ofReal (2 * ρ)
      rw [Manifold.riemannianEDist_comm]
      exact hy.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)))
  exact ⟨Q₂, ψ₂, z, hQ₂1, hQ₂2, hψ₂, hz, hzx⟩

end Riemannian.Surgery
