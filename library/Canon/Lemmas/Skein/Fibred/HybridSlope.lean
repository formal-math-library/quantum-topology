/-
The slope function of a hybrid of two times of a family of band germs near a point of the base.
-/
import Canon.Lemmas.Skein.Fibred.PositionStep
import Canon.Lemmas.Skein.Fibred.LocalFamily
import Canon.Lemmas.Skein.Fibred.Shadow
import Canon.Lemmas.Skein.BandGermSlice

/-!
# The slope function of a hybrid germ

Let `G u` be a smooth family of band germs of a fibred three-manifold and `x₀` a point of the
plane of the base chart of a fibre chart.  This file constructs a slope function `σ` on the
parameter lines, equal to `1` where the core at a given time `c` passes near `x₀` over the chart
and to `0` away from it, such that the maps `(s, t) ↦ G (a + w * σ i s) i (s, t)`, which are the
germs of the time `a + w` near the point and those of the time `a` away from it, are band germs
for all small `w`, and are joined to the germs of the time `a + w` by a smooth family of band
germs which moves only where the family `G` does.

## Main results

* `Skein.Fibred.IsFibreChart.exists_slope_of_bump`: the slope function of a given bump function
  and the family from the hybrid germ to the germ of the later time.
* `Skein.Fibred.IsFibreChart.exists_hybrid_slope`: the same with a bump function of a given
  radius.
-/

open Set Filter Topology

open scoped Manifold ContDiff

noncomputable section

namespace Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]

/-- **The slope function of a bump.**  Let `G u` be a smooth family of band germs, `c` a time,
`x₀` a point of the plane of the base chart `e` of a fibre chart, `ρ` a radius and `χ` a smooth
function of the plane with values in `[0, 1]`, equal to `1` on the closed disc of radius `ρ / 2`
about `x₀` and to `0` outside the open disc of radius `ρ`.  Then the functions `σ i` which read
`χ` along the shadows of the cores at the time `c` in the chart, and vanish where the shadow is
not in the domain of the chart, are smooth functions of period `1` on the parameter lines, with
values in `[0, 1]`, equal to `1` where the shadow lies within `ρ / 2` of `x₀` in the chart and to
`0` where it does not lie within `ρ`; and there is `w₀ > 0` such that for every time `a ≥ 0` and
every `0 ≤ w ≤ w₀` with `a + w ≤ 1` the maps
`(s, t) ↦ G (a + w * (σ i s + v * (1 - σ i s))) i (s, t)`, `0 ≤ v ≤ 1`, form a smooth family of
band germs, from the hybrid `G (a + w * σ i s)` at `v = 0` to `G (a + w)` at `v = 1`; and this
family moves only over a disc of the chart if `G` does. -/
theorem IsFibreChart.exists_slope_of_bump [T2Space M] [T2Space F] {o : Manifold.Orientation I M}
    {p : M → F} (hp : IsFibred o p) {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → M} (hψ : IsFibreChart o p e ψ) {n : ℕ}
    {G : ℝ → Fin n → ℝ × ℝ → M} (hG : IsGermFamily I G) {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1)
    {x₀ : EuclideanSpace ℝ (Fin 2)} {ρ : ℝ} {χ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχ01 : ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1)
    (hχ1 : ∀ x ∈ Metric.closedBall x₀ (ρ / 2), χ x = 1)
    (hχ0 : ∀ x, x ∉ Metric.ball x₀ ρ → χ x = 0) :
    ∃ (σ : Fin n → ℝ → ℝ) (w₀ : ℝ),
      (∀ i s, p (G c i (s, 0)) ∈ e.source → σ i s = χ (e (p (G c i (s, 0))))) ∧
      (∀ i s, p (G c i (s, 0)) ∉ e.source → σ i s = 0) ∧
      0 < w₀ ∧ (∀ i, ContDiff ℝ ∞ (σ i)) ∧
      (∀ i s, σ i (s + 1) = σ i s) ∧ (∀ i s, σ i s ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ i s, p (G c i (s, 0)) ∈ e.symm '' Metric.closedBall x₀ (ρ / 2) → σ i s = 1) ∧
      (∀ i s, p (G c i (s, 0)) ∉ e.symm '' Metric.ball x₀ ρ → σ i s = 0) ∧
      ∀ a w : ℝ, 0 ≤ a → 0 ≤ w → w ≤ w₀ → a + w ≤ 1 →
        IsGermFamily I
          (fun v i (q : ℝ × ℝ) => G (a + w * (σ i q.1 + v * (1 - σ i q.1))) i q) ∧
        ∀ r : ℝ, IsLocalFamily p e r G → IsLocalFamily p e r
          (fun v i (q : ℝ × ℝ) => G (a + w * (σ i q.1 + v * (1 - σ i q.1))) i q) := by
  have hgc := hG.2 c hc
  -- the bump function read along the cores of the time `c`
  obtain ⟨σ, hσdef⟩ : ∃ σ : Fin n → ℝ → ℝ,
      σ = fun i => cutAlong p e χ (fun s => G c i (s, 0)) := ⟨_, rfl⟩
  have hcore : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ fun s : ℝ => G c i (s, 0) := fun i =>
    (hgc.1 i).comp (contDiff_id.prodMk contDiff_const).contMDiff
  have hint : ∀ i s, I.IsInteriorPoint (G c i (s, 0)) := hgc.2.2.2.2
  have hσsm : ∀ i, ContDiff ℝ ∞ (σ i) := by
    intro i
    have h1 := hψ.contDiff_cutAlong_smul hp (hcore i) (hint i) (f := χ) hχ (x₀ := x₀)
      (r := ρ) (fun x hx => hχ0 x fun hmem => (Metric.mem_ball.1 hmem).not_gt hx)
      (B := fun _ => (1 : ℝ)) (fun s _ => contDiffAt_const)
    have h2 : σ i = fun s => cutAlong p e χ (fun s => G c i (s, 0)) s • (1 : ℝ) := by
      rw [hσdef]
      funext s
      rw [smul_eq_mul, mul_one]
    rw [h2]
    exact h1
  have hσper : ∀ i s, σ i (s + 1) = σ i s := by
    intro i s
    rw [hσdef]
    exact cutAlong_congr (hgc.2.1 i s 0)
  have hσ01 : ∀ i s, σ i s ∈ Icc (0 : ℝ) 1 := by
    intro i s
    rw [hσdef]
    by_cases hs : p (G c i (s, 0)) ∈ e.source
    · simp only
      rw [cutAlong_of_mem hs]
      exact hχ01 _
    · simp only
      rw [cutAlong_of_notMem hs]
      exact ⟨le_rfl, zero_le_one⟩
  have hσ1 : ∀ i s, p (G c i (s, 0)) ∈ e.symm '' Metric.closedBall x₀ (ρ / 2) → σ i s = 1 := by
    intro i s hs
    obtain ⟨hsrc, hball⟩ := hψ.mem_symm_image_iff.1 hs
    rw [hσdef]
    simp only
    rw [cutAlong_of_mem hsrc]
    exact hχ1 _ hball
  have hσ0 : ∀ i s, p (G c i (s, 0)) ∉ e.symm '' Metric.ball x₀ ρ → σ i s = 0 := by
    intro i s hs
    rw [hσdef]
    simp only
    by_cases hsrc : p (G c i (s, 0)) ∈ e.source
    · rw [cutAlong_of_mem hsrc]
      exact hχ0 _ fun hmem => hs (hψ.mem_symm_image_iff.2 ⟨hsrc, hmem⟩)
    · exact cutAlong_of_notMem hsrc
  -- the slopes between `σ` and `1`
  have hslope01 : ∀ v ∈ Icc (0 : ℝ) 1, ∀ i s, σ i s + v * (1 - σ i s) ∈ Icc (0 : ℝ) 1 := by
    intro v hv i s
    obtain ⟨h0, h1⟩ := hσ01 i s
    exact ⟨by nlinarith [hv.1, hv.2], by nlinarith [hv.1, hv.2]⟩
  obtain ⟨w₀, hw₀, hslice⟩ := exists_pos_forall_isBandGerm_slice hG.1 hG.2
    (σ := fun v i s => σ i s + v * (1 - σ i s))
    (fun i => by
      have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => σ i q.2 := (hσsm i).comp contDiff_snd
      exact h1.add (contDiff_fst.mul (contDiff_const.sub h1)))
    (fun v i s => by simp only [hσper]) hslope01
  refine ⟨σ, w₀, fun i s hs => by rw [hσdef]; exact cutAlong_of_mem hs,
    fun i s hs => by rw [hσdef]; exact cutAlong_of_notMem hs,
    hw₀, hσsm, hσper, hσ01, hσ1, hσ0, fun a w ha hw hww haw =>
    ⟨⟨fun i => ?_, fun v hv => hslice a w v ha hw hww haw hv⟩, fun r hloc i s => ?_⟩⟩
  · have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => σ i q.2.1 :=
      (hσsm i).comp (contDiff_fst.comp contDiff_snd)
    have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ =>
        ((a + w * (σ i q.2.1 + q.1 * (1 - σ i q.2.1)), q.2) : ℝ × ℝ × ℝ) :=
      (contDiff_const.add (contDiff_const.mul
        (h1.add (contDiff_fst.mul (contDiff_const.sub h1))))).prodMk contDiff_snd
    exact (hG.1 i).comp h2.contMDiff
  · have hmem : ∀ v ∈ Icc (0 : ℝ) 1, a + w * (σ i s + v * (1 - σ i s)) ∈ Icc (0 : ℝ) 1 := by
      intro v hv
      obtain ⟨h0, h1⟩ := hslope01 v hv i s
      exact ⟨by nlinarith, by nlinarith⟩
    rcases hloc i s with hst | hdisc
    · refine Or.inl fun v hv => ?_
      filter_upwards [hst _ (hmem v hv), hst _ (hmem 0 ⟨le_rfl, zero_le_one⟩)] with t h1 h2
      rw [h1, h2]
    · exact Or.inr fun v hv => hdisc _ (hmem v hv)

/-- **The slope function of a hybrid germ.**  Let `G u` be a smooth family of band germs, `c` a
time, `x₀` a point of the plane of the base chart `e` of a fibre chart and `ρ > 0`.  Then there
are a smooth function `χ` of the plane, equal to `1` on the closed disc of radius `ρ / 2` about
`x₀` and to `0` outside the open disc of radius `ρ`, the functions `σ i` which read `χ` along
the shadows of the cores at the time `c` in the chart (and vanish where the shadow is not in the
domain of the chart): smooth functions of period `1` on the parameter lines, with values in
`[0, 1]`, equal to `1` where the shadow lies within `ρ / 2` of `x₀` in the chart and to `0`
where it does not lie within `ρ`; and `w₀ > 0` such that for every time `a ≥ 0` and every
`0 ≤ w ≤ w₀` with `a + w ≤ 1` the maps `(s, t) ↦ G (a + w * (σ i s + v * (1 - σ i s))) i (s, t)`,
`0 ≤ v ≤ 1`, form a smooth family of band germs, from the hybrid `G (a + w * σ i s)` at `v = 0`
to `G (a + w)` at `v = 1`; and this family moves only over a disc of the chart if `G` does. -/
theorem IsFibreChart.exists_hybrid_slope [T2Space M] [T2Space F] {o : Manifold.Orientation I M}
    {p : M → F} (hp : IsFibred o p) {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → M} (hψ : IsFibreChart o p e ψ) {n : ℕ}
    {G : ℝ → Fin n → ℝ × ℝ → M} (hG : IsGermFamily I G) {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1)
    (x₀ : EuclideanSpace ℝ (Fin 2)) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (χ : EuclideanSpace ℝ (Fin 2) → ℝ) (σ : Fin n → ℝ → ℝ) (w₀ : ℝ), ContDiff ℝ ∞ χ ∧
      (∀ x ∈ Metric.closedBall x₀ (ρ / 2), χ x = 1) ∧ (∀ x, x ∉ Metric.ball x₀ ρ → χ x = 0) ∧
      (∀ i s, p (G c i (s, 0)) ∈ e.source → σ i s = χ (e (p (G c i (s, 0))))) ∧
      0 < w₀ ∧ (∀ i, ContDiff ℝ ∞ (σ i)) ∧
      (∀ i s, σ i (s + 1) = σ i s) ∧ (∀ i s, σ i s ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ i s, p (G c i (s, 0)) ∈ e.symm '' Metric.closedBall x₀ (ρ / 2) → σ i s = 1) ∧
      (∀ i s, p (G c i (s, 0)) ∉ e.symm '' Metric.ball x₀ ρ → σ i s = 0) ∧
      ∀ a w : ℝ, 0 ≤ a → 0 ≤ w → w ≤ w₀ → a + w ≤ 1 →
        IsGermFamily I
          (fun v i (q : ℝ × ℝ) => G (a + w * (σ i q.1 + v * (1 - σ i q.1))) i q) ∧
        ∀ r : ℝ, IsLocalFamily p e r G → IsLocalFamily p e r
          (fun v i (q : ℝ × ℝ) => G (a + w * (σ i q.1 + v * (1 - σ i q.1))) i q) := by
  -- a bump function at `x₀`
  let χ : ContDiffBump x₀ := ⟨ρ / 2, ρ, by positivity, by linarith⟩
  have hχ1 : ∀ x ∈ Metric.closedBall x₀ (ρ / 2), χ x = 1 := fun x hx =>
    χ.one_of_mem_closedBall hx
  have hχ0 : ∀ x, x ∉ Metric.ball x₀ ρ → χ x = 0 := fun x hx =>
    χ.zero_of_le_dist (not_lt.1 fun h => hx (Metric.mem_ball.2 h))
  obtain ⟨σ, w₀, hσχ, -, hw₀, hσsm, hσper, hσ01, hσ1, hσ0, hfam⟩ :=
    hψ.exists_slope_of_bump hp hG hc χ.contDiff (fun x => ⟨χ.nonneg, χ.le_one⟩) hχ1 hχ0
  exact ⟨χ, σ, w₀, χ.contDiff, hχ1, hχ0, hσχ, hw₀, hσsm, hσper, hσ01, hσ1, hσ0, hfam⟩

end Skein.Fibred

