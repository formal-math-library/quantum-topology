import Canon.Lemmas.Skein.Relative.EndNormal.Chart
import Canon.Lemmas.Skein.Relative.WingEnd

/-!
# Chart collars as maps into the manifold

A collar of a piece of a framed point, given in a chart (`Skein.IsChartCollar`), is read as a
map into the manifold by `Skein.collarMap`.  This file shows that the map is an embedded
rectangle which meets the boundary of the manifold exactly in the piece, and that cutting a
framed point down to a part below an edge cuts its collars down with it.

## Main results

* `Skein.IsChartCollar.contMDiffOn_collarMap`, `Skein.IsChartCollar.injOn_collarMap`,
  `Skein.IsChartCollar.injective_mfderivWithin_collarMap`: the collar map is a smooth injective
  immersion of the rectangle.
* `Skein.IsChartCollar.collarMap_mem_boundary_iff`: the collar map of a collar of a framed point
  meets the boundary exactly in the side of depth `0`.
* `Skein.IsChartCollar.trim`: the collar of the framed point cut down to its part below `t₃`.
-/

open scoped Manifold ContDiff

open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {k : ℕ}

omit [T2Space W] [IsManifold I ∞ W] in
/-- The rectangle of a chart collar has unique differentials. -/
theorem IsChartCollar.uniqueDiffOn {ξ : Fin k → ℝ → W} {i : Fin k} {x₀ : W} {c d : ℝ}
    {G : ℝ × ℝ → E} (h : IsChartCollar I ξ i x₀ c d G) :
    UniqueDiffOn ℝ (Icc (0 : ℝ) 1 ×ˢ Icc c d) :=
  (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc h.lt)

omit [T2Space W] in
/-- The collar map of a chart collar is smooth on the rectangle. -/
theorem IsChartCollar.contMDiffOn_collarMap {ξ : Fin k → ℝ → W} {i : Fin k} {x₀ : W} {c d : ℝ}
    {G : ℝ × ℝ → E} (h : IsChartCollar I ξ i x₀ c d G) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (collarMap I x₀ G) (Icc 0 1 ×ˢ Icc c d) :=
  (contMDiffOn_extChartAt_symm x₀).comp h.contDiffOn.contMDiffOn h.target

omit [T2Space W] in
/-- The collar map of a chart collar is immersed on the rectangle. -/
theorem IsChartCollar.injective_mfderivWithin_collarMap {ξ : Fin k → ℝ → W} {i : Fin k}
    {x₀ : W} {c d : ℝ} {G : ℝ × ℝ → E} (h : IsChartCollar I ξ i x₀ c d G) {q : ℝ × ℝ}
    (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc c d) :
    Function.Injective
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (collarMap I x₀ G) (Icc 0 1 ×ˢ Icc c d) q) :=
  injective_mfderivWithin_extChartAt_symm_comp h.uniqueDiffOn hq
    (h.contDiffOn.differentiableOn (by simp) q hq) h.target (h.immersion q hq)

omit [T2Space W] [IsManifold I ∞ W] in
/-- The collar map of a chart collar is injective on the rectangle. -/
theorem IsChartCollar.injOn_collarMap {ξ : Fin k → ℝ → W} {i : Fin k} {x₀ : W} {c d : ℝ}
    {G : ℝ × ℝ → E} (h : IsChartCollar I ξ i x₀ c d G) :
    InjOn (collarMap I x₀ G) (Icc 0 1 ×ˢ Icc c d) := fun p hp q hq hpq =>
  h.injOn hp hq ((extChartAt I x₀).symm.injOn (h.target p hp) (h.target q hq) hpq)

/-- The collar map of a chart collar of a framed point meets the boundary of the manifold
exactly in the side of depth `0`, the piece of the framed point. -/
theorem IsChartCollar.collarMap_mem_boundary_iff {ξ : Fin k → ℝ → W} {i : Fin k} {x₀ : W}
    {c d : ℝ} {G : ℝ × ℝ → E} (h : IsChartCollar I ξ i x₀ c d G) (hξ : IsFramedPoints I univ ξ)
    {q : ℝ × ℝ} (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc c d) :
    collarMap I x₀ G q ∈ I.boundary W ↔ q.1 = 0 := by
  rw [collarMap, extChartAt_symm_mem_boundary_iff (h.target q hq)]
  constructor
  · intro hn
    by_contra h0
    exact hn (h.mem_interior q ⟨⟨lt_of_le_of_ne hq.1.1 (Ne.symm h0), hq.1.2⟩, hq.2⟩)
  · intro h0
    obtain ⟨s, t⟩ := q
    obtain rfl : s = 0 := h0
    have ht : t ∈ Icc (-1 : ℝ) 1 := ⟨h.le_left.trans hq.2.1, hq.2.2.trans h.le_right⟩
    have hb : ξ i t ∈ I.boundary W := by
      have := hξ.2.2.2 i t ht
      simpa only [regionBoundary, frontier_univ, univ_inter, empty_union] using this
    rw [h.zero t hq.2]
    exact (mem_boundary_iff_extChartAt (h.source t hq.2)).1 hb

/-- The change of variables `(s, t) ↦ (s, edgeMap t₃ t)` of the plane and its derivative. -/
theorem hasFDerivAt_prodMk_edgeMap (t₃ : ℝ) (q : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ => ((q.1, edgeMap t₃ q.2) : ℝ × ℝ))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (((t₃ + 1) / 2) • ContinuousLinearMap.snd ℝ ℝ ℝ))
      q := by
  refine hasFDerivAt_fst.prodMk ?_
  have h0 : HasFDerivAt (fun q : ℝ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    hasFDerivAt_snd
  have h1 := ((h0.const_mul (t₃ + 1)).add_const (t₃ - 1)).mul_const (1 / 2 : ℝ)
  refine (h1.congr_fderiv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun p => ?_)
  · ext <;> simp
    ring
  · simp only [edgeMap]
    ring

omit [T2Space W] [IsManifold I ∞ W] in
/-- **The collar of a trimmed framed point.**  If `G` is a chart collar of the piece `[c, 1]` of
the framed point `ξ i` and `c < t₃ ≤ 1`, then `(s, t) ↦ G (s, edgeMap t₃ t)` is a chart collar
of the end piece of the framed point cut down to its part below `t₃`. -/
theorem IsChartCollar.trim {ξ : Fin k → ℝ → W} {i : Fin k} {x₀ : W} {c : ℝ} {G : ℝ × ℝ → E}
    (h : IsChartCollar I ξ i x₀ c 1 G) {t₃ : ℝ} (hct : c < t₃) (ht₃ : t₃ ≤ 1) :
    IsChartCollar I (Function.update ξ i fun t => ξ i (edgeMap t₃ t)) i x₀
      ((2 * c - (t₃ - 1)) / (t₃ + 1)) 1 fun q => G (q.1, edgeMap t₃ q.2) := by
  have ht : -1 < t₃ := h.le_left.trans_lt hct
  have h0 : 0 < t₃ + 1 := by linarith
  have hlt : (2 * c - (t₃ - 1)) / (t₃ + 1) < 1 := by
    rw [div_lt_one h0]
    linarith
  -- the change of variables maps the new rectangle into the old one
  have hm : ∀ t ∈ Icc ((2 * c - (t₃ - 1)) / (t₃ + 1)) 1, edgeMap t₃ t ∈ Icc c 1 := by
    intro t htt
    have h1 : edgeMap t₃ ((2 * c - (t₃ - 1)) / (t₃ + 1)) ≤ edgeMap t₃ t := by
      simp only [edgeMap]
      nlinarith [htt.1]
    rw [edgeMap_div ht] at h1
    have h2 : edgeMap t₃ t ≤ edgeMap t₃ 1 := by
      simp only [edgeMap]
      nlinarith [htt.2]
    rw [edgeMap_apply_one] at h2
    exact ⟨h1, h2.trans ht₃⟩
  have hmaps : MapsTo (fun q : ℝ × ℝ => ((q.1, edgeMap t₃ q.2) : ℝ × ℝ))
      (Icc (0 : ℝ) 1 ×ˢ Icc ((2 * c - (t₃ - 1)) / (t₃ + 1)) 1) (Icc (0 : ℝ) 1 ×ˢ Icc c 1) :=
    fun q hq => ⟨hq.1, hm q.2 hq.2⟩
  have hU : UniqueDiffOn ℝ (Icc (0 : ℝ) 1 ×ˢ Icc ((2 * c - (t₃ - 1)) / (t₃ + 1)) 1) :=
    (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc hlt)
  -- the derivative of the new collar
  have hfd : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc ((2 * c - (t₃ - 1)) / (t₃ + 1)) 1,
      fderivWithin ℝ (fun q : ℝ × ℝ => G (q.1, edgeMap t₃ q.2))
        (Icc (0 : ℝ) 1 ×ˢ Icc ((2 * c - (t₃ - 1)) / (t₃ + 1)) 1) q =
      (fderivWithin ℝ G (Icc (0 : ℝ) 1 ×ˢ Icc c 1) (q.1, edgeMap t₃ q.2)).comp
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          (((t₃ + 1) / 2) • ContinuousLinearMap.snd ℝ ℝ ℝ)) := by
    intro q hq
    have hG : HasFDerivWithinAt G (fderivWithin ℝ G (Icc (0 : ℝ) 1 ×ˢ Icc c 1)
        (q.1, edgeMap t₃ q.2)) (Icc (0 : ℝ) 1 ×ˢ Icc c 1) (q.1, edgeMap t₃ q.2) :=
      (h.contDiffOn.differentiableOn (by simp) _ (hmaps hq)).hasFDerivWithinAt
    exact (hG.comp q (hasFDerivAt_prodMk_edgeMap t₃ q).hasFDerivWithinAt hmaps).fderivWithin
      (hU q hq)
  refine ⟨hlt, ?_, le_rfl, fun t htt => ?_, ?_, fun t htt => ?_, fun q hq => h.target _ (hmaps hq),
    fun q hq => h.mem_interior _ ⟨hq.1, hm q.2 hq.2⟩, fun p hp q hq hpq => ?_, fun q hq => ?_,
    fun t htt => ?_⟩
  · rw [le_div_iff₀ h0]
    linarith [h.le_left]
  · rw [Function.update_self]
    exact h.source _ (hm t htt)
  · exact h.contDiffOn.comp (contDiff_fst.prodMk (by simp only [edgeMap]; fun_prop)).contDiffOn
      hmaps
  · rw [Function.update_self]
    exact h.zero _ (hm t htt)
  · have h1 := h.injOn (hmaps hp) (hmaps hq) hpq
    have h2 : edgeMap t₃ p.2 = edgeMap t₃ q.2 := (Prod.ext_iff.1 h1).2
    have h3 : p.2 = q.2 := by
      rw [← div_edgeMap ht p.2, ← div_edgeMap ht q.2, h2]
    exact Prod.ext (Prod.ext_iff.1 h1).1 h3
  · rw [hfd q hq]
    refine (h.immersion _ (hmaps hq)).comp fun v w hvw => ?_
    have h1 : v.1 = w.1 := (Prod.ext_iff.1 hvw).1
    have h2 : (t₃ + 1) / 2 * v.2 = (t₃ + 1) / 2 * w.2 := (Prod.ext_iff.1 hvw).2
    exact Prod.ext h1 (mul_left_cancel₀ (by positivity) h2)
  · obtain ⟨τ, hτ, hin⟩ := h.inward _ (hm t htt)
    refine ⟨τ, hτ, ?_⟩
    have hq : ((0 : ℝ), t) ∈ Icc (0 : ℝ) 1 ×ˢ Icc ((2 * c - (t₃ - 1)) / (t₃ + 1)) 1 :=
      ⟨⟨le_rfl, zero_le_one⟩, htt⟩
    rw [hfd _ hq]
    simpa using hin

end Skein
