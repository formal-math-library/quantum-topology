/-
The strip of a band turned over.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.Outermost

/-!
# A strip turned over

Turning the strip over along the band keeps regular levels, takes low arcs to low arcs with their
ends exchanged and takes coordinates along an arc to coordinates along the turned arc.

## Main definitions

* `Manifold3.SeifertIsotopy.Thin.stripFlip`

## Main results

* `Manifold3.SeifertIsotopy.Thin.IsSideArc.flip`
* `Manifold3.SeifertIsotopy.Thin.IsArcChart.flip`
-/

open Set Function Filter Topology
open scoped ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy.Thin

variable {t : ℝ}

/-- The reflection of the strip along the band. -/
def stripFlip (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1, -z.2)

theorem stripFlip_stripFlip (z : ℝ × ℝ) : stripFlip (stripFlip z) = z := by
  simp [stripFlip]

theorem hasFDerivAt_stripFlip (z : ℝ × ℝ) : HasFDerivAt stripFlip
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-(ContinuousLinearMap.snd ℝ ℝ ℝ))) z :=
  hasFDerivAt_fst.prodMk hasFDerivAt_snd.neg

theorem contDiff_stripFlip : ContDiff ℝ ∞ stripFlip :=
  contDiff_fst.prodMk contDiff_snd.neg

/-- **A side arc run backwards.** -/
theorem IsSideArc.flip {g : ℝ × ℝ → ℝ} {e p q : ℝ} {w : ℝ → ℝ × ℝ} (h : IsSideArc g t e p q w) :
    IsSideArc (g ∘ stripFlip) t e (-q) (-p) fun y => stripFlip (w (-y)) := by
  have hr := h.arc.reverse
  refine ⟨⟨contDiff_stripFlip.comp hr.smooth, fun y hy => ?_, fun y hy h0 => ?_, hr.start,
    hr.finish, hr.inside, fun y hy r hr' k he => ?_⟩, by simp [stripFlip, h.right],
    by simp [stripFlip, h.left], by linarith [h.lt], fun θ hθ => ?_⟩
  · show g (stripFlip (stripFlip (w (-y)))) = t
    rw [stripFlip_stripFlip]
    exact hr.level y hy
  · have hd := ((hasFDerivAt_stripFlip (w (-y))).comp_hasDerivAt y
      ((hr.smooth.differentiable (by simp) y).hasDerivAt)).deriv
    simp only [comp_def] at hd
    rw [hd] at h0
    refine hr.velocity y hy ?_
    simpa [Prod.ext_iff] using h0
  · suffices h1 : w (-y) = w (-r) + (0, ((-k : ℤ) : ℝ)) by
      obtain ⟨h3, h4⟩ := hr.injOn y hy r hr' (-k) h1
      exact ⟨h3, neg_eq_zero.1 h4⟩
    have h2 : stripFlip (stripFlip (w (-y))) = stripFlip (stripFlip (w (-r)) + (0, (k : ℝ))) :=
      congrArg stripFlip he
    rw [stripFlip_stripFlip] at h2
    rw [h2]
    simp only [stripFlip, Prod.fst_add, Prod.snd_add, add_zero, Prod.ext_iff, true_and]
    push_cast
    ring
  · show g (e, -θ) < t
    exact h.below _ ⟨by linarith [hθ.2], by linarith [hθ.1]⟩

/-- A regular level is one of the height run backwards. -/
theorem IsRegularLevel.flip {g : ℝ × ℝ → ℝ} (h : IsRegularLevel g t) :
    IsRegularLevel (g ∘ stripFlip) t where
  smooth := h.smooth.comp contDiff_stripFlip
  period z := by
    show g (stripFlip (z + (0, 1))) = g (stripFlip z)
    rw [← h.period (stripFlip (z + (0, 1)))]
    congr 1
    simp [stripFlip]
  regular z hz hzt h0 := by
    have hd := ((h.smooth.differentiable (by simp) (stripFlip z)).hasFDerivAt.comp z
      (hasFDerivAt_stripFlip z)).fderiv
    rw [hd] at h0
    refine h.regular (stripFlip z) hz hzt (ContinuousLinearMap.ext fun v => ?_)
    simpa [stripFlip] using DFunLike.congr_fun h0 (stripFlip v)
  edge z hz hzt h0 := by
    have hd := ((h.smooth.differentiable (by simp) (stripFlip z)).hasFDerivAt.comp z
      (hasFDerivAt_stripFlip z)).fderiv
    rw [hd] at h0
    refine h.edge (stripFlip z) hz hzt ?_
    have h1 : fderiv ℝ g (stripFlip z) ((0 : ℝ), -1) = 0 := by simpa using h0
    rw [show ((0 : ℝ), (-1 : ℝ)) = -((0 : ℝ), (1 : ℝ)) by simp, map_neg, neg_eq_zero] at h1
    exact h1

/-- Coordinates along an arc run backwards. -/
theorem IsArcChart.flip {g : ℝ × ℝ → ℝ} {C : ℝ × ℝ → ℝ × ℝ} {δ : ℝ} (h : IsArcChart g t C δ) :
    IsArcChart (g ∘ stripFlip) t (fun p => stripFlip (C (-p.1, p.2))) δ where
  pos := h.pos
  smooth := contDiff_stripFlip.comp (h.smooth.comp (contDiff_fst.neg.prodMk contDiff_snd))
  height y hy τ hτ := by
    show g (stripFlip (stripFlip (C (-y, τ)))) = t + τ
    rw [stripFlip_stripFlip]
    exact h.height _ ⟨by linarith [hy.2], by linarith [hy.1]⟩ τ hτ
  start := by simpa [stripFlip] using h.finish
  finish := by simpa [stripFlip] using h.start
  fst_end y τ hy := h.fst_end (-y) τ (by rcases hy with rfl | rfl <;> simp)
  inside y hy τ := h.inside (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩ τ
  immersed y hy τ hτ := by
    have hd := (hasFDerivAt_stripFlip _).comp (y, τ)
      ((h.smooth.differentiable (by simp) (-y, τ)).hasFDerivAt.comp (y, τ)
        (((hasFDerivAt_fst (𝕜 := ℝ) (p := (y, τ))).neg).prodMk hasFDerivAt_snd))
    rw [show fderiv ℝ (fun p : ℝ × ℝ => stripFlip (C (-p.1, p.2))) (y, τ) = _ from hd.fderiv]
    intro v w hvw
    have h1 := h.immersed (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩ τ hτ
      (a₁ := (-v.1, v.2)) (a₂ := (-w.1, w.2)) (by simpa [Prod.ext_iff] using hvw)
    simpa [Prod.ext_iff] using h1
  injOn y hy r hr τ σ hτ hσ k he := by
    have h2 : C (-y, τ) = stripFlip (stripFlip (C (-r, σ)) + (0, (k : ℝ))) := by
      rw [← he, stripFlip_stripFlip]
    obtain ⟨h3, h4, h5⟩ := h.injOn (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩ (-r)
      ⟨by linarith [hr.2], by linarith [hr.1]⟩ τ σ hτ hσ (-k) (h2.trans (by
        simp only [stripFlip, Prod.fst_add, Prod.snd_add, add_zero, Prod.ext_iff, true_and]
        push_cast
        ring))
    exact ⟨neg_inj.1 h3, h4, neg_eq_zero.1 h5⟩

end Manifold3.SeifertIsotopy.Thin
