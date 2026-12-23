import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.Handle
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.SlabExtension
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.SpanningDisc
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Straightening two-handles

A two-handle is read in `ℂ × ℝ`, where it is regular outside a thin vertical cylinder. The loop
theorem gives a regular embedding of a thin horizontal slab that agrees with it outside a wider
cylinder; the change of variables is extended to a homeomorphism of space of compact support.

## Main results

* `Canon.Smoothing.handleStraightens_two`
-/

noncomputable section

open Set Metric Filter Topology Function
open scoped Manifold ContDiff

namespace Canon.Smoothing

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The coordinates of a two-handle: the disc is enlarged four times. -/
private def handleCoord : (ℂ × ℝ) ≃L[ℝ] E3 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => !₂[4 * p.1.re, 4 * p.1.im, p.2]
      invFun := fun x => (⟨x 0 / 4, x 1 / 4⟩, x 2)
      left_inv := fun p => by simp
      right_inv := fun x => by ext i; fin_cases i <;> simp <;> ring
      map_add' := fun p q => by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun c p => by ext i; fin_cases i <;> simp <;> ring }

private lemma handleCoord_symm_snd (x : E3) : (handleCoord.symm x).2 = x 2 := rfl

/-- The horizontal contraction by four fifths. -/
private def contractDisc : (ℂ × ℝ) ≃L[ℝ] (ℂ × ℝ) :=
  ContinuousLinearEquiv.prodCongr
    (LinearEquiv.smulOfNeZero ℝ ℂ (4 / 5 : ℝ) (by norm_num)).toContinuousLinearEquiv
    (ContinuousLinearEquiv.refl ℝ ℝ)

/-- Two-handles can be straightened. -/
theorem handleStraightens_two : HandleStraightens 2 := by
  intro h hh hreg
  let D : (ℂ × ℝ) ≃ₘ⟮𝓘(ℝ, ℂ × ℝ), 𝓡 3⟯ E3 := handleCoord.toDiffeomorph
  set g := h ∘ D
  have hg : IsOpenEmbedding g := hh.comp D.toHomeomorph.isOpenEmbedding
  have hgreg : ∀ x : ℂ × ℝ, 2 / 5 ≤ ‖x.1‖ →
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ g x := fun x hx =>
    (D.isLocalDiffeomorph x).comp (g := h) (hg := hreg <| by
      have h0 : (handleCoord x) 0 = 4 * x.1.re := rfl
      have h1 : (handleCoord x) 1 = 4 * x.1.im := rfl
      by_contra hcon
      simp only [handleEnd, mem_ofPred_eq, not_exists, not_and, not_le] at hcon
      have a0 := hcon 0 (by norm_num)
      have a1 := hcon 1 (by norm_num)
      change |handleCoord x 0| < 1 at a0
      change |handleCoord x 1| < 1 at a1
      rw [h0, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at a0
      rw [h1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at a1
      have hsq : ‖x.1‖ ^ 2 = x.1.re ^ 2 + x.1.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      nlinarith [sq_abs x.1.re, sq_abs x.1.im, abs_nonneg x.1.re, abs_nonneg x.1.im])
  have hC1 : ∀ x, ‖(contractDisc x).1‖ = 4 / 5 * ‖x.1‖ := fun x => by
    show ‖(4 / 5 : ℝ) • x.1‖ = _
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
  have hC2 : ∀ x, (contractDisc x).2 = x.2 := fun x => rfl
  have hCs1 : ∀ x, ‖(contractDisc.symm x).1‖ = 5 / 4 * ‖x.1‖ := fun x => by
    have h1 := hC1 (contractDisc.symm x)
    rw [contractDisc.apply_symm_apply] at h1
    linarith
  have hCs2 : ∀ x, (contractDisc.symm x).2 = x.2 := fun x => by
    rw [← hC2 (contractDisc.symm x), contractDisc.apply_symm_apply]
  obtain ⟨η₀, E₀, hη₀, -, hE₀r, hE₀i, hE₀g, hE₀m⟩ := exists_slabEmbedding (h := g ∘ contractDisc)
    (hg.comp contractDisc.toHomeomorph.isOpenEmbedding) fun x hx =>
      (contractDisc.toDiffeomorph.isLocalDiffeomorph x).comp (g := g)
        (hg := hgreg _ (by show 2 / 5 ≤ ‖(contractDisc x).1‖; rw [hC1]; linarith))
  set E := E₀ ∘ contractDisc.symm
  have hEi : InjOn E {x | |x.2| < η₀} := hE₀i.comp contractDisc.symm.injective.injOn fun x hx => by
    show |(contractDisc.symm x).2| < η₀
    rwa [hCs2]
  have hEr : ∀ x : ℂ × ℝ, |x.2| < η₀ → IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ E x := fun x hx =>
    (contractDisc.symm.toDiffeomorph.isLocalDiffeomorph x).comp (g := E₀)
      (hg := hE₀r _ (by show |(contractDisc.symm x).2| < η₀; rwa [hCs2]))
  have hEg : ∀ x : ℂ × ℝ, |x.2| < η₀ → 1 ≤ ‖x.1‖ → E x = g x := fun x _ h1 => by
    show E₀ (contractDisc.symm x) = g x
    rw [hE₀g _ (by rw [hCs1]; linarith), comp_apply, contractDisc.apply_symm_apply]
  have hEm : MapsTo E {x | |x.2| < η₀ ∧ ‖x.1‖ < 1} (g '' {x | ‖x.1‖ < 1 ∧ |x.2| < 1}) :=
    fun x ⟨hx, h1⟩ => by
      obtain ⟨y, ⟨hy1, hy2⟩, hy⟩ := hE₀m (x := contractDisc.symm x)
        ⟨by rwa [hCs2], by rw [hCs1]; linarith⟩
      exact ⟨contractDisc y, ⟨by rw [hC1]; linarith, by rwa [hC2]⟩, hy⟩
  set η := min η₀ 1
  have hη : 0 < η := lt_min hη₀ one_pos
  have hle : ∀ x : ℂ × ℝ, |x.2| < η → |x.2| < η₀ := fun x hx => hx.trans_le (min_le_left _ _)
  have hrg : ∀ x : ℂ × ℝ, |x.2| < η₀ → E x ∈ range g := fun x hx => by
    by_cases h1 : ‖x.1‖ < 1
    · exact image_subset_range g _ (hEm ⟨hx, h1⟩)
    · exact ⟨x, (hEg x hx (not_lt.1 h1)).symm⟩
  set j := invFun g ∘ E
  have hgj : ∀ x : ℂ × ℝ, |x.2| < η₀ → g (j x) = E x := fun x hx => invFun_eq (hrg x hx)
  have hjc : ContinuousOn j {x | |x.2| < η} := fun x hx => by
    refine (ContinuousAt.comp ?_ (hEr x (hle x hx)).contMDiffAt.continuousAt).continuousWithinAt
    obtain ⟨y, hy⟩ := hrg x (hle x hx)
    rw [← hy, ← hg.continuousAt_iff, comp_def]
    exact continuousAt_id.congr (Eventually.of_forall fun z =>
      (leftInverse_invFun hg.injective z).symm)
  have hji : InjOn j {x | |x.2| < η} := fun a ha b hb hab => hEi (hle a ha) (hle b hb) <| by
    rw [← hgj a (hle a ha), ← hgj b (hle b hb), hab]
  obtain ⟨Φ, hΦj, hΦid⟩ := exists_homeomorph_of_slab hη (min_le_right _ _) hjc hji
    (fun x hx h1 => by
      show invFun g (E x) = x
      rw [hEg x (hle x hx) h1, leftInverse_invFun hg.injective x])
    (fun x hx h1 => by
      obtain ⟨y, hy, hyE⟩ := hEm ⟨hle x hx, h1⟩
      show ‖(invFun g (E x)).1‖ < 1 ∧ |(invFun g (E x)).2| < 1
      rw [← hyE, leftInverse_invFun hg.injective y]
      exact hy)
  refine ⟨g ∘ Φ ∘ D.symm, hg.comp (Φ.isOpenEmbedding.comp D.symm.toHomeomorph.isOpenEmbedding),
    ?_, ⟨D '' closedBall 0 2, (isCompact_closedBall _ _).image D.continuous, fun x hx => ?_⟩,
    fun x hx => ?_⟩
  · have hs : Surjective (Φ ∘ D.symm) := Φ.surjective.comp D.symm.surjective
    rw [hs.range_comp g]
    exact D.surjective.range_comp h
  · have hx' : 2 ≤ ‖D.symm x‖ := by
      by_contra hc
      exact hx ⟨_, mem_closedBall_zero_iff.2 (not_le.1 hc).le, D.apply_symm_apply x⟩
    show g (Φ (D.symm x)) = h x
    rw [hΦid _ hx']
    exact congrArg h (D.apply_symm_apply x)
  · have h2 : (D.symm x).2 = 0 := (handleCoord_symm_snd x).trans (hx 2 le_rfl)
    have hev : ∀ᶠ y in 𝓝 (D.symm x), g (Φ y) = E y := by
      have hs : ∀ᶠ y : ℂ × ℝ in 𝓝 (D.symm x), |y.2| < η :=
        continuous_snd.abs.continuousAt.eventually_lt_const
          (by show |(D.symm x).2| < η; rw [h2, abs_zero]; exact hη)
      filter_upwards [eventually_nhdsSet_iff_forall.1 hΦj _ h2, hs] with y hy hys
      rw [hy, hgj y (hle y hys)]
    exact (D.symm.isLocalDiffeomorph x).comp (g := g ∘ Φ)
      (hg := (hEr _ (by rw [h2, abs_zero]; exact hη₀)).congr_of_eventuallyEq hev)

end Canon.Smoothing

end
