import Canon.Geometry.Manifold.RegularValueOn
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.ArcChart
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Regular levels of a height on a strip

The proofs about the isotopy of Seifert surfaces and vertical tori cut a strip along the levels of a
periodic height.  A level is regular for them if it is a regular value of the height throughout the
strip, and also of the restrictions of the height to the two edges.

## Main result

* `Published3.Links.RegularStrip.isRegularLevel_iff`
-/

open scoped Manifold ContDiff

namespace Published3.Links.RegularStrip

/-- The regular values of a differentiable function on a normed space, by its derivative. -/
theorem isRegularValueOn_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    (hf : Differentiable ℝ f) {t : ℝ} {X : Set E} :
    Manifold.IsRegularValueOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f t X ↔ ∀ x ∈ X, f x = t → fderiv ℝ f x ≠ 0 := by
  refine forall₃_congr fun x _ _ => ?_
  rw [mfderiv_eq_fderiv, and_iff_right (hf x).mdifferentiableAt]
  change Function.Surjective (fderiv ℝ f x : E →L[ℝ] ℝ) ↔ _
  constructor
  · intro h h0
    obtain ⟨v, hv⟩ := h 1
    rw [h0] at hv
    exact zero_ne_one hv
  · exact fun h => LinearMap.surjective fun h0 => h (ContinuousLinearMap.coe_injective h0)

/-- **Regular levels of a strip.** The level `t` of the periodic height `g` is regular in the sense
of the proofs exactly when it is a regular value of `g` throughout the strip `-1 ≤ z.1 ≤ 1` and of
the restrictions of `g` to the edges. -/
theorem isRegularLevel_iff {g : ℝ × ℝ → ℝ} {t : ℝ} :
    Manifold3.SeifertIsotopy.Thin.IsRegularLevel g t ↔
      ContDiff ℝ ∞ g ∧ (∀ z, g (z + (0, 1)) = g z) ∧
        Manifold.IsRegularValueOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) g t {z | |z.1| ≤ 1} ∧
          ∀ e : ℝ, |e| = 1 →
            Manifold.IsRegularValueOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s => g (e, s)) t Set.univ := by
  have key (hg : ContDiff ℝ ∞ g) (e s : ℝ) :
      fderiv ℝ (fun s => g (e, s)) s = 0 ↔ fderiv ℝ g (e, s) (0, 1) = 0 := by
    rw [show fderiv ℝ (fun s => g (e, s)) s = _ from ((hg.differentiable (by simp)
      (e, s)).hasFDerivAt.comp s (hasFDerivAt_prodMk_right e s)).fderiv]
    exact ⟨fun h => by simpa using congrArg (· 1) h,
      fun h => ContinuousLinearMap.ext_ring (by simpa)⟩
  have hd (hg : ContDiff ℝ ∞ g) (e : ℝ) : Differentiable ℝ fun s => g (e, s) :=
    (hg.comp (contDiff_prodMk_right e)).differentiable (by simp)
  constructor
  · intro h
    refine ⟨h.smooth, h.period, (isRegularValueOn_iff (h.smooth.differentiable (by simp))).2
      h.regular, fun e he => (isRegularValueOn_iff (hd h.smooth e)).2 fun s _ hs => ?_⟩
    rw [ne_eq, key h.smooth]
    exact h.edge (e, s) he hs
  · rintro ⟨hg, hp, hr, he⟩
    refine ⟨hg, hp, (isRegularValueOn_iff (hg.differentiable (by simp))).1 hr, fun z hz hzt => ?_⟩
    rw [ne_eq, ← key hg]
    exact (isRegularValueOn_iff (hd hg z.1)).1 (he z.1 hz) z.2 trivial hzt

end Published3.Links.RegularStrip
