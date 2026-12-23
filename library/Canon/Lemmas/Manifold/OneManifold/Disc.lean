/-
Compact one-manifolds lie in the disc.
-/
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Manifold.OneManifold.PeriodicCurves

/-!
# Compact one-manifolds in the disc

A compact one-manifold without boundary is a finite union of circles.  Concentric circles in the
open unit disc form a copy of it.

## Main result

* `Manifold.exists_isSmoothEmbedding_disc`
-/

open Set Function Topology
open scoped Manifold ContDiff

namespace Manifold

variable (M : Type*) [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M] [IsManifold (𝓡 1) ∞ M]

/-- **A compact one-manifold without boundary is a curve in the disc**: it has a smooth embedding in
the open unit disc. -/
theorem exists_isSmoothEmbedding_disc :
    ∃ f : M → ℂ, IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ f ∧ range f ⊆ Metric.ball 0 1 := by
  obtain ⟨n, g, hg, hs, he⟩ := exists_periodic_curves M
  choose i t hit using hs
  let r : Fin n → ℝ := fun k => (k + 1) / (n + 1)
  have hr0 : ∀ k, 0 < r k := fun k => by positivity
  have hr1 : ∀ k, r k < 1 := fun k => by
    rw [div_lt_one (by positivity)]
    exact_mod_cast Nat.succ_lt_succ k.2
  let c : Fin n → ℝ → ℂ := fun k s => r k * Circle.exp s
  have hc : ∀ k s, ‖c k s‖ = r k := fun k s => by
    simp [c, abs_of_pos (hr0 k)]
  let f : M → ℂ := fun x => c (i x) (t x)
  have hf : ∀ k s, f (g k s) = c k s := fun k s => by
    obtain ⟨h, m, hm⟩ := (he _ _ _ _).1 (hit (g k s))
    simp only [f, h, c]
    rw [(Circle.exp_eq_exp (x := t (g k s)) (y := s)).2 ⟨m, by linarith⟩]
  have hd : ∀ k s, HasDerivAt (c k) (r k * (Circle.exp s * Complex.I)) s := fun k s => by
    have h := ((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const Complex.I).cexp
    simpa [c, Circle.coe_exp] using h.const_mul (r k : ℂ)
  have hsm : ∀ k, ContDiff ℝ ∞ (c k) := fun k => by
    have : c k = fun s : ℝ => (r k : ℂ) * Complex.exp (s * Complex.I) :=
      funext fun s => by simp [c, Circle.coe_exp]
    rw [this]
    exact contDiff_const.mul ((Complex.ofRealCLM.contDiff.mul contDiff_const).cexp)
  have hfs : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ f := fun x => by
    have hx := hg (i x) (t x)
    have h := ((hsm (i x)).contMDiff.contMDiffAt.comp _
      hx.localInverse_contMDiffAt).congr_of_eventuallyEq <|
        hx.localInverse_eventuallyEq_right.mono fun y hy => (congrArg f hy.symm).trans (hf _ _)
    rwa [hit] at h
  refine ⟨f, (isSmoothEmbedding_iff_injective_mfderiv (by simp)).2
    ⟨hfs, fun x y h => ?_, fun x => ?_⟩, ?_⟩
  · have hr : r (i x) = r (i y) := by rw [← hc _ (t x), ← hc _ (t y)]; exact congrArg norm h
    have hi : i x = i y := Fin.ext (by
      have := (div_left_inj' (by positivity : (n + 1 : ℝ) ≠ 0)).1 hr
      exact_mod_cast add_right_cancel this)
    have ht : Circle.exp (t x) = Circle.exp (t y) := Circle.ext
      (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (hr0 (i y)).ne') (by simpa [f, c, hi] using h))
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ht
    rw [← hit x, ← hit y, he]
    exact ⟨hi, m, by linarith⟩
  · have hx := hg (i x) (t x)
    have h := mfderiv_comp (t x) (hfs.mdifferentiableAt (by simp) (x := g (i x) (t x)))
      (hx.mdifferentiableAt (by simp))
    rw [show f ∘ g (i x) = c (i x) from funext (hf _), hit] at h
    refine injective_of_ne_zero_of_finrank_eq_one (V := EuclideanSpace ℝ (Fin 1)) (W := ℂ)
      (A := mfderiv (𝓡 1) 𝓘(ℝ, ℂ) f x) (by simp) fun h0 => ?_
    have h1 := (hd (i x) (t x)).hasFDerivAt.hasMFDerivAt.mfderiv.symm.trans h
    rw [h0] at h1
    have h2 : (1 : ℝ) • ((r (i x) : ℂ) * (Circle.exp (t x) * Complex.I)) = 0 :=
      congrArg (fun T : ℝ →L[ℝ] ℂ => T 1) h1
    simp [(hr0 (i x)).ne'] at h2
  · rintro _ ⟨x, rfl⟩
    simpa [f, hc] using hr1 (i x)

end Manifold
