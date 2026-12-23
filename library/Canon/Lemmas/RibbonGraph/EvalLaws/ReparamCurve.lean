/-
Two smooth parametrisations of one embedded arc differ by a smooth increasing change of parameter.
-/
import Canon.Lemmas.Analysis.ArcInverse

/-!
# The change of parameter between two parametrisations of an embedded arc

Let `γ` be a smooth curve in a finite-dimensional real normed space that is injective on `[0, 1]`
with nonvanishing velocity there, and let `γ₀` be a second smooth curve with the same ends that
runs, for the parameters in `[0, 1]`, through points of the arc `γ [0, 1]` with a velocity that is
a positive multiple of the velocity of `γ` at the same point. Then `γ₀ = γ ∘ φ` on `[0, 1]` for a
smooth function `φ` on the line that fixes `0` and `1`, maps `[0, 1]` into itself and has positive
derivative on `[0, 1]` (`RibbonGraphB.exists_contDiff_reparam`).

The function `φ` is `σ ∘ γ₀`, where `σ` is a smooth left inverse of the arc `γ`
(`ArcInverse.exists_contDiff_leftInverse`): the derivative of `σ` along the velocity of `γ` is `1`
at the points of the arc, so the derivative of `φ` is the factor between the two velocities.
-/

open Set

open scoped ContDiff

namespace RibbonGraphB

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A smooth function `σ` with `σ (γ t) = t` for `t ∈ [0, 1]` has derivative `1` along the
velocity of the smooth curve `γ` at every point `γ u` with `u ∈ [0, 1]`, the ends included. -/
theorem fderiv_apply_deriv_of_leftInverse {γ : ℝ → E} {σ : E → ℝ} (hγ : ContDiff ℝ ∞ γ)
    (hσ : ContDiff ℝ ∞ σ) (hσγ : ∀ t ∈ Icc (0 : ℝ) 1, σ (γ t) = t) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) : fderiv ℝ σ (γ u) (deriv γ u) = 1 := by
  have hcomp : HasDerivAt (σ ∘ γ) (fderiv ℝ σ (γ u) (deriv γ u)) u :=
    (hσ.differentiable (by simp) (γ u)).hasFDerivAt.comp_hasDerivAt u
      (hγ.differentiable (by simp) u).hasDerivAt
  have hud : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) u := uniqueDiffOn_Icc zero_lt_one u hu
  have hw : derivWithin (σ ∘ γ) (Icc 0 1) u = 1 := by
    have he : derivWithin (σ ∘ γ) (Icc 0 1) u = derivWithin id (Icc 0 1) u :=
      derivWithin_congr (fun t ht => hσγ t ht) (hσγ u hu)
    rw [he]
    exact derivWithin_id u (Icc 0 1) hud
  rw [← hcomp.deriv, ← hcomp.differentiableAt.derivWithin hud, hw]

/-- **Two parametrisations of an embedded arc.** Let `γ` be a smooth curve that is injective on
`[0, 1]` with nonzero velocity there, and `γ₀` a smooth curve with `γ₀ 0 = γ 0` and `γ₀ 1 = γ 1`
such that for every `s ∈ [0, 1]` the point `γ₀ s` is a point `γ u` of the arc, `u ∈ [0, 1]`, at
which the velocity of `γ₀` is a positive multiple of the velocity of `γ`. Then there is a smooth
function `φ` on the line with `φ 0 = 0` and `φ 1 = 1` that maps `[0, 1]` into itself, has positive
derivative at every point of `[0, 1]` and satisfies `γ (φ s) = γ₀ s` for `s ∈ [0, 1]`. -/
theorem exists_contDiff_reparam [FiniteDimensional ℝ E] {γ₀ γ : ℝ → E} (hγ₀ : ContDiff ℝ ∞ γ₀)
    (hγ : ContDiff ℝ ∞ γ) (hinj : InjOn γ (Icc 0 1)) (hne : ∀ u ∈ Icc (0 : ℝ) 1, deriv γ u ≠ 0)
    (h0 : γ₀ 0 = γ 0) (h1 : γ₀ 1 = γ 1)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∃ u ∈ Icc (0 : ℝ) 1, γ u = γ₀ s ∧
      ∃ a > (0 : ℝ), deriv γ₀ s = a • deriv γ u) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ φ 0 = 0 ∧ φ 1 = 1 ∧
      ∀ s ∈ Icc (0 : ℝ) 1, φ s ∈ Icc (0 : ℝ) 1 ∧ γ (φ s) = γ₀ s ∧ 0 < deriv φ s := by
  obtain ⟨σ, hσ, hσγ⟩ := ArcInverse.exists_contDiff_leftInverse hγ hinj hne
  refine ⟨σ ∘ γ₀, hσ.comp hγ₀, ?_, ?_, fun s hs => ?_⟩
  · rw [Function.comp_apply, h0, hσγ 0 (left_mem_Icc.2 zero_le_one)]
  · rw [Function.comp_apply, h1, hσγ 1 (right_mem_Icc.2 zero_le_one)]
  · obtain ⟨u, hu, hus, a, ha, hd⟩ := h s hs
    have hφ : (σ ∘ γ₀) s = u := by rw [Function.comp_apply, ← hus, hσγ u hu]
    have hcomp : HasDerivAt (σ ∘ γ₀) (fderiv ℝ σ (γ₀ s) (deriv γ₀ s)) s :=
      (hσ.differentiable (by simp) (γ₀ s)).hasFDerivAt.comp_hasDerivAt s
        (hγ₀.differentiable (by simp) s).hasDerivAt
    refine ⟨hφ ▸ hu, by rw [hφ, hus], ?_⟩
    rw [hcomp.deriv, hd, ← hus, map_smul, fderiv_apply_deriv_of_leftInverse hγ hσ hσγ hu,
      smul_eq_mul, mul_one]
    exact ha

end RibbonGraphB
