/-
Necks: parts of a Riemannian manifold that are close to a round cylinder after rescaling.
-/
import Canon.Lemmas.Riemannian.Coordinate.Defs
import Canon.Riemannian.Complete
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Geometry.Manifold.Riemannian.Basic

/-!
# Necks

The round cylinder `Sⁿ⁻¹ × ℝ` is `ℝⁿ` less the origin with the metric `2 |x|⁻² |dx|²`; for
`n = 3` its scalar curvature is `1`. A neck of quality `ε` and scale `Q` in a manifold is a
parametrisation `φ` of the shell `exp (-1/ε) < |x| < exp (1/ε)` that pulls `Q g` back to within
`ε` of the cylinder in the scale invariant `C^k` norms, `k ≤ 1/ε`.

* `Riemannian.Surgery.shell`, `cylinder`, `pullback`, `IsNeck`.
* `Riemannian.Surgery.IsNeck.mono`: a neck is one of every worse quality.
* `Riemannian.Surgery.IsNeck.abs_sub_cylinder_le`: the rescaled pullback against the cylinder.
* `Riemannian.Surgery.IsNeck.injective_mfderiv`: the parametrisation is an immersion for `ε < 2`.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Bundle Set

noncomputable section

set_option maxSynthPendingDepth 3

namespace Riemannian.Surgery

open Coord (Space)

variable {n : ℕ}

/-- The shell `exp (-L) < |x| < exp L`. -/
def shell (n : ℕ) (L : ℝ) : Set (Space n) :=
  {x | Real.exp (-L) < ‖x‖ ∧ ‖x‖ < Real.exp L}

/-- The round cylinder `2 |x|⁻² |dx|²` over the sphere of radius `√2`. -/
def cylinder {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x : E) :
    E →L[ℝ] E →L[ℝ] ℝ :=
  (2 / ‖x‖ ^ 2) • innerSL ℝ

/-- The value of the cylinder. -/
theorem cylinder_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x u v : E) :
    cylinder x u v = 2 / ‖x‖ ^ 2 * ⟪u, v⟫ := by
  simp [cylinder, innerSL_apply_apply ℝ]

theorem isOpen_shell (n : ℕ) (L : ℝ) : IsOpen (shell n L) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

theorem shell_mono {L L' : ℝ} (h : L ≤ L') : shell n L ⊆ shell n L' := fun _ hx =>
  ⟨lt_of_le_of_lt (Real.exp_le_exp.2 (neg_le_neg h)) hx.1, hx.2.trans_le (Real.exp_le_exp.2 h)⟩

/-- The unit sphere lies in every shell of positive width. -/
theorem mem_shell_of_norm_eq_one {L : ℝ} (hL : 0 < L) {x : Space n} (hx : ‖x‖ = 1) :
    x ∈ shell n L :=
  ⟨by rw [hx]; exact Real.exp_lt_one_iff.2 (neg_lt_zero.2 hL), by
    rw [hx]; exact Real.one_lt_exp_iff.2 hL⟩

theorem ne_zero_of_mem_shell {L : ℝ} {x : Space n} (hx : x ∈ shell n L) : x ≠ 0 :=
  norm_pos_iff.1 ((Real.exp_pos _).trans hx.1)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Space n) M] [IsManifold (𝓡 n) ∞ M]

/-- The pullback of the metric `g` by a map `φ` from coordinates. -/
def pullback (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun x : M => TangentSpace (𝓡 n) x))
    (φ : Space n → M) (x : Space n) : Space n →L[ℝ] Space n →L[ℝ] ℝ :=
  let A : Space n →L[ℝ] Space n := mfderiv (𝓡 n) (𝓡 n) φ x
  let B : Space n →L[ℝ] Space n →L[ℝ] ℝ := g.inner (φ x)
  B.bilinearComp A A

/-- **A neck.** The map `φ` embeds the shell of width `1/ε` and pulls `Q g` back to within `ε` of
the round cylinder in the scale invariant `C^k` norms, `k ≤ 1/ε`. -/
structure IsNeck
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun x : M => TangentSpace (𝓡 n) x))
    (ε Q : ℝ) (φ : Space n → M) : Prop where
  /-- The quality is positive. -/
  quality_pos : 0 < ε
  /-- The scale is positive. -/
  scale_pos : 0 < Q
  /-- The parametrisation is smooth. -/
  contMDiffOn : ContMDiffOn (𝓡 n) (𝓡 n) ∞ φ (shell n ε⁻¹)
  /-- The parametrisation is injective. -/
  injOn : InjOn φ (shell n ε⁻¹)
  /-- The rescaled pullback is close to the cylinder. -/
  close : ∀ j : ℕ, (j : ℝ) ≤ ε⁻¹ → ∀ x ∈ shell n ε⁻¹,
    ‖x‖ ^ (2 + j) * ‖iteratedFDeriv ℝ j (fun z => Q • pullback g φ z - cylinder z) x‖ ≤ ε

variable {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun x : M => TangentSpace (𝓡 n) x)}
  {ε ε' Q : ℝ} {φ : Space n → M} {x : Space n}

/-- A neck is one of every worse quality. -/
theorem IsNeck.mono (h : IsNeck g ε Q φ) (hε : ε ≤ ε') : IsNeck g ε' Q φ := by
  have hinv : ε'⁻¹ ≤ ε⁻¹ := inv_anti₀ h.quality_pos hε
  exact ⟨h.quality_pos.trans_le hε, h.scale_pos, h.contMDiffOn.mono (shell_mono hinv),
    h.injOn.mono (shell_mono hinv), fun j hj x hx =>
      (h.close j (hj.trans hinv) x (shell_mono hinv hx)).trans hε⟩

/-- The rescaled pullback is within `ε |x|⁻²` of the cylinder. -/
theorem IsNeck.abs_sub_cylinder_le (h : IsNeck g ε Q φ) (hx : x ∈ shell n ε⁻¹) (u v : Space n) :
    |Q * pullback g φ x u v - 2 / ‖x‖ ^ 2 * ⟪u, v⟫| ≤ ε / ‖x‖ ^ 2 * ‖u‖ * ‖v‖ := by
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 (ne_zero_of_mem_shell hx)
  have h0 := h.close 0 (by simpa using inv_nonneg.2 h.quality_pos.le) x hx
  rw [norm_iteratedFDeriv_zero, add_zero] at h0
  have h1 := (Q • pullback g φ x - cylinder x).le_opNorm₂ u v
  have h2 : ‖Q • pullback g φ x - cylinder x‖ ≤ ε / ‖x‖ ^ 2 :=
    (le_div_iff₀ (pow_pos hx0 2)).2 (by linarith)
  simp only [sub_apply, smul_apply, cylinder_apply, smul_eq_mul, Real.norm_eq_abs] at h1
  refine h1.trans ?_
  gcongr

/-- The parametrisation of a neck of quality less than `2` is an immersion. -/
theorem IsNeck.injective_mfderiv (h : IsNeck g ε Q φ) (hε : ε < 2) (hx : x ∈ shell n ε⁻¹) :
    Function.Injective (mfderiv (𝓡 n) (𝓡 n) φ x) := by
  let A : Space n →L[ℝ] Space n := mfderiv (𝓡 n) (𝓡 n) φ x
  show Function.Injective A
  refine (injective_iff_map_eq_zero A).2 fun u hu => by_contra fun h0 => ?_
  have hz : pullback g φ x u u = 0 := by
    let B : Space n →L[ℝ] Space n →L[ℝ] ℝ := g.inner (φ x)
    show B (A u) (A u) = 0
    simp [hu]
  have h1 := h.abs_sub_cylinder_le hx u u
  rw [hz, mul_zero, zero_sub, abs_neg, real_inner_self_eq_norm_sq, abs_of_nonneg (by positivity),
    mul_assoc, ← pow_two, div_mul_eq_mul_div, div_mul_eq_mul_div] at h1
  have hx0 : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.2 (ne_zero_of_mem_shell hx)) 2
  have hu0 : 0 < ‖u‖ ^ 2 := pow_pos (norm_pos_iff.2 h0) 2
  rw [div_le_div_iff_of_pos_right hx0] at h1
  nlinarith

end Riemannian.Surgery
