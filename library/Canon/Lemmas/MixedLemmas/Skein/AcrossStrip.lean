/-
Changing the parameter across a strip.
-/
import Canon.Lemmas.MixedLemmas.Skein.SubStrip
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Changing the parameter across a strip

The parameter across the strip `[0, 1] × [-1, 1]`, read close to the centre line, is changed by one
function at the end `t = 0` and by another one at the end `t = 1`, and in between by their convex
combinations.  When the two functions increase, this is an embedding of the strip into itself which
keeps the centre line and both ends.

## Main definitions and results

* `MixedLemmas.Skein.acrossStrip`: the change of parameter.
* `MixedLemmas.Skein.isSubStrip_acrossStrip`: it embeds the strip into itself.
-/

open Set Function
open scoped ContDiff

noncomputable section

namespace MixedLemmas.Skein

/-- The change of the parameter across the strip `[0, 1] × [-1, 1]`, read at the distance `δ` from
the centre line, by `θ₀` at the end `t = 0` and by `θ₁` at the end `t = 1`, at the time `τ`. -/
def acrossStrip (θ₀ θ₁ : ℝ × ℝ → ℝ) (δ τ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1, (1 - p.1) * θ₀ (τ, δ * p.2) + p.1 * θ₁ (τ, δ * p.2))

variable {θ₀ θ₁ : ℝ × ℝ → ℝ}

/-- The change of parameter is smooth in all variables. -/
theorem contDiff_acrossStrip (h₀ : ContDiff ℝ ∞ θ₀) (h₁ : ContDiff ℝ ∞ θ₁) (δ : ℝ) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => acrossStrip θ₀ θ₁ δ q.1 q.2 := by
  unfold acrossStrip
  fun_prop

/-- **Changing the parameter across a strip.**  When `θ₀` and `θ₁` increase near the centre line and
keep it, the change of parameter embeds the strip into itself. -/
theorem isSubStrip_acrossStrip (h₀ : ContDiff ℝ ∞ θ₀) (h₁ : ContDiff ℝ ∞ θ₁) {δ : ℝ} (hδ : 0 < δ)
    {τ : ℝ} (hz₀ : θ₀ (τ, 0) = 0) (hz₁ : θ₁ (τ, 0) = 0)
    (hθ₀ : ∀ s, |s| ≤ δ → |θ₀ (τ, s)| ≤ 1 ∧ 0 < deriv (fun s => θ₀ (τ, s)) s)
    (hθ₁ : ∀ s, |s| ≤ δ → |θ₁ (τ, s)| ≤ 1 ∧ 0 < deriv (fun s => θ₁ (τ, s)) s) :
    IsSubStrip (Icc 0 1) (acrossStrip θ₀ θ₁ δ τ) := by
  have hs : ∀ s ∈ Icc (-1 : ℝ) 1, |δ * s| ≤ δ := fun s hs => by
    rw [abs_mul, abs_of_pos hδ]
    exact mul_le_of_le_one_right hδ.le (abs_le.2 hs)
  -- the speed across the strip
  have hd : ∀ {θ : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ θ → ∀ s, HasDerivAt (fun s => θ (τ, δ * s))
      (deriv (fun s => θ (τ, s)) (δ * s) * δ) s := fun {θ} hθ s => by
    have h1 : ContDiff ℝ ∞ fun s => θ (τ, s) := by fun_prop
    have h2 := (h1.differentiable (by simp) (δ * s)).hasDerivAt.comp s
      ((hasDerivAt_id' s).const_mul δ)
    rwa [mul_one] at h2
  have hspeed : ∀ t s, HasDerivAt (fun s => (acrossStrip θ₀ θ₁ δ τ (t, s)).2)
      ((1 - t) * (deriv (fun s => θ₀ (τ, s)) (δ * s) * δ) +
        t * (deriv (fun s => θ₁ (τ, s)) (δ * s) * δ)) s := fun t s =>
    ((hd h₀ s).const_mul (1 - t)).add ((hd h₁ s).const_mul t)
  have hpos : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (-1 : ℝ) 1,
      0 < (1 - t) * (deriv (fun s => θ₀ (τ, s)) (δ * s) * δ) +
        t * (deriv (fun s => θ₁ (τ, s)) (δ * s) * δ) := fun t ht s hs' =>
    (convex_Ioi (0 : ℝ)) (mul_pos (hθ₀ _ (hs s hs')).2 hδ) (mul_pos (hθ₁ _ (hs s hs')).2 hδ)
      (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
  refine ⟨fun x hx => ⟨hx.1, ?_⟩, fun x hx y hy hxy => ?_, fun x hx => ?_, fun t _ => ?_⟩
  · exact (convex_Icc (-1 : ℝ) 1) (abs_le.1 (hθ₀ _ (hs _ hx.2)).1) (abs_le.1 (hθ₁ _ (hs _ hx.2)).1)
      (sub_nonneg.2 hx.1.2) hx.1.1 (sub_add_cancel 1 x.1)
  · obtain ⟨t, s⟩ := x
    obtain ⟨t', s'⟩ := y
    obtain ⟨rfl : t = t', h⟩ := Prod.ext_iff.1 hxy
    refine Prod.ext rfl ((strictMonoOn_of_deriv_pos (convex_Icc (-1 : ℝ) 1)
      (fun s _ => (hspeed t s).continuousAt.continuousWithinAt) fun s hs' => ?_).injOn hx.2 hy.2 h)
    rw [(hspeed t s).deriv]
    exact hpos t hx.1 s (interior_subset hs')
  · have h1 : ContDiff ℝ ∞ fun x => (acrossStrip θ₀ θ₁ δ τ x).2 := by
      unfold acrossStrip
      fun_prop
    have h2 := (h1.differentiable (by simp) x).hasFDerivAt
    have h3 : HasFDerivAt (acrossStrip θ₀ θ₁ δ τ) _ x := hasFDerivAt_fst.prodMk h2
    have h4 : HasDerivAt (fun s => (x.1, s)) ((0 : ℝ), (1 : ℝ)) x.2 :=
      (hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id x.2)
    have h5 := h2.comp_hasDerivAt x.2 h4
    replace h5 := h5.unique (hspeed x.1 x.2)
    rw [h3.fderiv]
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    obtain ⟨h6 : v.1 = 0, h7 : fderiv ℝ (fun x => (acrossStrip θ₀ θ₁ δ τ x).2) x v = 0⟩ :=
      Prod.ext_iff.1 hv
    have h8 : v = v.2 • ((0 : ℝ), (1 : ℝ)) := Prod.ext (by simp [h6]) (by simp)
    rw [h8, map_smul, h5] at h7
    exact Prod.ext h6 ((smul_eq_zero.1 h7).resolve_right (hpos _ hx.1 _ hx.2).ne')
  · simp [acrossStrip, hz₀, hz₁]

end MixedLemmas.Skein
