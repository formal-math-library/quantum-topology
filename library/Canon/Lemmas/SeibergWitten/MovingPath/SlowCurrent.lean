/-
Positive currents vanish where one-forms with weights have positive derivatives.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.CurrentStokes

/-!
# Positive currents and slow one-forms

Let a one-form on `ℝ × Y` have a derivative that is positive on complex planes off a set `X`, also
if the one-form is multiplied by a slow function of the time. Then positive currents vanish off `X`,
up to the boundary term of Stokes' theorem.

## Main result

* `SeibergWitten.MovingPath.IsPositiveCurrent.vanishesOn_of_slowForm`
-/

open Manifold Set Topology
open FurtherProofs.MonopoleKnot (IsSmoothFunctionFamily)
open SeibergWitten.VortexSurface
open scoped ContDiff Matrix

noncomputable section

namespace SeibergWitten.MovingPath

/-- Positive multiples of two-forms that are positive on complex planes. -/
private theorem isStrictlyPositiveAt_smul {v η ζ : Fin 3 → ℝ} (h : IsStrictlyPositiveAt v η ζ)
    {c : ℝ} (hc : 0 < c) : IsStrictlyPositiveAt v (c • η) (c • ζ) := by
  rw [IsStrictlyPositiveAt, ← smul_sub, ← smul_add, smul_dotProduct, smul_dotProduct,
    dotProduct_smul, smul_smul, smul_eq_mul, smul_eq_mul, Real.sqrt_mul (mul_self_nonneg c),
    Real.sqrt_mul_self hc.le, mul_assoc]
  exact mul_lt_mul_of_pos_left h hc

/-- If a two-form is positive on complex planes over a compact set, then it stays positive if we add
a small multiple of another one. -/
private theorem exists_isPositiveAt_sub_smul {P : Type*} [TopologicalSpace P] {K : Set P}
    (hK : IsCompact K) {w η ζ η' ζ' : P → Fin 3 → ℝ} (hw : Continuous w) (hη : Continuous η)
    (hζ : Continuous ζ) (hη' : Continuous η') (hζ' : Continuous ζ')
    (h : ∀ p ∈ K, IsStrictlyPositiveAt (w p) (η p) (ζ p)) :
    ∃ ε > 0, ∀ s : ℝ, |s| ≤ ε → ∀ p ∈ K,
      IsPositiveAt (w p) (η p - s • η' p) (ζ p - s • ζ' p) := by
  have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ p ∈ K,
      IsPositiveAt (w p) (η p - s • η' p) (ζ p - s • ζ' p) := by
    refine hK.eventually_forall_of_forall_eventually fun p hp => ?_
    let u (x : ℝ × P) : Fin 3 → ℝ := η x.2 - x.1 • η' x.2
    let v (x : ℝ × P) : Fin 3 → ℝ := ζ x.2 - x.1 • ζ' x.2
    have hu : Continuous u := by fun_prop
    have hv : Continuous v := by fun_prop
    have h2 : Continuous fun x => √((u x - v x) ⬝ᵥ (u x - v x)) * √(w x.2 ⬝ᵥ w x.2) :=
      ((hu.sub hv).dotProduct (hu.sub hv)).sqrt.mul
        ((hw.comp continuous_snd).dotProduct (hw.comp continuous_snd)).sqrt
    have h3 : Continuous fun x => (u x + v x) ⬝ᵥ w x.2 :=
      (hu.add hv).dotProduct (hw.comp continuous_snd)
    have h4 := h p hp
    refine (h2.continuousAt.eventually_lt h3.continuousAt ?_).mono fun x hx => hx.le
    simpa only [u, v, zero_smul, sub_zero, IsStrictlyPositiveAt] using h4
  obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨ε / 2, half_pos hε, fun s hs => h2 ?_⟩
  rw [dist_zero_right, Real.norm_eq_abs]
  linarith only [hs, hε]

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {w : ℝ → Y → Fin 3 → ℝ}
  {T : PathForm Y →ₗ[ℝ] ℝ} {f : ℝ → Y → ℝ}
  {α : ℝ → (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ} {g : Y → ℝ} {X : Set (ℝ × Y)} {γ : ℝ}

/-- **A current vanishes where the derivative of a slow one-form is positive**, if it vanishes on
the product of this one-form and the differential of the cut-off function. -/
theorem IsPositiveCurrent.vanishesOn_of_slowForm (h : IsPositiveCurrent e w T)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hw : Continuous fun p : ℝ × Y => w p.1 p.2) (hwD : ∃ D, ∀ t y, w t y ⬝ᵥ w t y ≤ D)
    (hf : IsSmoothFunctionFamily f) (hα : IsSmoothFunctionFamily fun t => formField e (α t))
    (h1 : ∃ C, ∀ t y, |f t y| + ‖formField e (α t) y‖ ≤ C * (w t y ⬝ᵥ w t y))
    (h2 : ∃ C, (PathForm.ofOneForm e f α).IsBoundedBy w C)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) (hg0 : ∀ y, 0 ≤ g y) (hγ : 0 < γ)
    (hpos : ∀ c, |c| ≤ 2 * γ → ∀ t y, g y ≠ 0 → let θ := PathForm.ofSlowForm e (fun _ => c) f α
      IsPositiveAt (w t y) (θ.1 t y) (θ.2 t y) ∧
        ((t, y) ∉ X → IsStrictlyPositiveAt (w t y) (θ.1 t y) (θ.2 t y)))
    (hE : ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
      T ((fun (t : ℝ) (_ : Y) => χ t) • PathForm.gradientWedge e g f α) = 0) :
    VanishesOn w T (univ ×ˢ {y | g y ≠ 0} \ X) := by
  rintro θ hθ hsupp ⟨c₀, hc₀, h0⟩
  -- the one-form with weights
  let κ (t : ℝ) : ℝ := -2 * γ * Real.tanh (γ * t)
  have hκ (t : ℝ) : |κ t| ≤ 2 * γ := by
    simp only [κ, abs_mul, abs_neg, abs_two, abs_of_pos hγ]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_tanh_lt_one _).le
  have hc (t : ℝ) : 0 < Real.cosh (γ * t) ^ 2 := pow_pos (Real.cosh_pos _) 2
  let η := (fun (t : ℝ) (y : Y) => g y / Real.cosh (γ * t) ^ 2) • PathForm.ofSlowForm e κ f α
  have hη (p : ℝ × Y) (hp : g p.2 ≠ 0) : IsPositiveAt (w p.1 p.2) (η.1 p.1 p.2) (η.2 p.1 p.2) ∧
      (p ∉ X → IsStrictlyPositiveAt (w p.1 p.2) (η.1 p.1 p.2) (η.2 p.1 p.2)) := by
    have h3 := hpos (κ p.1) (hκ p.1) p.1 p.2 hp
    have h4 : 0 < g p.2 / Real.cosh (γ * p.1) ^ 2 := div_pos ((hg0 p.2).lt_of_ne' hp) (hc p.1)
    exact ⟨h3.1.smul h4.le, fun h5 => isStrictlyPositiveAt_smul (h3.2 h5) h4⟩
  obtain ⟨hs1, hs2⟩ := isSmoothFunctionFamily_ofOneForm he hf hα
  have hκ' : Continuous κ := by
    simp only [κ, Real.tanh_eq_sinh_div_cosh]
    exact continuous_const.mul ((Real.continuous_sinh.comp (by fun_prop)).div
      (Real.continuous_cosh.comp (by fun_prop)) fun t => (Real.cosh_pos _).ne')
  have hg' : Continuous fun p : ℝ × Y => g p.2 / Real.cosh (γ * p.1) ^ 2 :=
    (hg.continuous.comp continuous_snd).div ((Real.continuous_cosh.comp (by fun_prop)).pow 2)
      fun p => (hc p.1).ne'
  obtain ⟨s, hs, h3⟩ := exists_isPositiveAt_sub_smul hθ.isCompact_closedSupport hw
    (hg'.smul (hs1.continuous.add ((hκ'.comp continuous_fst).smul hα.continuous)))
    (hg'.smul (hs2.continuous.add continuous_const)) hθ.smooth_fst.continuous
    hθ.smooth_snd.continuous fun p hp => (hη p (hsupp hp).1.2).2 (hsupp hp).2
  obtain ⟨Q, hQ⟩ := hθ.exists_isBoundedBy hc₀ h0
  have h4 (r : ℝ) (hr : |r| ≤ s) : r * T θ ≤ 0 := by
    rw [← smul_eq_mul, ← map_smul]
    refine h.apply_le he hwD hf hα h1 h2 hg hg0 hγ (fun c hc t y hy => (hpos c hc t y hy).1)
      (fun χ hχ hχ0 _ => ?_) (hθ.cutOff (χ := fun _ _ => r) contMDiff_const)
      ⟨_, hQ.cutOff_mul (χ := fun _ _ => r) fun _ _ => le_rfl⟩ fun t y => ?_
    · refine (neg_zero.trans (hE (fun t => χ t / Real.cosh (γ * t) ^ 2) ?_ ?_).symm).le
      · exact hχ.div ((Real.contDiff_cosh.comp (by fun_prop)).pow 2) fun t => (hc t).ne'
      · simp only [div_eq_mul_inv]
        exact hχ0.mul_right
    by_cases hp : (t, y) ∈ θ.closedSupport
    · exact h3 r hr (t, y) hp
    · obtain ⟨h5, h6⟩ := PathForm.eq_zero_of_notMem_closedSupport hp
      change IsPositiveAt _ (η.1 t y - r • θ.1 t y) (η.2 t y - r • θ.2 t y)
      rw [h5, h6, smul_zero, sub_zero, sub_zero]
      by_cases hy : g y = 0
      · change IsPositiveAt _ ((g y / _) • _) ((g y / _) • _)
        simp [IsPositiveAt, hy]
      · exact (hη (t, y) hy).1
  have h5 := h4 s (abs_of_pos hs).le
  have h6 := h4 (-s) ((abs_neg s).trans_le (abs_of_pos hs).le)
  exact (mul_eq_zero.1 (le_antisymm h5 (by linarith only [h6]))).resolve_left hs.ne'

end SeibergWitten.MovingPath
