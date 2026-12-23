/-
Positive currents near lines of exact fields that move slowly.
-/
import Canon.Lemmas.Manifold.FamilyInverse
import Canon.Lemmas.SeibergWitten.MovingPath.CurrentNear
import Canon.Lemmas.SeibergWitten.MovingPath.LineForm
import Canon.Manifold.CompactIsotopy

/-!
# Currents near moving lines

An isotopy carries the lines of an exact field from zero to zero along, and a moving field makes the
surface of the moving lines holomorphic. We carry a one-form near the lines along, too. If all moves
slowly, its derivative is positive on complex planes off the surface, so positive currents near the
lines live on this surface.

## Main results

* `SeibergWitten.MovingPath.isPositiveAt_of_dotProduct_le`: a criterion for positive two-forms.
* `SeibergWitten.MovingPath.IsLineForm.exists_forall_vanishesOn`: currents near moving lines.
-/

open Filter Manifold Set Topology
open FurtherProofs.MonopoleKnot (IsSmoothFunctionFamily)
open SeibergWitten.VortexSurface (curlField formField)
open scoped ContDiff Matrix

noncomputable section

namespace SeibergWitten.MovingPath

section Algebra

variable {w η ζ : Fin 3 → ℝ} {s : ℝ}

variable (w η ζ s) in
private theorem sqrt_mul_sqrt_le : 2 * s * (√((η - ζ) ⬝ᵥ (η - ζ)) * √(w ⬝ᵥ w)) ≤
    (η + ζ - s • w) ⬝ᵥ (η + ζ - s • w) - 4 * (η ⬝ᵥ ζ) + 2 * s * ((η + ζ) ⬝ᵥ w) := by
  have h2 := sq_nonneg (√((η - ζ) ⬝ᵥ (η - ζ)) - s * √(w ⬝ᵥ w))
  rw [sub_sq, mul_pow, Real.sq_sqrt (zero_le_dotProduct _),
    Real.sq_sqrt (zero_le_dotProduct _)] at h2
  have h3 : (η + ζ - s • w) ⬝ᵥ (η + ζ - s • w) - 4 * (η ⬝ᵥ ζ) + 2 * s * ((η + ζ) ⬝ᵥ w) =
      (η - ζ) ⬝ᵥ (η - ζ) + s ^ 2 * (w ⬝ᵥ w) := by
    simp only [dotProduct, Fin.sum_univ_three, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]
    ring
  rw [h3]
  linarith

/-- A criterion for two-forms that are not negative on complex planes. -/
theorem isPositiveAt_of_dotProduct_le (hs : 0 < s)
    (h : (η + ζ - s • w) ⬝ᵥ (η + ζ - s • w) ≤ 4 * (η ⬝ᵥ ζ)) : IsPositiveAt w η ζ := by
  have h1 := sqrt_mul_sqrt_le w η ζ s
  exact le_of_mul_le_mul_left (by linarith) (by positivity : 0 < 2 * s)

/-- A criterion for two-forms that are positive on complex planes. -/
theorem isStrictlyPositiveAt_of_dotProduct_lt (hs : 0 < s)
    (h : (η + ζ - s • w) ⬝ᵥ (η + ζ - s • w) < 4 * (η ⬝ᵥ ζ)) : IsStrictlyPositiveAt w η ζ := by
  have h1 := sqrt_mul_sqrt_le w η ζ s
  exact lt_of_mul_lt_mul_left (by linarith) (by positivity : 0 ≤ 2 * s)

private theorem dotProduct_sub_add_le (p q r : Fin 3 → ℝ) :
    (p - q + r) ⬝ᵥ (p - q + r) ≤ 3 * (p ⬝ᵥ p + q ⬝ᵥ q + r ⬝ᵥ r) := by
  have h (k : Fin 3) : (p k - q k + r k) * (p k - q k + r k) ≤
      3 * (p k * p k + q k * q k + r k * r k) := by
    nlinarith [sq_nonneg (p k + q k), sq_nonneg (q k + r k), sq_nonneg (p k - r k)]
  refine (Finset.sum_le_sum fun k _ => h k).trans (le_of_eq ?_)
  simp only [dotProduct, Fin.sum_univ_three]
  ring

/-- The derivative of a one-form near lines that move slowly. -/
private theorem isPositiveAt_of_slow {v D g a : Fin 3 → ℝ} {C c : ℝ} (hC : 1 ≤ C) (hs : 0 < s)
    (hD : D ⬝ᵥ v = 0) (hga : g ⬝ᵥ g + a ⬝ᵥ a + |a ⬝ᵥ v| ≤ -(C * (g ⬝ᵥ v)))
    (hw : (D + v - s • w) ⬝ᵥ (D + v - s • w) ≤ -((18 * C)⁻¹ * (g ⬝ᵥ v)))
    (hc : |c| ≤ (24 * C ^ 2)⁻¹) :
    IsPositiveAt w (D - (3 * C)⁻¹ • g + c • a) v ∧
      (g ⬝ᵥ v < 0 → IsStrictlyPositiveAt w (D - (3 * C)⁻¹ • g + c • a) v) := by
  set m := -(g ⬝ᵥ v) with hm
  have hC0 : 0 < C := by linarith
  have hga' : g ⬝ᵥ g + a ⬝ᵥ a + |a ⬝ᵥ v| ≤ C * m := hga.trans_eq (mul_neg _ _).symm
  have hg0 := zero_le_dotProduct g
  have ha0 := zero_le_dotProduct a
  have hav0 := abs_nonneg (a ⬝ᵥ v)
  have hm0 : 0 ≤ m := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ C * m) hC0
  set η := D - (3 * C)⁻¹ • g + c • a with hη
  have h2 : (η + v - s • w) ⬝ᵥ (η + v - s • w) ≤ 3 * ((D + v - s • w) ⬝ᵥ (D + v - s • w) +
      (3 * C)⁻¹ ^ 2 * (g ⬝ᵥ g) + c ^ 2 * (a ⬝ᵥ a)) := by
    rw [show η + v - s • w = (D + v - s • w) - (3 * C)⁻¹ • g + c • a by rw [hη]; abel]
    refine (dotProduct_sub_add_le _ _ _).trans (le_of_eq ?_)
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  have h3 : η ⬝ᵥ v = (3 * C)⁻¹ * m + c * (a ⬝ᵥ v) := by
    simp only [hη, add_dotProduct, sub_dotProduct, smul_dotProduct, smul_eq_mul, hD, hm]
    ring
  have h5 : C⁻¹ * C = 1 := inv_mul_cancel₀ hC0.ne'
  have h6 : C⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hC
  have h7 : 0 < C⁻¹ := by positivity
  have h15 : (3 * C)⁻¹ = C⁻¹ / 3 := by
    rw [mul_inv]
    ring
  have h8 : (D + v - s • w) ⬝ᵥ (D + v - s • w) ≤ C⁻¹ / 18 * m := by
    refine hw.trans_eq ?_
    rw [hm, mul_inv]
    ring
  have h9 : (C⁻¹ / 3) ^ 2 * (g ⬝ᵥ g) ≤ C⁻¹ / 9 * m := by
    refine (mul_le_mul_of_nonneg_left (by linarith : g ⬝ᵥ g ≤ C * m) (sq_nonneg _)).trans_eq ?_
    linear_combination C⁻¹ / 9 * m * h5
  have h10 : |c| ≤ C⁻¹ ^ 2 / 24 := by
    refine hc.trans_eq ?_
    rw [mul_inv, inv_pow]
    ring
  have h11 : |c| * (C * m) ≤ C⁻¹ / 24 * m := by
    refine (mul_le_mul_of_nonneg_right h10 (by positivity)).trans (le_of_eq ?_)
    linear_combination C⁻¹ / 24 * m * h5
  have h12 : |c| ≤ 1 / 24 := h10.trans (by nlinarith)
  have h13 : c ^ 2 * (a ⬝ᵥ a) ≤ 1 / 24 * (C⁻¹ / 24 * m) := by
    rw [← sq_abs, sq, mul_assoc]
    exact mul_le_mul h12 ((mul_le_mul_of_nonneg_left (by linarith : a ⬝ᵥ a ≤ C * m)
      (abs_nonneg c)).trans h11) (mul_nonneg (abs_nonneg c) ha0) (by norm_num)
  have h14 : -(C⁻¹ / 24 * m) ≤ c * (a ⬝ᵥ v) := by
    refine neg_le_of_abs_le ((abs_mul c _).le.trans ?_)
    exact (mul_le_mul_of_nonneg_left (by linarith : |a ⬝ᵥ v| ≤ C * m) (abs_nonneg c)).trans h11
  have hmain : (η + v - s • w) ⬝ᵥ (η + v - s • w) + C⁻¹ * m / 6 ≤ 4 * (η ⬝ᵥ v) := by
    have h16 : 0 ≤ C⁻¹ * m := by positivity
    rw [h3, h15]
    rw [h15] at h2
    linarith
  refine ⟨isPositiveAt_of_dotProduct_le hs ?_, fun h => isStrictlyPositiveAt_of_dotProduct_lt hs ?_⟩
  · have h4 : 0 ≤ C⁻¹ * m := by positivity
    linarith
  · have h4 : 0 < C⁻¹ * m := mul_pos h7 (by linarith)
    linarith

end Algebra

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e e₀ : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {V X : Set Y} {C : ℝ}
  {f : Y → ℝ} {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}

section Moved

variable {Θ : ℝ → Y → Y}
  (hΘ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × Y => Θ p.1 p.2)

/-- The velocity of the moving map `Θ`. -/
private def velocity (Θ : ℝ → Y → Y) (t : ℝ) (y : Y) : TangentSpace (𝓡 3) (Θ t y) :=
  mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => Θ s y) t (1 : ℝ)

/-- The time component of the moving one-form. -/
private def movedFunction (κ : ℝ) (Θ : ℝ → Y → Y) (f : Y → ℝ)
    (α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ) (t : ℝ) (y : Y) : ℝ :=
  κ * f (Θ t y) + α (Θ t y) fun _ => velocity Θ t y

include hΘ

private theorem ofOneForm_pullback (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (hα : IsSmoothForm (𝓡 3) α)
    (κ t : ℝ) (y : Y) : (PathForm.ofOneForm e (movedFunction κ Θ f α)
        fun t => pullback (𝓡 3) (𝓡 3) (Θ t) α).1 t y =
      (fun k => extDeriv (𝓡 3) α (Θ t y)
        ![velocity Θ t y, mfderiv (𝓡 3) (𝓡 3) (Θ t) y (e k y)]) -
          κ • fun k => frameDeriv e k (fun y => f (Θ t y)) y := by
  have h1 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => f (Θ t y)) y :=
    ((hf.comp (hΘ.comp (contMDiff_const.prodMk contMDiff_id))).contMDiffAt
      (x := y)).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => α (Θ t y) fun _ => velocity Θ t y) y :=
    (((contMDiff_form_velocity hΘ hα).comp (contMDiff_const.prodMk contMDiff_id)).contMDiffAt
      (x := y)).mdifferentiableAt (by simp)
  funext k
  have h3 : deriv (fun s => α (Θ s y) fun _ => mfderiv (𝓡 3) (𝓡 3) (Θ s) y (e k y)) t -
      frameDeriv e k (fun y => α (Θ t y) fun _ => velocity Θ t y) y =
        extDeriv (𝓡 3) α (Θ t y) ![velocity Θ t y, mfderiv (𝓡 3) (𝓡 3) (Θ t) y (e k y)] :=
    deriv_pullback_sub_frameDeriv hΘ hα e t y k
  have h5 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => κ * f (Θ t y)) y :=
    mdifferentiableAt_const.mul h1
  have h4 : frameDeriv e k (movedFunction κ Θ f α t) y =
      κ * frameDeriv e k (fun y => f (Θ t y)) y +
        frameDeriv e k (fun y => α (Θ t y) fun _ => velocity Θ t y) y := by
    refine (frameDeriv_fun_add e k h5 h2).trans ?_
    exact congrArg (· + _) (frameDeriv_clm_apply e k (κ • ContinuousLinearMap.id ℝ ℝ) h1)
  change deriv (fun s => α (Θ s y) fun _ => mfderiv (𝓡 3) (𝓡 3) (Θ s) y (e k y)) t -
    frameDeriv e k (movedFunction κ Θ f α t) y = extDeriv (𝓡 3) α (Θ t y) ![velocity Θ t y, _] -
      κ * frameDeriv e k (fun y => f (Θ t y)) y
  rw [h4, ← h3]
  ring

variable [CompactSpace Y] [T2Space Y]
  (he₀ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e₀ univ) (h : IsLineForm e₀ V X C f α)
  (κ : ℝ)
include he₀ h

/-- Near a point the moving one-form comes from smooth ones. -/
private theorem exists_moved_near {p : ℝ × Y} (hp : Θ p.1 p.2 ∈ V) :
    ∃ f' α', ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f' ∧ IsSmoothForm (𝓡 3) α' ∧
      (∀ᶠ y in 𝓝 (Θ p.1 p.2), f' y = f y ∧ α' y = α y) ∧
        ∀ᶠ q in 𝓝 p, movedFunction κ Θ f α q.1 q.2 = movedFunction κ Θ f' α' q.1 q.2 ∧
          pullback (𝓡 3) (𝓡 3) (Θ q.1) α q.2 = pullback (𝓡 3) (𝓡 3) (Θ q.1) α' q.2 := by
  obtain ⟨f', α', hf', hα', h1⟩ :=
    exists_smooth_near he₀ h.isOpen h.smooth_function h.smooth_form hp
  refine ⟨f', α', hf', hα', h1, ?_⟩
  filter_upwards [hΘ.continuous.continuousAt.eventually h1] with q hq
  simp only [movedFunction, pullback, hq.1, hq.2, and_self]

private theorem contMDiffOn_movedFunction : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
    (fun p : ℝ × Y => movedFunction κ Θ f α p.1 p.2) {p | Θ p.1 p.2 ∈ V} := by
  intro p hp
  obtain ⟨f', α', hf', hα', -, h1⟩ := exists_moved_near hΘ he₀ h κ hp
  have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : ℝ × Y => movedFunction κ Θ f' α' p.1 p.2 :=
    (contMDiff_const.mul (hf'.comp hΘ)).add (contMDiff_form_velocity hΘ hα')
  exact ((h2 p).congr_of_eventuallyEq (h1.mono fun q hq => hq.1)).contMDiffWithinAt

private theorem contMDiffOn_pullback
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞
      (fun p : ℝ × Y => formField e (pullback (𝓡 3) (𝓡 3) (Θ p.1) α) p.2)
        {p | Θ p.1 p.2 ∈ V} := by
  intro p hp
  obtain ⟨f', α', hf', hα', -, h1⟩ := exists_moved_near hΘ he₀ h 0 hp
  have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞
      fun p : ℝ × Y => formField e (pullback (𝓡 3) (𝓡 3) (Θ p.1) α') p.2 :=
    contMDiff_pi_space.2 fun k =>
      contMDiff_form_mfderiv hΘ hα' (contMDiffOn_univ.1 (he.contMDiffOn k))
  refine ((h2 p).congr_of_eventuallyEq (h1.mono fun q hq => funext fun k => ?_)).contMDiffWithinAt
  exact congrArg (fun β => β fun _ => e k q.2) hq.2

/-- The derivative of the moving one-form. -/
private theorem ofOneForm_moved {t : ℝ} {y : Y} (hp : Θ t y ∈ V) :
    (PathForm.ofOneForm e (movedFunction κ Θ f α) fun t => pullback (𝓡 3) (𝓡 3) (Θ t) α).1 t y =
      (fun k => extDeriv (𝓡 3) α (Θ t y)
        ![velocity Θ t y, mfderiv (𝓡 3) (𝓡 3) (Θ t) y (e k y)]) -
          κ • fun k => frameDeriv e k (fun y => f (Θ t y)) y := by
  obtain ⟨f', α', hf', hα', h0, h1⟩ := exists_moved_near hΘ he₀ h κ (p := (t, y)) hp
  have h2 := (ofOneForm_congr (e := e) (p := (t, y)) (f := movedFunction κ Θ f α)
    (f' := movedFunction κ Θ f' α') (α := fun t => pullback (𝓡 3) (𝓡 3) (Θ t) α)
    (α' := fun t => pullback (𝓡 3) (𝓡 3) (Θ t) α') h1).1.trans
      (ofOneForm_pullback (e := e) hΘ hf' hα' κ t y)
  have h3 : extDeriv (𝓡 3) α' (Θ t y) = extDeriv (𝓡 3) α (Θ t y) :=
    extDeriv_congr_of_eventuallyEq (h0.mono fun y hy => hy.2)
  have h4 : ∀ᶠ y in 𝓝 y, f' (Θ t y) = f (Θ t y) :=
    ((hΘ.comp (contMDiff_const.prodMk contMDiff_id)).continuous.continuousAt.eventually h0).mono
      fun y hy => hy.1
  simpa only [h3, frameDeriv_eq_of_eventuallyEq h4] using h2

end Moved

private theorem dotProduct_cross_single (v x : Fin 3 → ℝ) (k : Fin 3) :
    v ⬝ᵥ (x ⨯₃ Pi.single k 1) = -(x ⨯₃ v) k := by
  fin_cases k <;> simp [cross_apply, dotProduct, Fin.sum_univ_three] <;> ring

section Velocity

variable {Ψ : ℝ → Y → Y} {ρ : ℝ → ℝ} {t : ℝ} {y : Y} {z : Fin 3 → ℝ}
  (hΨ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × Y => Ψ p.1 p.2)
  (hρ : Differentiable ℝ ρ) (hz : mfderiv (𝓡 3) (𝓡 3) (Ψ (ρ t)) y (∑ k, z k • e k y) =
    -mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => Ψ s y) (ρ t) (1 : ℝ))
include hΨ hρ hz

omit [IsManifold (𝓡 3) ∞ Y] in
private theorem velocity_eq_sum : velocity (fun t => Ψ (ρ t)) t y =
    ∑ k, (-deriv ρ t * z k) • mfderiv (𝓡 3) (𝓡 3) (Ψ (ρ t)) y (e k y) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (fun s => Ψ s y) (ρ t) :=
    ((hΨ.comp (contMDiff_id.prodMk contMDiff_const)).contMDiffAt (x := ρ t)).mdifferentiableAt
      (by simp)
  have h2 := HasMFDerivAt.comp t h1.hasMFDerivAt (hρ t).hasFDerivAt.hasMFDerivAt
  let A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => Ψ s y) (ρ t)
  let B : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv (𝓡 3) (𝓡 3) (Ψ (ρ t)) y
  have h3 : velocity (fun t => Ψ (ρ t)) t y = A (deriv ρ t) :=
    congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => L 1) h2.mfderiv
  have h4 : A (deriv ρ t) = deriv ρ t • A 1 := by rw [← map_smul, smul_eq_mul, mul_one]
  have h5 : A 1 = -B (∑ k, z k • e k y) := neg_eq_iff_eq_neg.1 hz.symm
  have h6 : B (∑ k, z k • e k y) = ∑ k, z k • B (e k y) :=
    (map_sum B _ _).trans (Finset.sum_congr rfl fun k _ => map_smul B _ _)
  rw [h3, h4, h5, h6, smul_neg, ← neg_smul, Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ => smul_smul _ _ _

omit [IsManifold (𝓡 3) ∞ Y] in
private theorem form_velocity : (α (Ψ (ρ t) y) fun _ => velocity (fun t => Ψ (ρ t)) t y) =
    -deriv ρ t * (z ⬝ᵥ formField e (pullback (𝓡 3) (𝓡 3) (Ψ (ρ t)) α) y) := by
  rw [velocity_eq_sum hΨ hρ hz]
  refine (VortexSurface.oneForm_sum_smul (E := EuclideanSpace ℝ (Fin 3)) (α (Ψ (ρ t) y))
    (fun k => mfderiv (𝓡 3) (𝓡 3) (Ψ (ρ t)) y (e k y)) fun k => -deriv ρ t * z k).trans ?_
  exact (dotProduct_comm _ _).trans (smul_dotProduct (-deriv ρ t) z _)

private theorem extDeriv_velocity (hα : curlField e (pullback (𝓡 3) (𝓡 3) (Ψ (ρ t)) α) y =
      fun k => extDeriv (𝓡 3) α (Ψ (ρ t) y) ![mfderiv (𝓡 3) (𝓡 3) (Ψ (ρ t)) y (e (k + 1) y),
        mfderiv (𝓡 3) (𝓡 3) (Ψ (ρ t)) y (e (k + 2) y)]) :
    (fun k => extDeriv (𝓡 3) α (Ψ (ρ t) y)
        ![velocity (fun t => Ψ (ρ t)) t y, mfderiv (𝓡 3) (𝓡 3) (Ψ (ρ t)) y (e k y)]) =
      deriv ρ t • (z ⨯₃ curlField e (pullback (𝓡 3) (𝓡 3) (Ψ (ρ t)) α) y) := by
  funext k
  let b (k : Fin 3) : EuclideanSpace ℝ (Fin 3) := mfderiv (𝓡 3) (𝓡 3) (Ψ (ρ t)) y (e k y)
  have h1 : b k = ∑ j, (Pi.single k 1 : Fin 3 → ℝ) j • b j := by
    simp [Pi.single_apply]
  rw [velocity_eq_sum hΨ hρ hz]
  change extDeriv (𝓡 3) α (Ψ (ρ t) y) ![∑ k, (-deriv ρ t * z k) • b k, b k] = _
  rw [h1]
  refine (VortexSurface.twoForm_sum_smul (E := EuclideanSpace ℝ (Fin 3)) _ b
    (fun k => -deriv ρ t * z k) (Pi.single k 1)).trans ?_
  rw [dotProduct_cross_single, hα]
  have h2 : (fun k => -deriv ρ t * z k) = -deriv ρ t • z := rfl
  rw [h2, map_smul, LinearMap.smul_apply, Pi.smul_apply, neg_smul, neg_neg]
  rfl

end Velocity

private theorem smul_cross_dotProduct (c : ℝ) (x v : Fin 3 → ℝ) : (c • (x ⨯₃ v)) ⬝ᵥ v = 0 := by
  rw [smul_dotProduct, dotProduct_comm, dot_cross_self, smul_zero]

private theorem abs_dotProduct_le (x y : Fin 3 → ℝ) {B : ℝ} (hx : ∀ k, |x k| ≤ B) :
    |x ⬝ᵥ y| ≤ 3 * B * ‖y‖ := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hx 0)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul Finset.univ _ (B * ‖y‖)
    fun k _ => ?_).trans_eq (by simp; ring))
  rw [abs_mul]
  exact mul_le_mul (hx k) (norm_le_pi_norm y k) (abs_nonneg _) hB

private theorem norm_cross_le (x y : Fin 3 → ℝ) {B : ℝ} (hx : ∀ k, |x k| ≤ B) :
    ‖x ⨯₃ y‖ ≤ 2 * B * ‖y‖ := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hx 0)
  have h1 (i j k l : Fin 3) : |x i * y j - x k * y l| ≤ 2 * B * ‖y‖ := by
    have h2 (i j : Fin 3) : |x i * y j| ≤ B * ‖y‖ := by
      rw [abs_mul]
      exact mul_le_mul (hx i) (norm_le_pi_norm y j) (abs_nonneg _) hB
    linarith [abs_sub (x i * y j) (x k * y l), h2 i j, h2 k l]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
  fin_cases k <;> simpa [cross_apply] using h1 _ _ _ _

section Fall

variable {g a v u w : Fin 3 → ℝ} {s : ℝ} (hC : 0 < C)
  (hg : g ⬝ᵥ g + a ⬝ᵥ a + |a ⬝ᵥ v| ≤ -(C * (g ⬝ᵥ v)))
include hC hg

/-- The fall is at most as large as the square of the field. -/
private theorem neg_dotProduct_le : -(g ⬝ᵥ v) ≤ C * (v ⬝ᵥ v) := by
  have h1 : (g ⬝ᵥ v) ^ 2 ≤ (g ⬝ᵥ g) * (v ⬝ᵥ v) := by
    simpa [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ g v
  have h2 : g ⬝ᵥ g ≤ C * -(g ⬝ᵥ v) := by
    linarith [zero_le_dotProduct a, abs_nonneg (a ⬝ᵥ v)]
  by_contra! h3
  have h4 : 0 < -(g ⬝ᵥ v) := (mul_nonneg hC.le (zero_le_dotProduct v)).trans_lt h3
  nlinarith [mul_le_mul_of_nonneg_right h2 (zero_le_dotProduct v)]

private theorem norm_gradient_le : ‖g‖ ≤ C * √(v ⬝ᵥ v) := by
  refine (norm_le_sqrt_dotProduct g).trans (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩)
  rw [mul_pow, Real.sq_sqrt (zero_le_dotProduct v)]
  have h1 := mul_le_mul_of_nonneg_left (neg_dotProduct_le hC hg) hC.le
  linarith [zero_le_dotProduct a, abs_nonneg (a ⬝ᵥ v)]

/-- A field near `u + v`, where `u` is orthogonal to `v`, is at least as large as `v`. -/
private theorem dotProduct_le_of_near (hu : u ⬝ᵥ v = 0)
    (hw : (u + v - s • w) ⬝ᵥ (u + v - s • w) ≤ -((18 * C)⁻¹ * (g ⬝ᵥ v))) :
    v ⬝ᵥ v ≤ 3 * s ^ 2 * (w ⬝ᵥ w) := by
  have h1 : -((18 * C)⁻¹ * (g ⬝ᵥ v)) ≤ v ⬝ᵥ v / 18 := by
    rw [mul_inv, ← mul_neg, mul_assoc]
    have h2 := mul_le_mul_of_nonneg_left (neg_dotProduct_le hC hg) (by positivity : 0 ≤ C⁻¹)
    rw [inv_mul_cancel_left₀ hC.ne'] at h2
    linarith
  have h2 : (u + v) ⬝ᵥ (u + v) ≤
      2 * ((u + v - s • w) ⬝ᵥ (u + v - s • w)) + 2 * (s ^ 2 * (w ⬝ᵥ w)) := by
    have h3 := zero_le_dotProduct (u + v - (2 * s) • w)
    simp only [dotProduct, Fin.sum_univ_three, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul] at h3 ⊢
    linarith
  have h3 : (u + v) ⬝ᵥ (u + v) = u ⬝ᵥ u + v ⬝ᵥ v := by
    rw [add_dotProduct, dotProduct_add, dotProduct_add, hu, dotProduct_comm v u, hu]
    ring
  linarith [zero_le_dotProduct u, mul_nonneg (sq_nonneg s) (zero_le_dotProduct w)]

end Fall

private theorem exists_forall_vanishesOn [CompactSpace Y] [T2Space Y]
    (h : IsLineForm e₀ V X C f α) (hC : 0 < C)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (he₀ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e₀ univ) {Ψ : ℝ → Y → Y}
    (hΨ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × Y => Ψ p.1 p.2)
    (hdet : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y, 0 < (Matrix.of fun k j =>
      he₀.coeff j (Ψ s y) (mfderiv (𝓡 3) (𝓡 3) (Ψ s) y (e k y))).det)
    {Z : ℝ → Y → Fin 3 → ℝ} (hZ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y,
      mfderiv (𝓡 3) (𝓡 3) (Ψ s) y (∑ k, Z s y k • e k y) =
        -mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => Ψ s y) s (1 : ℝ))
    (hZB : ∃ B, ∀ s ∈ Icc (0 : ℝ) 1, ∀ y k, |Z s y k| ≤ B) :
    ∃ δ > 0, ∀ {w : ℝ → Y → Fin 3 → ℝ} {T : PathForm Y →ₗ[ℝ] ℝ} {ρ : ℝ → ℝ} {O : Set Y},
      IsPositiveCurrent e w T → IsSmoothFunctionFamily w → (∃ D, ∀ t y, w t y ⬝ᵥ w t y ≤ D) →
      IsOpen O → VanishesOn w T (univ ×ˢ O) → ContDiff ℝ ∞ ρ → (∀ t, ρ t ∈ Icc (0 : ℝ) 1) →
      (∃ R, ∀ t, |deriv ρ t| ≤ R) → (∀ t, ∀ y ∉ O, Ψ (ρ t) y ∈ V) →
      (∃ D : ℝ, ∀ t y, Ψ (ρ t) y ∈ V → ∃ s ∈ Ioc 0 D,
        let v := curlField e (pullback (𝓡 3) (𝓡 3) (Ψ (ρ t)) α) y
        let z := deriv ρ t • (Z (ρ t) y ⨯₃ v) + v - s • w t y
        z ⬝ᵥ z ≤ -(δ * ((fun k => frameDeriv e₀ k f (Ψ (ρ t) y)) ⬝ᵥ curlField e₀ α (Ψ (ρ t) y)))) →
      VanishesOn w T {p | Ψ (ρ p.1) p.2 ∉ X} := by
  obtain ⟨C', hC', hI⟩ := h.exists_pullback hC he he₀ hΨ hdet
  obtain ⟨B, hB⟩ := hZB
  have hC0 : 0 < C' := by linarith
  refine ⟨(18 * C' ^ 2)⁻¹, by positivity, ?_⟩
  rintro w T ρ O hT hw hwD hO hTO hρ hρI ⟨R, hR⟩ hOV ⟨D, hD⟩
  have hΘ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × Y => Ψ (ρ p.1) p.2 :=
    hΨ.comp ((hρ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  have hρd : Differentiable ℝ ρ := hρ.differentiable (by simp)
  have hR0 : 0 ≤ R := (abs_nonneg _).trans (hR 0)
  have hu {t : ℝ} {y : Y} (hy : Ψ (ρ t) y ∈ V) :
      (fun k => extDeriv (𝓡 3) α (Ψ (ρ t) y)
        ![velocity (fun t => Ψ (ρ t)) t y, mfderiv (𝓡 3) (𝓡 3) (Ψ (ρ t)) y (e k y)]) =
          deriv ρ t • (Z (ρ t) y ⨯₃ curlField e (pullback (𝓡 3) (𝓡 3) (Ψ (ρ t)) α) y) :=
    extDeriv_velocity hΨ hρd (hZ _ (hρI t) y) (curlField_pullback he₀ h.isOpen h.smooth_form
      (hΨ.comp (contMDiff_const.prodMk contMDiff_id)) hy)
  have hform {t : ℝ} {y : Y} (hy : Ψ (ρ t) y ∈ V) :=
    (ofOneForm_moved (e := e) (Θ := fun t => Ψ (ρ t)) hΘ he₀ h (3 * C')⁻¹ hy).trans
      (congrArg (· - _) (hu hy))
  have hnear {t : ℝ} {y : Y} (hy : Ψ (ρ t) y ∈ V) : ∃ s ∈ Ioc 0 D,
      let v := curlField e (pullback (𝓡 3) (𝓡 3) (Ψ (ρ t)) α) y
      let z := deriv ρ t • (Z (ρ t) y ⨯₃ v) + v - s • w t y
      z ⬝ᵥ z ≤ -((18 * C')⁻¹ * ((fun k => frameDeriv e k (fun y => f (Ψ (ρ t) y)) y) ⬝ᵥ v)) := by
    obtain ⟨s, hs, h1⟩ := hD t y hy
    refine ⟨s, hs, h1.trans ?_⟩
    have h2 := mul_le_mul_of_nonneg_left ((hI _ (hρI t)).2 y hy)
      (by positivity : 0 ≤ (18 * C' ^ 2)⁻¹)
    rw [mul_neg] at h2
    refine h2.trans_eq ?_
    field_simp
  have hvw {t : ℝ} {y : Y} (hy : Ψ (ρ t) y ∈ V) :
      curlField e (pullback (𝓡 3) (𝓡 3) (Ψ (ρ t)) α) y ⬝ᵥ
        curlField e (pullback (𝓡 3) (𝓡 3) (Ψ (ρ t)) α) y ≤ 3 * D ^ 2 * (w t y ⬝ᵥ w t y) := by
    obtain ⟨s, hs, h1⟩ := hnear hy
    refine (dotProduct_le_of_near hC0 ((hI _ (hρI t)).1.le_fall y hy)
      (smul_cross_dotProduct (deriv ρ t) (Z (ρ t) y) _) h1).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hs.1.le hs.2 2) (by norm_num)) (zero_le_dotProduct _)
  refine hT.vanishesOn_compl he hw hwD (isOpen_univ.prod hO).isClosed_compl
    (h.isOpen.preimage hΘ.continuous) (fun p hp => hOV p.1 p.2 fun hpO => hp ⟨mem_univ _, hpO⟩)
    (by rwa [compl_compl]) (f := movedFunction (3 * C')⁻¹ (fun t => Ψ (ρ t)) f α)
    (α := fun t => pullback (𝓡 3) (𝓡 3) (Ψ (ρ t)) α) (X := {p | Ψ (ρ p.1) p.2 ∈ X})
    (contMDiffOn_movedFunction hΘ he₀ h _)
    (contMDiffOn_pullback (Θ := fun t => Ψ (ρ t)) hΘ he₀ h he)
    ⟨(1 + 3 * R * B) * (C' * (3 * D ^ 2)), fun ⟨t, y⟩ hy => ?_⟩
    ⟨(2 * R * B + 2) * √(3 * D ^ 2), fun ⟨t, y⟩ hy => ?_⟩ (γ := (24 * C' ^ 2)⁻¹) (by positivity)
    fun c hc ⟨t, y⟩ hy => ?_
  · have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB _ (hρI t) y 0)
    have h1 := (hI _ (hρI t)).1.abs_le y hy
    have h2 := abs_dotProduct_le (Z (ρ t) y)
      (formField e (pullback (𝓡 3) (𝓡 3) (Ψ (ρ t)) α) y) (hB _ (hρI t) y)
    have h3 : (3 * C')⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have h4 : |movedFunction (3 * C')⁻¹ (fun t => Ψ (ρ t)) f α t y| ≤ |f (Ψ (ρ t) y)| +
        R * (3 * B * ‖formField e (pullback (𝓡 3) (𝓡 3) (Ψ (ρ t)) α) y‖) := by
      rw [movedFunction, form_velocity hΨ hρd (hZ _ (hρI t) y)]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_pos (by positivity)]
        exact mul_le_of_le_one_left (abs_nonneg _) h3
      · rw [abs_mul, abs_neg]
        exact mul_le_mul (hR t) h2 (abs_nonneg _) hR0
    have h5 := mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left (hvw hy) hC0.le))
      (by positivity : 0 ≤ 1 + 3 * R * B)
    have h6 : 0 ≤ R * B * |f (Ψ (ρ t) y)| := by positivity
    dsimp only at h5 ⊢
    linarith
  · have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB _ (hρI t) y 0)
    have h3 := norm_gradient_le hC0 ((hI _ (hρI t)).1.le_fall y hy)
    have h4 := Real.sqrt_le_sqrt (hvw hy)
    rw [Real.sqrt_mul' _ (zero_le_dotProduct _)] at h4
    set v := curlField e (pullback (𝓡 3) (𝓡 3) (Ψ (ρ t)) α) y
    have h5 := norm_cross_le (Z (ρ t) y) v (hB _ (hρI t) y)
    have h6 := norm_le_sqrt_dotProduct v
    have h7 : ‖deriv ρ t • (Z (ρ t) y ⨯₃ v)‖ ≤ R * (2 * B * √(v ⬝ᵥ v)) := by
      rw [norm_smul]
      exact mul_le_mul (hR t) (h5.trans (mul_le_mul_of_nonneg_left h6 (by positivity)))
        (norm_nonneg _) hR0
    have h8 : ‖(3 * C')⁻¹ • fun k => frameDeriv e k (fun y => f (Ψ (ρ t) y)) y‖ ≤ √(v ⬝ᵥ v) := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans ?_
      rw [← mul_assoc, mul_inv, mul_assoc _ C'⁻¹, inv_mul_cancel₀ hC0.ne', mul_one]
      linarith [Real.sqrt_nonneg (v ⬝ᵥ v)]
    refine (add_le_add (((congrArg norm (hform hy)).trans_le (norm_sub_le _ _)).trans
      (add_le_add h7 h8)) h6).trans ?_
    refine Eq.trans_le ?_ ((mul_le_mul_of_nonneg_left h4
      (by positivity : 0 ≤ 2 * R * B + 2)).trans_eq (mul_assoc _ _ _).symm)
    ring
  · obtain ⟨s, hs, h1⟩ := hnear hy
    have h2 := isPositiveAt_of_slow hC' hs.1 (smul_cross_dotProduct (deriv ρ t) (Z (ρ t) y) _)
      ((hI _ (hρI t)).1.le_fall y hy) h1 hc
    intro θ
    rw [show θ.1 t y = _ from congrArg (· + c • _) (hform hy), show θ.2 t y = _ from add_zero _]
    exact ⟨h2.1, fun hX => h2.2 ((hI _ (hρI t)).1.fall_pos y hy hX)⟩

section Isotopy

variable [T2Space Y] {Φ : ℝ → Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y}
  (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × Y => Φ p.1 p.2)
include hΦ

private theorem contMDiff_symm :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × Y => (Φ p.1).symm p.2 :=
  fun _ => contMDiffAt_symm_family hΦ BoundarylessManifold.isInteriorPoint

/-- The velocities of an isotopy and of the inverse maps. -/
private theorem mfderiv_symm_velocity (s : ℝ) (y : Y) {v : EuclideanSpace ℝ (Fin 3)}
    (hv : v = mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => Φ s y) s (1 : ℝ)) :
    mfderiv (𝓡 3) (𝓡 3) (Φ s).symm (Φ s y) v =
      -mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s' => (Φ s').symm (Φ s y)) s (1 : ℝ) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (fun s => Φ s y) s :=
    ((hΦ.comp (contMDiff_id.prodMk contMDiff_const)).contMDiffAt (x := s)).mdifferentiableAt
      (by simp)
  have h2 : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) (fun p : ℝ × Y => (Φ p.1).symm p.2)
      (s, Φ s y) := (contMDiff_symm hΦ _).mdifferentiableAt (by simp)
  have h3 := HasMFDerivAt.comp s h2.hasMFDerivAt ((hasMFDerivAt_id s).prodMk h1.hasMFDerivAt)
  have h4 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (fun _ : ℝ => y) s
      (0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) := hasMFDerivAt_const y s
  have h5 : (fun p : ℝ × Y => (Φ p.1).symm p.2) ∘ (fun s => (id s, Φ s y)) = fun _ => y :=
    funext fun s => (Φ s).symm_apply_apply y
  rw [h5] at h3
  have h6 := congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => L 1) (hasMFDerivAt_unique h4 h3)
  have h7 := mfderiv_prod_eq_add_apply (v := ((1 : ℝ), v)) h2
  refine eq_neg_of_add_eq_zero_right ?_
  refine h7.symm.trans ?_
  rw [hv]
  exact h6.symm

end Isotopy

/-- Diffeomorphisms that are isotopic to the identity keep the orientation. -/
private theorem det_coeff_mfderiv_pos
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (he₀ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e₀ univ) {Ψ : ℝ → Y → Y}
    (hΨ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × Y => Ψ p.1 p.2) (h0 : Ψ 0 = id)
    (hb : ∀ s y, Function.Bijective (mfderiv (𝓡 3) (𝓡 3) (Ψ s) y))
    (hdet : ∀ y, 0 < (frameMatrix he₀ e y).det) (s : ℝ) (y : Y) : 0 < (Matrix.of fun k j =>
      he₀.coeff j (Ψ s y) (mfderiv (𝓡 3) (𝓡 3) (Ψ s) y (e k y))).det := by
  let D (s : ℝ) : ℝ := (Matrix.of fun k j =>
    he₀.coeff j (Ψ s y) (mfderiv (𝓡 3) (𝓡 3) (Ψ s) y (e k y))).det
  have h (k j : Fin 3) : Continuous fun s : ℝ =>
      he₀.coeff j (Ψ s y) (mfderiv (𝓡 3) (𝓡 3) (Ψ s) y (e k y)) := by
    have h := (contMDiff_coeff_mfderiv he he₀ hΨ k j).continuous.comp (Continuous.prodMk_left y)
    exact h
  have h1 : Continuous D :=
    Continuous.matrix_det (continuous_pi fun k => continuous_pi fun j => h k j)
  have h2 (s : ℝ) : D s ≠ 0 := by
    let L : TangentSpace (𝓡 3) y →ₗ[ℝ] TangentSpace (𝓡 3) (Ψ s y) := mfderiv (𝓡 3) (𝓡 3) (Ψ s) y
    let b := he₀.toBasisAt (mem_univ (Ψ s y))
    let b' := (he.toBasisAt (mem_univ y)).map (LinearEquiv.ofBijective L (hb s y))
    have h3 : (Matrix.of fun k j => he₀.coeff j (Ψ s y) (mfderiv (𝓡 3) (𝓡 3) (Ψ s) y (e k y))) =
        (b.toMatrix b').transpose := by
      ext i j
      rw [Matrix.transpose_apply, Module.Basis.toMatrix_apply, Module.Basis.map_apply,
        he.toBasisAt_coe]
      exact he₀.coeff_apply_of_mem (mem_univ (Ψ s y)) (fun _ => _) j
    have h4 : D s = b.det b' := by
      rw [Module.Basis.det_apply, ← Matrix.det_transpose, ← h3]
    rw [h4]
    exact (b.isUnit_det b').ne_zero
  have h3 : 0 < D 0 := by
    refine (hdet y).trans_eq (congrArg Matrix.det (Matrix.ext fun k j => ?_))
    have h4 (φ : Y → Y) (hφ : φ = id) :
        he₀.coeff j (φ y) (mfderiv (𝓡 3) (𝓡 3) φ y (e k y)) = he₀.coeff j y (e k y) := by
      subst hφ
      rw [mfderiv_id]
      rfl
    exact (h4 _ h0).symm
  by_contra! h4
  obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge h1 ⟨s, h4⟩ ⟨0, h3.le⟩
  exact h2 t ht

/-- **Positive currents near lines that move slowly.** Near its lines an exact field has the
one-form `α`. The isotopy `Φ` with the velocity `Z` carries the lines along, and the field `w` is
near one for which the surface of the moving lines is holomorphic. Then a positive current that
lives near the lines lives on this surface. -/
theorem IsLineForm.exists_forall_vanishesOn [CompactSpace Y] [T2Space Y]
    (h : IsLineForm e₀ V X C f α) (hC : 0 < C)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (he₀ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e₀ univ)
    (hdet : ∀ y, 0 < (frameMatrix he₀ e y).det) {Φ : ℝ → Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y}
    (hΦ : IsCompactlySupportedIsotopy (𝓡 3) Φ) {Z : ℝ → Y → Fin 3 → ℝ}
    (hZ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y, mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => Φ s y) s (1 : ℝ) =
      ∑ k, Z s (Φ s y) k • e k (Φ s y)) :
    ∃ δ > 0, ∀ {w : ℝ → Y → Fin 3 → ℝ} {T : PathForm Y →ₗ[ℝ] ℝ} {ρ : ℝ → ℝ} {O : Set Y},
      IsPositiveCurrent e w T → IsSmoothFunctionFamily w → (∃ D, ∀ t y, w t y ⬝ᵥ w t y ≤ D) →
      IsOpen O → VanishesOn w T (univ ×ˢ O) → ContDiff ℝ ∞ ρ → (∀ t, ρ t ∈ Icc (0 : ℝ) 1) →
      (∃ R, ∀ t, |deriv ρ t| ≤ R) → (∀ t, ∀ y ∉ V, Φ (ρ t) y ∈ O) →
      (∃ D : ℝ, ∀ t, ∀ y ∈ V, ∃ s ∈ Ioc 0 D,
        let v := curlField e (pullback (𝓡 3) (𝓡 3) (Φ (ρ t)).symm α) (Φ (ρ t) y)
        let z := deriv ρ t • (Z (ρ t) (Φ (ρ t) y) ⨯₃ v) + v - s • w t (Φ (ρ t) y)
        z ⬝ᵥ z ≤ -(δ * ((fun k => frameDeriv e₀ k f y) ⬝ᵥ curlField e₀ α y))) →
      VanishesOn w T {p | (Φ (ρ p.1)).symm p.2 ∉ X} := by
  let Ψ (s : ℝ) : Y → Y := (Φ s).symm
  have hΨ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × Y => Ψ p.1 p.2 :=
    contMDiff_symm hΦ.1
  have h0 : Ψ 0 = id := by
    simp only [Ψ, hΦ.2.1]
    rfl
  have hb (s : ℝ) (y : Y) : Function.Bijective (mfderiv (𝓡 3) (𝓡 3) (Ψ s) y) :=
    ((Φ s).symm.mfderivToContinuousLinearEquiv (by simp) y).bijective
  have hZ' (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (y : Y) :
      mfderiv (𝓡 3) (𝓡 3) (Ψ s) y (∑ k, Z s y k • e k y) =
        -mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => Ψ s y) s (1 : ℝ) := by
    obtain ⟨y, rfl⟩ := (Φ s).surjective y
    exact mfderiv_symm_velocity hΦ.1 s y (hZ s hs y).symm
  have hZB : ∃ B, ∀ s ∈ Icc (0 : ℝ) 1, ∀ y k, |Z s y k| ≤ B := by
    let β (k : Fin 3) := ofFrame he fun i _ => if i = k then (1 : ℝ) else 0
    have h1 (k : Fin 3) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (y : Y) : (β k (Φ s y) fun _ =>
        mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => Φ s y) s (1 : ℝ)) = Z s (Φ s y) k := by
      rw [hZ s hs y]
      refine (VortexSurface.oneForm_sum_smul (E := EuclideanSpace ℝ (Fin 3)) (β k (Φ s y))
        (fun k => e k (Φ s y)) (Z s (Φ s y))).trans ?_
      have h2 (j : Fin 3) : (β k (Φ s y) fun _ => e j (Φ s y)) = if j = k then 1 else 0 := by
        rw [← ofFrame_apply_frame he (fun i _ => if i = k then (1 : ℝ) else 0) j (Φ s y)]
        exact congrArg (β k (Φ s y)) (Matrix.vec_single_eq_const _).symm
      exact (Finset.sum_congr rfl fun j _ => congrArg (· * Z s (Φ s y) j) (h2 j)).trans (by simp)
    choose B hB using fun k => (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn
      (s := Icc (0 : ℝ) 1 ×ˢ (univ : Set Y)) (contMDiff_form_velocity (Ψ := fun s => Φ s) hΦ.1
        (isSmoothForm_ofFrame he fun i => contMDiff_const (c := if i = k then (1 : ℝ) else 0))
        ).continuous.continuousOn
    refine ⟨∑ k, |B k|, fun s hs y k => ?_⟩
    obtain ⟨y, rfl⟩ := (Φ s).surjective y
    refine (congrArg abs (h1 k s hs y)).symm.trans_le ((hB k (s, y) ⟨hs, trivial⟩).trans ?_)
    exact (le_abs_self _).trans (Finset.single_le_sum (f := fun k => |B k|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ k))
  obtain ⟨δ, hδ, h1⟩ := MovingPath.exists_forall_vanishesOn h hC he he₀ hΨ
    (fun s _ => det_coeff_mfderiv_pos he he₀ hΨ h0 hb hdet s) hZ' hZB
  refine ⟨δ, hδ, ?_⟩
  rintro w T ρ O hT hw hwD hO hTO hρ hρI hR hV ⟨D, hD⟩
  refine h1 hT hw hwD hO hTO hρ hρI hR (fun t y hy => ?_) ⟨D, fun t y hy => ?_⟩
  · by_contra hy'
    exact hy ((Φ (ρ t)).apply_symm_apply y ▸ hV t _ hy')
  · obtain ⟨x, rfl⟩ := (Φ (ρ t)).surjective y
    have hx : Ψ (ρ t) ((Φ (ρ t)).toEquiv x) = x := (Φ (ρ t)).symm_apply_apply x
    rw [hx] at hy ⊢
    exact hD t x hy

end SeibergWitten.MovingPath
