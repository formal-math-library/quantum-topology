/-
The derivative of a smooth map of spaces of SU(2)-representations.
-/
import Canon.Lemmas.SU2Rep.LocusMap
import Canon.Lemmas.Walker.Perturbation.Velocity

/-!
# The action of smooth maps on velocities

A map of `Hom(Γ, SU(2))` to itself that is smooth in the matrix entries carries the velocities of
curves through a given representation to velocities, and does so by a linear map.

## Main results

* `ComparisonTheorems.Walker.HasVelocity.mem_cocycles`: velocities are crossed homomorphisms into `su(2)`.
* `ComparisonTheorems.Walker.IsSmoothFamily.exists_velocityMap`: the derivative of a smooth map.
-/

open Matrix SU2Rep
open scoped ContDiff

namespace ComparisonTheorems.Walker

variable {Γ Δ : Type*} [Group Γ] [Group Δ] {ρ : ℝ → Γ →* specialUnitaryGroup (Fin 2) ℂ}
  {X Y : Γ → Matrix (Fin 2) (Fin 2) ℂ}

/-- The velocity of a curve that is pulled back along a homomorphism. -/
theorem HasVelocity.comp (h : HasVelocity ρ X) (j : Δ →* Γ) :
    HasVelocity (fun t => (ρ t).comp j) fun δ => X (j δ) := fun δ => h (j δ)

/-- A curve has at most one velocity. -/
theorem HasVelocity.unique (h : HasVelocity ρ X) (h' : HasVelocity ρ Y) : X = Y := by
  funext γ
  ext i j
  exact (h γ i j).unique (h' γ i j)

/-- Velocities are crossed homomorphisms into `su(2)`. -/
theorem HasVelocity.mem_cocycles (h : HasVelocity ρ X) : X ∈ cocycles (ρ 0) := by
  have hX : X = familyVelocity ρ 0 1 := by
    funext γ
    have h1 : Matrix.of (fun i j => fderiv ℝ (fun t => (ρ t γ).1 i j) 0 1) = X γ * (ρ 0 γ).1 := by
      ext i j
      exact (h.hasDerivAt γ i j).deriv
    rw [familyVelocity, h1, Matrix.mul_assoc, coe_mul_coe_inv, Matrix.mul_one]
  rw [hX]
  exact familyVelocity_mem_cocycles (fun γ i j => (h.hasDerivAt γ i j).differentiableAt) 1

/-- The members of a smooth family of maps of `Hom(Γ, SU(2))` carry the velocities at a given
representation linearly to velocities. -/
theorem IsSmoothFamily.exists_velocityMap
    {φ : ℝ → (Γ →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
    (hφ : IsSmoothFamily φ) (s : ℝ) (ρ₀ : Γ →* specialUnitaryGroup (Fin 2) ℂ) :
    ∃ L : (Γ → Matrix (Fin 2) (Fin 2) ℂ) →ₗ[ℝ] Γ → Matrix (Fin 2) (Fin 2) ℂ,
      ∀ ρ X, ρ 0 = ρ₀ → HasVelocity ρ X → HasVelocity (fun t => φ s (ρ t)) (L X) := by
  choose k δ F hF hFφ using hφ
  let e : Γ → (Γ → Matrix (Fin 2) (Fin 2) ℂ) →ₗ[ℝ] Fin 2 → Fin 2 → ℂ := fun γ =>
    { toFun := fun X => fderiv ℝ (F γ) (s, fun i p q => (ρ₀ (δ γ i)).1 p q)
        (0, fun i p q => (X (δ γ i) * (ρ₀ (δ γ i)).1) p q)
      map_add' := fun X Y => by
        rw [← map_add]
        congr 1
        refine Prod.ext (by simp) ?_
        funext i p q
        simp [add_mul]
      map_smul' := fun c X => by
        rw [RingHom.id_apply, ← map_smul]
        congr 1
        refine Prod.ext (by simp) ?_
        funext i p q
        simp }
  refine ⟨LinearMap.pi fun γ => (LinearMap.mulRight ℝ ((φ s ρ₀ γ)⁻¹.1)) ∘ₗ
    (Matrix.ofLinearEquiv ℝ).toLinearMap ∘ₗ e γ, fun ρ X h0 hX => ?_⟩
  subst h0
  refine hasVelocity_of_hasDerivAt fun γ i j => ?_
  have h1 : HasDerivAt (fun t => (s, fun i p q => (ρ t (δ γ i)).1 p q))
      ((0 : ℝ), fun i p q => (X (δ γ i) * (ρ 0 (δ γ i)).1) p q) 0 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun p =>
      hasDerivAt_pi.2 fun q => hX.hasDerivAt (δ γ i) p q)
  have h2 := ((hF γ).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
  have h3 := hasDerivAt_pi.1 (hasDerivAt_pi.1 h2 i) j
  simp only [Function.comp_def, hFφ] at h3
  exact h3

end ComparisonTheorems.Walker
