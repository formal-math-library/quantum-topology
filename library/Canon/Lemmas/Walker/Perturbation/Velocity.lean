/-
Normal vectors of sets of SU(2)-representations at abelian representations.
-/
import Canon.Casson.Walker.CorrectionTerm
import Canon.Lemmas.Walker.Perturbation.SmoothFamily

/-!
# Normal vectors at abelian representations

The upper right entries of the velocity of a curve of representations that starts at an abelian
representation form a crossed homomorphism.

## Main results

* `ComparisonTheorems.Walker.isCrossed_of_mem_normalVectors`: normal vectors are crossed homomorphisms.
* `ComparisonTheorems.Walker.IsSmoothFamily.exists_hasVelocity`: a smooth family of maps sends a curve
  with a velocity to a curve with a velocity.
* `ComparisonTheorems.Walker.normalVectors_image_comp`: normal vectors of a set of representations that is
  pulled back along a surjective homomorphism.
-/

open Matrix
open scoped ContDiff ComplexConjugate

namespace ComparisonTheorems.Walker

variable {F Γ : Type*} [Group F] [Group Γ] {ρ : ℝ → Γ →* specialUnitaryGroup (Fin 2) ℂ}
  {X : Γ → Matrix (Fin 2) (Fin 2) ℂ} {χ : Γ →* Circle}

/-- The upper right entry of a matrix conjugated by a value of an abelian representation. -/
theorem abelianRep_mul_mul_inv_apply (χ : Γ →* Circle) (γ : Γ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ((abelianRep χ γ).1 * A * (abelianRep χ γ)⁻¹.1) 0 1 = (χ γ : ℂ) ^ 2 * A 0 1 := by
  have h1 : (abelianRep χ γ).1 = diagonal ![(χ γ : ℂ), ((χ γ)⁻¹ : Circle)] :=
    Gauge.coe_torusSU2 (χ γ)
  have h2 : (abelianRep χ γ)⁻¹.1 = diagonal ![(((χ γ)⁻¹ : Circle) : ℂ), ((χ γ)⁻¹⁻¹ : Circle)] := by
    rw [← Gauge.coe_torusSU2, map_inv]
    rfl
  rw [h1, h2, mul_diagonal, diagonal_mul, inv_inv]
  simp only [cons_val_zero, cons_val_one]
  ring

/-- Normal vectors at an abelian representation are crossed homomorphisms. -/
theorem HasVelocity.isCrossed (h : HasVelocity ρ X) (h0 : ρ 0 = abelianRep χ) :
    IsCrossed χ fun γ => X γ 0 1 := by
  intro γ δ
  show X (γ * δ) 0 1 = _
  rw [h.map_mul, h0, Matrix.add_apply, abelianRep_mul_mul_inv_apply]

/-- Normal vectors at an abelian representation are crossed homomorphisms. -/
theorem isCrossed_of_mem_normalVectors {Q : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ)} {z : Γ → ℂ}
    (hz : z ∈ normalVectors Q χ) : IsCrossed χ z := by
  obtain ⟨ρ, X, -, h0, hX, hz⟩ := hz
  rw [funext hz]
  exact HasVelocity.isCrossed hX h0

/-- A member of a smooth family of maps sends a curve with a velocity to a curve with a velocity. -/
theorem IsSmoothFamily.exists_hasVelocity
    {φ : ℝ → (Γ →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
    (hφ : IsSmoothFamily φ) (h : HasVelocity ρ X) (s : ℝ) :
    ∃ Y, HasVelocity (fun t => φ s (ρ t)) Y := by
  have hd : ∀ γ i j, DifferentiableAt ℝ (fun t => (φ s (ρ t) γ).1 i j) 0 := fun γ i j => by
    obtain ⟨k, δ, G, hG, hGφ⟩ := hφ γ
    have h1 : DifferentiableAt ℝ (fun t : ℝ => (s, fun l p q => (ρ t (δ l)).1 p q)) 0 :=
      (differentiableAt_const s).prodMk (differentiableAt_pi.2 fun l => differentiableAt_pi.2
        fun p => differentiableAt_pi.2 fun q => (h.hasDerivAt (δ l) p q).differentiableAt)
    have h2 := ((hG.differentiable (by simp)).differentiableAt (x := (s, fun l p q =>
      (ρ 0 (δ l)).1 p q))).comp (0 : ℝ) h1
    have h3 := differentiableAt_pi.1 (differentiableAt_pi.1 h2 i) j
    exact h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t =>
      (congrFun (congrFun (hGφ s (ρ t)) i) j).symm)
  exact ⟨_, hasVelocity_of_hasDerivAt (D := fun γ => of fun i j => deriv _ 0) fun γ i j =>
    (hd γ i j).hasDerivAt⟩

/-- Normal vectors of a set of representations that is pulled back along a surjective
homomorphism. -/
theorem normalVectors_image_comp {p : F →* Γ} (hp : Function.Surjective p)
    (Q : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ)) (χ : Γ →* Circle) :
    normalVectors ((fun ρ => ρ.comp p) '' Q) (χ.comp p) =
      (fun z => z ∘ p) '' normalVectors Q χ := by
  ext z
  constructor
  · rintro ⟨σ, Y, hσ, h0, hY, hz⟩
    choose ρ hρ hρσ using hσ
    obtain rfl : (fun t => (ρ t).comp p) = σ := funext hρσ
    refine ⟨fun γ => z (Function.surjInv hp γ), ⟨ρ, fun γ => Y (Function.surjInv hp γ), hρ,
      MonoidHom.cancel_right hp |>.1 h0, fun γ i j => ?_, fun γ => hz _⟩, funext fun γ => ?_⟩
    · simpa only [MonoidHom.comp_apply, Function.surjInv_eq hp] using hY (Function.surjInv hp γ) i j
    · have h1 := hY (Function.surjInv hp (p γ)) 0 1
      simp only [MonoidHom.comp_apply, Function.surjInv_eq hp] at h1
      exact (hz _).trans ((h1.unique (hY γ 0 1)).trans (hz γ).symm)
  · rintro ⟨y, ⟨ρ, X, hρ, h0, hX, hy⟩, rfl⟩
    exact ⟨fun t => (ρ t).comp p, X ∘ p, fun t => ⟨ρ t, hρ t, rfl⟩, congrArg (fun σ => σ.comp p) h0,
      fun γ => hX (p γ), fun γ => hy (p γ)⟩

/-- Sets of representations meet cleanly if and only if they do so after they are pulled back along
a surjection. -/
theorem meetCleanly_comp_iff {p : F →* Γ} (hp : Function.Surjective p)
    {Q Q' : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ)} {χ : Γ →* Circle} :
    MeetCleanly ((fun ρ => ρ.comp p) '' Q) ((fun ρ => ρ.comp p) '' Q') (χ.comp p) ↔
      MeetCleanly Q Q' χ := by
  have h : (Set.range fun (c : ℂ) γ => c * ((χ.comp p γ : ℂ) ^ 2 - 1)) =
      (fun z => z ∘ p) '' Set.range fun (c : ℂ) γ => c * ((χ γ : ℂ) ^ 2 - 1) := by
    rw [← Set.range_comp]
    rfl
  rw [MeetCleanly, normalVectors_image_comp hp, normalVectors_image_comp hp,
    ← Set.image_inter hp.injective_comp_right, h, hp.injective_comp_right.image_injective.eq_iff]
  rfl

/-- A crossed homomorphism vanishes at `1`. -/
theorem IsCrossed.apply_one {z : Γ → ℂ} (hz : IsCrossed χ z) : z 1 = 0 := by
  simpa using hz 1 1

/-- The value of a crossed homomorphism at a commutator. -/
theorem IsCrossed.apply_commutator {z : Γ → ℂ} (hz : IsCrossed χ z) (γ δ : Γ) :
    z (γ * δ * γ⁻¹ * δ⁻¹) = (1 - (χ δ : ℂ) ^ 2) * z γ - (1 - (χ γ : ℂ) ^ 2) * z δ := by
  have h1 : γ * δ * γ⁻¹ * δ⁻¹ * (δ * γ) = γ * δ := by group
  have h2 : χ (γ * δ * γ⁻¹ * δ⁻¹) = 1 := by simp
  have h3 := hz (γ * δ * γ⁻¹ * δ⁻¹) (δ * γ)
  rw [h1, h2, hz γ δ, hz δ γ, Circle.coe_one, one_pow, one_mul] at h3
  linear_combination -h3

/-- Crossed homomorphisms that agree on generators are equal. -/
theorem IsCrossed.ext_of_surjective {ι : Type*} {x : ι → Γ}
    (hx : Function.Surjective (FreeGroup.lift x)) {z w : Γ → ℂ} (hz : IsCrossed χ z)
    (hw : IsCrossed χ w) (h : ∀ i, z (x i) = w (x i)) : z = w := by
  funext γ
  obtain ⟨u, rfl⟩ := hx γ
  induction u using FreeGroup.induction_on with
  | C1 => rw [map_one, hz.apply_one, hw.apply_one]
  | of i => simpa using h i
  | inv_of i ih =>
    have h2 := hz (x i) (x i)⁻¹
    have h3 := hw (x i) (x i)⁻¹
    rw [mul_inv_cancel, hz.apply_one, h i] at h2
    rw [mul_inv_cancel, hw.apply_one, h2] at h3
    simpa using h3
  | mul u v hu hv => rw [_root_.map_mul, hz, hw, hu, hv]

end ComparisonTheorems.Walker
