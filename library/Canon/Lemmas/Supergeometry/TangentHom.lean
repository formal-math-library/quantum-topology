import Canon.Lemmas.Supergeometry.TangentPath

/-!
# The homomorphism given by a point and an element of square zero

## Main definitions

* `Supermanifold.tangentHom hx hε`: the homomorphism `f ↦ f(x) + f'(x) ε` from the smooth functions
  on an open set of the line to an algebra, for an element `ε` of square zero.
-/

open TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace Supermanifold

variable {A : Type*} [Ring A] [Algebra ℝ A] {U V : Opens ℝ} {x : ℝ}

theorem extendZero_apply {f : V → ℝ} (hx : x ∈ V) : extendZero f x = f ⟨x, hx⟩ :=
  dif_pos hx

theorem extendZero_mul (f g : C^∞⟮𝓘(ℝ), V; 𝓘(ℝ), ℝ⟯) :
    extendZero ⇑(f * g) = extendZero f * extendZero g := funext fun t => by
  by_cases ht : t ∈ V <;> simp [extendZero, valueAt, ht]

theorem extendZero_add (f g : C^∞⟮𝓘(ℝ), V; 𝓘(ℝ), ℝ⟯) :
    extendZero ⇑(f + g) = extendZero f + extendZero g := funext fun t => by
  by_cases ht : t ∈ V <;> simp [extendZero, valueAt, ht]

theorem extendZero_smul (r : ℝ) (f : C^∞⟮𝓘(ℝ), V; 𝓘(ℝ), ℝ⟯) :
    extendZero ⇑(r • f) = r • extendZero f := funext fun t => by
  by_cases ht : t ∈ V <;> simp [extendZero, valueAt, ht]

theorem deriv_extendZero_one (hx : x ∈ V) :
    deriv (extendZero ⇑(1 : C^∞⟮𝓘(ℝ), V; 𝓘(ℝ), ℝ⟯)) x = 0 := by
  have e : extendZero ⇑(1 : C^∞⟮𝓘(ℝ), V; 𝓘(ℝ), ℝ⟯) =ᶠ[nhds x] fun _ => 1 :=
    Filter.eventually_of_mem (V.2.mem_nhds hx) fun t ht => extendZero_apply ht
  rw [e.deriv_eq, deriv_const]

/-- The homomorphism `f ↦ f(x) + f'(x) ε`. -/
def tangentHom (hx : x ∈ V) {ε : A} (hε : ε * ε = 0) : C^∞⟮𝓘(ℝ), V; 𝓘(ℝ), ℝ⟯ →ₐ[ℝ] A :=
  AlgHom.ofLinearMap
    { toFun := fun f => f ⟨x, hx⟩ • 1 + deriv (extendZero f) x • ε
      map_add' := fun f g => by
        change (f ⟨x, hx⟩ + g ⟨x, hx⟩) • (1 : A) + _ = _
        rw [extendZero_add, deriv_add (differentiableAt_extendZero f hx)
          (differentiableAt_extendZero g hx), add_smul, add_smul, add_add_add_comm]
      map_smul' := fun r f => by
        rw [extendZero_smul, deriv_const_smul _ (differentiableAt_extendZero f hx), smul_add,
          smul_smul, smul_smul]
        rfl }
    (by
      change (1 : ℝ) • (1 : A) + _ • ε = 1
      rw [deriv_extendZero_one hx, zero_smul, one_smul, add_zero])
    fun f g => by
      change (f ⟨x, hx⟩ * g ⟨x, hx⟩) • (1 : A) + deriv (extendZero ⇑(f * g)) x • ε =
        (f ⟨x, hx⟩ • 1 + deriv (extendZero f) x • ε) * (g ⟨x, hx⟩ • 1 + deriv (extendZero g) x • ε)
      rw [extendZero_mul, deriv_mul (differentiableAt_extendZero f hx)
        (differentiableAt_extendZero g hx), extendZero_apply hx, extendZero_apply hx]
      simp only [add_mul, mul_add, smul_mul_smul_comm, hε, smul_zero, one_mul, mul_one, add_zero,
        add_smul]
      abel

theorem tangentHom_restrict (h : U ≤ V) (hx : x ∈ U) {ε : A} (hε : ε * ε = 0)
    (f : C^∞⟮𝓘(ℝ), V; 𝓘(ℝ), ℝ⟯) :
    tangentHom hx hε (restrictFunction 𝓘(ℝ) h f) = tangentHom (h hx) hε f := by
  have e : extendZero ⇑(restrictFunction 𝓘(ℝ) h f) =ᶠ[nhds x] extendZero f :=
    Filter.eventually_of_mem (U.2.mem_nhds hx) fun t ht =>
      (extendZero_apply ht).trans (extendZero_apply (h ht)).symm
  exact congrArg (f ⟨x, h hx⟩ • (1 : A) + · • ε) e.deriv_eq

theorem map_tangentHom {B : Type*} [Ring B] [Algebra ℝ B] (φ : A →ₐ[ℝ] B) (hx : x ∈ V) {ε : A}
    {ε' : B} (h : φ ε = ε') (hε : ε * ε = 0) (hε' : ε' * ε' = 0) (f : C^∞⟮𝓘(ℝ), V; 𝓘(ℝ), ℝ⟯) :
    φ (tangentHom hx hε f) = tangentHom hx hε' f :=
  (map_add φ _ _).trans (congrArg₂ (· + ·) ((map_smul φ _ _).trans (congrArg _ (map_one φ)))
    ((map_smul φ _ _).trans (congrArg _ h)))

/-- The coordinate of the line is sent to `x + ε`. -/
theorem tangentHom_coordinate (hx : x ∈ V) {ε : A} (hε : ε * ε = 0) :
    tangentHom hx hε ⟨fun t => t.1, contMDiff_subtype_val⟩ = x • 1 + ε := by
  have e : extendZero (V := V) (fun t => t.1) =ᶠ[nhds x] id :=
    Filter.eventually_of_mem (V.2.mem_nhds hx) fun t ht => extendZero_apply ht
  exact congrArg (x • (1 : A) + ·) ((congrArg (· • ε) (e.deriv_eq.trans (deriv_id x))).trans
    (one_smul ℝ ε))

end Supermanifold

end
