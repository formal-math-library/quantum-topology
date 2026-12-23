import Canon.Lemmas.Skein.QuantumTorus

/-!
# The quantum torus as a based algebra

Berenstein and Zelevinsky, and Frohman and Gelca, describe a quantum torus as an algebra with a
distinguished basis `X^a`, indexed by a lattice, and the product `X^a X^b = q ^ ω a b X^(a + b)`.
These algebras with their bases are exactly the ones isomorphic to `Skein.QuantumTorus R q ω` with
its generators.

* `Skein.QuantumTorus.exists_algEquiv_iff`: the theorem.
-/

namespace Skein.QuantumTorus

variable {R : Type*} [CommRing R] {q : Rˣ} {Λ : Type*} [AddCommGroup Λ] {ω : Λ →+ Λ →+ ℤ}
  {B : Type*} [Ring B] [Algebra R B]

/-- **The quantum torus is the algebra with a basis multiplied by the cocycle**: an algebra `B` with
elements `X a` is isomorphic to it, with `e a` going to `X a`, if and only if these form a basis of
`B` with `X a * X b = q ^ ω a b • X (a + b)`. -/
theorem exists_algEquiv_iff {X : Λ → B} :
    (∃ φ : QuantumTorus R q ω ≃ₐ[R] B, ∀ a, φ (e q ω a) = X a) ↔
      LinearIndependent R X ∧ Submodule.span R (Set.range X) = ⊤ ∧
        ∀ a b, X a * X b = ((q ^ ω a b : Rˣ) : R) • X (a + b) := by
  constructor
  · rintro ⟨φ, hφ⟩
    obtain rfl : φ.toLinearEquiv ∘ e q ω = X := funext hφ
    refine ⟨linearIndependent_e.map' φ.toLinearEquiv.toLinearMap φ.toLinearEquiv.ker, ?_,
      fun a b => ?_⟩
    · rw [Set.range_comp, ← LinearEquiv.coe_toLinearMap, Submodule.span_image, span_e,
        Submodule.map_top, LinearEquiv.range]
    · exact (map_mul φ _ _).symm.trans ((congrArg φ (e_mul_e a b)).trans (map_smul φ _ _))
  · rintro ⟨h₁, h₂, h⟩
    let b : Module.Basis Λ R B := .mk h₁ h₂.ge
    have h₀ : X 0 = 1 := by
      have key : LinearMap.mulLeft R (X 0) = LinearMap.id := b.ext fun a => by simp [b, h]
      simpa using LinearMap.congr_fun key 1
    have hb (x : QuantumTorus R q ω) : lift X h h₀ x = (basis q ω).equiv b (.refl Λ) x := by
      refine LinearMap.congr_fun (f := (lift X h h₀).toLinearMap)
        (g := ((basis q ω).equiv b (.refl Λ)).toLinearMap) ((basis q ω).ext fun a => ?_) x
      exact (congrArg (lift X h h₀) (basis_apply a)).trans ((lift_e X h h₀ a).trans
        (((basis q ω).equiv_apply a b _).trans (Module.Basis.mk_apply h₁ h₂.ge a)).symm)
    exact ⟨.ofBijective (lift X h h₀) (funext hb ▸ LinearEquiv.bijective _), lift_e X h h₀⟩

end Skein.QuantumTorus
