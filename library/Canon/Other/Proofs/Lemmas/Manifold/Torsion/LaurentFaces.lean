import Canon.Other.Proofs.Lemmas.KnotPolynomial.SymmetrisedPotential
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.ExponentChar
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.FaceComplex

/-!
# Complexes of faces twisted by monomials

Faces twisted by the monomials of exponent vectors are, at the squares of `exp (u i)`, those
twisted by the values of these exponents.

## Main definitions

* `Canon.monomialUnit`: a monomial as a unit of the Laurent polynomials.

## Main results

* `Canon.BasedChainComplex.baseChange_twist_monomialUnit`
-/

noncomputable section

namespace Canon

/-- The monomial of an exponent vector, as a unit of the Laurent polynomials. -/
def monomialUnit {n : ℕ} (v : Fin n → ℤ) : (AddMonoidAlgebra ℤ (Fin n → ℤ))ˣ :=
  (AddMonoidAlgebra.of ℤ (Fin n → ℤ)).toHomUnits (Multiplicative.ofAdd v)

theorem monomialUnit_add {n : ℕ} (v w : Fin n → ℤ) :
    monomialUnit (v + w) = monomialUnit v * monomialUnit w :=
  map_mul _ (Multiplicative.ofAdd v) (Multiplicative.ofAdd w)

theorem squaresHom_monomialUnit {n : ℕ} (u : Fin n → ℂ) (v : Fin n → ℤ) :
    Units.map ((squaresHom u).comp castExponents).toMonoidHom (monomialUnit v) =
      exponentChar u v := by
  ext
  simp [monomialUnit, castExponents_single, coe_exponentChar, AddMonoidAlgebra.of_apply]

namespace BasedChainComplex

variable {σ : Type*} [Fintype σ] {deg : σ → ℕ} {n : ℕ} {d : σ → σ → ℤ}

/-- Incidence numbers twisted by monomials become, at `u`, those twisted by their values. -/
theorem baseChange_twist_monomialUnit {g : σ → σ → Fin n → ℤ} (u : Fin n → ℂ)
    (hR : IsSquareZero deg
      (twist d fun r s => monomialUnit (g r s) : σ → σ → AddMonoidAlgebra ℤ (Fin n → ℤ)))
    (hu : IsSquareZero deg (twist d fun r s => exponentChar u (g r s) : σ → σ → ℂ)) :
    (ofFaces deg _ hR).baseChange ((squaresHom u).comp castExponents) = ofFaces deg _ hu := by
  rw [baseChange_ofFaces]
  congr 1
  funext r s
  rw [map_twist]
  simp only [twist, ← squaresHom_monomialUnit u]
  rfl

omit [Fintype σ] in
/-- Exponents that add along the order give monomials that form a cocycle. -/
theorem isCocycle_monomialUnit {g : σ → σ → Fin n → ℤ}
    (hg : ∀ r t t' s, d r t ≠ 0 → d t s ≠ 0 → d r t' ≠ 0 → d t' s ≠ 0 →
      g r t + g t s = g r t' + g t' s) : IsCocycle d fun r s => monomialUnit (g r s) :=
  fun r t t' s h₁ h₂ h₃ h₄ => by
    rw [← monomialUnit_add, ← monomialUnit_add, hg r t t' s h₁ h₂ h₃ h₄]

end BasedChainComplex

end Canon
