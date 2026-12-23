/-
The symplectic leaves of an affine Poisson variety in terms of its strata, with all notions written
out.
-/
import Canon.Lemmas.RingTheory.Poisson.StratumFlows

/-!
# The symplectic leaves as orbits on the strata

Let `X 0`, `X 1`, … be the strata of an affine Poisson variety: `X j` is the smooth locus of what
the strata before it leave.  Two points lie in one symplectic leaf if and only if they lie in one
stratum and are joined there by finitely many Hamiltonian flows of regular functions on it
(`PoissonAlgebra.mem_symplecticLeaf_iff_joined_in_stratum`).
-/

noncomputable section

open Set

namespace PoissonAlgebra

variable {A : Type*} [CommRing A] [Algebra ℂ A]

/-- What is left when the first strata are removed. -/
theorem residual_eq_compl (j : ℕ) : residual A j = (⋃ l < j, stratum A l)ᶜ := by
  induction j with
  | zero => simp [residual]
  | succ j ih =>
    rw [biUnion_lt_succ, compl_union, ← ih]
    rfl

/-- The strata are the one sequence of sets in which each is the smooth locus of what those before
it leave. -/
theorem eq_stratum_iff (X : ℕ → Set (A →ₐ[ℂ] ℂ)) :
    (∀ j, X j = smoothLocus (⋃ l < j, X l)ᶜ) ↔ X = stratum A := by
  constructor
  · intro h
    funext j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      rw [h, stratum, residual_eq_compl, iUnion₂_congr ih]
  · rintro rfl j
    rw [← residual_eq_compl]
    rfl

/-- **The symplectic leaves of an affine Poisson variety are the orbits of the Hamiltonian flows of
the regular functions on its strata.**  Here `X j` is the smooth locus of what the strata `X l` with
`l < j` leave; a function `f` on the stratum `X i` is regular if it is locally a quotient of two
elements of `A`; and where `f = a / b` its Hamiltonian flow `γ` moves `g` by
`{a / b, g} = (b {a, g} - a {b, g}) / b²`. -/
theorem mem_symplecticLeaf_iff_joined_in_stratum [Algebra.FiniteType ℂ A] (P : PoissonAlgebra ℂ A)
    (χ χ' : A →ₐ[ℂ] ℂ) :
    χ' ∈ P.symplecticLeaf χ ↔ ∃ (X : ℕ → Set (A →ₐ[ℂ] ℂ)) (i : ℕ),
      (∀ j, X j = {ψ ∈ (⋃ l < j, X l)ᶜ |
        ∃ p ∈ Algebra.smoothLocus ℂ (A ⧸ ⨅ φ ∈ (⋃ l < j, X l)ᶜ, RingHom.ker φ),
          p.asIdeal.comap (Ideal.Quotient.mk _) = RingHom.ker ψ}) ∧
      χ ∈ X i ∧ χ' ∈ X i ∧ Relation.ReflTransGen (fun x y => ∃ f : (A →ₐ[ℂ] ℂ) → ℂ,
        (∀ ψ ∈ X i, ∃ a b : A, ψ b ≠ 0 ∧ ∀ φ ∈ X i, φ b ≠ 0 → f φ = φ a / φ b) ∧
        ∃ (γ : ℝ → A →ₐ[ℂ] ℂ) (t : ℝ), γ 0 = x ∧ γ t = y ∧ ∀ s ∈ uIcc 0 t, γ s ∈ X i ∧
          ∀ a b : A, γ s b ≠ 0 → (∀ φ ∈ X i, φ b ≠ 0 → f φ = φ a / φ b) → ∀ g : A,
            HasDerivWithinAt (fun r => γ r g)
              ((γ s b * γ s (P.bracket a g) - γ s a * γ s (P.bracket b g)) / γ s b ^ 2)
              (uIcc 0 t) s) χ χ' := by
  rw [mem_symplecticLeaf_iff_exists_stratum]
  constructor
  · rintro ⟨i, h⟩
    exact ⟨stratum A, i, (eq_stratum_iff _).2 rfl, h⟩
  · rintro ⟨X, i, hX, h⟩
    obtain rfl := (eq_stratum_iff X).1 hX
    exact ⟨i, h⟩

end PoissonAlgebra

end
