/-
Reductions of the quantum representations of surfaces without banded points at primes of `O_p`.
-/
import Canon.Lemmas.RingTheory.Lattice.StableReduction
import Canon.Lemmas.WRT.IntegralRing
import Canon.WRT.IntegralLattice

/-!
# Reductions of quantum representations

A quantum representation that keeps a free lattice descends modulo every nonzero ideal of `O_p`
to a representation on a finite module, over a finite field in the same dimension at a prime.

## Main results

* `WRT.PointStateSpace.finite_reduction`
-/

open scoped Manifold ContDiff
open BordismB Set

noncomputable section

namespace WRT.PointStateSpace

variable {p : ℕ} [Fact p.Prime] {A : ℂˣ} {S : ExtendedSurface}

/-- A group action that keeps a lattice spanned by a basis descends modulo every nonzero ideal to
an action on a finite module, over a finite field in the dimension of the space at a prime. -/
theorem finite_reduction (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) {P : BandedPoints S}
    {m : ℕ} (b : Module.Basis (Fin m) ℂ (PointStateSpace p A P))
    (hb : Submodule.span (integralRing p A) (range b) = lattice p A P)
    {G : Type*} [Group G] (ρ : G →* (PointStateSpace p A P ≃ₗ[ℂ] PointStateSpace p A P))
    (hρ : ∀ g, ρ g '' (lattice p A P : Set (PointStateSpace p A P)) = lattice p A P)
    (𝔞 : Ideal (integralRing p A)) (h𝔞 : 𝔞 ≠ ⊥) :
    Finite (integralRing p A ⧸ 𝔞) ∧
      Finite (lattice p A P ⧸ 𝔞 • (⊤ : Submodule (integralRing p A) (lattice p A P))) ∧
      (𝔞.IsPrime → IsField (integralRing p A ⧸ 𝔞) ∧
        Module.finrank (integralRing p A ⧸ 𝔞)
            (lattice p A P ⧸ 𝔞 • (⊤ : Submodule (integralRing p A) (lattice p A P))) =
          Module.finrank ℂ (PointStateSpace p A P)) ∧
      ∃ ρ' : G →*
          ((lattice p A P ⧸ 𝔞 • (⊤ : Submodule (integralRing p A) (lattice p A P)))
              ≃ₗ[integralRing p A ⧸ 𝔞]
            (lattice p A P ⧸ 𝔞 • (⊤ : Submodule (integralRing p A) (lattice p A P)))),
        ∀ (g : G) (x y : lattice p A P), ρ g (x : PointStateSpace p A P) = y →
          ρ' g (Submodule.Quotient.mk x) = Submodule.Quotient.mk y := by
  have := finite_quotient_integralRing_of_ne_bot hA 𝔞 h𝔞
  refine ⟨this, Submodule.finite_quotient_smul_top ?_ 𝔞, fun _ =>
    ⟨(finite_quotient_integralRing hA 𝔞 h𝔞).2,
      Submodule.finrank_quotient_smul_top_of_basis Subtype.val_injective b hb 𝔞⟩,
    Submodule.exists_monoidHom_quotient_smul_top ρ hρ 𝔞⟩
  exact hb ▸ Submodule.fg_span (finite_range b)

end WRT.PointStateSpace
