/-
The trace of the inverse of `K_{2ρ}` on the Weyl modules of the restricted quantum group of
type `A₁`.
-/
import Canon.Lemmas.Tilting.RankOneDual
import Canon.Lemmas.Tilting.RankOneTilting
import Canon.Lemmas.QuantumGroup.RestrictedHopf
import Canon.Lemmas.QuantumGroup.NaturalModule
import Canon.QuantumInvariant.WeightForm

/-!
# The quantum dimension of the Weyl modules in type `A₁`

* `QuantumGroup.CartanDatum.isFiniteType_typeA_one`: the Cartan datum of type `A₁` is of finite
  type.
* `Tilting.trace_antipode_K_twoRho_rankOneWeyl`: the trace of the action of the inverse of
  `K_{2ρ}` on the Weyl module of highest weight `n` of type `A₁` is the quantum integer
  `[n + 1]`, at every value of the parameter.
-/

namespace QuantumGroup

namespace CartanDatum

/-- The Cartan datum of type `A₁` is of finite type: `(β, β) = 2 β₀ ^ 2`. -/
theorem isFiniteType_typeA_one : (CartanDatum.typeA 1).IsFiniteType := by
  intro β hβ
  have h0 : β 0 ≠ 0 := fun h => hβ (funext fun i => by fin_cases i; exact h)
  have e : (CartanDatum.typeA 1).rootNorm β = 2 * β 0 ^ 2 := by
    have e1 : (CartanDatum.typeA 1).cartan 0 0 = 2 := by decide
    have e2 : ((CartanDatum.typeA 1).d 0 : ℤ) = 1 := rfl
    simp only [CartanDatum.rootNorm, CartanDatum.form, CartanDatum.toWeight,
      CartanDatum.simpleRoot, Fin.sum_univ_one, Pi.smul_apply, smul_eq_mul, e1, e2]
    ring
  rw [e]
  positivity

end CartanDatum

end QuantumGroup

namespace Tilting

open QuantumGroup

universe u

variable {F : Type u} [Field F] [Algebra ℚ F] (ξ : Fˣ)

/-- The trace of the action of the inverse of `K_{2ρ}` on the Weyl module of highest weight `n`
of type `A₁` is the quantum integer `[n + 1]` at `ξ`. -/
theorem trace_antipode_K_twoRho_rankOneWeyl (n : ℕ) :
    LinearMap.trace F (rankOneWeyl (CartanDatum.typeA 1) ξ n).V
        ((rankOneWeyl (CartanDatum.typeA 1) ξ n).ρ (HopfAlgebra.antipode F
          (RestrictedUq.K (RootDatum.rootLattice (CartanDatum.typeA 1)) F ξ
            (CartanDatum.typeA 1).twoRho))) =
      qInt ξ ((n : ℤ) + 1) := by
  rw [RestrictedUq.antipode_K, CartanDatum.twoRho_typeA_one]
  have h := trace_K_neg_root_weylModule (CartanDatum.typeA 1) F ξ (fun _ => (n : ℤ)) n rfl 0
  have hd : (CartanDatum.typeA 1).d default = 1 := rfl
  rw [hd, pow_one] at h
  exact h

end Tilting
