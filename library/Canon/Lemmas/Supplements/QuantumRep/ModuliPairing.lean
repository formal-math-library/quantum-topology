/-
The symplectic form of the moduli space on the classes of cocycles.
-/
import Canon.QuantumRep.SUn.Prequantum

/-!
# The symplectic form on the classes of cocycles

The tangent space of the moduli space of flat connections at the class of a representation `ρ` is
the space of the tangent cocycles of `ρ` up to coboundaries.  The symplectic form of two tangent
vectors is the pairing of any cocycles that represent them.

## Main result

* `Supplements.moduliForm_eq_atiyahBottPairing`
-/

open FurtherTheory.Faithful FlatConnection QuantumRep.SUn

namespace Supplements

variable {g n : ℕ} {d : ZMod n}

/-- **The symplectic form of the moduli space** on two tangent vectors is the pairing of cocycles
that represent them. -/
theorem moduliForm_eq_atiyahBottPairing (hg : 2 ≤ g) {ρ : IrreducibleRep g n d}
    {L : ρ.tangentCocycles →ₗ[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n))}
    (hL : letI := (moduliAtlas hg n d).1; IsTangentMap ρ L) {m : irreducibleModuli g n d}
    (hm : ρ.toModuli = m) {c c' : ρ.tangentCocycles} {v w : EuclideanSpace ℝ (Fin (moduliDim g n))}
    (hv : L c = v) (hw : L c' = w) : (moduliForm hg n d).1 m v w = atiyahBottPairing c c' := by
  let _ := (moduliAtlas hg n d).1
  subst hm hv hw
  have hΩ : IsAtiyahBottForm 1 (moduliForm hg n d).1 := fun γ γ' hγ hγ' h =>
    ((moduliForm hg n d).2.2 γ γ' hγ hγ' h).trans (one_mul _).symm
  exact (hΩ.apply_tangentMap hL c c').trans (one_mul _)

end Supplements
