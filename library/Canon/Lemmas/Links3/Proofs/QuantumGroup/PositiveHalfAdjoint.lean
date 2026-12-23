import Canon.Lemmas.Links3.Proofs.QuantumGroup.PositiveHalfSymmetry
import Canon.Other.Proofs.Lemmas.QuantumGroup.HalfAlgebra.Nondegenerate
import Canon.Published3.QuantumGroup.PositiveHalfAdjoint

/-!
# The adjoint action on the positive half

The isomorphism `positiveHalfEquiv` from the positive half of the proofs to the official one carries
the q-commutator with a generator `θ_i` to the official adjoint action of `E_i`, and the subalgebra
that the iterated q-commutators with `θ_i` generate to the official subalgebra `V_{i}⁺`.

## Main results

* `Published3.Links.positiveHalfEquiv_qComm`: the adjoint action.
* `Published3.Links.map_commutatorSubalgebra`: the subalgebra.
-/

noncomputable section

namespace Published3.Links

open Canon.RootDatum Published3.QuantumGroup TriangularModel

variable {I : Type*} (D : Canon.CartanDatum I) {k : Type*} [Field k] (q : kˣ)

/-- **The adjoint action.** The q-commutator with `θ_i` is the adjoint action of `E_i`. -/
theorem positiveHalfEquiv_qComm (i : I) (x : Pos D q) :
    positiveHalfEquiv D q (Pos.qComm D q i x) =
      PositiveHalf.adTheta k q (RootDatum.cartanDatum D) i (positiveHalfEquiv D q x) := by
  rw [Pos.qComm_apply, map_sub, map_mul, map_mul, positiveHalfEquiv_theta, positiveHalfEquiv_twist]
  rfl

/-- The iterated q-commutators with `θ_i`. -/
theorem positiveHalfEquiv_qComm_pow (i j : I) (n : ℕ) :
    positiveHalfEquiv D q ((Pos.qComm D q i ^ n) (theta D q j)) =
      (List.replicate n i).foldr (fun i => PositiveHalf.adTheta k q (RootDatum.cartanDatum D) i)
        (PositiveHalf.theta k q (RootDatum.cartanDatum D) j) := by
  induction n with
  | zero => exact positiveHalfEquiv_theta D q j
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, positiveHalfEquiv_qComm, ih]
    rfl

/-- **The subalgebra** that the iterated q-commutators with `θ_i` generate is the official
subalgebra for the set `{i}`. -/
theorem map_commutatorSubalgebra (i : I) :
    (Pos.commutatorSubalgebra D q i).map (positiveHalfEquiv D q).toAlgHom =
      PositiveHalf.adSubalgebra k q (RootDatum.cartanDatum D) {i} := by
  rw [Pos.commutatorSubalgebra, AlgHom.map_adjoin, PositiveHalf.adSubalgebra]
  congr 1
  ext y
  constructor
  · rintro ⟨_, ⟨j, n, hj, rfl⟩, rfl⟩
    exact ⟨List.replicate n i, j, fun _ h => List.eq_of_mem_replicate h, hj,
      positiveHalfEquiv_qComm_pow D q i j n⟩
  · rintro ⟨w, j, hw, hj, rfl⟩
    refine ⟨_, ⟨j, w.length, hj, rfl⟩, (positiveHalfEquiv_qComm_pow D q i j w.length).trans ?_⟩
    rw [← List.eq_replicate_of_mem hw]

end Published3.Links

end
