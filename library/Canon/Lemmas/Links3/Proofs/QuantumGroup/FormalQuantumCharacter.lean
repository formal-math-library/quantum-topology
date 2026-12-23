import Canon.Hopf.QuantumTrace
import Canon.Lemmas.Links3.Proofs.QuantumGroup.FormalRootVector
import Canon.Lemmas.QuantumGroup.CartanProduct
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Truncation.Rep
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Truncation.Trace

/-!
# Quantum traces of the quantum group over formal power series

A `Canon.FormalQuantumGroup.MatrixRep` represents the quantum group by series of matrices, that is,
on a free module of finite rank over `k⟦ℏ⟧`.  Its `balancedTrace` is the official quantum trace of
this representation of the official quantum group, at the pivotal element `K_{-2ρ}`.

## Main definitions and results

* `representation`: the representation of the official quantum group.
* `balancedTrace_eq_quantumCharacter`: the quantum trace.
-/

noncomputable section

namespace Published3.Links.FormalQuantumCharacter

open PowerSeries QuantumGroup Canon.FormalQuantumGroup
open QuantumGroup.UhB (halfParameter)
open Published3.Links.FormalQuantumGroup (equiv equiv_K)

variable {I : Type*} {k : Type*} [Field k] [Algebra ℚ k] {C : CartanDatum I} {d : I → kˣ} {n : ℕ}
  (hd : ∀ i, (d i : k) = C.d i) (φ : MatrixRep C.toOther.a d n)

/-- The representation of the official quantum group on `k⟦ℏ⟧ⁿ` by the matrices of a representation
by series of matrices. -/
def representation : UhB k C (halfParameter k) →ₐ[k⟦X⟧] Module.End k⟦X⟧ (Fin n → k⟦X⟧) :=
  (Matrix.toLinAlgEquiv'.toAlgHom.comp (AlgHom.ofLinearMap
    (LinearMap.pi fun i => LinearMap.pi fun j => φ.entryFunctional i j :
      Canon.FormalQuantumGroup C.toOther.a d →ₗ[k⟦X⟧] Matrix (Fin n) (Fin n) k⟦X⟧)
    (Matrix.ext fun i j => PowerSeries.ext fun m => by
      change coeff m (matrixEntry i j (φ.toHom 1)) = _
      rw [map_one, coeff_matrixEntry, coeff_one, Matrix.one_apply]
      split_ifs <;> simp_all [coeff_one, Matrix.one_apply])
    fun x y => Matrix.ext fun i j =>
      (congrArg (matrixEntry i j) (map_mul φ.toHom x y)).trans (matrixEntry_mul i j _ _))).comp
    (equiv C d hd).symm.toAlgHom

/-- The matrix of an element in the representation. -/
theorem representation_equiv (x : Canon.FormalQuantumGroup C.toOther.a d) :
    representation hd φ (equiv C d hd x) =
      Matrix.toLin' (Matrix.of fun i j => matrixEntry i j (φ.toHom x)) :=
  congrArg (fun x => Matrix.toLin' (Matrix.of fun i j => matrixEntry i j (φ.toHom x)))
    ((equiv C d hd).symm_apply_apply x)

/-- **The quantum trace.**  It is the official quantum trace at the element `K_{-2ρ}`. -/
theorem balancedTrace_eq_quantumCharacter [Fintype I] [DecidableEq I] {w : List I}
    (hw : C.IsLongestWord w) (x : Canon.FormalQuantumGroup C.toOther.a d) :
    φ.balancedTrace w x = Hopf.quantumCharacter (representation hd φ)
      (UhB.rootK k C (halfParameter k) (-C.twoRho) : UhB k C (halfParameter k))
      (equiv C d hd x) := by
  have h : mk C.toOther.a d (balancedSeries C.toOther d w 1) = K C.toOther.a d (-C.twoRho) := by
    rw [balancedSeries, K]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← C.sum_wordRoot_eq_twoRho hw]
    simp [Bridge.UhFormal.wordRoot_toOther]
  rw [MatrixRep.balancedTrace_apply, h]
  change _ = LinearMap.trace _ _ (representation hd φ (_ * _))
  rw [← equiv_K hd, ← map_mul, representation_equiv, Matrix.trace_toLin'_eq]
  rfl

end Published3.Links.FormalQuantumCharacter
