import Canon.Lemmas.Links3.Proofs.QuantumGroup.FormalClassicalLimit
import Canon.Lemmas.Links3.Proofs.QuantumGroup.FormalQuantumCharacter
import Canon.Lemmas.Links3.QuantumGroup.VectorModH
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.ExtremalFamily
import Canon.Published3.QuantumGroup.UhModuleLimit

/-!
# The classical limit of a representation by matrices

A representation of the quantum group by matrices of power series in `ℏ` has a constant term, the
representation `Canon.FormalQuantumGroup.MatrixRep.classicalRep` of the classical limit.  It is the
official classical limit of the module of vectors of power series, whose classes modulo `ℏ` are
the vectors over the field.

## Main result

* `moduleLimit_classEquiv`: the two representations correspond.
-/

noncomputable section

namespace Published3.Links.ClassicalRep

open PowerSeries QuantumGroup Canon.FormalQuantumGroup DrinfeldJimbo
open QuantumGroup.UhB (halfParameter)
open FormalQuantumCharacter (representation representation_equiv)

variable {I : Type*} {k : Type*} [Field k] {n : ℕ}

variable (k n) in
/-- The vectors over the field are the classes modulo `ℏ` of the vectors of power series: a vector
over the field is the class of the same vector, with constant power series as its entries. -/
def classEquiv : (Fin n → k) ≃ₗ[k]
    (Fin n → k⟦X⟧) ⧸ (Ideal.span {(X : k⟦X⟧)} • ⊤ : Submodule k⟦X⟧ (Fin n → k⟦X⟧)) :=
  LinearEquiv.ofBijective
    ((Submodule.mkQ _).restrictScalars k ∘ₗ (Algebra.linearMap k k⟦X⟧).compLeft (Fin n))
    ⟨(injective_iff_map_eq_zero _).2 fun u hu => funext fun j => by
      simpa using (mk_pi_eq_zero_iff _).1 hu j,
    fun q => by
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      refine ⟨fun j => constantCoeff (v j), sub_eq_zero.1 ((mk_pi_eq_zero_iff _).2 fun j => ?_)⟩
      simp⟩

variable [DecidableEq I] [Algebra ℚ k] {C : CartanDatum I} {d : I → kˣ}
  (hd : ∀ i, (d i : k) = C.d i) (φ : MatrixRep C.toOther.a d n)

/-- **The classical limit** of the module of vectors of power series is the constant term of the
representation by matrices. -/
theorem moduleLimit_classEquiv (x : Classical C.toOther.a k) (u : Fin n → k) :
    moduleLimit (representation hd φ) (Classical.envelopingEquiv C.toOther k x) (classEquiv k n u) =
      classEquiv k n (φ.classicalRep x u) := by
  obtain ⟨z, rfl⟩ := Classical.mk_surjective _ _ x
  let y := FormalQuantumGroup.equiv C d hd
    (Canon.FormalQuantumGroup.mk C.toOther.a d (PowerSeries.C z))
  have h : toEnveloping k C (halfParameter k) y =
      Classical.envelopingEquiv C.toOther k (Classical.mk C.toOther.a k z) := by
    rw [FormalQuantumGroup.toEnveloping_equiv, classicalHom_mk, constantCoeff_C]
  have h' : moduleLimit (representation hd φ) (toEnveloping k C (halfParameter k) y)
      (classEquiv k n u) = Submodule.Quotient.mk
        (representation hd φ y fun j => algebraMap k k⟦X⟧ (u j)) :=
    congrArg (fun y => modHAction (representation hd φ) y (classEquiv k n u))
      ((modHEquiv k C (halfParameter k)).symm_apply_apply (UhB.toModH k C _ y))
  rw [← h, h']
  refine sub_eq_zero.1 ((mk_pi_eq_zero_iff _).2 fun j =>
    (map_sub constantCoeff _ _).trans (sub_eq_zero.2 ?_))
  have h2 (i : Fin n) :
      constantCoeff (matrixEntry j i (φ.action z)) = constantCoeff (φ.action z) j i := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_matrixEntry, coeff_zero_eq_constantCoeff_apply]
  rw [representation_equiv, φ.classicalRep_mk]
  simp [Matrix.mulVec, dotProduct, Canon.HAdic.extend_apply_C, h2]

end Published3.Links.ClassicalRep
