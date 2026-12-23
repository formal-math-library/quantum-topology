import Canon.Lemmas.Links3.Proofs.QuantumGroup.FormalQuantumGroup
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.ClassicalEnveloping
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.ClassicalHom
import Canon.Published3.QuantumGroup.UhClassicalLimit

/-!
# The classical limit of the formal quantum group

`Canon.FormalQuantumGroup` of a Cartan datum is the official quantum group at `q = e^{ℏ / 2}`
(`Published3.Links.FormalQuantumGroup.equiv`). Its constant term, read in the enveloping algebra of
the Lie algebra of the datum, is the official reduction modulo `ℏ`.

## Main results

* `Published3.Links.FormalQuantumGroup.toEnveloping_equiv`: the reduction modulo `ℏ`.
* `Published3.Links.FormalQuantumGroup.modHEquiv_equiv`: the isomorphism of the quotient with the
  enveloping algebra.
-/

noncomputable section

namespace Published3.Links.FormalQuantumGroup

open PowerSeries QuantumGroup Canon.FormalQuantumGroup
open QuantumGroup.UhB (halfParameter)

variable {I : Type*} [DecidableEq I] {k : Type*} [Field k] [Algebra ℚ k] {C : CartanDatum I}
  {d : I → kˣ} (hd : ∀ i, (d i : k) = C.d i)

/-- **The reduction modulo `ℏ`** is the constant term, read in the enveloping algebra. -/
theorem toEnveloping_equiv (x : Canon.FormalQuantumGroup C.toOther.a d) :
    DrinfeldJimbo.toEnveloping k C (halfParameter k) (equiv C d hd x) =
      Classical.envelopingEquiv C.toOther k (classicalHom C.toOther.a d x) := by
  obtain ⟨u, rfl⟩ := Quotient.exists_rep x
  have h : constantCoeff (series I k u) = symbols I k (constantCoeff u) := by
    rw [series_apply, mapAlgHom_apply, ← coeff_zero_eq_constantCoeff_apply, coeff_map,
      coeff_zero_eq_constantCoeff_apply]
    rfl
  refine (congrArg (FreeAlgebra.lift k _) h).trans (DFunLike.congr_fun
    (f := (FreeAlgebra.lift k _).comp (symbols I k).toAlgHom)
    (g := (Classical.envelopingEquiv C.toOther k).toAlgHom.comp (Classical.mk C.toOther.a k))
    (FreeAlgebra.hom_ext (funext ?_)) (constantCoeff u))
  rintro (i | i | i)
  · exact (congrArg (FreeAlgebra.lift k _) (symbols_freeH i)).trans <|
      (FreeAlgebra.lift_ι_apply _ _).trans (Classical.envelopingEquiv_H C.toOther k i).symm
  · exact (congrArg (FreeAlgebra.lift k _) (symbols_freeE i)).trans <|
      (FreeAlgebra.lift_ι_apply _ _).trans (Classical.envelopingEquiv_E C.toOther k i).symm
  · exact (congrArg (FreeAlgebra.lift k _) (symbols_freeF i)).trans <|
      (FreeAlgebra.lift_ι_apply _ _).trans (Classical.envelopingEquiv_F C.toOther k i).symm

/-- **The classical limit**, the quotient by the multiples of `ℏ`, is the enveloping algebra in the
same way. -/
theorem modHEquiv_equiv (x : Canon.FormalQuantumGroup C.toOther.a d) :
    DrinfeldJimbo.modHEquiv k C (halfParameter k)
        (UhB.toModH k C (halfParameter k) (equiv C d hd x)) =
      Classical.envelopingEquiv C.toOther k (classicalHom C.toOther.a d x) :=
  toEnveloping_equiv hd x

end Published3.Links.FormalQuantumGroup
