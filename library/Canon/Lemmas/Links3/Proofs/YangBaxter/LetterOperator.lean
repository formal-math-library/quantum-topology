import Canon.Lemmas.YangBaxter.PureTensor
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SwitchedInvariant
import Canon.RepresentationTheory.QuantumGroup.YangBaxter

/-!
# The operators of the letters of a braid word

An enhanced Yang–Baxter operator `(R, μ, a, b)` on `V` gives a representation of every braid group
on a tensor power of `V`.  For Turaev's invariant of a braid word the operator of every letter is
also corrected by a power of `a`.

## Main definitions

* `Published3.Links.LetterOperator.ofOther`: a `Canon.EnhancedYangBaxterOperator` over a field as
  an official enhanced Yang–Baxter operator.

## Main results

* `Published3.Links.LetterOperator.letterOperator_eq`: the operator of a letter is a power of `a`
  times the operator of the braid of the letter in the official representation.
-/

open TensorProduct

noncomputable section

namespace Published3.Links.LetterOperator

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [Nontrivial V]

/-- A `Canon.EnhancedYangBaxterOperator` on a nonzero vector space of finite dimension, as an
official enhanced Yang–Baxter operator with the same four data. -/
def ofOther (e : Canon.EnhancedYangBaxterOperator K V) : EnhancedYangBaxterOperator K V where
  R := e.R
  μ := e.μ
  a := e.a
  b := e.b
  yangBaxter := by
    have h := congrArg (TensorProduct.assoc K V V V).conj e.yangBaxter
    simpa [Module.End.mul_eq_comp, LinearEquiv.conj_comp] using h
  commute_map_μ := e.commute_map
  partialTrace_R := e.partialTrace_R
  partialTrace_R_symm := e.partialTrace_R_symm

/-- **The operators of the letters agree**: the operator of the letter `σ i` or its inverse is the
operator of this braid in the official representation, times `a⁻¹` or `a`. -/
theorem letterOperator_eq (e : Canon.EnhancedYangBaxterOperator K V) {n : ℕ} (i : Fin (n - 1))
    (b : Bool) :
    e.letterOperator (i, b) = ((e.a ^ (if b then (-1 : ℤ) else 1) : Kˣ) : K) •
      ((ofOther e).braidRepresentation n
        (if b then Braid.BraidGroup.σ i else (Braid.BraidGroup.σ i)⁻¹)).toLinearMap := by
  have hpair (T : Module.End K (V ⊗[K] V)) :
      Canon.pairMap T (Canon.EnhancedYangBaxterOperator.left_ne_right i) =
        YangBaxter.adjacentSite K V n i T :=
    PiTensorProduct.ext (MultilinearMap.ext fun v =>
      (Canon.pairMap_tprod _ _ v).trans (YangBaxter.adjacentSite_tprod n i T v).symm)
  have hrep (o : Bool) : ((ofOther e).braidRepresentation n
      (if o then Braid.BraidGroup.σ i else (Braid.BraidGroup.σ i)⁻¹)).toLinearMap =
        YangBaxter.adjacentSite K V n i (if o then e.R.toLinearMap else e.R.symm.toLinearMap) := by
    cases o <;> rfl
  rw [hrep, Canon.EnhancedYangBaxterOperator.letterOperator, hpair, map_smul]

end Published3.Links.LetterOperator

end
