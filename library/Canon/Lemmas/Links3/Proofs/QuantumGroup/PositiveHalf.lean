import Canon.Bridge.Proofs.QuantumLie.Antipode
import Canon.Lemmas.Links3.Proofs.QuantumGroup.RootDatum
import Canon.Other.Proofs.Lemmas.QuantumGroup.Triangular.Model
import Canon.Published3.QuantumGroup.PositiveHalf

/-!
# The positive half of a quantum group

The proof of the triangular decomposition uses `Canon.RootDatum.TriangularModel.Pos`, the algebra
on generators `θ_i` presented by the quantum Serre relations. It has the relations of the official
positive half `Published3.QuantumGroup.PositiveHalf` of the same Cartan datum, so the two algebras
are isomorphic, and the isomorphism keeps the generators.

## Main definitions and results

* `serreRelation_agreement`: the relations are the same.
* `positiveHalfEquiv`, `positiveHalfEquiv_theta`: the isomorphism.
-/

noncomputable section

namespace Published3.Links

open _root_.QuantumGroup Canon.RootDatum Published3.QuantumGroup

variable {I : Type*} (D : Canon.CartanDatum I) {k : Type*} [Field k] (q : kˣ)

/-- **The quantum Serre relations** between the free generators are the official ones. -/
theorem serreRelation_agreement :
    TriangularModel.posRel (k := k) D q = SerreRelation k q (RootDatum.cartanDatum D) := by
  funext x y
  refine propext (exists₂_congr fun i j => and_congr_right fun _ => and_congr_left fun _ => ?_)
  exact Eq.congr_right
    (qSerre_eq_quantumSerre (RootDatum.cartanDatum D) q (FreeAlgebra.ι k) i j).symm

/-- **The positive half.** The algebra presented by the quantum Serre relations is isomorphic to the
official positive half of the same Cartan datum. -/
def positiveHalfEquiv :
    TriangularModel.Pos (k := k) D q ≃ₐ[k] PositiveHalf k q (RootDatum.cartanDatum D) :=
  AlgEquiv.ofAlgHom
    (RingQuot.liftAlgHom k ⟨RingQuot.mkAlgHom k (SerreRelation k q (RootDatum.cartanDatum D)),
      fun _ _ h => RingQuot.mkAlgHom_rel k (serreRelation_agreement D q ▸ h)⟩)
    (RingQuot.liftAlgHom k ⟨RingQuot.mkAlgHom k (TriangularModel.posRel D q),
      fun _ _ h => RingQuot.mkAlgHom_rel k (serreRelation_agreement D q ▸ h)⟩)
    (RingQuot.ringQuot_ext' k _ _ <| AlgHom.ext fun x =>
      (congrArg _ (RingQuot.liftAlgHom_mkAlgHom_apply k _ _ x)).trans
        (RingQuot.liftAlgHom_mkAlgHom_apply k _ _ x))
    (RingQuot.ringQuot_ext' k _ _ <| AlgHom.ext fun x =>
      (congrArg _ (RingQuot.liftAlgHom_mkAlgHom_apply k _ _ x)).trans
        (RingQuot.liftAlgHom_mkAlgHom_apply k _ _ x))

/-- **The generators.** The isomorphism carries `θ_i` to `θ_i`. -/
theorem positiveHalfEquiv_theta (i : I) :
    positiveHalfEquiv D q (TriangularModel.theta D q i) =
      PositiveHalf.theta k q (RootDatum.cartanDatum D) i :=
  RingQuot.liftAlgHom_mkAlgHom_apply k _ _ _

end Published3.Links
