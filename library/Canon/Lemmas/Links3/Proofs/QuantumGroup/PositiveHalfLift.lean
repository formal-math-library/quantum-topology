import Canon.Lemmas.Links3.Proofs.QuantumGroup.PositiveHalf
import Canon.Other.Proofs.Lemmas.QuantumGroup.HalfAlgebra.Basic
import Canon.Published3.QuantumGroup.PositiveHalfSymmetry

/-!
# The universal property of the positive half

Elements of an algebra that satisfy the quantum Serre relations of a Cartan datum give an algebra
map out of the positive half.  The two maps, out of the positive half used in the proofs and out of
the official one, agree along the isomorphism of the two halves.
-/

noncomputable section

namespace Published3.Links

open _root_.QuantumGroup Canon.RootDatum Published3.QuantumGroup TriangularModel

variable {I : Type*} (D : Canon.CartanDatum I) {k : Type*} [Field k] (q : kˣ)
  {A : Type*} [Ring A] [Algebra k A]

/-- Elements of an algebra satisfy the quantum Serre relations in the one form exactly when they
satisfy them in the other. -/
theorem quantumSerre_eq_zero_iff (x : I → A) :
    (∀ ⦃i j⦄, i ≠ j → D.quantumSerre q x i j = 0) ↔
      ∀ i j, i ≠ j → qSerre k (q ^ (RootDatum.cartanDatum D).d i)
        ((RootDatum.cartanDatum D).serreExp i j) (x i) (x j) = 0 :=
  forall₃_congr fun i j _ =>
    (Eq.congr_left (qSerre_eq_quantumSerre (RootDatum.cartanDatum D) q x i j)).symm

/-- **The universal property.**  The algebra map out of the positive half given by elements that
satisfy the quantum Serre relations is the official one, along the isomorphism of the halves. -/
theorem lift_positiveHalfEquiv (x : I → A) (h : ∀ ⦃i j⦄, i ≠ j → D.quantumSerre q x i j = 0) :
    (PositiveHalf.lift k q (RootDatum.cartanDatum D) x ((quantumSerre_eq_zero_iff D q x).1 h)).comp
      (positiveHalfEquiv D q).toAlgHom = Pos.lift x h :=
  Pos.hom_ext fun i => by
    change PositiveHalf.lift k q _ x _ (positiveHalfEquiv D q (theta D q i)) = _
    rw [positiveHalfEquiv_theta, PositiveHalf.lift_theta, Pos.lift_theta]

end Published3.Links
