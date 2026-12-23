import Canon.Lemmas.MainEquivalence.Kernels.Proofs.LoopPoints

/-!
# Coefficients of killed crystals on translates of the orbit

A crystal that is killed at a point of the curve has no coefficient at the bundles that the loops of
the orbit of `1` make of a bundle with a section on the disc.  Loops `g` change such a bundle into
another one, so the coefficients on the translate of the orbit by `g` vanish, too.

## Main results

* `ClassicalLanglands.Glueing.exists_torsor_eq`: changes by two loops.
* `SatakeTheory.MainEquivalence.isZero_coefficient_of_killedAt`: coefficients on translates.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  AlgebraicGeometry.SchemeTorsor BeilinsonDrinfeldGrassmannian ClassicalLanglands DerivedGeometry
  HopfAlgebra LanglandsStatement LaurentSeries SatakeTheory.CoarseFunctor SatakeTheory.OneLabel
open Opposite (op)
open scoped MonObj

namespace ClassicalLanglands

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {C : DiscCover X}
  {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- A bundle changed by a product of two loops is changed twice, first over a smaller algebra. -/
theorem Glueing.exists_torsor_eq {P Q : OffPoint (LanglandsStatement.hopfGroup k H) C}
    {h g : C.meet.obj (op Q.algebra) ⟶ LanglandsStatement.hopfGroup k H} (n : P ⟶ Q.move h)
    {q : P.algebra ⟶ Q.algebra} (hq : n.map = q) (D : Glueing (Q.move (h * g))) :
    ∃ D' : Glueing ((P.push q).move g), D'.torsor = D.torsor := by
  obtain ⟨T, o, s, hs, hm⟩ := D
  have e : lift (lift Q.point h ≫ Q.torsor.act) g ≫ Q.torsor.act =
    lift Q.point (h * g) ≫ Q.torsor.act := (Q.torsor.action.act_mul _ _ _).symm
  subst hq
  exact ⟨Glueing.ofHom n ⟨T, o, s, hs, (congrArg (· ≫ o.hom) e).trans hm⟩, rfl⟩

end ClassicalLanglands

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} {t : X.left.presheaf.stalk (ratPointImage x)}
  {ht : IsUniformizerAt x t} {I : Type u} {Λ Λ' : Type*} [AddCommGroup Λ] [AddCommGroup Λ']
  {D : CellDatum k H I Λ Λ'} {b : D.P.Base} {m : I → ℤ}

/-- **A crystal that is killed at a point** has no coefficient on a translate of the orbit. -/
theorem isZero_coefficient_of_killedAt {F : StableHomotopy (isStableCategory_halfTwisted L)}
    (hF : killedAt L ht D b m F) {E : OffPoint (hopfGroup k H) (pointCover ht)}
    {S : CommAlgCat.{u} k} [hS : Algebra.Smooth k S] (f₀ : E.algebra ⟶ S) (g₀ : LoopGroup k H S)
    {f : E.algebra ⟶ CommAlgCat.of k (MvPolynomial (D.OrbitIndex b m 0) S)}
    (hf : f = f₀ ≫ toOrbit D b m 0 S)
    {l : (pointCover ht).meet.obj (op (CommAlgCat.of k (MvPolynomial (D.OrbitIndex b m 0) S))) ⟶
      hopfGroup k H}
    (hl : l = loopSection k H _ (pointsMap k H (mapCoeffAlgHom (toOrbit D b m 0 S).hom) g₀ *
      D.orbitLoop b m 0 S))
    (c : RegluedRoot L E f l) [hc : Algebra.Smooth k ((squareRootGerbe L).p.obj c.point)] :
    IsZero ((Joint.coefficient c.point (toOrbit D b m 0 S ≫ c.hom.map).hom
      (c.hom.map.hom (D.orbitCharacter b m 0 S))).obj ((ofHalfTwisted L).obj F)) := by
  let R : CommAlgCat.{u} k := CommAlgCat.of k (MvPolynomial (D.OrbitIndex b m 0) S)
  let h : (pointCover ht).meet.obj (op R) ⟶ hopfGroup k H :=
    (pointCover ht).meet.map (toOrbit D b m 0 S).op ≫ loopSection k H S g₀
  let g : (pointCover ht).meet.obj (op R) ⟶ hopfGroup k H := loopSection k H R (D.orbitLoop b m 0 S)
  obtain rfl : l = h * g := hl.trans ((loopSection_mul k H R _ _).trans (congrArg (· * g)
    (puncturedDiscOverMap_loopSection k H (toOrbit D b m 0 S) g₀).symm))
  let P : OffPoint (hopfGroup k H) (pointCover ht) := (E.push f₀).move (loopSection k H S g₀)
  let n : P ⟶ (E.push f).move h :=
    OffPoint.moveHom (OffPoint.factor (E.toPush f₀) (E.toPush f) (toOrbit D b m 0 S) hf) rfl
  obtain ⟨p, ⟨T, o, s, hs, hm⟩, u, hu⟩ := c
  obtain ⟨D', rfl⟩ := Glueing.exists_torsor_eq (P := P) (Q := E.push f) n
    (q := toOrbit D b m 0 S) rfl ⟨T, o, s, hs, hm⟩
  exact hF P hS ⟨p, D', u, hu⟩ hc

end SatakeTheory.MainEquivalence

end
