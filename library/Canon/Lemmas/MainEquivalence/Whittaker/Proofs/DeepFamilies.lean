import Canon.AlgebraicGeometry.AffineGrassmannian.Schubert
import Canon.Lemmas.MainEquivalence.Irregular.OrbitPoint
import Canon.Lemmas.MainEquivalence.Levels.RelativeLifting
import Canon.Lemmas.MainEquivalence.Whittaker.Proofs.KilledAt

/-!
# Deep families of bundles

A family of bundles with a section on the disc at a rational point is deep of level `m` when the
bundles that it gives after a change by a loop are versal relative to the loop, for all loops that
conjugate the arcs which are trivial modulo `t ^ m` to arcs.

## Main definitions

* `SatakeTheory.MainEquivalence.KeepsArcs`: the loops.
* `SatakeTheory.MainEquivalence.IsDeep`: deep families.
* `SatakeTheory.MainEquivalence.OrbitRoot`, `SatakeTheory.MainEquivalence.orbitCoefficient`: the
  coefficients of half-twisted crystals on the orbit of a coweight.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands DerivedGeometry LanglandsStatement
  HopfAlgebra SatakeTheory.CoarseFunctor LanglandsSpectral
open scoped TensorProduct PowerSeries

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- Loops that conjugate the arcs that are `1` modulo `t ^ m` to arcs. -/
def KeepsArcs (m : ℕ) {B : Type u} [CommRing B] [Algebra k B] (g : LoopGroup k H B) : Prop :=
  ∀ (R : Type u) [CommRing R] [Algebra k R] (f : B →ₐ[k] R) (c : ArcGroup k H R),
    pointsMap k H (Ideal.Quotient.mkₐ k (Ideal.span {(PowerSeries.X : R⟦X⟧) ^ m})) c = 1 →
      (LoopGroup.map k H f g)⁻¹ * ArcGroup.toLoopGroup k H R c * LoopGroup.map k H f g ∈
        (ArcGroup.toLoopGroup k H R).range

theorem KeepsArcs.mono {m n : ℕ} (h : m ≤ n) {B : Type u} [CommRing B] [Algebra k B]
    {g : LoopGroup k H B} (hg : KeepsArcs m g) : KeepsArcs n g := fun R _ _ f c hc =>
  hg R f c ((congrArg (pointsMap k H (Ideal.Quotient.factorₐ k
    (Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ h)))) hc).trans (map_one _))

variable [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (L : StackLine (bunStack X (hopfGroup k H)))
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} {t : X.left.presheaf.stalk (ratPointImage x)}
  (ht : IsUniformizerAt x t)

/-- **Deep families** of bundles with a section on the disc: the bundles that loops of level `m`
make of them are versal, relative to the loops. -/
def IsDeep (m : ℕ) (P : OffPoint (hopfGroup k H) (pointCover ht)) : Prop :=
  ∀ (B : Type u) [CommRing B] [Algebra k B] (g : LoopGroup k H B) (_ : KeepsArcs m g)
    (c : RegluedRoot L P (A := .of k (P.algebra ⊗[k] B))
      (CommAlgCat.ofHom Algebra.TensorProduct.includeLeft)
      (loopSection k H _ (LoopGroup.map k H Algebra.TensorProduct.includeRight g))),
    (squareRootGerbe L).HasRelativeLifting (B := .of k B)
      (CommAlgCat.ofHom (Algebra.TensorProduct.includeRight : B →ₐ[k] P.algebra ⊗[k] B) ≫
        c.hom.map)

variable {L ht} in
theorem IsDeep.anti {m n : ℕ} (h : m ≤ n) {P : OffPoint (hopfGroup k H) (pointCover ht)}
    (hP : IsDeep L ht n P) : IsDeep L ht m P :=
  fun B _ _ g hg => hP B g (hg.mono h)

variable [CharZero k] [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {ι : Type u} [Fintype ι]
  (D : CellDatum k H ι Λ (Λ →+ ℤ)) (b : D.P.Base)

/-- The points over a bundle changed by the universal point of an orbit. -/
abbrev OrbitRoot (P : OffPoint (hopfGroup k H) (pointCover ht)) (ν : Λ →+ ℤ) :=
  RegluedRoot L P (toOrbit D b b.height ν P.algebra)
    (loopSection k H _ (D.orbitPoint b b.height ν P.algebra))

/-- Coefficients on the orbit of `t ^ ν`, in the degrees in which they are exact. -/
def orbitCoefficient {P : OffPoint (hopfGroup k H) (pointCover ht)} [Algebra.Smooth k P.algebra]
    {ν : Λ →+ ℤ} (c : OrbitRoot L ht D b P ν)
    [Algebra.Smooth k ((squareRootGerbe L).p.obj c.point)] :
    StableHomotopy (isStableCategory_halfTwisted L) ⥤
      DerivedCategory (ModuleCat.{u} (differentialOperators k P.algebra)) :=
  c.coefficient (D.orbitCharacter b b.height ν P.algebra) ⋙
    shiftFunctor _ (Nat.card (D.OrbitIndex b b.height ν) : ℤ)

end SatakeTheory.MainEquivalence

end
