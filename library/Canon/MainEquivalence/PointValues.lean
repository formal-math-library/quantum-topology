import Canon.Lemmas.MainEquivalence.Covectors.BaseChange
import Canon.Lemmas.MainEquivalence.Nilpotency.NilpotentCoadjoint
import Canon.Lemmas.MainEquivalence.Nilpotency.Power
import Canon.Lemmas.MainEquivalence.Regular.BorelTangent
import Canon.Lemmas.MainEquivalence.Uniformisation.LoopForm
import Canon.MainEquivalence.DiscFrame

/-!
# Nilpotent and regular covectors at the points of a curve

Let `t` be a coordinate at a point of a curve.  A covector of a bundle and a frame of the bundle on
the disc there give a linear form `θ` on the Lie algebra of loops.  The value of the covector at the
point is the form `v ↦ θ (t⁻¹ v)` on the Lie algebra of the group.

## Main definitions

* `SatakeTheory.MainEquivalence.loopForm`: the linear form of a covector in a frame.
* `SatakeTheory.MainEquivalence.IsNilpotentAt`: covectors with a nilpotent value at a point.
* `SatakeTheory.MainEquivalence.IsRegularAt`: covectors with a regular nilpotent value at a point.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands HopfAlgebra
  LanglandsStatement TensorProduct
open DerivedGeometry.ClassicalPrestack
open scoped LaurentSeries

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- A linear form on the Lie algebra of loops has a **regular nilpotent value**: the value vanishes
on the Borel subalgebra, and it is a unit on the simple root vectors of the opposite one. -/
def IsRegularNilpotent {ι Λ Y : Type*} [AddCommGroup Λ] [AddCommGroup Y] [Fintype ι]
    (D : CellDatum k H ι Λ Y) (b : D.P.Base) {A : Type u} [CommRing A] [Algebra k A]
    (θ : tangentSpace k H A⸨X⸩ →+ A) : Prop :=
  (∀ v ∈ D.borelTangent b A, θ (pole v) = 0) ∧
    ∀ j, b.height j = -1 → IsUnit (θ (pole ((D.isRootHom j).rootTangent A)))

variable [IsAlgClosed k] [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage x)} {ht : IsUniformizerAt x t}
  {E : BunPoint X (hopfGroup k H)}

/-- **The linear form of a covector** in a frame: its values on the deformations of the bundle by
the loops `1 + ε v`. -/
def loopForm (r : DiscFrame ht E) (ξ : Covector (X := bunStack X (hopfGroup k H)) E) :
    tangentSpace k H E.algebra⸨X⸩ →+ E.algebra :=
  (Glueing.ofFrame (C := pointCover ht) E r.hom r.hom_proj).loopForm ξ

variable (ht) in
/-- A covector is **nilpotent** at a point: its images under all changes of the base have, in every
frame on the disc, a nilpotent value there, as a vector of the coadjoint representation. The bundle
itself need not have a frame, but it has one after a covering of the base. -/
def IsNilpotentAt (ξ : Covector (X := bunStack X (hopfGroup k H)) E) : Prop :=
  ∀ ⦃E' : BunPoint X (hopfGroup k H)⦄ (u : E ⟶ E')
    (ξ' : Covector (X := bunStack X (hopfGroup k H)) E'), ξ.IsMap u ξ' →
    ∀ (r : DiscFrame ht E') (s : E'.algebra ⊗[k] Module.Dual k (PointDerivation k H)),
      (∀ v : PointDerivation k H, coadjointValue s v =
        loopForm r ξ' (pole (tangentBaseChange (Algebra.ofId k E'.algebra) (toTangent v)))) →
      IsNilpotentCoadjoint s

/-- A covector is **regular nilpotent** at a point: in some frame its value is. -/
def IsRegularAt {ι Λ Y : Type*} [AddCommGroup Λ] [AddCommGroup Y] [Fintype ι]
    (D : CellDatum k H ι Λ Y) (b : D.P.Base) (ht : IsUniformizerAt x t)
    (ξ : Covector (X := bunStack X (hopfGroup k H)) E) : Prop :=
  ∃ r : DiscFrame ht E, IsRegularNilpotent D b (loopForm r ξ)

end SatakeTheory.MainEquivalence

end
