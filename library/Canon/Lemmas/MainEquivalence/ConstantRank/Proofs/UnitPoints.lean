import Canon.LanglandsStatement.SatakeFunctor.DiscSections
import Canon.Lemmas.LanglandsStatement.Whittaker.GerbeStable
import Canon.Lemmas.MainEquivalence.ConstantRank.Proofs.LocalSystemMembers
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.UnitBijective

/-!
# Local systems at which a left adjoint is fully faithful

Let `e` be the left adjoint of a functor from half-twisted crystals to the sheaves on the stack of
local systems.  It is fully faithful if it is bijective on the maps from the structure sheaf to the
direct images from all points over fields.  Here is the condition at one bundle with connection.

## Main definitions

* `SatakeTheory.MainEquivalence.unitBijective`: the sheaves to which `e` is bijective on the maps from
  the structure sheaf and from its shifts.
* `SatakeTheory.MainEquivalence.HasUnitAt`: the condition at a bundle with connection.
* `SatakeTheory.MainEquivalence.IsClosedPoint`: bundles with connection over the ground field.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry SSet DerivedGeometry ClassicalLanglands LanglandsStatement
  LanglandsSpectral DerivedGeometry.Prestack

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]

/-- A bundle with connection over the ground field. -/
def IsClosedPoint (A : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k)))) : Prop :=
  Function.Bijective (algebraMap k A.toBunPoint.algebra)

variable {BG : Prestack k} {L : StackLine (bunStack X (hopfGroup k H))}
  (e : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤
    StableHomotopy (isStableCategory_halfTwisted L))

/-- The sheaves to which a functor is bijective on the maps from the structure sheaf and from its
shifts. -/
abbrev unitBijective :
    ObjectProperty (StableHomotopy (isStableCategory_qcoh (localSystems X BG))) :=
  e.homBijectiveFrom (hoObj (structureSheaf (localSystems X BG)))

variable (f : Over.mk (nerveMap (localSystemAlgebras X Hd) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
    (localSystems X BG).obj)

/-- **The functor is fully faithful at a bundle with connection**: it is bijective on the maps from
the structure sheaf to the direct images from the point of this bundle. -/
def HasUnitAt (A : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k)))) : Prop :=
  pointImages (localSystems X BG) (localSystemPoint f A).pt ≤ unitBijective e

variable {e f} [ConnectedSpace (PrimeSpectrum Hd)] (hGd : HopfAlgebra.IsReductive k Hd)
  {η : classifyingPoints k Hd ⟶ BG.obj} (hη : IsClassifyingStack k Hd η)

include hGd hη

/-- The condition passes from a family of bundles with connection to its members. -/
theorem HasUnitAt.of_hom {A B : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k)))}
    (h : HasUnitAt e f A) (m : A ⟶ B) : HasUnitAt e f B :=
  have : Algebra.Smooth k Hd := hGd.1
  (pointImages_localSystemPoint_le hGd hη m).trans h

/-- The left adjoint of a functor that preserves colimits is triangulated, and the sheaves to which
it is bijective on maps from the structure sheaf form a localizing subcategory. -/
theorem exists_isLocalizing_unitBijective
    {c : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (localSystems X BG)}
    (hc : SSet.PreservesSmallColimits.{u} c)
    (adj : e ⊣ StableHomotopy.map (isStableCategory_halfTwisted L)
      (isStableCategory_qcoh (localSystems X BG)) c) :
    ∃ _ : e.CommShift ℤ, e.IsTriangulated ∧ (unitBijective e).IsLocalizing.{u} := by
  have : Algebra.Smooth k Hd := hGd.1
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u} (hC := isStableCategory_halfTwisted L)
    (hD := isStableCategory_qcoh _) hc
  let := adj.leftAdjointCommShift ℤ
  have := adj.commShift_of_rightAdjoint ℤ
  exact ⟨_, adj.isTriangulated_leftAdjoint, isLocalizing_unitBijective
    (isPerfectArtinStack_localSystems hGd hη) (isCocomplete_halfTwisted L) hc adj⟩

end SatakeTheory.MainEquivalence

end
