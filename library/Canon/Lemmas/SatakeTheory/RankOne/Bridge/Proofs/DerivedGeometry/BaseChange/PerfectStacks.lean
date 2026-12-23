import Canon.Bridge.Proofs.DerivedGeometry.BaseChange.SliceData
import Canon.Bridge.Proofs.InfinityCat.StableTriangulated
import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.DerivedGeometry.BaseChange.Assembly

/-!
# Base change for maps of perfect Artin stacks

Over a field of characteristic zero the modules over semifree algebras satisfy the clauses asked
for pushforward, and pushforward along affine left fibrations is pointwise, cocontinuous and
conservative.  So for a map `f` of perfect Artin stacks pushforward along its path replacement is
pointwise, pushforward from every fibre product with `f` exists, and base change holds along every
map (Ben-Zvi, Francis and Nadler, Proposition 3.10).

## Main results

* `DerivedGeometry.Prestack.hasPointwisePushforward_pathReplacement_proj`,
  `DerivedGeometry.Prestack.hasPointwisePushforward_fst`: pointwise pushforwards.
* `DerivedGeometry.Prestack.exists_adjunction_fibreProduct`: pushforward from fibre products.
* `DerivedGeometry.Prestack.isExchangeEquivalence_of_isPerfectArtinStack`: base change.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open InfinityCat.SymmetricMonoidalInfinityCategory
open scoped Cardinal

namespace SatakeTheory.RankOne.DerivedGeometry.Prestack

open _root_.DerivedGeometry _root_.DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hq : IsCoCartesianFamily (moduleFamilyProj k)) {X Y Y' : Prestack k}

variable (f : X ⟶ Y) (hX : IsPerfectArtinStack X) (hY : IsPerfectArtinStack Y)

include hq hX hY in
/-- **Pushforward from the slices of base changes** of the path replacement is pointwise. -/
theorem hasPointwisePushforward_fst (Z : Prestack k) (g₀ : Z ⟶ Y)
    (z : (dgPoints Z : SSet.{u + 1}) _⦋0⦌) (hg : leftFibrations (dgPointsMap g₀)) :
    HasPointwisePushforward (fibreProduct.fst (pointSlice.toBase Z z.1.1 ≫ g₀) f) := by
  have : InnerFibration (moduleFamilyProj k) := innerFibration_moduleFamilyProj k
  have : Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  obtain ⟨⟨G, ⟨adj⟩⟩, h⟩ := pathReplacement.exists_pushforward_proj hq
    (fun R => isSymmetricMonoidal_modProj R) exists_isPresentable_moduleCategory
    isStableCategory_moduleCategory isCompatibleWithColimitsOfShape_modProj
    exists_adjunction_baseChange f hX hY
  exact hasPointwisePushforward_fst_slice hq (isEquivalence_toAnimated k)
    InfinityFoundations.exists_isTriangulated_hoFunctor f
    hY.1.2.1 (pathReplacement.isCompactlyGenerated_qcoh f hX.2.1)
    (fun _ hx => pathReplacement.isDualisable_of_isCardinalCompact hq f
      (fun x => (hX.2.2 x).1) hx) adj (h G adj).1 Z g₀ z hg

include hq hX hY in
/-- **Pushforward along the path replacement is pointwise.** -/
theorem hasPointwisePushforward_pathReplacement_proj :
    HasPointwisePushforward (pathReplacement.proj f) := by
  have : InnerFibration (moduleFamilyProj k) := innerFibration_moduleFamilyProj k
  have : Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  obtain ⟨⟨G, ⟨adj⟩⟩, h⟩ := pathReplacement.exists_pushforward_proj hq
    (fun R => isSymmetricMonoidal_modProj R) exists_isPresentable_moduleCategory
    isStableCategory_moduleCategory isCompatibleWithColimitsOfShape_modProj
    exists_adjunction_baseChange f hX hY
  have hP := pathReplacement.isCompactlyGenerated_qcoh f hX.2.1
  exact exists_isPointwiseFinal_pathReplacement_proj hq (fun R => isSymmetricMonoidal_modProj R)
    exists_isPresentable_moduleCategory isStableCategory_moduleCategory
    isCompatibleWithColimitsOfShape_modProj exists_adjunction_baseChange
    (isEquivalence_toAnimated k) f hY.2.1 (fun y => (hY.2.2 y).1) hP
    (fun _ hx => pathReplacement.isDualisable_of_isCardinalCompact hq f
      (fun x => (hX.2.2 x).1) hx) adj (h G adj).2
    (exists_sliceData hq (isEquivalence_toAnimated k)
      InfinityFoundations.exists_isTriangulated_hoFunctor f hY.1.2.1 hP)

include hq hX hY in
/-- **Pullback to a fibre product has a right adjoint.** -/
theorem exists_adjunction_fibreProduct (g : Y' ⟶ Y)
    (hX' : Quasicategory (QCoh (Prestack.fibreProduct g f) : SSet.{u + 1}))
    (hY' : Quasicategory (QCoh Y' : SSet.{u + 1})) :
    ∃ G, Nonempty (InfinityCat.Adjunction (C := ⟨_, hY'⟩) (D := ⟨_, hX'⟩)
      (ObjectProperty.homMk (underlyingPullback (fibreProduct.fst g f))) G) :=
  exists_adjunction_fst f g hq.1 (hq.1.of_isPullback isPullback_moduleOneProj)
    (isEquivalence_toAnimated k) (hasPointwisePushforward_fst hq f hX hY) hX' hY'

include hq hX hY in
/-- **Base change along any map** for a map of perfect Artin stacks. -/
theorem isExchangeEquivalence_of_isPerfectArtinStack (g : Y' ⟶ Y)
    {hY₀ : Quasicategory (QCoh Y : SSet.{u + 1})} {hX₀ : Quasicategory (QCoh X : SSet.{u + 1})}
    {hY' : Quasicategory (QCoh Y' : SSet.{u + 1})}
    {hX' : Quasicategory (QCoh (Prestack.fibreProduct g f) : SSet.{u + 1})}
    {G : (⟨_, hX₀⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hY₀⟩}
    (adj : InfinityCat.Adjunction (ObjectProperty.homMk (underlyingPullback f)) G)
    {G' : (⟨_, hX'⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hY'⟩}
    (adj' : InfinityCat.Adjunction
      (ObjectProperty.homMk (underlyingPullback (fibreProduct.fst g f))) G') :
    IsExchangeEquivalence adj adj' (ObjectProperty.homMk (underlyingPullback g))
      (ObjectProperty.homMk (underlyingPullback (fibreProduct.snd g f)))
      (fibreProduct.pullbackTransformation g f) := by
  have : InnerFibration (moduleFamilyProj k) := innerFibration_moduleFamilyProj k
  have : Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  obtain ⟨⟨G₁, ⟨adj₁⟩⟩, -⟩ := pathReplacement.exists_pushforward_proj hq
    (fun R => isSymmetricMonoidal_modProj R) exists_isPresentable_moduleCategory
    isStableCategory_moduleCategory isCompatibleWithColimitsOfShape_modProj
    exists_adjunction_baseChange f hX hY
  exact isExchangeEquivalence_fibreProduct f g hq
    (hasPointwisePushforward_pathReplacement_proj hq f hX hY) adj adj₁ adj'

end SatakeTheory.RankOne.DerivedGeometry.Prestack
