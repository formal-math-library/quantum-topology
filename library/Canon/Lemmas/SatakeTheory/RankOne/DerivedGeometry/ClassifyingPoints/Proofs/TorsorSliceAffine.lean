import Canon.Bridge.Proofs.DerivedGeometry.FibreProductArtin
import Canon.Lemmas.DerivedGeometry.AnimatedDG.GroundInitial
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.Proofs.LocallyTrivial
import Canon.Lemmas.DerivedGeometry.Sieves.SliceIdentity
import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.PerfectStacks.Proofs.LocallyAffine
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.Postnikov.Proofs.LoopsLifts

/-!
# The trivial torsor is an affine map to the classifying stack

Let `v` be the image of the trivial torsor in a classifying stack of `G = Spec H` whose loops at
`v` are `G`.  The pairs of arrows out of `v` with a common end then have a strongly initial point,
so the arrows out of `v` are affine over every point receiving an arrow from `v`.  Every point is
such a point over an étale covering, so, given effective étale descent of affines, the arrows out
of `v` form an affine map to the classifying stack.

## Main results

* `DerivedGeometry.exists_isStronglyInitial_underObjects_torsorSlice`: affineness over a point
  receiving an arrow from the trivial torsor.
* `DerivedGeometry.isAffineMorphism_forget_trivialTorsor`: affineness.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SSet InfinityCat
open InfinityCat.LeftLocalization InfinityCat.mappingFibration

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {W : Over (animatedAlgebras k : SSet.{u + 1})} (η : classifyingPoints k H ⟶ W)

omit [CharZero k] in
/-- **The arrows out of the trivial torsor are affine over a point receiving one of them**, when
the universal pair over the ground ring is initial over its source. -/
theorem exists_isStronglyInitial_underObjects_torsorSlice (hW : leftFibrations W.hom)
    (hloop : IsInitialOver (pullback.snd (sliceEnd (torsorVertex H η)) (arrowTarget W.left) ≫
        arrowSource W.left)
      ((torsorArrows η).app _ (universalPair (Translation.torsor (CommAlgCat.of k k)))))
    {y : W.left _⦋0⦌} (d : SSet.Edge (torsorVertex H η) y) :
    ∃ c : (underObjects
      (altSlice.forget (SSet.const (torsorVertex H η) : Δ[0] ⟶ W.left)) y) _⦋0⦌,
        IsStronglyInitial c := by
  have := animatedAlgebras.quasicategory k
  have := hW.innerFibration
  have : Quasicategory W.left := quasicategory_of_innerFibration W.hom
  let v := torsorVertex H η
  let σ := altSlice.forget (SSet.const v : Δ[0] ⟶ W.left)
  have hσ : leftFibrations σ := altSlice.leftFibrations_forget _
  obtain ⟨s, hs, hsv⟩ := exists_slice_vertex v
  -- the pairs of arrows out of `v` have a strongly initial point
  obtain ⟨w, hw, -⟩ := exists_isStronglyInitial_torsorIntersection η hW hloop
  have hi := isStronglyInitial_identityArrow v
  have hiv := sliceEnd_identityArrow v
  obtain ⟨p, hp, -⟩ := SSet.leftFibrations.exists_isStronglyInitial_pullback
    (leftFibrations_sliceEnd v) (leftFibrations_sliceEnd v) hσ hσ hi hi hs hs
    (hsv.trans hiv.symm) (hsv.trans hiv.symm) hw
  -- so their projection to the arrows out of `v` is affine
  have hq : leftFibrations (σ ≫ W.hom) :=
    MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ hσ hW
  have := quasicategory_of_leftFibrations hq
  have hG : IsAffineMorphism (pullback.snd σ σ) :=
    isAffineMorphism_of_isStronglyInitial (animatedAlgebras.hasPushouts k) _ hq
      (MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _
        (MorphismProperty.pullback_snd (P := leftHornInclusions.{u + 1}.rlp) σ σ hσ) hq)
      ⟨p, hp⟩ ⟨s, hs⟩
  obtain ⟨z, e, hz, -⟩ := hσ.exists_edge_lift s (d.ofEq hsv.symm rfl)
  rw [← hz]
  exact (exists_isStronglyInitial_underObjects_iff_of_isPullback
    (IsPullback.of_hasPullback σ σ) hσ z).1 (isAffineMorphism_iff_forall_underObjects.1 hG z)

/-- **The trivial torsor is an affine map to a classifying stack with loops the group**, given
effective étale descent of affines. -/
theorem isAffineMorphism_forget_trivialTorsor
    (hdesc : ∀ {T L : SSet.{u + 1}} (p : T ⟶ L) (r : L ⟶ animatedAlgebras k),
      leftFibrations p → leftFibrations r → IsDerivedStack (Over.mk (p ≫ r)) →
      ∀ (l₀ b : L _⦋0⦌) (e : SSet.Edge l₀ b), IsStronglyInitial l₀ →
        r.app _ e.edge ∈ etaleCoverings k →
        (∃ u : (pullback (altSlice.forget (SSet.const b : Δ[0] ⟶ L)) p : SSet.{u + 1}) _⦋0⦌,
          IsStronglyInitial u) →
        ∃ t : T _⦋0⦌, IsStronglyInitial t)
    (hη : IsUniversalMapTo IsDerivedStack η)
    (hloop : IsInitialOver (pullback.snd (sliceEnd (torsorVertex H η)) (arrowTarget W.left) ≫
        arrowSource W.left)
      ((torsorArrows η).app _ (universalPair (Translation.torsor (CommAlgCat.of k k))))) :
    IsAffineMorphism (altSlice.forget (SSet.const (torsorVertex H η) : Δ[0] ⟶ W.left)) := by
  have hT := isEquivalence_toAnimated (k := k)
  have := animatedAlgebras.quasicategory k
  have hW : leftFibrations W.hom := hη.1
  have := hW.innerFibration
  have : Quasicategory W.left := quasicategory_of_innerFibration W.hom
  let v := torsorVertex H η
  let σ := altSlice.forget (SSet.const v : Δ[0] ⟶ W.left)
  -- the arrows out of `v` are the stack of points of the algebra of `v`
  have hx : (SSet.const v : Δ[0] ⟶ W.left) ≫ W.hom = SSet.const (W.hom.app _ v) :=
    SSet.const_comp _ _
  let r : Over.mk (σ ≫ W.hom) ⟶ (Prestack.Spec (W.hom.app _ v)).obj :=
    Over.homMk (altSlice.postcomp W.hom hx) (altSlice.postcomp_forget W.hom hx)
  have hS : IsDerivedStack (Over.mk (σ ≫ W.hom)) :=
    isDerivedStack_of_rlp r (altSlice.trivialFibrations_postcomp_vertex hW v hx)
      (Prestack.isDerivedStack_spec hT _)
  refine isAffineMorphism_of_locally hT hdesc hη.2.1 σ (altSlice.leftFibrations_forget _) hS
    fun x => ?_
  obtain ⟨y, e, he, ⟨d⟩⟩ := exists_covering_edge_trivialTorsor hT hη x
  exact ⟨y, e, he, exists_isStronglyInitial_underObjects_torsorSlice η hW hloop d⟩

end SatakeTheory.RankOne.DerivedGeometry

end
