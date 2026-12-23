import Canon.Lemmas.DerivedGeometry.QCohSmall.BasicCoverDescent
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.PerfectStacks.Proofs.KernelGenerators
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.PerfectStacks.Proofs.SchemeCharts
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.PerfectStacks.Proofs.SchemePerfect
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.PerfectStacks.Proofs.SheavesSmall
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ZariskiRestriction.Proofs.PushforwardCriterion

/-!
# Quasi-compact stacks with affine diagonal and an affine cover are perfect

On a prestack with affine diagonal and finitely many affine opens containing the points with
values in fields, restrictions to the opens commute and the modules on one open that vanish on some
of the others are those with torsion homology for finitely many elements.  So the criterion for
finitely many charts applies.

See more: Ben-Zvi–Francis–Nadler, Proposition 3.19.

## Main results

* `DerivedGeometry.PerfectStacks.isPerfectStack_of_affineCover`
* `DerivedGeometry.PerfectStacks.isPerfectStack_of_hasFiniteAffineOpenCover`
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Simplicial Opposite SSet
  MonoidalCategory InfinityCat InfinityFoundations

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.PerfectStacks

open _root_.DerivedGeometry
open _root_.DerivedGeometry.Prestack SatakeTheory.RankOne.DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k]

attribute [local instance] DivisionRing.toRatAlgebra

/-- **Quasi-compact stacks with affine diagonal and an affine open cover are perfect**; a sheaf
with perfect values on a finite affine cover is dualisable. -/
theorem isPerfectStack_of_affineCover (X : Prestack k) (hdiag : HasAffineDiagonal X.proj)
    (hcov : HasFiniteAffineOpenCover (animatedAlgebras.piZero k) X.proj)
    {ι : Type} [Finite ι] (c : ι → (dgPoints X : SSet.{u + 1}) _⦋0⦌)
    (hc : ∀ i, IsAffineOpenPoint X (c i).1.1)
    (hfield : ∀ x, IsField (pointRing (animatedAlgebras.piZero k) X.proj x) →
      ∃ i, Nonempty (Edge (c i).1.1 x)) :
    IsPerfectStack X ∧ ∀ x : (QCoh X : SSet.{u + 1}) _⦋0⦌,
      (∀ i a, ((tupleOf ((Prestack.evaluation X (c i) ≫ (DerivedGeometry.Mod _).ι).app _ x.1)).obj
        a).toDGModule.IsPerfect) → InfinityCat.IsDualisable (qcohProj X) x := by
  have hT := isEquivalence_toAnimated k
  have := quasicategory_dgAlgebra k
  have : Quasicategory (dgPoints X : SSet.{u + 1}) := quasicategory_dgPoints X
  have hloc := exists_small_homSpace_qcoh hT
    (fun s n f hf => descends_unitArrows_toAnimated s n f hf) hcov hdiag
  choose P hP hmem hinit using hc
  choose G hGc hadj hfull hfaith hvals using fun i =>
    exists_chart_pushforward hT hdiag (hP i) (hmem i) (hinit i)
  let adj := fun i => Classical.choice (hadj i)
  have := hfull
  have := hfaith
  obtain ⟨hst, -, hdet⟩ := qcoh_stable_cocomplete (isCoCartesianFibration_moduleFamilyProj k)
    exists_isPresentable_moduleCategory (fun R => isStableCategory_moduleCategory R)
    exists_adjunction_baseChange X
  have := hst.quasicategory
  have : ∀ i, Quasicategory
      (underlying (modProj ((dgPoints.algebra X).app _ (c i))) : SSet.{u + 1}) := fun i =>
    isStableCategory_underlying_modProj.quasicategory
  have hmap : ∀ i, ∃ h, IsStronglyInitial (X := (InfinityCat.fullSubcomplex
      (dgPoints X : SSet.{u + 1}) {z | z.1.1 ∈ P i} : SSet.{u + 1})) ⟨c i, h⟩ := fun i =>
    isStronglyInitial_dgPoints_of_open hT (hP i) (hmem i) (hinit i)
  choose hcP hcinit using hmap
  have hinter : ∀ i j, ∃ (w : (dgPoints X : SSet.{u + 1}) _⦋0⦌)
      (hw : w ∈ (InfinityCat.fullSubcomplex (dgPoints X : SSet.{u + 1})
        {x | x.1.1 ∈ P i ∩ P j}).obj (op ⦋0⦌)),
      IsStronglyInitial (X := (InfinityCat.fullSubcomplex (dgPoints X : SSet.{u + 1})
        {x | x.1.1 ∈ P i ∩ P j} : SSet.{u + 1})) ⟨w, hw⟩ ∧
      Nonempty (Edge (c i) w) ∧ Nonempty (Edge (c j) w) ∧
      ∀ b n, (∀ a, ((valueTuple X ((hoFunctor.map (G i)).toFunctor.obj b).as.as (c j)).obj
          a).toDGModule.HomologyVanishes n) ↔
        ∀ a, ((valueTuple X ((hoFunctor.map (G i)).toFunctor.obj b).as.as w).obj
          a).toDGModule.HomologyVanishes n := fun i j => by
    obtain ⟨w, hw, hwinit, hwv⟩ := hvals i (hP j) (hmem j) (hinit j)
    have hwij : w.1.1 ∈ P i ∩ P j := (vertex_mem_fullSubcomplex_iff w).1 hw
    obtain ⟨e⟩ := (hcinit i).nonempty_edge ⟨w, (vertex_mem_fullSubcomplex_iff _).2 hwij.1⟩
    obtain ⟨e'⟩ := (hcinit j).nonempty_edge ⟨w, (vertex_mem_fullSubcomplex_iff _).2 hwij.2⟩
    exact ⟨w, hw, hwinit, ⟨e.map (InfinityCat.fullSubcomplex _ _).ι⟩,
      ⟨e'.map (InfinityCat.fullSubcomplex _ _).ι⟩, fun b n => hwv b.as.as n⟩
  choose w hw hwinit he he' hwv using hinter
  refine isPerfectStack_of_evaluations X hdiag hloc c G hGc
    (fun i => (preservesSmallColimits_iff _).2 fun K hK d x hd => (hdet K hK d x hd.1).1 hd (c i))
    adj hfull hfaith (fun M hM => ?_) (fun i j M hM => ?_) (fun i s _ _ _ _ _ φ hdist => ?_)
  · let : Preadditive (hoFunctor.obj (QCoh X : SSet.{u + 1})) := hoPreadditive hst
    let : ∀ i, Preadditive (hoFunctor.obj
        (underlying (modProj ((dgPoints.algebra X).app _ (c i))) : SSet.{u + 1})) := fun i =>
      hoPreadditive isStableCategory_underlying_modProj
    exact isZero_of_isZero_evaluation hT (fun i => ⟨P i, hP i, hmem i, hinit i⟩) hfield M hM
  · let : Preadditive (hoFunctor.obj
        (underlying (modProj ((dgPoints.algebra X).app _ (c j))) : SSet.{u + 1})) :=
      hoPreadditive isStableCategory_underlying_modProj
    exact isZero_evaluation_pushforward (hP i) ((hP i).inter (hP j)) (hcinit i) (hwinit i j)
      (he i j).some (adj i) (hwv i j) (hP j) (hcinit j) (he' i j).some M hM
  · obtain ⟨R, hR⟩ : ∃ R, (dgPoints.algebra X).app _ (c i) = algebraVertex R :=
      ⟨_, CoherentNerve.eq_ofNerve_zero _⟩
    refine exists_kernel_generators hR φ hdist s
      (fun j b => IsZero ((hoFunctor.map (underlyingEvaluation X (c j))).toFunctor.obj
        ((hoFunctor.map (G i)).toFunctor.obj b))) fun j _ => ?_
    let : Preadditive (hoFunctor.obj
        (underlying (modProj ((dgPoints.algebra X).app _ (c j))) : SSet.{u + 1})) :=
      hoPreadditive isStableCategory_underlying_modProj
    exact exists_isZero_criterion (hP i) ((hP i).inter (hP j)) (hcinit i) (hwinit i j)
      (he i j).some (adj i) (hwv i j) hR

/-- **A prestack with affine diagonal and a finite affine open cover is perfect.** -/
theorem isPerfectStack_of_hasFiniteAffineOpenCover (X : Prestack k)
    (hdiag : HasAffineDiagonal X.proj)
    (hcov : HasFiniteAffineOpenCover (animatedAlgebras.piZero k) X.proj) : IsPerfectStack X := by
  obtain ⟨m, c, hc, hfield⟩ := exists_dgPoints_cover (isEquivalence_toAnimated k) hcov
  exact (isPerfectStack_of_affineCover X hdiag hcov c hc hfield).1

end SatakeTheory.RankOne.DerivedGeometry.PerfectStacks

end
