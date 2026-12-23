import Canon.Lemmas.LanglandsTheory.Hecke.ColourSlice.FrameLattice

/-!
# Frames that extend over a cut

The torsor of the parameters is a lattice in itself.  A frame of a chain in it extends to the bundle
at a cut exactly when the lattice there is the image of this one.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 3.1.

## Main definitions and results

* `LanglandsTheory.Hecke.FrameBase.bundleLattice`: the lattice of the torsor of the parameters.
* `LanglandsTheory.Hecke.Frame.pushLattice_bundleLattice_eq_iff`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry HopfAlgebra ClassicalLanglands LanglandsStatement
  LanglandsSpectral
open AlgebraicGeometry.SchemeTorsor
open LanglandsTheory.PointsDescend
open FactorisationOperation (Label colour)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory.Hecke

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {I : Type u} [Fintype I]

namespace FrameBase

variable (b : FrameBase X H I)

theorem tupleAt_id (i : I) : b.tupleAt (𝟙 b.disc.algebra) i = b.tuple i :=
  (congrArg (· ≫ b.tuple i) (PuncturedDiscData.testHom_id _)).trans (Category.id_comp _)

/-- The disc of the parameters is that of the tuple. -/
theorem isCutDisc_id : b.IsCutDisc (𝟙 b.disc) where
  nonpunctured := b.punctured_eq
  mem i := b.tupleAt_id i ▸ b.mem i
  covers q hq := (b.covers q hq).imp fun i hi => (b.tupleAt_id i).trans hi

/-- The torsor of the parameters where all points are punctured. -/
abbrev puncturedBundle : MapOver (functionsTestHom X (toPunctureAll b.disc))
    (b.bundle.pullback (functionsTestHom X (toPunctureAll b.disc))) b.bundle :=
  MapOver.ofPullback _ _

variable {n : ℕ} (e : Fin n → Fin n → H)

theorem exists_bundleLattice : ∃ Λ, IsTorsorLattice b.restriction
    (b.isCutDisc_id.frameBase_chart (toPunctureAll b.disc) rfl) b.puncturedBundle e
    b.puncturedBundle b.isCutDisc_id.chart Λ :=
  exists_isTorsorLattice _ _ _ _ _ (discChart_map b.isCutDisc_id.nonpunctured b.isCutDisc_id.mem
    b.isCutDisc_id.covers _ rfl)

/-- **The lattice of the torsor of the parameters.** -/
def bundleLattice : Submodule (discRing (b.tupleAt (𝟙 b.disc.algebra)))
    (DiskRows n b.affine (AlgHom.id k b.disc.algebra)) :=
  (b.exists_bundleLattice e).choose

theorem isTorsorLattice_bundleLattice : IsTorsorLattice b.restriction
    (b.isCutDisc_id.frameBase_chart (toPunctureAll b.disc) rfl) b.puncturedBundle e
    b.puncturedBundle b.isCutDisc_id.chart (b.bundleLattice e) :=
  (b.exists_bundleLattice e).choose_spec

end FrameBase

namespace Frame

variable {b : FrameBase X H I} {A : ChainPoint.{u, w} X (hopfGroup k H)} {n : ℕ}
  {e : Fin n → Fin n → H} (hc : FDComod.IsComatrix (k := k) e) (f : Frame b A)
  (U : InputSet A.operation)

/-- The map of the disc of the parameters to that of a cut. -/
abbrev cutHom : b.disc ⟶ (fullNode f.isHecke U ∅).disc A.points :=
  b.toDiscAt f.map f.label f.points_eq (fullNode f.isHecke U ∅)

include hc in
/-- A bundle at a cut to which the frame extends has the lattice of the parameters. -/
theorem pushLattice_bundleLattice {Q : SchemeTorsor (hopfGroup k H) (testScheme
      (PuncturedDiscData.functionsFunctor.obj ((fullNode f.isHecke U ∅).disc A.points)))}
    (a : MapOver (functionsTestHom X (f.cutHom U)) Q b.bundle)
    {q : MapOver (functionsTestHom X
      (ChainNode.discHom A.disjoint (le_topNode f.isHecke (fullNode f.isHecke U ∅) ∅)))
      (A.torsor (topNode f.isHecke)) Q} (hq : q.hom ≫ a.hom = f.top.hom)
    {L : Submodule (discRing (b.tupleAt f.map)) (DiskRows n b.affine f.map.hom)}
    (hL : IsTorsorLattice b.restriction (f.topChart_comp U) f.top e q (f.isCutDisc U).chart L) :
    pushLattice b.affine (AlgHom.comp_id f.map.hom) (b.bundleLattice e) = L := by
  let dK : punctureAll b.disc ⟶ (topNode f.isHecke).disc A.points :=
    { map := f.map
      exists_eq := (f.cutHom U).exists_eq
      mem_punctured := fun q hq => Or.inl (by
        obtain ⟨i, rfl⟩ := b.covers q hq
        obtain ⟨j, rfl⟩ := f.surjective_label i
        exact (ChainNode.mem_pointsAt _).2 ⟨j, Set.mem_univ j, f.points_eq j⟩) }
  let aK : MapOver (functionsTestHom X dK) (A.torsor (topNode f.isHecke))
      (b.bundle.pullback (functionsTestHom X (toPunctureAll b.disc))) :=
    b.puncturedBundle.lift f.top _ (ChainPoint.functionsTestHom_comp _ _ _ (Category.id_comp _))
  refine (b.isTorsorLattice_bundleLattice e).push (y := functionsTestHom X (f.cutHom U))
    (yK := functionsTestHom X dK) (AlgHom.comp_id f.map.hom) hc ?_ ?_ a aK
    (MapOver.lift_hom_fst _ _ _ _) (hq.trans (MapOver.lift_hom_fst _ _ _ _).symm) hL
  · exact discChart_natural b.isCutDisc_id.nonpunctured b.isCutDisc_id.mem b.isCutDisc_id.covers
      (f.isCutDisc U).nonpunctured (f.isCutDisc U).mem (f.isCutDisc U).covers (f.cutHom U)
      (paramTuple_comp (AlgHom.comp_id f.map.hom))
  · exact puncturedChart_natural b.isCutDisc_id.nonpunctured b.isCutDisc_id.mem
      b.isCutDisc_id.covers (f.isCutDisc U).nonpunctured (f.isCutDisc U).mem (f.isCutDisc U).covers
      (f.cutHom U) (paramTuple_comp (AlgHom.comp_id f.map.hom)) dK rfl

include hc in
/-- **A frame extends over a cut exactly when the lattice there is that of the parameters.** -/
theorem pushLattice_bundleLattice_eq_iff
    (hadj : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ e p.1 p.2) = ⊤) :
    pushLattice b.affine (AlgHom.comp_id f.map.hom) (b.bundleLattice e) = f.cutLattice e U ↔
      ∃ m : MapOver (functionsTestHom X (f.cutHom U)) (A.torsor (fullNode f.isHecke U ∅)) b.bundle,
        (A.restrict (le_topNode f.isHecke (fullNode f.isHecke U ∅) ∅)).hom ≫ m.hom = f.top.hom := by
  refine ⟨fun h => ?_, fun ⟨m, hm⟩ =>
    f.pushLattice_bundleLattice hc U m hm (f.isTorsorLattice_cutLattice e U)⟩
  let a := MapOver.ofPullback b.bundle (functionsTestHom X (f.cutHom U))
  let q := a.lift f.top (functionsTestHom X (ChainNode.discHom A.disjoint
      (le_topNode f.isHecke (fullNode f.isHecke U ∅) ∅)))
    (ChainPoint.functionsTestHom_comp _ _ _ (Category.comp_id _))
  obtain ⟨Λ, hΛ⟩ := exists_isTorsorLattice b.restriction (f.topChart_comp U) f.top e q
    (j := (f.isCutDisc U).chart) (discChart_map (D := (fullNode f.isHecke U ∅).disc A.points)
      (f.isCutDisc U).nonpunctured (f.isCutDisc U).mem (f.isCutDisc U).covers _ rfl)
  obtain ⟨m, hm⟩ := IsTorsorLattice.exists_hom hc hadj
    (injective_algebraMap_discRing (D := (fullNode f.isHecke U ∅).disc A.points)
      (f.isCutDisc U).nonpunctured (f.isCutDisc U).mem (f.isCutDisc U).covers)
    hΛ (f.isTorsorLattice_cutLattice e U)
    ((f.pushLattice_bundleLattice hc U a (MapOver.lift_hom_fst _ _ _ _) hΛ).symm.trans h).le
  exact ⟨m.compOver a (Category.id_comp _), (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ a.hom) hm).trans (MapOver.lift_hom_fst _ _ _ _))⟩

end Frame

end LanglandsTheory.Hecke

end
