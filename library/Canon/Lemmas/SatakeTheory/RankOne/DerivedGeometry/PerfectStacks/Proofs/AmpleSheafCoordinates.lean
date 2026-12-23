import Canon.Lemmas.DerivedGeometry.LineBundleInvariance
import Canon.Lemmas.DerivedGeometry.PerfectStacks.AmpleCoordinateCriterion
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.PerfectStacks.Proofs.AmpleLoci
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.PerfectStacks.Proofs.ClassicalScalars
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.PerfectStacks.Proofs.LineBundleTrivialisation
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.PerfectStacks.Proofs.SchemeChartCover
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.PerfectStacks.Proofs.SchemeChartSheaves

/-!
# The coordinates of an ample line bundle on a quasi-compact derived scheme

A line bundle has generators on finitely many charts covering the points with values in fields,
and when its restriction to the classical points is ample the sections there have coordinates in
them, with affine loci.

See more: Ben-Zvi–Francis–Nadler, Corollary 3.22.

## Main results

* `DerivedGeometry.PerfectStacks.exists_chart_generator`: generators around a field point.
* `DerivedGeometry.PerfectStacks.nonempty_ampleCoordinates_schemeChartSheaves`: the coordinates.
* `DerivedGeometry.PerfectStacks.nonempty_ampleCoordinates_pullback`: for a linearisation.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Simplicial Opposite SSet
  MonoidalCategory InfinityCat InfinityCat.Operators InfinityFoundations
open scoped MonObj

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.PerfectStacks

open _root_.DerivedGeometry _root_.DerivedGeometry.PerfectStacks
open _root_.DerivedGeometry.Prestack SatakeTheory.RankOne.DerivedGeometry.Prestack

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] {X : Prestack k}

/-- A map out of the source of a bijective map of rings factors through it. -/
private lemma exists_comp_eq_of_bijective {A B C : Type*} [Semiring A] [Semiring B] [Semiring C]
    (f : A →+* B) (hf : Function.Bijective f) (g : A →+* C) : ∃ ψ : B →+* C, ψ.comp f = g :=
  ⟨g.comp (RingEquiv.ofBijective f hf).symm.toRingHom,
    RingHom.ext fun x => congrArg g ((RingEquiv.ofBijective f hf).symm_apply_apply x)⟩

/-- A point of a chart receives an edge of dg points from it, over a map of algebras that is
restriction on functions. -/
theorem exists_algebraEdge_of_mem_schemePoints (hT : InfinityCat.IsEquivalence (toAnimated k))
    (a : AffineChart X) {y : (dgPoints X : SSet.{u + 1}) _⦋0⦌} (hy : y ∈ schemePoints a) :
    ∃ (E : SSet.Edge (X := (dgPoints X : SSet.{u + 1})) a.1 y)
      (f : (algebraOf ((dgPoints.algebra X).app _ a.1)).1 ⟶
        (algebraOf ((dgPoints.algebra X).app _ y)).1),
      (dgPoints.algebra X).app _ E.edge = (algebraEdge f).edge ∧
        ∀ t, edgeRes hy.some t = CommDGAlgCat.zeroHomologyMap f t := by
  obtain ⟨E⟩ := nonempty_edge_of_mem_schemePoints hT a hy
  let d := E.map (dgPoints.algebra X)
  obtain ⟨f, hf⟩ := exists_algebraEdge_eq
    (R := algebraOf ((dgPoints.algebra X).app _ a.1))
    (S := algebraOf ((dgPoints.algebra X).app _ y))
    (SSet.Edge.mk d.edge (d.src_eq.trans (CoherentNerve.eq_vertexOf_obj _))
      (d.tgt_eq.trans (CoherentNerve.eq_vertexOf_obj _)))
  exact ⟨E, f, hf.symm,
    RingHom.congr_fun (schemeRes_eq_zeroHomologyMap a hy.some E hf.symm)⟩

variable (hY : IsSymmetricMonoidal (qcohProj X))
  (hT : InfinityCat.IsEquivalence (toAnimated k)) (hdiag : HasAffineDiagonal X.proj)

/-- **A line bundle has a generator on a chart around each point with values in a field.** -/
theorem exists_chart_generator (hcov : HasFiniteAffineOpenCover (animatedAlgebras.piZero k) X.proj)
    {L : (QCoh X : SSet.{u + 1}) _⦋0⦌} (hL : IsLineBundle X L)
    {y : (dgPoints X : SSet.{u + 1}) _⦋0⦌} (hy : y ∈ (schemeChartSystem hT hdiag).fieldPoints) :
    ∃ b : AffineChart X, (∃ g : 𝟙_ (HomotopyQCoh X hY) ⟶
        PerfectStacks.homotopyClass hY L ⊗ chartSheaf hY hdiag b.2, IsIso (generatorMap g)) ∧
      y ∈ schemePoints b := by
  obtain ⟨n, c, hc, hfield⟩ := exists_dgPoints_cover hT hcov
  obtain ⟨i, e⟩ := hfield y.1.1 ((isField_schemeRing_iff y).1 hy.2)
  let a : AffineChart X := ⟨c i, hc i⟩
  have hya : y ∈ schemePoints a := e
  have : IsDomain (schemeRing y) := hy.2.isDomain
  let p : Ideal (algebraOf ((dgPoints.algebra X).app _ a.1)).1.zeroHomology :=
    RingHom.ker (edgeRes hya.some)
  have hp : p.IsPrime := RingHom.ker_isPrime _
  obtain ⟨f, hf, hgen⟩ := @exists_forall_generator k _ _ _ X hY a.1
    (CoherentNerve.eq_vertexOf_obj ((dgPoints.algebra X).app _ a.1)) L hdiag hL p hp
  obtain ⟨b, hb⟩ := exists_basic_chart hT a f
  obtain ⟨hba, hu⟩ := (hb b.1).1 ⟨Edge.id _⟩
  obtain ⟨E, φ, hE, hres⟩ := exists_algebraEdge_of_mem_schemePoints hT a hba
  refine ⟨b, hgen (CoherentNerve.eq_vertexOf_obj _) φ E hE (hres f ▸ hu) b.2,
    (hb y).2 ⟨hya, ?_⟩⟩
  obtain ⟨r, hr⟩ := hy.2.mul_inv_cancel (fun h => hf h)
  exact IsUnit.of_mul_eq_one r hr

variable [Preadditive (HomotopyQCoh X hY)] [MonoidalPreadditive (HomotopyQCoh X hY)]
  [HasShift (HomotopyQCoh X hY) ℤ] [HasZeroObject (HomotopyQCoh X hY)]
  [∀ n : ℤ, (shiftFunctor (HomotopyQCoh X hY) n).Additive]
  [Pretriangulated (HomotopyQCoh X hY)]
  [∀ Z : HomotopyQCoh X hY, (MonoidalCategory.tensorRight Z).CommShift ℤ]
  [∀ Z : HomotopyQCoh X hY, (MonoidalCategory.tensorRight Z).IsTriangulated]
  [HasShift (hoFunctor.obj (QCoh X : SSet.{u + 1})) ℤ]
  (φ : SuspensionIso (QCoh X : SSet.{u + 1})
    (shiftFunctor (hoFunctor.obj (QCoh X : SSet.{u + 1})) (1 : ℤ)))
  (LC : hoFunctor.obj (QCoh X : SSet.{u + 1}) ⥤ HomotopyQCoh X hY) [LC.CommShift ℤ]
  (hLC : LC = underlyingToColours (qcohTensorCategory X hY))

/-- **The coordinates of an ample line bundle** on the charts of a quasi-compact derived scheme
with affine diagonal. -/
theorem nonempty_ampleCoordinates_schemeChartSheaves
    (hcov : HasFiniteAffineOpenCover (animatedAlgebras.piZero k) X.proj)
    {L : (QCoh X : SSet.{u + 1}) _⦋0⦌} (hL : IsAmpleOnClassicalPoints X L) :
    Nonempty (AmpleCoordinates (schemeChartSheaves hY hT hdiag φ LC hLC)
      (PerfectStacks.homotopyClass hY L)) := by
  classical
  have hl : (homotopyIndex (qcohTensorCategory X hY).proj).obj
      (Truncated.HomotopyCategory.mk L.1) = FinPtd.of 1 :=
    (mem_fibre_iff (qcohTensorCategory X hY) _).1 L.2
  obtain ⟨m, n, σ, hn, haff, hfield⟩ := exists_classicalSections_of_isAmple hY hl hL
  -- the scalars at the classical points
  have hs := fun y : ((schemeChartSystem hT hdiag).classical : Type (u + 1)) =>
    exists_classicalScalar hY hdiag (classicalVertex y.1 y.2)
      (CoherentNerve.eq_vertexOf_obj ((dgPoints.algebra X).app _ y.1))
  choose scalar hscalar using hs
  -- the generators
  obtain ⟨t, ht, hcover⟩ := exists_finset_chart_cover hT hdiag hcov
    (fun b => ∃ g : 𝟙_ (HomotopyQCoh X hY) ⟶ PerfectStacks.homotopyClass hY L ⊗ chartSheaf hY hdiag
      b.2,
      IsIso (generatorMap g)) fun y hy => exists_chart_generator hY hT hdiag hcov hL.1 hy
  have hg : ∀ a : AffineChart X, ∃ g : 𝟙_ (HomotopyQCoh X hY) ⟶
      PerfectStacks.homotopyClass hY L ⊗ chartSheaf hY hdiag a.2, a ∈ t → IsIso (generatorMap g) :=
        fun a => by
    by_cases h : a ∈ t
    · exact (ht a h).imp fun g hg _ => hg
    · exact ⟨0, fun ha => absurd ha h⟩
  choose gen hgen using hg
  -- the loci
  let P := fun j : ULift.{u + 1} (Fin m) => {y : (classicalDGPoints X : SSet.{u + 1}) _⦋0⦌ |
    IsIso ((classicalEvaluation y).map (σ j.down))}
  choose o res hcomp hopen using fun j => exists_classicalLocus_origin hT hdiag
    (P := P j) (haff j.down)
  refine nonempty_ampleCoordinates_of_values (X := schemeChartSystem hT hdiag)
    (C := HomotopyQCoh X hY) (S := schemeChartSheaves hY hT hdiag φ LC hLC)
    (classicalColours hY) (fun y => classicalEvaluation (classicalVertex y.1 y.2)) scalar
    ?_ ?_ ?_ t hcover gen hgen
    (J := ULift.{u + 1} (Fin m)) (fun j => n j.down) (fun j => hn j.down) (fun j => σ j.down)
    (fun j => classicalLocus (P j)) (fun j y => Iff.rfl) ?_ o res hcomp hopen
  · intro a y hy
    obtain ⟨E, ψ, hE, -⟩ := exists_algebraEdge_of_mem_schemePoints hT a hy
    exact (hscalar y a.2 (CoherentNerve.eq_vertexOf_obj _) ψ E hE).1
  · intro a y hy f
    obtain ⟨E, ψ, hE, hres⟩ := exists_algebraEdge_of_mem_schemePoints hT a hy
    refine ((hscalar y a.2 (CoherentNerve.eq_vertexOf_obj _) ψ E hE).2 f).trans ?_
    exact congrArg (fun x => (show End _ from scalar y x) ≫ _) (hres f).symm
  · intro a z y hz hb hy P Q f g h
    obtain ⟨ψ, hψ⟩ := exists_comp_eq_of_bijective (edgeRes hz.some) hb (edgeRes hy.some)
    obtain ⟨E, -⟩ := exists_classical_edge_edgeRes_eq hT a (z := classicalVertex z.1 z.2)
      (y := classicalVertex y.1 y.2) hz hy ψ hψ
    exact classicalEvaluation_map_eq_of_edge E f g h
  · exact exists_mem_classicalLocus hT hdiag fun y hy =>
      (hfield y hy).elim fun j hj => ⟨⟨j⟩, hj⟩

/-- **The coordinates of an ample linearisation**: the pullback of a line bundle that is ample on
the classical points has coordinates. -/
theorem nonempty_ampleCoordinates_pullback [Quasicategory (DGAlgebra k)]
    (hm : IsCoCartesianFamily (moduleFamilyProj k))
    (hcov : HasFiniteAffineOpenCover (animatedAlgebras.piZero k) X.proj)
    {Z : Prestack k} (q : X ⟶ Z) {L : (QCoh Z : SSet.{u + 1}) _⦋0⦌}
    (hL : IsAmpleLinearisation q L) :
    Nonempty (AmpleCoordinates (schemeChartSheaves hY hT hdiag φ LC hLC)
      ((pullbackColourMap hm q).obj
        (PerfectStacks.homotopyClass (isSymmetricMonoidal_qcohProj hm Z) L))) :=
  nonempty_ampleCoordinates_schemeChartSheaves hY hT hdiag φ LC hLC hcov hL.2

end SatakeTheory.RankOne.DerivedGeometry.PerfectStacks

end
