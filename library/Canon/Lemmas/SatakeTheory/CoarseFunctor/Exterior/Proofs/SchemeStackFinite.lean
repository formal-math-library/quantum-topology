import Canon.DerivedGeometry.SchemeAlmostFiniteType
import Canon.Lemmas.DerivedGeometry.ClassicalStacks.Charts
import Canon.Lemmas.DerivedGeometry.ProperPushforward.LaftLocality
import Canon.Lemmas.DerivedGeometry.StructureSheafHomology
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.DiscreteAlgebras
import Canon.Lemmas.DerivedGeometry.UnderlyingScheme.Smooth
import Canon.Lemmas.FurtherTheory.HomotopyAlgebra.SphereClasses
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.SchemeStackOpenImages
import Canon.Lemmas.FurtherNotions.LocallyFiniteScheme.Proofs.Scheme

/-!
# The stack of a scheme of finite type is classical and almost of finite type

The affine opens of a separated quasi-compact scheme are affine opens of its stack, with discrete
algebras.  Being classical is local on a cover by charts, so the stack is classical, and when the
scheme is of finite type it is almost of finite type.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, I.2, 3.

## Main results

* `DerivedGeometry.Prestack.isClassical_of_charts`: classical charts that cover.
* `SatakeTheory.CoarseFunctor.isClassical_schemeStack`,
  `SatakeTheory.CoarseFunctor.isSchemeAlmostFiniteType_schemeStack`: the stack of a scheme.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat AlgebraicGeometry

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- A discrete animated algebra is almost of finite type when its algebra is of finite type. -/
theorem animatedAlgebras.IsTruncated.isAlmostFiniteType {A : (animatedAlgebras k) _⦋0⦌}
    (hA : animatedAlgebras.IsTruncated 0 A)
    (hf : Algebra.FiniteType k ((animatedAlgebras.piZeroChain A).obj (0 : Fin 1))) :
    animatedAlgebras.IsAlmostFiniteType A := by
  refine ⟨hf, fun n => ?_⟩
  cases n with
  | zero =>
    exact Module.Finite.equiv (FurtherTheory.HomotopyAlgebra.zeroGroupEquiv A (0 : Fin 1)).symm
  | succ n =>
    have := hA (n + 1) n.succ_pos
    exact Module.Finite.of_finite

namespace Prestack

variable [Algebra ℚ k] {Z : Prestack k} (hT : InfinityCat.IsEquivalence (toAnimated k)) {ι : Type*}
  {c : ι → AffineChart Z}
  (hcov : ∀ x, IsField (pointRing (animatedAlgebras.piZero k) Z.proj x) →
    ∃ i, Nonempty (Edge (c i).1.1.1 x))

/-- The structure sheaf at a chart has the homology of its algebra. -/
theorem AffineChart.homologyVanishes_structureSheaf_iff (y : AffineChart Z) (n : ℤ) :
    (∀ b, ((valueTuple Z (structureSheaf Z) y.1).obj b).toDGModule.HomologyVanishes n) ↔
      (DGModule.self y.algebra.1.obj).HomologyVanishes n := by
  unfold valueTuple
  rw [tupleOf_structureSheaf]
  refine (forall_const (Fin 1)).trans ((SemifreeModule.homologyVanishes_unit_iff n).trans ?_)
  exact ⟨fun h x hx => h x hx.1 hx.2, fun h a ha hd => h ⟨ha, hd⟩⟩

include hT hcov in
/-- **A derived stack with a cover by classical charts is a classical scheme.** -/
theorem isClassical_of_charts (hZ : IsDerivedStack Z.obj)
    (h : ∀ i, animatedAlgebras.IsTruncated 0 (Z.proj.app _ (c i).1.1.1)) : IsClassical Z :=
  (isClassical_iff_charts hT hZ fun x hx =>
    (hcov x hx).imp' (fun i => (c i).1.1.1) fun i e => ⟨(c i).2, e⟩).2 fun y n hn =>
    (y.homologyVanishes_structureSheaf_iff n).1 <|
      homologyVanishes_of_charts hT hcov (exists_basicOpen hT) (structureSheaf Z) n
        (fun i => ((c i).homologyVanishes_structureSheaf_iff n).2
          ((c i).isTruncated_zero_iff.1 (h i) n hn)) y

end Prestack

end DerivedGeometry

open DerivedGeometry DerivedGeometry.Prestack

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] {U : Prestack k}
  {W : Over (AlgebraicGeometry.Spec (CommRingCat.of k))} [AlgebraicGeometry.IsSeparated W.hom]
  {η : (schemeOrdinaryPoints k).obj W ⟶ U.obj} (hη : IsUniversalMapTo IsDerivedStack η)
  (hcl : InfinityCat.IsEquivalence (schemeOnClassicalPoints η))

include hη hcl

/-- **The stack of a scheme is classical**: the affine opens of the scheme are charts that cover,
with discrete algebras. -/
theorem isClassical_schemeStack : IsClassical U := by
  have hT := isEquivalence_toAnimated k
  have := U.2.innerFibration
  have : SSet.Quasicategory U.points := SSet.quasicategory_of_innerFibration U.proj
  have := animatedAlgebras.quasicategory k
  obtain ⟨s, r, hs, hr, hst⟩ := exists_pointFunction_schemeOnClassicalPoints η hcl
  choose R j hj hV using fun V : W.left.affineOpens =>
    Scheme.exists_algSpec_range_eq (S := W) V.2
  choose hmem hinit using fun V =>
    LanglandsSpectral.isStronglyInitial_image_of_isOpenImmersion hη r hs hr hst (j V)
  choose c e he using fun V => exists_chart_of_isAffineOpenPoint (Z := U) hT
    ⟨_, isZariskiOpen_pointLocus hs (j V).left.opensRange, hmem V, hinit V⟩
  refine isClassical_of_charts hT (c := c) (fun x hx => ?_) hη.2.1 fun V =>
    (animatedAlgebras.isTruncated_iff_of_isInvertibleEdge
      ((e V).map U.proj) ((he V).map _)).1 ?_
  · let A := pointRing (animatedAlgebras.piZero k) U.proj x
    have hA : Subsingleton (PrimeSpectrum A) :=
      let := hx.toField
      inferInstance
    have : Nontrivial A := ⟨hx.exists_pair_ne⟩
    obtain ⟨q₀⟩ : Nonempty (PrimeSpectrum A) := inferInstance
    obtain ⟨V, hq₀⟩ := TopologicalSpace.Opens.mem_iSup.1 ((iSup_affineOpens_eq_top W.left).ge
      (TopologicalSpace.Opens.mem_top ((s x).left q₀)))
    have hx' : x ∈ pointLocus s (Set.range (j V).left) := by
      rintro _ ⟨q, rfl⟩
      rw [hV]
      exact Set.mem_of_eq_of_mem (congrArg (s x).left (hA.elim q q₀)) hq₀
    obtain ⟨a⟩ := (hinit V).nonempty_edge ⟨x, (vertex_mem_fullSubcomplex_iff _).2 hx'⟩
    obtain ⟨I⟩ := (he V).nonempty_invStruct
    obtain ⟨P, hP, hc, hi⟩ := (c V).2
    obtain ⟨b⟩ := hi.nonempty_edge ⟨x, (vertex_mem_fullSubcomplex_iff _).2 (hP.mem_of_edge
      (a.map (InfinityCat.fullSubcomplex U.points _).ι)
      (hP.mem_of_edge I.inv ((vertex_mem_fullSubcomplex_iff _).1 hc)))⟩
    exact ⟨V, ⟨b.map (InfinityCat.fullSubcomplex U.points P).ι⟩⟩
  · exact (congrArg (animatedAlgebras.IsTruncated 0)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w η) (op ⦋0⦌)) _)).mpr
        (isTruncated_discreteVertex (R V))

/-- **The stack of a scheme of finite type is almost of finite type.** -/
theorem isSchemeAlmostFiniteType_schemeStack [CompactSpace W.left] [LocallyOfFiniteType W.hom] :
    IsSchemeAlmostFiniteType U := by
  obtain ⟨e, he, -⟩ := exists_isUnderlyingScheme_of_schemeOnClassicalPoints η hcl
  have hq := isQuasiCompactScheme_of_schemeOnClassicalPoints hη hcl
  refine ⟨hq, FurtherNotions.LocallyFiniteScheme.isLocallyAlmostOfFiniteType_of_isQuasiCompactScheme hq
    fun y hy => ?_, W, e, he, inferInstance⟩
  obtain ⟨F, hF⟩ := exists_openImmersion_of_isAffineOpenPoint he y hy
  refine ((isClassical_schemeStack hη hcl).isTruncated y hy).isAlmostFiniteType ?_
  have : LocallyOfFiniteType (F.left ≫ W.hom) := inferInstance
  rw [Over.w F] at this
  exact RingHom.finiteType_algebraMap.1
    ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).1 this)

end SatakeTheory.CoarseFunctor
