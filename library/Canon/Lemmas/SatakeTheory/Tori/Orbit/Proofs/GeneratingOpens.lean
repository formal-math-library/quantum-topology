import Canon.Lemmas.DerivedGeometry.AffineMorphism.OpenIntersection
import Canon.Lemmas.DerivedGeometry.BaseChange.AffineSlices
import Canon.Lemmas.DerivedGeometry.BaseChange.OpenSubprestack
import Canon.Lemmas.DerivedGeometry.IndProper.Proofs.SurjectionConservative
import Canon.Lemmas.DerivedGeometry.ZariskiOpenEdges
import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.Locality
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.Generation

/-!
# Finitely many affine opens generate

The pushforward along an affine open of a prestack is fully faithful, and sheaves that vanish on
the members of an open cover vanish.  So the inclusions of finitely many affine opens that contain
the points with values in fields are a generating family.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*,
Proposition 3.19.

## Main results

* `SatakeTheory.isGenerating_openMap`
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial MonoidalCategory Opposite SSet InfinityCat
  InfinityCat.Operators InfinityFoundations DerivedGeometry DerivedGeometry.Prestack
open LanglandsSpectral.RankOne
open InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace SatakeTheory

attribute [local instance] DivisionRing.toRatAlgebra quasicategory_underlyingSSet_qcohMonoidal
  preadditive_hoQCoh hasShift_hoQCoh hasZeroObject_hoQCoh additive_shift_hoQCoh
  pretriangulated_hoQCoh preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours monoidalPreadditiveColours commShiftLeftColours
  commShiftRightColours isTriangulatedLeftColours isTriangulatedRightColours commShiftPullback
  isTriangulated_pullbackColourMap

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {P B : Prestack k}

/-- The pushforward along an affine left fibration that is a monomorphism is fully faithful. -/
theorem nonempty_fullyFaithful_of_mono (p : P ⟶ B) (hp : leftFibrations (Hom.points p))
    (ha : IsAffineMorphism (Hom.points p)) [Mono (Hom.points p)]
    {S : ColoursQCoh hm P ⥤ ColoursQCoh hm B} (adj : pullbackColourMap hm p ⊣ S) :
    Nonempty S.FullyFaithful := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations P.property
  have := isEquivalence_pullbackColourMap hm (𝟙 P) (isEquivalence_of_isIso (𝟙 P.points))
  obtain ⟨e, -, -, he⟩ := exists_baseChangeSquare hm p hp ha p (a := 𝟙 P) (p' := 𝟙 P) rfl
    (IsKernelPair.id_of_mono (Hom.points p))
  let adj' := (pullbackColourMap hm (𝟙 P)).asEquivalence.toAdjunction
  have : IsIso adj.counit := by
    refine (NatTrans.isIso_iff_isIso_app _).2 fun M => ?_
    let I := pullbackColourMap hm (𝟙 P)
    have h : IsIso (adj'.homEquiv _ _ (e.hom.app (S.obj M) ≫ I.map (adj.counit.app M))) :=
      he adj adj' M
    rw [CategoryTheory.Adjunction.homEquiv_unit, isIso_comp_left_iff,
      isIso_iff_of_reflects_iso] at h
    exact (isIso_iff_of_reflects_iso _ I).1
      ((isIso_comp_left_iff (e.hom.app (S.obj M)) (I.map (adj.counit.app M))).1 h)
  exact ⟨adj.fullyFaithfulROfIsIsoCounit⟩

variable {ι : Type*} {O : ι → Set (B.points _⦋0⦌)}
  (hO : ∀ i, IsZariskiOpen (animatedAlgebras.piZero k) B.proj (O i))

/-- The inclusion of a member of an open cover. -/
abbrev openMap (i : ι) : subprestack B (P := O i) (fun _ _ e => (hO i).mem_of_edge e) ⟶ B :=
  subprestackMap B _

/-- Sheaves that vanish on the members of an open cover vanish. -/
theorem isZero_of_isZero_pullback_openMap
    (hcov : ∀ x, IsField (pointRing (animatedAlgebras.piZero k) B.proj x) → ∃ i, x ∈ O i)
    (M : ColoursQCoh hm B) (hM : ∀ i, IsZero ((pullbackColourMap hm (openMap hO i)).obj M)) :
    IsZero M := by
  have hdet := fun Y : Prestack k => (qcoh_stable_cocomplete
    (isCoCartesianFibration_moduleFamilyProj k) exists_isPresentable_moduleCategory
    (fun R => isStableCategory_moduleCategory R) exists_adjunction_baseChange Y).2.2
  let L := underlyingToColours (qcohMonoidal hm B)
  have := isEquivalence_underlyingToColours (qcohMonoidal hm B)
  let e := L.objObjPreimageIso M
  obtain ⟨F, hF⟩ := Truncated.HomotopyCategory.mk_surjective (L.objPreimage M)
  suffices h : IsZero (L.objPreimage M) from
    (IsZero.of_full_of_faithful_of_isZero L.inv _
      (h.of_iso (L.asEquivalence.unitIso.app _).symm)).of_iso e.symm
  have hF' : ∀ i, IsZero (hoObj ((underlyingPullback (openMap hO i)).app _ F)) := fun i => by
    let U := subprestack B (P := O i) (fun _ _ e => (hO i).mem_of_edge e)
    let hQ := isSymMonFunctor_pullback hm (openMap hO i)
    let LU := underlyingToColours (qcohMonoidal hm U)
    have := isEquivalence_underlyingToColours (qcohMonoidal hm U)
    have h : IsZero (LU.obj ((HoCat.functor (underlyingFunctor (C := qcohMonoidal hm B)
        (D := qcohMonoidal hm U) hQ)).obj (L.objPreimage M))) :=
      ((hM i).of_iso ((pullbackColourMap hm (openMap hO i)).mapIso e)).of_iso
        ((underlyingToColoursIso (C := qcohMonoidal hm B) (D := qcohMonoidal hm U) hQ).app _).symm
    rw [← hF] at h
    exact IsZero.of_full_of_faithful_of_isZero LU _ h
  rw [← hF]
  refine (isZero_hoObj_iff_forall_homologyVanishes (isStableCategory_qcoh B) (hdet B) F).2
    fun y n => homologyVanishes_of_cover hO hcov F n ?_ y
  rintro z ⟨i, hz⟩
  let U := subprestack B (P := O i) (fun _ _ e => (hO i).mem_of_edge e)
  let o : (dgPoints U : SSet.{u + 1}) _⦋0⦌ :=
    ⟨(⟨z.1.1, (vertex_mem_fullSubcomplex_iff _).2 hz⟩, z.1.2), z.2⟩
  have hv : valueTuple U ((underlyingPullback (openMap hO i)).app _ F) o = valueTuple B F z :=
    valueTuple_pullback (openMap hO i) F o
  exact hv ▸ (isZero_hoObj_iff_forall_homologyVanishes (isStableCategory_qcoh U) (hdet U) _).1
    (hF' i) o n

/-- **Finitely many affine opens generate** if they contain the points with values in fields. -/
theorem isGenerating_openMap [Finite ι] (hB : HasAffineDiagonal B.proj)
    (hinit : ∀ i, ∃ c, IsStronglyInitial
      (X := (InfinityCat.fullSubcomplex B.points (O i) : SSet.{u + 1})) c)
    (hcov : ∀ x, IsField (pointRing (animatedAlgebras.piZero k) B.proj x) → ∃ i, x ∈ O i) :
    IsGenerating hm (openMap hO) := by
  have hT := isEquivalence_toAnimated k
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations B.property
  have hl : ∀ i, leftFibrations (Hom.points (openMap hO i)) := fun i =>
    leftFibrations_fullSubcomplex_ι (O i) fun _ _ e => (hO i).mem_of_edge e
  have ha : ∀ i, IsAffineMorphism (Hom.points (openMap hO i)) := fun i =>
    isAffineMorphism_fullSubcomplex_ι (isAffineMorphism_forget_points hT hB)
      (fun _ _ e => (hO i).mem_of_edge e) (hinit i).choose_spec
  have : ∀ i, Mono (Hom.points (openMap hO i)) := fun i =>
    inferInstanceAs (Mono (InfinityCat.fullSubcomplex B.points (O i)).ι)
  choose S adj hproj using fun i => exists_affineProjection hm (openMap hO i) (hl i) (ha i)
  have hS := fun i => (nonempty_fullyFaithful_of_mono (openMap hO i) (hl i) (ha i) (adj i)).some
  have := fun i => (hS i).full
  have := fun i => (hS i).faithful
  exact ⟨S, adj, fun i => preservesCoproducts_affinePushforward (hl i) (ha i) (adj i),
    fun Q _ _ hQ M => (generatesUnit_of_cover adj hproj
      (isZero_of_isZero_pullback_openMap hO hcov)).prop adj hproj Q hQ M⟩

end SatakeTheory

end
