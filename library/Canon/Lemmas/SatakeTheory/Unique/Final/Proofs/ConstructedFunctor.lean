import Mathlib.CategoryTheory.Sites.Sheafification
import Canon.Lemmas.SatakeTheory.Unique.Final.Proofs.TwistedUniqueness
import Canon.Lemmas.SatakeTheory.Unique.Final.ReflectedFunctors
import Canon.Lemmas.SatakeTheory.Unique.RegularObject.Proofs.FullRepresentations
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.FullValues
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.SatakeFactors

/-!
# Satake functors are unique up to a twist

Let one Satake functor be constructed from a rigid commutative functor of one label with values
the crystals of the Satake category.  Then any two Satake functors differ by a twist.

See more: Gaitsgory and Raskin, *Proof of the geometric Langlands conjecture I*, Section 1.5.

## Main results

* `SatakeTheory.exists_hasLineFactors_of_isSatakeMap`: the values of all Satake functors.
* `SatakeTheory.exists_twist_of_isSatakeMap`: **uniqueness up to a twist**.
-/

universe w u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  DerivedGeometry.Prestack InfinityCat LanglandsStatement SSet LanglandsSpectral LanglandsTheory
  FactorisationOperad SatakeTheory.OneLabel
open ClassicalLanglands hiding schemePrestack
open SSet.Truncated (HomotopyCategory)
open InfinityCat.SegalFibration (mapHo)
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory

attribute [local instance] CrystalPoint.smooth_of_fullSubcategory
  CrystalPoint.isSeparated_of_fullSubcategory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {hH : HopfAlgebra.IsReductive k H} {𝒜 : HalfFormAtlas X} {F₀ : AdjointForm k H}
  {hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))}
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {σ : MatrixRealisation k H}
  [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
  {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
    HoCrystals (CrystalPoint.schemePrestack Y.obj)}
  (hE₀ : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, Nonempty
    ((E Y).obj ((DerivedCategory.singleFunctor _ 0).obj (DModule.structureSheaf Y.obj)) ≅
      hoObj (Prestack.structureSheaf (CrystalPoint.schemePrestack Y.obj).deRham)))
  (hE : ∀ Y, IsCrystalComparison Y (E Y))
  (hloc : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory,
    (SmoothCrystals.fromKFlat Y.obj ⋙ DerivedCategory.Q).IsLocalization
      ((SmoothCrystals.qcQuasiIso Y.obj).inverseImage (SmoothCrystals.fromKFlat Y.obj)))
  (hpull : ∀ {Y Z : (smoothSeparatedFiniteType k).FullSubcategory} (f : Z ⟶ Y),
    Nonempty (transferKFlat f.hom ⋙ (SmoothCrystals.fromKFlat Z.obj ⋙ DerivedCategory.Q) ⋙ E Z ≅
      ((SmoothCrystals.fromKFlat Y.obj ⋙ DerivedCategory.Q) ⋙ E Y) ⋙
        (SSet.hoFunctor.map (Prestack.underlyingPullback
          ((Prestack.schemeDeRham k).map f.hom))).toFunctor))
  (hext : TakesExternalFunctors E) (hσ : IsSelfDual σ)
  (hdec : σ.IsSumOfIntersectionCohomologyAtLevels P)
  {L : LatticeCrystals σ (P := σ.IsSatakeModule P)
    (F := fun N => pushforwardDModule (σ.ambientInclusion N k))
    fun _ _ => LanglandsSatake.isSatakeModule_pushforward σ hH}
  (hLE : L.crystal = levelCrystal σ P E)
  [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))]
  (hq : IsCoCartesianFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X)))
  {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]
  [ConnectedSpace (PrimeSpectrum A)] {Pd : HopfAlgebra.BorelTorus k A (Module.Dual ℤ Λ)}
  {W : Prestack k} {η : classifyingPoints k A ⟶ W.obj} (hA : HopfAlgebra.IsReductive k A)
  (hη : IsClassifyingStack k A η)
  {F : OneLabelFunctor (FDComod.{u, u} k A) (indexFunctor (sheafFamily.proj
    (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X)))}
  {C : FDComod.{u, u} k A ⥤ σ.SatakeCategory P}
  (hC : ∀ l, P.IsDominant l → ∃ V, Simple V ∧ σ.IsIntersectionCohomologySystem P l (C.obj V))
  (hC₁ : σ.IsIntersectionCohomologySystem P 0 (C.obj (𝟙_ _)))
  (hF : F.toFunctor = C ⋙ L.toCrystals (.id (loopPrestack k H (Fin 2)).toBasedCategory) 0 1 k ⋙
    stepSheaf hH 𝒜 F₀ hL)
  (hFf : F.IsFullyFaithful) (hFe : F.IsExchanged) (hFR : F.IsRigid)
  [PreservesFiniteCoproducts F.toFiber]
  (hFl : ∀ V (c : k), F.toFunctor.map (c • 𝟙 V) = scalarMap _ fun _ => c)
  (h𝒬 : ∀ V, halfTwisted k H X (F.toFunctor.obj V))
  (hFJ : OneLabelFunctor.HasRigidJoins.{u} F (localStrata hL hH hq).realisation
    (halfTwisted k H X))
  {hP : HasTuples (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X)))} (hFu : F.KeepsUnitsIn (halfTwisted k H X) hP)
  {T S S' : representationFamily X W ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hT : HasSatakeValues P Pd η T)
  (hv : ∀ {V v}, IsGivenByRepresentation X η 0 (PowerRepresentation.ofComodule V) v →
    ∃ i : F.toFunctor.obj V ≅ (mapHo (T ≫ (automorphicFamily k H X).ι)).obj (HomotopyCategory.mk v),
      (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
        (automorphicPoints.toAlgebras k H X))).IsHomLift (𝟙 (steps 1)) i.hom)

include hE₀ hE hloc hpull hext hσ hdec hLE hq hA hη hC hC₁ hF hFf hFe hFR hFl hFu hT hv

/-- **The values of all Satake functors** on irreducible representations are those of a constructed
one, up to line bundles on the curve.  Maps with such values are fully faithful on representations,
so they are Satake functors. -/
theorem exists_hasLineFactors_of_isSatakeMap [InnerFibration (automorphicFamily.proj k H X)] :
    ∃ (R : OneLabelFunctor (FDComod.{u, u} k A) (indexFunctor (representationFamily.proj X W)))
      (G : OneLabelFunctor (FDComod.{u, u} k A) (LocalHecke.twistedIndex k H X)),
      (∀ V, ∃ v, R.toFunctor.obj V = HomotopyCategory.mk v ∧
        IsGivenByRepresentation X η 0 (PowerRepresentation.ofComodule V) v) ∧
      (∀ V, ∃ i : F.toFunctor.obj V ≅
          (mapHo (automorphicFamily k H X).ι).obj (G.toFunctor.obj V),
        (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
          (automorphicPoints.toAlgebras k H X))).IsHomLift (𝟙 (steps 1)) i.hom) ∧
      (∀ V, ∃ i : (mapHo (automorphicFamily k H X).ι).obj (G.toFunctor.obj V) ≅
          (stepSheaf hH 𝒜 F₀ hL).obj ((L.toCrystals
            (.id (loopPrestack k H (Fin 2)).toBasedCategory) 0 1 k).obj (C.obj V)),
        (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
          (automorphicPoints.toAlgebras k H X))).IsHomLift (𝟙 (steps 1)) i.hom) ∧
      ∀ {S}, HasSatakeValues P Pd η S → IsSatakeMap P Pd η S ∧ HasLineFactors hL R G S := by
  have hA₀ : IsCoCartesianFibration (automorphicFamily.proj k H X) :=
    isCoCartesianFibration_fullSubfamily hq (isPushforwardClosed_isHalfTwisted hH)
  have := quasicategory_of_innerFibration (automorphicFamily.proj k H X)
  have := quasicategory_localHeckeSheaves (X := X) hH
  have hr := isCoCartesianFibration_representationFamily X W
  have := hr.1
  have := quasicategory_of_innerFibration (representationFamily.proj X W)
  have hQ := hasTuples_automorphicFamily hH hA₀
  have hι := preservesValuesAndColimits_automorphicFamily_ι (X := X) hH
  obtain ⟨hI, hI'⟩ := OneLabel.full_faithful_fullSubcomplex_ι (LocalHecke.halfTwistedObjects k H X)
  have : (mapHo (automorphicFamily k H X).ι).Full := hI
  have : (mapHo (automorphicFamily k H X).ι).Faithful := hI'
  let J := indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))
  have hι' : mapHo (automorphicFamily k H X).ι ⋙ J = indexFunctor (automorphicFamily.proj k H X) :=
    (mapHomotopyCategory_comp_indexFunctor _ _).trans (congrArg indexFunctor hι.choose)
  obtain ⟨R, hRf, hRe, _, hRl, hR⟩ := exists_isFullyFaithful_representations hη hA X
  let G := imageFunctor hA₀ hQ R hT.1
  obtain ⟨e, he⟩ : ∃ e : F.toFunctor ≅ R.toFunctor ⋙ mapHo T ⋙ mapHo (automorphicFamily k H X).ι,
      ∀ V, J.IsHomLift (𝟙 (steps 1)) (e.hom.app V) := by
    obtain ⟨e, he, -⟩ := exists_iso_imageFunctor hq (preservesValuesAndColimits_comp hT.1 hι) hA hFf
      hFe hFR hFl hRe hRl (hasTuples_localHeckeSheaves hH) hT.2.1 fun V _ => by
        obtain ⟨v, hv', hv''⟩ := hR V
        exact hv' ▸ hv hv''
    exact InfinityCat.SegalFibration.mapHo_comp T (automorphicFamily k H X).ι ▸ ⟨e, he⟩
  have he' (V) : J.IsHomLift (𝟙 (steps 1)) (e.app V).inv :=
    have : J.IsHomLift (𝟙 (steps 1)) (e.app V).hom := he V
    IsHomLift.lift_id_inv J (steps 1) (e.app V)
  have hval (V) : ∃ i : (mapHo (automorphicFamily k H X).ι).obj (G.toFunctor.obj V) ≅
      (stepSheaf hH 𝒜 F₀ hL).obj ((L.toCrystals
        (.id (loopPrestack k H (Fin 2)).toBasedCategory) 0 1 k).obj (C.obj V)),
        J.IsHomLift (𝟙 (steps 1)) i.hom := by
    have h := congrArg (·.obj V) hF
    have := he' V
    have := IsHomLift.eqToHom_domain_lift_id (p := J) h (F.obj_toFunctor V)
    exact ⟨(e.app V).symm ≪≫ eqToIso h,
      IsHomLift.comp_of_lift_id J (steps 1) (e.app V).inv (eqToHom h)⟩
  have hGf : G.IsFullyFaithful := hFf.of_iso_comp hι' e he
  have hGu : G.KeepsUnits hQ := hFu.of_iso hι' hQ (keepsAt_of_preservesValuesAndColimits hA₀ hq hι)
    (fun y => (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 y.as.as.2) (e.app _) (he _)
  let I (V N) := (mapHo (automorphicFamily k H X).ι).obj (G.toFunctor.obj V) ≅
    (stepSheaf hH 𝒜 F₀ hL).obj ((L.toCrystals
      (.id (loopPrestack k H (Fin 2)).toBasedCategory) 0 1 k).obj N)
  have hV (l) (hl : P.IsDominant l) : ∃ V N, ∃ i : I V N, Simple V ∧
      σ.IsIntersectionCohomologySystem P l N ∧ J.IsHomLift (𝟙 (steps 1)) i.hom :=
    have ⟨V, hV, hV'⟩ := hC l hl
    have ⟨i, hi⟩ := hval V
    ⟨V, C.obj V, i, hV, hV', hi⟩
  have h₁ : ∃ N, ∃ i : I (𝟙_ _) N, σ.IsIntersectionCohomologySystem P 0 N ∧
      J.IsHomLift (𝟙 (steps 1)) i.hom :=
    have ⟨i, hi⟩ := hval (𝟙_ _)
    ⟨C.obj (𝟙_ _), i, hC₁, hi⟩
  have hc := isCocomplete_fibre_sheafFamily (leftFibrations_representationPoints X W)
  refine ⟨R, G, hR, fun V => ⟨e.app V, he V⟩, hval, fun hS => ⟨hS.isSatakeMap ?_,
    OpenWindow.hasLineFactors_satake hE₀ hE hloc hpull hext hσ hdec hLE hR hS hT hA₀ hA hη hRl hV h₁
      hc hr hGf hGu⟩⟩
  have h : (imageFunctor hA₀ hQ R hS.1).IsFullyFaithful := OpenWindow.isFullyFaithful_satake hE₀ hE
    hloc hpull hext hσ hdec hLE hR hS hT hA₀ hA hη hRl hV h₁ hc hr hGf hGu
  exact fun _ _ _ _ => bijective_map_of_isGivenByRepresentation hη hRf hR h

include h𝒬 hFJ

/-- **Satake functors are unique up to a twist** by a local system of the centre, if one of them is
constructed from a functor of one label. -/
theorem exists_twist_of_isSatakeMap (hS : IsSatakeMap P Pd η S) (hS' : IsSatakeMap P Pd η S') :
    ∃ (Hz : Type u) (_ : CommRing Hz) (_ : HopfAlgebra k Hz) (i : A →ₐc[k] Hz)
      (hi : IsCentreInclusion i) (BZ : Prestack k) (ηZ : classifyingPoints k Hz ⟶ BZ.obj)
      (_ : IsClassifyingStack k Hz ηZ)
      (m : Over.mk (pullback.fst W.proj BZ.proj ≫ W.proj) ⟶ W.obj)
      (_ : IsCentralAction η ηZ hi m) (τ : LanglandsStatement.schemeDeRham X ⟶ BZ),
      AreNaturallyEquivalentOver (automorphicFamily.proj k H X) S'
        (representationFamily.twist X m τ ≫ S) := by
  have hA₀ : IsCoCartesianFibration (automorphicFamily.proj k H X) :=
    isCoCartesianFibration_fullSubfamily hq (isPushforwardClosed_isHalfTwisted hH)
  have := hA₀.1
  obtain ⟨R, G, hR, hG, -, key⟩ := exists_hasLineFactors_of_isSatakeMap hE₀ hE hloc hpull hext hσ
    hdec hLE hq hA hη hC hC₁ hF hFf hFe hFR hFl hFu hT hv
  exact exists_twist_of_hasLineFactors hL hH hq (G := G) hA hη hFf hFe hFR hFl h𝒬 hFJ hR
    (fun V _ => hG V) hS.1 hS.2.1 hS'.1 hS'.2.1 (key hS.hasSatakeValues).2
      (key hS'.hasSatakeValues).2

end SatakeTheory

end
