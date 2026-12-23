import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ConstructedSatake
import Canon.Lemmas.SatakeTheory.Existence.Assembly.Proofs.SatakeEquivalence
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.LocalColour
import Canon.Lemmas.SatakeTheory.Tori.Scalars.Automorphic.Proofs.FibreColimits
import Canon.Lemmas.SatakeTheory.Unique.Final.OneLabelIsos
import Canon.Lemmas.SatakeTheory.Unique.Final.Proofs.ImageFunctors
import Canon.Lemmas.SatakeTheory.Unique.Final.ReflectedFunctors
import Canon.Lemmas.SatakeTheory.Unique.Final.SimpleValues
import Canon.Lemmas.SatakeTheory.Unique.Representations.Proofs.KeptScalars
import Canon.Lemmas.SatakeTheory.Unique.Representations.Proofs.Sums
import Canon.Lemmas.SatakeTheory.Unique.Scalars.TupleScalars
import Canon.Lemmas.SatakeTheory.Unique.Twist

/-!
# Satake functors differ by lines on the curve

The value of a Satake functor at a representation is a half-twisted crystal on chains of two bundles
on the disc at a point of the curve, the kernel of a Hecke functor.  The kernel of an irreducible
representation under any Satake functor is the one under a Satake functor constructed from the
Satake category times a line bundle with connection on the curve.

See more: Gaitsgory and Raskin, *Proof of the geometric Langlands conjecture I*, Section 1.5.

## Main definitions and results

* `SatakeTheory.MainEquivalence.IsKernelUpTo`, `SatakeTheory.MainEquivalence.IsKernelUpToLine`: the
  kernels of a Satake functor, and kernels that are known up to a line on the curve.
* `SatakeTheory.MainEquivalence.sheafClass_discSheaf`: the kernel as a crystal on chains of one step.
* `SatakeTheory.MainEquivalence.exists_representationLabels`: representations as sheaves.
* `SatakeTheory.MainEquivalence.ConstructedSatake.exists_iso_comp`: the values of a constructed Satake
  functor, naturally in the representation.
* `SatakeTheory.MainEquivalence.ConstructedSatake.exists_lines`, with
  `ConstructedSatake.isKernelUpToLine`: Satake functors differ by lines, which multiply.
-/

universe w u

open CategoryTheory AlgebraicGeometry Simplicial Limits MonoidalCategory DerivedGeometry
  DerivedGeometry.Prestack InfinityCat LanglandsStatement SSet LanglandsSpectral LanglandsTheory
  FactorisationOperad SatakeTheory.OneLabel SatakeTheory.LocalHecke SatakeTheory.Tori
open ClassicalLanglands hiding schemePrestack
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open LanglandsStatement.FactorisationOperation (identity)
open SSet.Truncated (HomotopyCategory)
open InfinityCat.SegalFibration (mapHo)
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory.MainEquivalence

section Kernels

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))

section

variable {A : Type u} [CommRing A] [HopfAlgebra k A]
  {W : Prestack k} (η : classifyingPoints k A ⟶ W.obj)
  (S : representationFamily X W ⟶ (automorphicFamily k H X : SSet.{u + 1}))

/-- The **kernel** of a representation `V` under a map `S` of families is the product of `J` with a
crystal `l` on the curve: this is the sheaf on discs of the value of `S` at `V`. -/
def IsKernelUpTo (V : FDComod.{u, u} k A) (l : SheafClasses (LanglandsStatement.schemeDeRham X))
    (J : HoCrystals (localFibre hL (identity (heckeColour.{u} 0)))) : Prop :=
  ∀ v, IsGivenByRepresentation X η 0 (PowerRepresentation.ofComodule V) v →
    ∀ v₀ (hv₀ : IsCorrespondenceSection (pullback.fst (automorphicPoints.toAlgebras k H X)
        (toAnimated k) ≫ automorphicPoints.toOperation k H X)
      (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
      (colourChain.{u} 0) v₀), (S.app _ v).1 = ⟨_, v₀, hv₀⟩ →
        sheafClass (discSheaf hL hv₀) =
          pullbackClass (deRhamMap (stepPoint hL)) l * sheafClass J.as.as

/-- The **kernel** of a representation `V` under a map `S` of families is `J` **up to a line**: it
is the product of `J` with a line bundle with connection on the curve. -/
def IsKernelUpToLine (V : FDComod.{u, u} k A)
    (J : HoCrystals (localFibre hL (identity (heckeColour.{u} 0)))) : Prop :=
  ∃ l : (QCoh (LanglandsStatement.schemeDeRham X) : SSet.{u + 1}) _⦋0⦌,
    IsLineBundle (LanglandsStatement.schemeDeRham X) l ∧ IsKernelUpTo hL η S V (sheafClass l) J

end

variable [InnerFibration (automorphicFamily.proj k H X)]
  {v₀ : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X) (colourChain.{u} 0) ⟶ moduleFamily k}
  (hv₀ : IsCorrespondenceSection
    (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X)
    (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
    (colourChain.{u} 0) v₀)

/-- **The sheaf of a colour on discs** is the crystal of the half-twisted sheaf on the chains of one
step. -/
theorem sheafClass_discSheaf {M : (automorphicFamily k H X : SSet.{u + 1}) _⦋0⦌}
    (hM : M.1 = ⟨_, v₀, hv₀⟩)
    (h : (twistedIndex k H X).obj (HomotopyCategory.mk M) = steps 1) :
    sheafClass (discSheaf hL hv₀) = sheafClass ((stepCrystals hL).obj ⟨_, h⟩).as.as := by
  have : InnerFibration (fullPartProj (ω := automorphicPoints.toOperation k H X)
      (a := automorphicPoints.toAlgebras k H X) (halfTwistedObjects k H X)) :=
    ‹InnerFibration (automorphicFamily.proj k H X)›
  have e := objectClass_section (P := halfTwistedObjects k H X)
    (leftFibrations_localPoints hL) isClosedUnderEquivalences_isHalfTwisted hv₀ (M := M) hM h
    (alone (heckeColour.{u} 0))
  have e' := sheafClass_fibreSheaf_positionPart (hlift := exists_isHomLift_of_leftFibrations hL)
    (hfac := existsUnique_factor_of_leftFibrations hL) (isPullback_localChains k H X)
    (leftFibrations_localPoints hL) hv₀ (alone (heckeColour.{u} 0)) (leaves_singlePart _)
  have h' : HeckeAction.fibreSheaf (hlift := exists_isHomLift_of_leftFibrations hL)
      (hfac := existsUnique_factor_of_leftFibrations hL) (isPullback_localChains k H X)
      (leftFibrations_localPoints hL) hv₀ (colourPart.{u} 0) (leaves_singlePart _) =
        discSheaf hL hv₀ :=
    HeckeAction.sheaf_ext ((Hecke.sectionMap_pulledSheaf hv₀ _ _ _ _).trans
      (sectionMap_discSheaf hL hv₀).symm)
  have s := sheafClass_stepCrystals hL ⟨HomotopyCategory.mk M, h⟩
  refine (congrArg sheafClass h'.symm).trans ?_
  refine Eq.trans ?_ s.symm
  refine e'.trans ?_
  exact congrArg (pullbackClass _) e.symm

end Kernels

section Representations

variable {k A : Type u} [Field k] [CharZero k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] (X : Over (Spec (CommRingCat.of k))) {W : Prestack k}
  {η : classifyingPoints k A ⟶ W.obj}

/-- **Representations as sheaves over one label** on the spaces of bundles, monoidally,
commutatively and linearly. -/
theorem exists_representationLabels (hη : IsClassifyingStack k A η) :
    ∃ R : OneLabelFunctor (FDComod.{u, u} k A) (indexFunctor (representationFamily.proj X W)),
      R.IsExchanged ∧ PreservesFiniteCoproducts R.toFiber ∧
        (∀ V (c : k), R.toFunctor.map (c • 𝟙 V) = scalarMap _ fun _ => c) ∧ ∀ V, ∃ v,
          R.toFunctor.obj V = HomotopyCategory.mk v ∧
            IsGivenByRepresentation X η 0 (PowerRepresentation.ofComodule V) v := by
  obtain ⟨_, -, _, hG, hg, hGe, -, hGs, hE⟩ := exists_representationSections hη
  exact ⟨representationFunctor X hg, isExchanged_representationFunctor X hg,
    preservesFiniteCoproducts_representationFunctor X hG.1 hGe hg,
    representationFunctor_map_smul X hGs hg,
    fun V => exists_isGivenBy_representationFunctor X hg V (hE V)⟩

/-- **The inclusion of half-twisted sheaves** preserves values and colimits. -/
theorem preservesValuesAndColimits_automorphicInclusion {H : Type u} [IsAlgClosed k] [CommRing H]
    [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    (hH : HopfAlgebra.IsReductive k H) :
    PreservesValuesAndColimits (automorphicFamily.proj k H X) (localProjection k H X)
      (automorphicFamily k H X).ι := by
  have hq := isCoCartesianFibration_localHeckeSheaves (X := X) hH
  have hc := isPushforwardClosed_isHalfTwisted (X := X) hH
  exact ⟨rfl, fun e he => (isCoCartesianEdge_iff_isLocallyCoCartesianEdge hq _).1
    (isCoCartesianEdge_of_fullSubfamily hq hc ((isCoCartesianEdge_iff_isLocallyCoCartesianEdge
      (isCoCartesianFibration_fullSubfamily hq hc) _).2 he)),
    preservesSmallColimits_automorphicFamily_ι hH⟩

end Representations

namespace ConstructedSatake

attribute [local instance] CrystalPoint.smooth_of_fullSubcategory
  CrystalPoint.isSeparated_of_fullSubcategory

variable {k H A : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [CommRing A] [HopfAlgebra k A]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {hH : HopfAlgebra.IsReductive k H} {𝒜 : HalfFormAtlas X} {F₀ : AdjointForm k H}
  {hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))}
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
  {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
    HoCrystals (CrystalPoint.schemePrestack Y.obj)}
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k A (Module.Dual ℤ Λ)}
  {W : Prestack k} {η : classifyingPoints k A ⟶ W.obj}
  [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))]
  (T : ConstructedSatake hH 𝒜 F₀ hL E P Pd η)

variable {R : OneLabelFunctor (FDComod.{u, u} k A) (indexFunctor (representationFamily.proj X W))}

variable [Algebra.FiniteType k A] [ConnectedSpace (PrimeSpectrum A)]
  (hA : HopfAlgebra.IsReductive k A) (hRe : R.IsExchanged) [PreservesFiniteCoproducts R.toFiber]
  (hRl : ∀ V (c : k), R.toFunctor.map (c • 𝟙 V) = scalarMap _ fun _ => c)
  (hR : ∀ V, ∃ v, R.toFunctor.obj V = HomotopyCategory.mk v ∧
    IsGivenByRepresentation X η 0 (PowerRepresentation.ofComodule V) v)

include hA hRe hRl hR

/-- **The values of a constructed Satake functor**, naturally in the representation. -/
theorem exists_iso_comp :
    ∃ e : T.functor.toFunctor ≅ R.toFunctor ⋙ mapHo T.map ⋙ mapHo (automorphicFamily k H X).ι,
      ∀ V, (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
        (automorphicPoints.toAlgebras k H X))).IsHomLift (𝟙 (steps 1)) (e.hom.app V) := by
  have hq := isCoCartesianFibration_localHeckeSheaves (X := X) hH
  have := quasicategory_localHeckeSheaves (X := X) hH
  have hr := isCoCartesianFibration_representationFamily X W
  have := hr.1
  have := quasicategory_of_innerFibration (representationFamily.proj X W)
  have hQ := hasTuples_localHeckeSheaves (X := X) hH
  have hΦ := preservesValuesAndColimits_comp T.isSatakeMap.1
    (preservesValuesAndColimits_automorphicInclusion (X := X) hH)
  have hk := keepsAt_of_preservesValuesAndColimits hr hq hΦ
  have := preservesFiniteCoproducts_imageFunctor hq hQ hΦ (F := R)
  have := T.preservesFiniteCoproducts
  obtain ⟨e, he, -⟩ := OneLabelFunctor.exists_iso_of_isRigid (G := imageFunctor hq hQ R hΦ) hA hQ
    T.isFullyFaithful T.isExchanged T.isRigid (hRe.map _ hk _ hQ)
    (fun c V V' x hx => by
      have h : (imageFunctor hq hQ R hΦ).toFunctor.map (c • 𝟙 V') = scalarMap _ fun _ => c :=
        (congrArg (mapHo (T.map ≫ (automorphicFamily k H X).ι)).map (hRl V' c)).trans
          (map_scalarMap _ _ _ hQ hΦ.choose hk T.isSatakeMap.2.1 (R.obj_toFunctor V') c)
      rw [T.map_smul, h]
      have : (indexFunctor (correspondenceFamily.proj (π := toFinPtd)
        (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫ _) (pullback.snd _ _)
          (moduleFamilyProj k))).IsHomLift (𝟙 (steps 1)) x := hx
      exact scalarMap_comp_of_isHomLift (𝟙 (steps 1)) x (s := fun _ => c) (t := fun _ => c)
        fun j => (congrArg (fun f => pushScalars f _ j) (positionMap_id _ _)).trans
          (congrFun (pushScalars_some _) j))
    fun V _ => by
      obtain ⟨v, hv, hv'⟩ := hR V
      obtain ⟨i, hi⟩ : ∃ i : T.functor.toFunctor.obj V ≅
          (mapHo (T.map ≫ (automorphicFamily k H X).ι)).obj (R.toFunctor.obj V),
            (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
              (automorphicPoints.toAlgebras k H X))).IsHomLift (𝟙 (steps 1)) i.hom :=
        hv ▸ T.exists_iso hv'
      exact ⟨⟨⟨i.hom, hi⟩, ⟨i.inv, IsHomLift.lift_id_inv _ (steps 1) i⟩,
        Subtype.ext i.hom_inv_id, Subtype.ext i.inv_hom_id⟩⟩
  exact InfinityCat.SegalFibration.mapHo_comp T.map (automorphicFamily k H X).ι ▸ ⟨e, he⟩

/-- They are the half-twisted sheaves of the systems. -/
theorem exists_iso_stepSheaf (V : FDComod.{u, u} k A) :
    ∃ i : (mapHo (automorphicFamily k H X).ι).obj ((mapHo T.map).obj (R.toFunctor.obj V)) ≅
        (stepSheaf hH 𝒜 F₀ hL).obj ((T.crystals.toCrystals
          (.id (loopPrestack k H (Fin 2)).toBasedCategory) 0 1 k).obj (T.system.obj V)),
      (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
        (automorphicPoints.toAlgebras k H X))).IsHomLift (𝟙 (steps 1)) i.hom := by
  let J := indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))
  obtain ⟨e, he⟩ := T.exists_iso_comp hA hRe hRl hR
  have h := congrArg (·.obj V) T.toFunctor_eq
  have : J.IsHomLift (𝟙 (steps 1)) (e.app V).hom := he V
  have := IsHomLift.lift_id_inv J (steps 1) (e.app V)
  have := IsHomLift.eqToHom_domain_lift_id (p := J) h (T.functor.obj_toFunctor V)
  exact ⟨(e.app V).symm ≪≫ eqToIso h,
    IsHomLift.comp_of_lift_id J (steps 1) (e.app V).inv (eqToHom h)⟩

section Kernel

variable [InnerFibration (automorphicFamily.proj k H X)]
  [Quasicategory (automorphicFamily k H X : SSet.{u + 1})]
  (hA₀ : IsCoCartesianFibration (automorphicFamily.proj k H X))
  (hQ : HasTuples (indexFunctor (automorphicFamily.proj k H X)))
  {S : representationFamily X W ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {l : SheafClasses (LanglandsStatement.schemeDeRham X)} {V : FDComod.{u, u} k A}

/-- **Kernels are known from the classes of values**: if the value at `V` is that of a constructed
Satake functor times a crystal on the curve, the kernel is the half-twisted crystal of the system of
`V` times this crystal. -/
theorem hasKernel (hη : IsClassifyingStack k A η)
    (hS : S ≫ automorphicFamily.proj k H X = representationFamily.proj X W)
    (hl : ∀ v, R.toFunctor.obj V = HomotopyCategory.mk v →
      IsGivenByRepresentation X η 0 (PowerRepresentation.ofComodule V) v → ∀ hy,
        crystalClass hL (y := HomotopyCategory.mk (S.app _ v)) hy (alone _) =
          pullbackClass (kindCurve hL true) l *
            (imageFunctor hA₀ hQ R T.isSatakeMap.1).valueClass hL V) :
    IsKernelUpTo hL η S V l ((rootedCrystals hH 𝒜 F₀ hasOneLabel_identity hL startEnd).obj
      ((T.crystals.toCrystals (.id (loopPrestack k H (Fin 2)).toBasedCategory) 0 1 k).obj
        (T.system.obj V))) := by
  intro v hv' v₀ hv₀ hv₁
  have h : (twistedIndex k H X).obj (HomotopyCategory.mk (S.app _ v)) = steps 1 :=
    congrArg (fun z => z.1.obj 0) hv₁
  obtain ⟨w, hw, hw'⟩ := hR V
  obtain ⟨a, ha⟩ := exists_iso_of_isGivenByRepresentation hη hv' hw'
  obtain ⟨i, hi⟩ := T.exists_iso_stepSheaf hA hRe hRl hR V
  let G := imageFunctor hA₀ hQ R T.isSatakeMap.1
  obtain ⟨j⟩ := OpenWindow.nonempty_stepCrystals_iso ⟨_, G.obj_eq V⟩ i hi
  let b := (mapHo S).mapIso a
  have hb : (twistedIndex k H X).IsHomLift (𝟙 (steps 1)) b.hom :=
    Hecke.isHomLift_map ((mapHomotopyCategory_comp_indexFunctor _ _).trans
      (congrArg indexFunctor hS)) ha
  have hb' := IsHomLift.lift_id_inv (twistedIndex k H X) (steps 1) b
  have hz := IsHomLift.codomain_eq (twistedIndex k H X) (𝟙 (steps 1)) b.hom
  let y : (twistedIndex k H X).Fiber (steps 1) := ⟨HomotopyCategory.mk (S.app _ v), h⟩
  let z : (twistedIndex k H X).Fiber (steps 1) := ⟨HomotopyCategory.mk (S.app _ w), hz⟩
  let c : y ≅ z := ⟨⟨b.hom, hb⟩, ⟨b.inv, hb'⟩, Subtype.ext b.hom_inv_id,
    Subtype.ext b.inv_hom_id⟩
  have h₂ := (sheafClass_eq_iff.2 ⟨(stepCrystals hL).mapIso c⟩).trans
    ((stepClass_eq_mul_iff hL (y := z) (z := ⟨_, G.obj_eq V⟩)).1 (hl w hw hw' _))
  exact ((sheafClass_discSheaf hL hv₀ hv₁ h).trans h₂).trans
    (congrArg (_ * ·) (sheafClass_eq_iff.2 ⟨j⟩))

end Kernel

variable [Algebra.FinitePresentation k H]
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
  (hext : TakesExternalFunctors E) (hη : IsClassifyingStack k A η)
  [InnerFibration (automorphicFamily.proj k H X)]
  {S : representationFamily X W ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : IsSatakeMap P Pd η S)

include hE₀ hE hloc hpull hext hη hS

/-- **Satake functors have line factors** over a constructed one. -/
theorem hasLineFactors [Quasicategory (automorphicFamily k H X : SSet.{u + 1})]
    (hA₀ : IsCoCartesianFibration (automorphicFamily.proj k H X))
    (hQ : HasTuples (indexFunctor (automorphicFamily.proj k H X))) :
    HasLineFactors hL R (imageFunctor hA₀ hQ R T.isSatakeMap.1) S := by
  have hq := isCoCartesianFibration_localHeckeSheaves (X := X) hH
  have := quasicategory_localHeckeSheaves (X := X) hH
  have hr := isCoCartesianFibration_representationFamily X W
  have := hr.1
  have := quasicategory_of_innerFibration (representationFamily.proj X W)
  have hι := preservesValuesAndColimits_automorphicInclusion (X := X) hH
  obtain ⟨hI, hI'⟩ := OneLabel.full_faithful_fullSubcomplex_ι (LocalHecke.halfTwistedObjects k H X)
  have : (mapHo (automorphicFamily k H X).ι).Full := hI
  have : (mapHo (automorphicFamily k H X).ι).Faithful := hI'
  have hι' : mapHo (automorphicFamily k H X).ι ⋙ indexFunctor (sheafFamily.proj
      (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X)) =
        indexFunctor (automorphicFamily.proj k H X) :=
    (mapHomotopyCategory_comp_indexFunctor _ _).trans (congrArg indexFunctor hι.choose)
  obtain ⟨e, he⟩ := T.exists_iso_comp hA hRe hRl hR
  have := T.isEquivalence
  exact OpenWindow.hasLineFactors_satake hE₀ hE hloc hpull hext T.isSelfDual T.isSum T.crystal_eq hR
    hS.hasSatakeValues T.isSatakeMap.hasSatakeValues hA₀ hA hη hRl
    (fun l hl =>
      have ⟨V, hV, hV'⟩ := exists_simple_isIntersectionCohomologySystem hH T.system hl
      have ⟨i, hi⟩ := T.exists_iso_stepSheaf hA hRe hRl hR V
      ⟨V, T.system.obj V, i, hV, hV', hi⟩)
    (have ⟨i, hi⟩ := T.exists_iso_stepSheaf hA hRe hRl hR (𝟙_ _)
     ⟨T.system.obj (𝟙_ _), i, T.isIntersectionCohomologySystem 0 _ inferInstance
       (isHighestWeight_zero FDComod.finrank_tensorUnit fun _ => rfl), hi⟩)
    (isCocomplete_fibre_sheafFamily (leftFibrations_representationPoints X W)) hr
    (T.isFullyFaithful.of_iso_comp hι' e he)
    ((T.keepsUnitsIn (hasTuples_localHeckeSheaves hH)).of_iso hι' hQ
      (keepsAt_of_preservesValuesAndColimits hA₀ hq hι)
      (fun y => (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 y.as.as.2) (e.app _) (he _))

omit hRe hRl hR [PreservesFiniteCoproducts R.toFiber]

/-- **The kernels of irreducible representations** under a Satake functor are the half-twisted
crystals of their systems times line bundles on the curve, which multiply. -/
theorem exists_lines :
    ∃ l : FDComod.{u, u} k A → (connectiveClasses (LanglandsStatement.schemeDeRham X))ˣ,
      (∀ U V W : FDComod.{u, u} k A, Simple U → Simple V → Simple W → ∀ f : U ⟶ V ⊗ W, f ≠ 0 →
        l U = l V * l W) ∧
      ∀ V, Simple V → IsKernelUpTo hL η S V (l V).val.1
        ((rootedCrystals hH 𝒜 F₀ hasOneLabel_identity hL startEnd).obj
          ((T.crystals.toCrystals (.id (loopPrestack k H (Fin 2)).toBasedCategory) 0 1 k).obj
            (T.system.obj V))) := by
  have hA₀ : IsCoCartesianFibration (automorphicFamily.proj k H X) :=
    isCoCartesianFibration_fullSubfamily (isCoCartesianFibration_localHeckeSheaves hH)
      (isPushforwardClosed_isHalfTwisted hH)
  have := quasicategory_of_innerFibration (automorphicFamily.proj k H X)
  have hQ := hasTuples_automorphicFamily hH hA₀
  obtain ⟨R, hRe, _, hRl, hR⟩ := exists_representationLabels X hη
  obtain ⟨l, hm, hl⟩ := T.hasLineFactors hA hRe hRl hR hE₀ hE hloc hpull hext hη hS hA₀ hQ
  exact ⟨l, hm, fun V hV => T.hasKernel hA hRe hRl hR hA₀ hQ hη hS.1.choose
    fun v hv _ => hl V hV v hv⟩

/-- **The kernel of an irreducible representation** under a Satake functor is the half-twisted
crystal of its system, up to a line on the curve. -/
theorem isKernelUpToLine {V : FDComod.{u, u} k A} (hV : Simple V) :
    IsKernelUpToLine hL η S V ((rootedCrystals hH 𝒜 F₀ hasOneLabel_identity hL startEnd).obj
      ((T.crystals.toCrystals (.id (loopPrestack k H (Fin 2)).toBasedCategory) 0 1 k).obj
        (T.system.obj V))) := by
  obtain ⟨l, -, hl⟩ := T.exists_lines hA hE₀ hE hloc hpull hext hη hS
  obtain ⟨M, hM, hM'⟩ := (l V).val.2
  obtain ⟨N, hN, hN'⟩ := (l V).inv.2
  have h : (l V).val.1 * (l V).inv.1 = 1 := congrArg Subtype.val (l V).val_inv
  exact ⟨M, isLineBundle_iff_sheafClass.2 ⟨hM, N, hN, hM' ▸ hN' ▸ h⟩, hM' ▸ hl V hV⟩

end ConstructedSatake

end SatakeTheory.MainEquivalence

end
