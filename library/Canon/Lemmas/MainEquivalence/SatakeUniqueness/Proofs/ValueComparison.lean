import Canon.Lemmas.MainEquivalence.Hecke.Proofs.SatakeLines
import Canon.Lemmas.MainEquivalence.SatakeUniqueness.Proofs.InducedTransport
import Canon.Lemmas.SatakeTheory.Existence.Duals.RigidCoproducts
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.RestrictedSums
import Canon.Lemmas.SatakeTheory.Tori.Scalars.Proofs.RepresentationPieces
import Canon.Lemmas.SatakeTheory.Unique.Final.Proofs.RepresentationComparison
import Canon.Lemmas.SatakeTheory.Unique.Generation.Proofs.CobarLimits
import Canon.Lemmas.SatakeTheory.Unique.Proofs.EquivalentModules
import Canon.Lemmas.SatakeTheory.Unique.Proofs.TrivialAdjunction
import Canon.Lemmas.SatakeTheory.Unique.RegularObject.Proofs.InducedRegular
import Canon.Lemmas.SatakeTheory.Unique.RegularObject.Proofs.OneLabelPush
import Canon.Lemmas.SatakeTheory.Unique.Representations.Proofs.TrivialValues
import Canon.Lemmas.SatakeTheory.Unique.TrivialPush.Proofs.SectionPush

/-!
# Maps out of the families of representations

Let a Satake functor be constructed from the Satake category.  Two maps from the family of
representations to the crystals on the local Hecke spaces that preserve values and colimits are
naturally equivalent if both are the identity on tuples and have the values of this functor on
irreducible representations.

See more: Gaitsgory and Raskin, *Proof of the geometric Langlands conjecture I*, Section 1.5.

## Main results

* `SatakeTheory.MainEquivalence.ConstructedSatake.exists_isRigid`: rigid classes with the joins of
  values.
* `SatakeTheory.MainEquivalence.ConstructedSatake.exists_iso_imageFunctor`: values are known from
  those on irreducible representations.
* `SatakeTheory.MainEquivalence.ConstructedSatake.areNaturallyEquivalentOver_of_values`
-/

universe w u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat LanglandsStatement SSet LanglandsSpectral LanglandsTheory FactorisationOperad
  InfinityCat.vertArrows SatakeTheory.OneLabel
open SSet.Truncated (HomotopyCategory)
open InfinityCat.SegalFibration (mapHo)
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory.MainEquivalence.ConstructedSatake

attribute [local instance] CrystalPoint.smooth_of_fullSubcategory
  CrystalPoint.isSeparated_of_fullSubcategory preservesFiniteCoproducts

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
  (hq : IsCoCartesianFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X)))

/-- The values are half-twisted. -/
theorem halfTwisted_obj (V : FDComod.{u, u} k A) :
    halfTwisted k H X (T.functor.toFunctor.obj V) :=
  congrArg (fun S => S.obj V) T.toFunctor_eq ▸ halfTwisted_stepSheaf hH 𝒜 F₀ hL _

/-- **Rigid classes** with the coproducts of joins of values. -/
theorem exists_isRigid :
    ∃ 𝒥 𝒩 : ∀ Y, ObjectProperty (StableHomotopy (isStableCategory_fibreQCat
        (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X) Y)),
      (localStrata hL hH hq).stratification.IsRigid 𝒥 𝒩 ∧
      (∀ {Y J}, T.functor.IsCoproductOfJoins.{u} (localStrata hL hH hq).realisation J → 𝒥 Y J) ∧
      ∀ {Y N}, (∀ {U : FactorisationOperad.{u + 1}} {r : Y ⟶ U}, IsUnaryMap r →
        (∃ c, IsSeparateAt U c) → T.functor.IsCoproductOfJoins.{u}
          (localStrata hL hH hq).realisation ((sheafTransport hq r).obj N)) → 𝒩 Y N := by
  obtain ⟨𝒥, 𝒩, -, h, -, h𝒥, h𝒩⟩ := OneLabelFunctor.HasRigidJoins.exists_isRigid
    (M := (localStrata hL hH hq).realisation) (isTupleClass_halfTwisted hH) T.halfTwisted_obj
    (isStrataClass_halfTwisted hH hq)
    (fun {Y _ _ _} hc h => halfTwisted_of_isColimit_cofan hH Y hc h) (T.hasRigidJoins hq)
    fun {Y d g} hg Λ => by
      obtain ⟨a, R, C, h, -⟩ := hg.exists_restrictsTo (s := (0 : Fin 1))
        fun _ => Subsingleton.elim (α := Fin 1) _ _
      exact preservesCoproducts_sheafTransport (localLabelledSpace hL hH) hq h Λ
  exact ⟨𝒥, 𝒩, h, h𝒥, h𝒩⟩

variable [Algebra.FiniteType k A] [ConnectedSpace (PrimeSpectrum A)]
  {R : OneLabelFunctor (FDComod.{u, u} k A) (indexFunctor (representationFamily.proj X W))}
  {Φ : representationFamily X W ⟶ localHeckeSheaves k H X}
  (hΦ : PreservesValuesAndColimits (representationFamily.proj X W) (sheafFamily.proj _ _) Φ)

/-- **The values of maps of families** are known from irreducible representations. -/
theorem exists_iso_imageFunctor (hA : HopfAlgebra.IsReductive k A) (hRe : R.IsExchanged)
    [PreservesFiniteCoproducts R.toFiber]
    (hRl : ∀ V (c : k), R.toFunctor.map (c • 𝟙 V) = scalarMap _ fun _ => c)
    (hQ : HasTuples (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X))))
    [Quasicategory (localHeckeSheaves k H X)]
    (hΦt : representationPullback X W ≫ Φ = automorphicPullback H X)
    (hs : ∀ V : FDComod.{u, u} k A, Simple V →
      ∃ i : T.functor.toFunctor.obj V ≅ (mapHo Φ).obj (R.toFunctor.obj V),
        (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
          (automorphicPoints.toAlgebras k H X))).IsHomLift (𝟙 (steps 1)) i.hom) :
    ∃ e : T.functor.toFunctor ≅ (imageFunctor hq hQ R hΦ).toFunctor,
      (∀ V, (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
          (automorphicPoints.toAlgebras k H X))).IsHomLift (𝟙 (steps 1)) (e.hom.app V)) ∧
      ∀ (V V' : FDComod.{u, u} k A) (h : T.functor.pair V V' ⟶ (imageFunctor hq hQ R hΦ).pair V V')
        [(indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
          (automorphicPoints.toAlgebras k H X))).IsHomLift (𝟙 (steps 2)) h],
        h ≫ (imageFunctor hq hQ R hΦ).fst V V' = T.functor.fst V V' ≫ e.hom.app V →
          h ≫ (imageFunctor hq hQ R hΦ).snd V V' = T.functor.snd V V' ≫ e.hom.app V' →
            h ≫ (imageFunctor hq hQ R hΦ).mul V V' = T.functor.mul V V' ≫ e.hom.app (V ⊗ V') := by
  have hr := isCoCartesianFibration_representationFamily X W
  have := hr.1
  have := quasicategory_of_innerFibration (representationFamily.proj X W)
  have := preservesFiniteCoproducts_imageFunctor hq hQ hΦ (F := R)
  have hk := keepsAt_of_preservesValuesAndColimits hr hq hΦ
  refine OneLabelFunctor.exists_iso_of_isRigid hA hQ T.isFullyFaithful T.isExchanged T.isRigid
    (hRe.map _ hk _ hQ) (fun c V V' x hx => ?_) fun V hV => ?_
  · have h : (imageFunctor hq hQ R hΦ).toFunctor.map (c • 𝟙 V') = scalarMap _ fun _ => c :=
      (congrArg (mapHo Φ).map (hRl V' c)).trans
        (map_scalarMap _ _ _ hQ hΦ.choose hk hΦt (R.obj_toFunctor V') c)
    rw [T.map_smul, h]
    have : (indexFunctor (correspondenceFamily.proj (π := toFinPtd)
      (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫ _) (pullback.snd _ _)
        (moduleFamilyProj k))).IsHomLift (𝟙 (steps 1)) x := hx
    exact scalarMap_comp_of_isHomLift (𝟙 (steps 1)) x (s := fun _ => c) (t := fun _ => c) fun j =>
      (congrArg (fun f => pushScalars f _ j) (positionMap_id _ _)).trans
        (congrFun (pushScalars_some _) j)
  · obtain ⟨i, hi⟩ := hs V hV
    exact ⟨⟨⟨i.hom, hi⟩, ⟨i.inv, IsHomLift.lift_id_inv _ (steps 1) i⟩, Subtype.ext i.hom_inv_id,
      Subtype.ext i.inv_hom_id⟩⟩

variable {Ψ : representationFamily X W ⟶ localHeckeSheaves k H X}
  (hΨ : PreservesValuesAndColimits (representationFamily.proj X W) (sheafFamily.proj _ _) Ψ)

include hΦ hΨ

/-- **Maps out of the families of representations** to crystals on the local Hecke spaces are known
from their values on irreducible representations. -/
theorem areNaturallyEquivalentOver_of_values (hA : HopfAlgebra.IsReductive k A)
    (hη : IsClassifyingStack k A η)
    (hΦt : representationPullback X W ≫ Φ = automorphicPullback H X)
    (hΨt : representationPullback X W ≫ Ψ = automorphicPullback H X)
    (hs : ∀ Ξ ∈ [Φ, Ψ], ∀ V : FDComod.{u, u} k A, Simple V → ∃ v : (representationFamily X W) _⦋0⦌,
      IsGivenByRepresentation X η 0 (PowerRepresentation.ofComodule V) v ∧
        ∃ i : T.functor.toFunctor.obj V ≅ (mapHo Ξ).obj (HomotopyCategory.mk v),
          (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
            (automorphicPoints.toAlgebras k H X))).IsHomLift (𝟙 (steps 1)) i.hom) :
    AreNaturallyEquivalentOver (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X)) Φ Ψ := by
  have := (isCoCartesianFibration_representationFamily X W).1
  have := quasicategory_of_innerFibration (representationFamily.proj X W)
  have hq := isCoCartesianFibration_localHeckeSheaves (X := X) hH
  have := quasicategory_localHeckeSheaves (X := X) hH
  have hQ := hasTuples_localHeckeSheaves (X := X) hH
  obtain ⟨s, hs', G, hG, hg, hGe, hGR, hGs', hE⟩ := exists_representationSections hη
  have := preservesFiniteCoproducts_representationFunctor X hG.1 hGe hg
  obtain ⟨𝒥, 𝒩, hrig, h𝒥, h𝒩⟩ := T.exists_isRigid hq
  obtain ⟨π, hπ, hπ'⟩ := exists_forgetsAction η
  obtain ⟨f, hf⟩ := exists_toRepresentations X W (isEquivalence_toAnimated k) hη.2.1.2.1
  have hfin := exists_isHomUniversal_restrictToTuples hη (trivialBundles π f)
  obtain ⟨adj, σ, hadj, hσ₁, hσ₀, hσ, hr'⟩ := exists_familyAdjunction (trivialBundles π f) hfin
  have := preservesColimitsOfShape_fibreMap_right hη _ hσ₁ hσ₀ hσ adj.right_comp
  have hval := isValueSection_inducedPower (𝓡 := fun _ _ r => IsUnaryMap r)
    (F := representationFunctor X hg) _ hσ₁ hσ₀ hσ adj.right_comp
      (fun _ hY => transportsFinal_joinLabels hη hf hY) (fun _ _ _ hr _ =>
        transportsFinal_of_heckeInput hη _ fun _ _ c ha hb _ _ => (hr.existsUnique c).unique ha hb)
    (isValueSum_inducedUnits hG hg hGe hη hπ hs' hGR hf hσ₁ hσ₀ hσ hA) fun V => by
      obtain ⟨J, -, i, hi⟩ := exists_isFiberSum_restrict hη hf hG.1 hGe hg hE hπ' V
      exact ⟨J, i, hi⟩
  obtain ⟨m, κ, B, V, ξ, hV, hξ, hsum, hκ, hκs, -⟩ := exists_isRegularCone_inducedUnits hG hg hGe hη
    hπ hs' hGR hf hσ₁ hσ₀ hσ hA (hval 0).toIsExteriorSection
  have hv (Ξ : representationFamily X W ⟶ localHeckeSheaves k H X) (hΞ : Ξ ∈ [Φ, Ψ])
      (hp : Ξ ≫ sheafFamily.proj _ _ = representationFamily.proj X W)
      (V : FDComod.{u, u} k A) (hV : Simple V) : ∃ i : T.functor.toFunctor.obj V ≅
        (mapHo Ξ).obj ((representationFunctor X hg).toFunctor.obj V),
          (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
            (automorphicPoints.toAlgebras k H X))).IsHomLift (𝟙 (steps 1)) i.hom := by
    obtain ⟨O, hO, hO'⟩ := exists_isGivenBy_representationFunctor X hg V (hE V)
    obtain ⟨v, hv, i, hi⟩ := hs Ξ hΞ V hV
    obtain ⟨j, hj⟩ := exists_iso_of_isGivenByRepresentation hη hv hO'
    rw [hO]
    have := Hecke.isHomLift_map (P := indexFunctor (sheafFamily.proj
      (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X)))
        ((mapHomotopyCategory_comp_indexFunctor _ _).trans (congrArg indexFunctor hp)) hj
    exact ⟨i ≪≫ (mapHo Ξ).mapIso j, IsHomLift.comp_of_lift_id _ _ i.hom ((mapHo Ξ).map j.hom)⟩
  obtain ⟨i, hi⟩ : ∃ i : (mapHo (restrictToTuples (trivialBundles π f))).obj
      ((representationFunctor X hg).toFunctor.obj (𝟙_ _)) ≅
        (nerveHoFunctor (unitTuples X)).obj (steps 1),
          (indexFunctor (tupleFamily.proj X)).IsHomLift (𝟙 (steps 1)) i.hom := by
    obtain ⟨O, hO, hO'⟩ := exists_isGivenBy_representationFunctor X hg (𝟙_ _) (hE _)
    obtain ⟨i, hi⟩ := exists_iso_restrict_unit (π := π) hη hf hO'
    rw [hO]
    exact ⟨i.symm, IsHomLift.lift_id_inv _ (steps 1) i⟩
  have hRe := isExchanged_representationFunctor X hg
  have hRl := representationFunctor_map_smul X hGs' hg
  obtain ⟨e, he, hmul⟩ := T.exists_iso_imageFunctor hq hΦ hA hRe hRl hQ hΦt
    (hv Φ (by simp) hΦ.choose)
  obtain ⟨e', he', hmul'⟩ := T.exists_iso_imageFunctor hq hΨ hA hRe hRl hQ hΨt
    (hv Ψ (by simp) hΨ.choose)
  have hst := isStableCategory_fibreQCat (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X)
  have hst' (v) : IsStableCategory (fibre (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X)) v : SSet.{u + 1}) := by
    obtain ⟨Y, rfl⟩ := nerveEquiv.symm.surjective v
    exact hst Y
  refine areNaturallyEquivalentOver_of_oneLabelFunctors hq hQ hΦ hΨ
    (fun κ hκ hK => keepsSums_localHeckeSheaves hH hκ hK) _ adj hadj hσ₁ hσ₀ hσ
      (isCoCartesianEdge_of_linearArrows hσ₁ hσ₀ hσ hη)
    (hst := hst) (hasSheafTuples_localHeckeSheaves hH).splitsFibre hrig h𝒥 h𝒩 hval hκ hξ hsum hκs
    (fun V => ?_) i hi (hΦt.trans hΨt.symm)
    (isCobarLimit_restrictToTuples hA hη hπ hf adj hadj hr' hfin hst' hΦ)
    (isCobarLimit_restrictToTuples hA hη hπ hf adj hadj hr' hfin hst' hΨ) e he hmul e' he' hmul'
  obtain ⟨J, hJ, i, hi, hi', -⟩ := exists_isFiberSum_restrict hη hf hG.1 hGe hg hE hπ' V
  exact ⟨J, hJ, i, hi, hi'⟩

end SatakeTheory.MainEquivalence.ConstructedSatake

end
