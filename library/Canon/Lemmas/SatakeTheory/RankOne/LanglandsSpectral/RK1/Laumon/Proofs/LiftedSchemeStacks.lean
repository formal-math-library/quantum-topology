import Canon.Lemmas.ClassicalLanglands.KFlatFamily.SymMonPullback
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SchemeStacks.Proofs.LiftedPointsQCoh
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Laumon.Proofs.SchemeStackComparison
import Canon.Lemmas.SatakeTheory.RankOne.SmoothCrystalsLight.Forgetful.Proofs.ForgetfulPullback

/-!
# Derived categories of schemes on their stacks, at lifted points

The equivalences of the derived categories of schemes with the sheaves on their stacks can be
chosen through the modules at affine points.  On a smooth scheme they then send a K-flat complex
to its family of inverse images at lifted points, so they agree with every family of functors
extending the inverse images.

## Main results

* `LanglandsSpectral.RankOne.exists_pointFunctors`: the functors into modules at affine points.
* `LanglandsSpectral.RankOne.exists_schemeStackEquivalences_single`: the equivalences.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  SatakeTheory.RankOne.InfinityCat InfinityCat.RelativeLocalization AlgebraicGeometry DerivedGeometry
  SatakeTheory.RankOne.DerivedGeometry
open SatakeTheory.RankOne.SmoothCrystalsLight (IsExtendedInverseImage)

noncomputable section

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.RankOne.LanglandsSpectral.RankOne

open SatakeTheory.RankOne

variable (k : Type u) [Field k] [CharZero k]

/-- **The functors into modules at affine points.**  Some family of derived categories maps by
natural symmetric monoidal equivalences to the sections of modules over the affine points, sending
K-flat complexes to the families of their pullbacks. -/
theorem exists_pointFunctors :
    ∃ (E : SSet.{u + 1}) (L : nerve (Scheme.KFlatTuple (qcsSchemes k)) ⟶ E)
      (q : E ⟶ Scheme.operatorBase (qcsSchemes k))
      (A : ∀ X : (qcsSchemes k).FullSubcategory, (Scheme.schemeFibre q X : SSet.{u + 1}) ⟶
        (coCartesianSections (moduleFamilyProj k) (pointModulesBase X) : SSet.{u + 1})),
      Scheme.IsDerivedQCohFamily (qcsSchemes k) L q ∧
      (∀ X, IsSymMonFunctor (Scheme.schemeFibreProj q X)
        (coCartesianSectionsProj (moduleFamilyProj k) (pointModulesBase X)) (A X)) ∧
      (∀ X, InfinityCat.IsEquivalence (A X)) ∧
      (∀ {X Y : (qcsSchemes k).FullSubcategory} (f : Y ⟶ X) G,
        Scheme.IsSymMonPullback q f G →
        AreNaturallyEquivalentOver (coCartesianSectionsProj (moduleFamilyProj k)
            (pointModulesBase Y)) (G ≫ A Y)
          (A X ≫ coCartesianSectionsRestrictTo (moduleFamilyProj k)
            ((affinePointsDiagram (qcsSchemes k)).map f)
            (affinePointsDiagram_map_pointModulesBase f))) ∧
      ∀ (P : ObjectProperty (Over (Spec (CommRingCat.of k)))) (hP : P ≤ qcsSchemes k)
        (c : CocartesianLifts (Scheme.KFlatTuple.proj (P := qcsSchemes k)))
        (X : P.FullSubcategory)
        (m : nerve (Scheme.isKFlatQuasicoherent X.obj.left).FullSubcategory ⟶
          (Scheme.schemeFibre q (qcsScheme hP X) : SSet.{u + 1})),
        m ≫ (Scheme.schemeFibre q (qcsScheme hP X)).ι =
          nerveMap (Scheme.KFlatTuple.single (qcsScheme hP X)) ≫ L →
        m ≫ Scheme.schemeFibreProj q (qcsScheme hP X) = SSet.const (NFin.pt 1) →
        AreNaturallyEquivalentOver (moduleFamilyProj k) (familyOf (m ≫ A (qcsScheme hP X)))
          (pointComplexes X ≫ nerveMap (TuplePoint.single hP X) ≫ TuplePoint.family hP c) := by
  obtain ⟨E, L, q, hF, haff⟩ := exists_isDerivedQCohFamily_affineModules (k := k)
  have hq := hF.isCoCartesianFibration
  have hM : IsCoCartesianFibration (moduleFamilyProj k) :=
    (isCoCartesianFamily_moduleFamilyProj k).1
  have : Quasicategory E := hF.isLocalization.1
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory (Scheme.operatorBase (qcsSchemes k)) :=
    inferInstanceAs (Quasicategory (nerve ((qcsSchemes k).FullSubcategoryᵒᵖ × FinPtd.{u + 1})))
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}) := quasicategory_tensor_NFin _
  have : Quasicategory (nerve (CommAlgCat.{u} k) ⊗ NFin.{u + 1} : SSet.{u + 1}) :=
    quasicategory_tensor_NFin _
  obtain ⟨M, θ, p, sq⟩ : ∃ M θ p, IsPullback (P := M) θ p q (affinesBase (k := k)) :=
    ⟨_, _, _, IsPullback.of_hasPullback _ _⟩
  obtain ⟨M₀, θ₀, p₀, sq₀⟩ : ∃ M θ p, IsPullback (P := M) θ p (moduleFamilyProj k)
      (resolvedPoints k ▷ NFin.{u + 1}) := ⟨_, _, _, IsPullback.of_hasPullback _ _⟩
  obtain ⟨e, L', T₀, he, hep, hL'θ, hL'p, hTθ, -, hover⟩ := haff sq sq₀
  subst hep
  choose G h hGs hGh hh₀ hhq hhe using fun X : (qcsSchemes k).FullSubcategory =>
    exists_toPointsSections (q := q) hq X
  obtain ⟨τ, hτp, hτ, hτn, hτf⟩ := exists_transferSections hq hM sq sq₀ he
    (fun X : (qcsSchemes k).FullSubcategory =>
      (nerve ((Scheme.schemePoints (CommRingCat.of k)).obj X.obj).Elements : SSet.{u + 1}))
    (fun X => nerveMap (elementAlgebras X) ▷ NFin.{u + 1}) pointsBase pi_affinesBase
    (fun X => pointModulesBase X) fun _ => (comp_whiskerRight _ _ _).symm
  have hΓ : ∀ {S D : SSet.{u + 1}} [Quasicategory S] {r : D ⟶ S}, IsCoCartesianFibration r →
      ∀ {K : SSet.{u + 1}} (g : K ⊗ NFin.{u + 1} ⟶ S),
        IsCoCartesianFibration (coCartesianSectionsProj r g) :=
    @fun _ _ _ _ hr _ _ => hr.isCoCartesianFibration_familiesProj
  refine ⟨E, L, q, fun X => G X ≫ τ X, hF, fun X => ⟨?_, fun a ha => ?_⟩,
    fun X => (isEquivalence_toPointsSections hF hq (hGh X) (hh₀ X) (hhq X) (hhe X)).comp (hτ X),
    fun {X Y} f T hT => ?_, fun P hP c X m hmι hmp =>
      areNaturallyEquivalentOver_pointModules hP c X hF sq sq₀ hL'θ hL'p hTθ hover
        (G := G (qcsScheme hP X)) (h := h (qcsScheme hP X)) (hGs (qcsScheme hP X)).1
        (hGh (qcsScheme hP X)) (hh₀ (qcsScheme hP X)) (hhq (qcsScheme hP X))
        (hhe (qcsScheme hP X)) (τ := τ (qcsScheme hP X)) (hτf (qcsScheme hP X)) hmι hmp⟩
  · exact (Category.assoc _ _ _).trans ((congrArg (G X ≫ ·) (hτp X)).trans (hGs X).1)
  · exact (CatTransfer.exists_inverse_preserving (hΓ hq _) (hΓ hM _)
      ((hτ X).isEquivalenceOver (hΓ hq _) (hΓ hM _) (hτp X))).2.1 _ ((hGs X).2 a ha)
  · have hn := areNaturallyEquivalentOver_toPointsSections hq f hT (hGs X).1 (hGh X) (hh₀ X)
      (hhq X) (hhe X) (hGs Y).1 (hGh Y) (hh₀ Y) (hhq Y) (hhe Y)
    have : InnerFibration (coCartesianSectionsProj (moduleFamilyProj k) (pointModulesBase Y)) :=
      (hΓ hM _).1
    have hn' := CatTransfer.areNaturallyEquivalentOver_comp_right (τ Y) (hτp Y) hn
    have w : nerveMap (pointsPostcomp f) ▷ NFin.{u + 1} ≫
        nerveMap (elementAlgebras X) ▷ NFin.{u + 1} =
        nerveMap (elementAlgebras Y) ▷ NFin.{u + 1} := by
      rw [← comp_whiskerRight]
      rfl
    have key := hτn X Y (nerveMap (pointsPostcomp f)) w (pointsPostcomp_pointsBase f)
      (affinePointsDiagram_map_pointModulesBase f)
    refine (congrArg₂ (AreNaturallyEquivalentOver _) (Category.assoc T (G Y) (τ Y)) ?_).mp hn'
    refine (Category.assoc (G X) _ (τ Y)).trans ?_
    exact (congrArg (G X ≫ ·) key).trans (Category.assoc (G X) (τ X) _).symm

variable {k}

/-- A map to stacks on all schemes, restricted to the smooth ones. -/
abbrev smoothStackMap (F : Over (Spec (CommRingCat.of k)) ⥤ Prestack k)
    (η : schemeOrdinaryPoints k ⟶ F ⋙ ObjectProperty.ι _) :
    (smoothSeparatedFiniteType k).ι ⋙ schemeOrdinaryPoints k ⟶
      ((smoothSeparatedFiniteType k).ι ⋙ F) ⋙ ObjectProperty.ι _ :=
  Functor.whiskerLeft (smoothSeparatedFiniteType k).ι η

/-- **Derived categories of schemes on their stacks, at lifted points.**  The equivalences are
restrictions of natural symmetric monoidal ones and agree on K-flat complexes on smooth schemes
with every family extending the inverse images. -/
theorem exists_schemeStackEquivalences_single [Quasicategory (DGAlgebra k)]
    (hM : IsCoCartesianFamily (moduleFamilyProj k))
    (F : Over (Spec (CommRingCat.of k)) ⥤ Prestack k)
    (η : schemeOrdinaryPoints k ⟶ F ⋙ ObjectProperty.ι _)
    (hη : ∀ X, IsUniversalMapTo IsDerivedStack (η.app X)) (D : DiscreteHomotopy k) :
    ∃ (E : SSet.{u + 1}) (L : nerve (Scheme.KFlatTuple (qcsSchemes k)) ⟶ E)
      (q : E ⟶ Scheme.operatorBase (qcsSchemes k))
      (h : Scheme.IsDerivedQCohFamily (qcsSchemes k) L q)
      (u : ∀ X : (qcsSchemes k).FullSubcategory, (Scheme.familyValue q X : SSet.{u + 1}) ⟶
        (Prestack.QCoh (F.obj X.obj) : SSet.{u + 1}))
      (Φ : ∀ X : (qcsSchemes k).FullSubcategory, (Scheme.schemeFibre q X : SSet.{u + 1}) ⟶
        (Prestack.QCohTensor (F.obj X.obj) : SSet.{u + 1})),
      ((∀ X, IsSymmetricMonoidal (Scheme.schemeFibreProj q X) ∧
        IsSymMonFunctor (Scheme.schemeFibreProj q X) (Prestack.qcohProj (F.obj X.obj)) (Φ X) ∧
        InfinityCat.IsEquivalence (Φ X)) ∧
      (∀ X Y (f : Y ⟶ X), (∃ G, Scheme.IsSymMonPullback q f G) ∧
        ∀ G, Scheme.IsSymMonPullback q f G →
          AreNaturallyEquivalentOver (Prestack.qcohProj (F.obj Y.obj)) (G ≫ Φ Y)
            (Φ X ≫ Prestack.pullback (F.map f.hom))) ∧
      ∀ X, ∃ w : (Scheme.familyValue q X : SSet.{u + 1}) ⟶
          (Scheme.schemeFibre q X : SSet.{u + 1}),
        w ≫ (Scheme.schemeFibre q X).ι = (Scheme.familyValue q X).ι ∧
          u X ≫ (Prestack.QCoh (F.obj X.obj)).ι = w ≫ Φ X) ∧
      (∀ X, InfinityCat.IsEquivalence (u X)) ∧
      (∀ {X Y : (qcsSchemes k).FullSubcategory} (f : Y ⟶ X) G,
        Scheme.IsFamilyPullback q f G →
        AreNaturallyEquivalent (G ≫ u Y)
          (u X ≫ Prestack.underlyingPullback (F.map f.hom))) ∧
      (∀ (X : (qcsSchemes k).FullSubcategory) Tq T c, Scheme.IsFamilyTensor q X Tq →
        (Prestack.qcohMonoidal hM (F.obj X.obj)).IsTensorProduct T →
        AreNaturallyEquivalent ((lift (𝟙 _) (SSet.const c) ≫ Tq) ≫ u X)
          (u X ≫ lift (𝟙 _) (SSet.const ((u X).app _ c)) ≫ T)) ∧
      ∀ (c : CocartesianLifts (Scheme.KFlatTuple.proj (P := qcsSchemes k)))
        (Λ₀ : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory,
          kFlatFibre X ⟶ Prestack.QCohTensor (F.obj X.obj)),
        IsExtendedInverseImage (smoothStackMap F η) c D Λ₀ →
        ∀ (X : (smoothSeparatedFiniteType k).FullSubcategory)
          (s₀ : nerve (Scheme.isKFlatQuasicoherent X.obj.left).FullSubcategory ⟶ kFlatFibre X),
          s₀ ≫ (operatorFibre (Scheme.KFlatTuple.proj
              (P := smoothSeparatedFiniteType k)) X).ι = nerveMap (Scheme.KFlatTuple.single X) →
          AreNaturallyEquivalentOver (Prestack.qcohProj (F.obj X.obj))
            (h.modelLocalization (qcsScheme smoothSeparatedFiniteType_le_qcsSchemes X) ≫
              u (qcsScheme smoothSeparatedFiniteType_le_qcsSchemes X) ≫
                (Prestack.QCoh (F.obj X.obj)).ι)
            (s₀ ≫ Λ₀ X) := by
  obtain ⟨E, L, q, A, h, hA, hAe, hAn, hAm⟩ := exists_pointFunctors k
  obtain ⟨Φ, hΦ, hΦe, hΦr, hΦn⟩ := exists_qcoh_of_pointModules D
    ((qcsSchemes k).ι ⋙ F) (Functor.whiskerLeft (qcsSchemes k).ι η) (fun X => hη X.obj)
    (fun X => (Scheme.schemeFibre q X : SSet.{u + 1})) (fun X => Scheme.schemeFibreProj q X) A hA
  obtain ⟨u, hu, huc, hup, hut⟩ := exists_schemeStackEquivalences_maps hM F h Φ
    (fun X => ⟨h.isSymmetricMonoidal_schemeFibreProj X, hΦ X, hΦe X (hAe X)⟩)
    fun X Y f => ⟨Scheme.exists_isSymMonPullback h.isCoCartesianFibration f,
      fun G hG => hΦn f G (hAn f G hG)⟩
  refine ⟨E, L, q, h, u, Φ, ⟨fun X => ⟨h.isSymmetricMonoidal_schemeFibreProj X, hΦ X,
    hΦe X (hAe X)⟩, fun X Y f => ⟨Scheme.exists_isSymMonPullback h.isCoCartesianFibration f,
      fun G hG => hΦn f G (hAn f G hG)⟩, huc⟩, hu, hup, hut, fun c Λ₀ hΛ₀ X s₀ hs₀ => ?_⟩
  obtain ⟨Φ₀, hΦ₀, he₀⟩ := hΛ₀
  let hP := smoothSeparatedFiniteType_le_qcsSchemes (k := k)
  let Y := qcsScheme hP X
  obtain ⟨w, hw, hwu⟩ := huc Y
  let m := h.modelLocalization Y ≫ w
  have hmι : m ≫ (Scheme.schemeFibre q Y).ι = nerveMap (Scheme.KFlatTuple.single Y) ≫ L := by
    rw [Category.assoc, hw, h.modelLocalization_ι]
  have hmΦ : (m ≫ Φ Y) ≫ Prestack.qcohProj (F.obj X.obj) = SSet.const (NFin.pt 1) := by
    change ((h.modelLocalization Y ≫ w) ≫ Φ Y) ≫ _ = _
    rw [Category.assoc (h.modelLocalization Y) w, ← hwu, Category.assoc, Category.assoc]
    refine (congrArg (fun g => h.modelLocalization Y ≫ u Y ≫ g)
      (InfinityCat.fibre_ι_comp _ _)).trans ?_
    rw [comp_const, comp_const]
  have hmp : m ≫ Scheme.schemeFibreProj q Y = SSet.const (NFin.pt 1) := by
    rw [← (hΦ Y).1, ← Category.assoc]
    exact hmΦ
  have hsp : (s₀ ≫ Λ₀ X) ≫ Prestack.qcohProj (F.obj X.obj) = SSet.const (NFin.pt 1) := by
    rw [Category.assoc]
    refine (congrArg (s₀ ≫ ·) (hΦ₀.proj X)).trans ?_
    rw [reassoc_of% hs₀]
    ext d σ
    exact CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl
  have hT := isEquivalence_toAnimated k
  have hMc : IsCoCartesianFibration (moduleFamilyProj k) := hM.1
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}) := quasicategory_tensor_NFin _
  obtain ⟨XM, qM, j, hqM, hj, hw'⟩ :=
    IsCoCartesianFamily.exists_replacement (isCoCartesianFamily_moduleFamilyProj k) hT
  have hdesc := isEquivalence_restrict_descentCone hT (fun R S φ hφ Z hZ hR =>
    (((modules_satisfy_flatDescent_proved k).2 R S φ hφ).2 Z hZ hR).2.2.2.1) hqM.1 hj hw'
  have := hMc.1
  let η' := Functor.whiskerLeft (qcsSchemes k).ι η
  let F' := (qcsSchemes k).ι ⋙ F
  let a := liftedPoints.toDgPointsAt D F' η' Y
  let ha := liftedPoints.toDgPointsAt_algebra_whiskerRight D F' η' Y
  let b := liftedPoints.sourceAt D F' η' Y
  let hb := liftedPoints.sourceAt_algebra D F' η' Y
  have hΓ : ∀ {K : SSet.{u + 1}} (g : K ⊗ NFin.{u + 1} ⟶ DGAlgebra k ⊗ NFin.{u + 1}),
      IsCoCartesianFibration (coCartesianSectionsProj (moduleFamilyProj k) g) := fun _ =>
    hMc.isCoCartesianFibration_familiesProj
  have hQ : InfinityCat.IsEquivalence (coCartesianSectionsRestrictTo (moduleFamilyProj k) a ha) :=
    (liftedPoints.isEquivalence_restrict_toDgPointsAt D F' η' Y hT hMc hqM.1 hj hw' hdesc
      (hη Y.obj)).comp (isEquivalence_homOfLE_of_eq ha _)
  have hQo := hQ.isEquivalenceOver (hΓ _) (hΓ _) (coCartesianSectionsRestrictTo_proj a ha)
  have := (hΓ (liftedPoints.algebra D F' η' Y ▷ NFin.{u + 1})).1
  have hgm : AreNaturallyEquivalentOver (coCartesianSectionsProj (moduleFamilyProj k)
      (liftedPoints.algebra D F' η' Y ▷ NFin.{u + 1}))
      ((s₀ ≫ Λ₀ X) ≫ coCartesianSectionsRestrictTo _ a ha)
      ((m ≫ A Y) ≫ coCartesianSectionsRestrictTo _ b hb) := by
    refine areNaturallyEquivalentOver_of_familyOf ?_ ?_
    · rw [Category.assoc, coCartesianSectionsRestrictTo_proj]
      refine hsp.trans ?_
      rw [Category.assoc, Category.assoc, coCartesianSectionsRestrictTo_proj, (hA Y).1]
      exact hmp.symm
    refine CatTransfer.areNaturallyEquivalentOver_trans hMc
      ((congrArg (AreNaturallyEquivalentOver (moduleFamilyProj k) · _)
        (familyOf_comp_restrictTo a ha (s₀ ≫ Λ₀ X))).mpr
          (areNaturallyEquivalentOver_single hP c hΦ₀ he₀ X hs₀))
      (CatTransfer.areNaturallyEquivalentOver_symm hMc
        ((congrArg (AreNaturallyEquivalentOver (moduleFamilyProj k) · _)
          (familyOf_comp_restrictTo b hb (m ≫ A Y))).mpr
            (CatTransfer.areNaturallyEquivalentOver_comp_left _ (hAm _ hP c X m hmι hmp))))
  have hgΦ := CatTransfer.areNaturallyEquivalentOver_comp_left m (hΦr Y)
  simp only [← Category.assoc] at hgΦ
  have hmain := CatTransfer.areNaturallyEquivalentOver_trans (hΓ _) hgΦ
    (CatTransfer.areNaturallyEquivalentOver_symm (hΓ _) hgm)
  have := CatTransfer.areNaturallyEquivalentOver_of_comp (hΓ _) (hΓ _) hQo hmain
  exact (congrArg (AreNaturallyEquivalentOver (Prestack.qcohProj (F.obj X.obj)) · (s₀ ≫ Λ₀ X))
    ((congrArg (h.modelLocalization Y ≫ ·) hwu).trans (Category.assoc _ _ _).symm)).mpr this

end SatakeTheory.RankOne.LanglandsSpectral.RankOne

end
