import Canon.Lemmas.MainEquivalence.Hecke.Proofs.CrystalWords
import Canon.Lemmas.MainEquivalence.HeckeAtPoints.Proofs.EmbeddedPullbacks
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.CouniversalPoints
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.WordActions
import Canon.Lemmas.MainEquivalence.StepActions.Proofs.LanglandsModules
import Canon.Lemmas.MainEquivalence.StepActions.Proofs.LinearValues
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Gluing.Proofs.EvaluationAtPoint

/-!
# Words on the right adjoint of a Langlands functor

Words of colours at a point of the curve act on half-twisted crystals.  On the values of the right
adjoint of a functor with labels, the maps to the values of these words are the maps of sheaves to
the products with the sheaf itself.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.6.

## Main results

* `SatakeTheory.MainEquivalence.PointWords.exists_couniversalWords`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Limits MonoidalCategory DerivedGeometry InfinityCat
  LanglandsStatement SSet ClassicalLanglands LanglandsTheory DerivedGeometry.Prestack
  SatakeTheory.ModuleFibre LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor
  Opposite
open InfinityCat.SegalFibration (mapHo)
open LanglandsTheory.RanTuples (Labels)
open MainEquivalence (LabelWord)
open MainEquivalence.LabelWord (atWord firstLabel)

noncomputable section

namespace SatakeTheory.MainEquivalence

section

variable {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟] {F G : 𝒞 ⥤ 𝒟} (ν : F ≅ G)

/-- Maps to the values of the right adjoint of an isomorphic functor. -/
theorem bijective_map_comp_inv_counit {R : 𝒟 ⥤ 𝒞} (adj : F ⊣ R) (Q : 𝒟) (M : 𝒞) :
    Function.Bijective fun g : M ⟶ R.obj Q => G.map g ≫ ν.inv.app _ ≫ adj.counit.app Q := by
  refine (congrArg Function.Bijective (funext fun g => ?_)).mp
    ((ν.app M).homFromEquiv.bijective.comp (adj.homEquiv M Q).symm.bijective)
  change ν.inv.app M ≫ (adj.homEquiv M Q).symm g = _
  rw [adj.homEquiv_counit, ← ν.inv.naturality_assoc]

/-- Maps from the values of isomorphic functors. -/
theorem map_hom_app_comp {ℰ : Type*} [Category* ℰ] (R : 𝒟 ⥤ ℰ) {T : 𝒞} {P Q : ℰ}
    {κ : R.obj (F.obj T) ⟶ P} {q : P ⟶ Q} {D : 𝒟} {μ : G.obj T ⟶ D} {ι : R.obj D ⟶ Q}
    (h : R.map μ ≫ ι = (R.map (ν.inv.app T) ≫ κ) ≫ q) :
    R.map (ν.hom.app T ≫ μ) ≫ ι = κ ≫ q := by
  rw [R.map_comp, Category.assoc, h, Category.assoc, ← R.map_comp_assoc, ν.hom_inv_id_app, R.map_id,
    Category.id_comp]

end

section

open SystemOp

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  {W : Prestack k} {𝒳 𝒴 𝒵 : Type*} [Category* 𝒳] [Category* 𝒴] [Category* 𝒵]
  {P' : 𝒳 ⥤ FactorisationOperad.{u + 1}} {𝒞 : ℕ → Type*} [∀ n, Category* (𝒞 n)]
  {O : ∀ n, 𝒞 n ⥤ FinPtd.{u + 1}} {R : SheafReading hm X W P' O}
  {P : 𝒴 ⥤ HeckeActionOperad.{u + 1}} {c : 𝒴 ⥤ 𝒳} {ℰ : ℕ → Type*} [∀ n, Category* (ℰ n)]
  {Z : ∀ n, ℰ n ⥤ FinPtd.{u + 1}} {T : SystemReading R P c Z} {P₀ : 𝒵 ⥤ PlainOperator.{u + 1}}
  {c₀ : 𝒵 ⥤ 𝒳} {F : 𝒵 ⥤ 𝒴} {s t : ℕ} (hF : ColouredFunctor P' P₀ c₀ P c F)
  {l : Fin s → Fin (t + 1)} {N M : 𝒵} {A : ColoursQCoh hm (spreadPrestack X W (Labels.{u} t))}
  (E : ModuleAction P' P₀ c₀ id l ((R.colour t).obj A) N M)
  {D D' : ColoursQCoh hm (localSystemsWithTuples X W (ULift.{u} (Fin s)))}
  {j : F.obj N ≅ (T.module s).obj D}
  (hj : P.IsHomLift (𝟙 (HeckeActionOperad.moduleObject.{u + 1} s)) j.hom)
  {K : ColoursQCoh hm (localSystemsWithTuples X W (ULift.{u} (Fin (t + 1))))}
  {m : F.obj M ≅ (T.module (t + 1)).obj K}
  (hk : P.IsHomLift (𝟙 (HeckeActionOperad.moduleObject.{u + 1} (t + 1))) m.hom)

/-- The values for another sheaf of the module. -/
theorem ColouredFunctor.sameIso_inv_comp {j' : F.obj N ≅ (T.module s).obj D'}
    (hj' : P.IsHomLift (𝟙 (HeckeActionOperad.moduleObject.{u + 1} s)) j'.hom) {β : D ⟶ D'}
    (hβ : j.hom ≫ (T.module s).map β = j'.hom) {D₁} (γ : D' ⟶ D₁) :
    (hF.sameIso E hj hk).inv ≫ _ ◁ (systemRelabel l).map (β ≫ γ) =
      (hF.sameIso E hj' hk).inv ≫ _ ◁ (systemRelabel l).map γ := by
  have h := hF.sameIso_comp hF E E hj hj' hk hk (w := 𝟙 _)
    (IsHomLift.id (hF.samePair (T := T) E hj).obj_eq)
    (by rw [CategoryTheory.Functor.map_id, Category.id_comp]) (β := β)
    (by rw [Category.id_comp, hβ]) (κ := 𝟙 K)
    (by rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id])
  rw [Category.comp_id] at h
  rw [(systemRelabel l).map_comp, MonoidalCategory.whiskerLeft_comp, Iso.inv_comp_eq, h,
    Category.assoc, Iso.hom_inv_id_assoc]

/-- The sheaves of modules are determined by the modules. -/
theorem SystemReading.exists_module_iso (T : SystemReading R P c Z) {𝒦 𝒦' : Type*} [Category* 𝒦]
    [Category* 𝒦'] {E : 𝒦 ⥤ 𝒦'} {N : 𝒦' ⥤ 𝒵} {n : ℕ}
    {M : 𝒦' ⥤ ColoursQCoh hm (localSystemsWithTuples X W (ULift.{u} (Fin n)))}
    {m₁ : N ⋙ F ≅ M ⋙ T.module n}
    (h₁ : ∀ a, P.IsHomLift (𝟙 (HeckeActionOperad.moduleObject.{u + 1} n)) (m₁.hom.app a))
    {S₁ : 𝒦 ⥤ ColoursQCoh hm (localSystemsWithTuples X W (ULift.{u} (Fin n)))}
    {m : (E ⋙ N) ⋙ F ≅ S₁ ⋙ T.module n}
    (h : ∀ a, P.IsHomLift (𝟙 (HeckeActionOperad.moduleObject.{u + 1} n)) (m.hom.app a)) :
    ∃ ν : S₁ ≅ E ⋙ M, ∀ a,
      m.hom.app a ≫ (T.module n).map (ν.hom.app a) = m₁.hom.app (E.obj a) := by
  let e : S₁ ⋙ T.module n ≅ (E ⋙ M) ⋙ T.module n := m.symm ≪≫ Functor.isoWhiskerLeft E m₁
  obtain ⟨ν, hν⟩ := (T.isFibreEquivalence_module n).exists_iso_of_comp e fun a =>
    (h₁ (E.obj a)).comp_left_id (@IsHomLift.lift_id_inv _ _ _ _ _ _ _ _ (m.app a) (h a))
  exact ⟨ν, fun a => (congrArg (m.hom.app a ≫ ·) (hν a)).trans (m.hom_inv_id_app_assoc a _)⟩

end

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  [Quasicategory (DGAlgebra k)] (hH : HopfAlgebra.IsReductive k H) (hL : IsDetLine L)
  (hS : IsSatakeMap P Pd η S) (hI : IsIdentityOnTuples S)
  (hLS : IsPerfectArtinStack (localSystems X BG))
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  -- the functor
  {c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}
  (hc : SSet.PreservesSmallColimits.{u} c)
  {e : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤
    StableHomotopy (isStableCategory_halfTwisted L)}
  (adj : e ⊣ StableHomotopy.map (isStableCategory_halfTwisted L)
    (isStableCategory_qcoh (localSystems X BG)) c)
  {i : (halfTwisted L : SSet.{u + 1}) ⟶ fibre (plainProj (satakeFamily.proj hχ S))
    (nerveEquiv.symm (PlainOperator.moduleObject 0))}
  (hi : i ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ S =
    globalAutomorphicFamily.fromBunSheaves χ hχ ≫ (fibre _ _).ι)
  {Φ : plainPart (satakeFamily.proj hχ S) ⟶ plainPart (spectralFamily.proj X BG)}
  (hΦ : Φ ≫ plainProj (spectralFamily.proj X BG) = plainProj (satakeFamily.proj hχ S))
  (hcolim : ∀ s, SSet.PreservesSmallColimits.{u} (InfinityCat.fibreMap Φ hΦ s))
  (hC : ColouredFunctor (indexFunctor (representationFamily.proj X BG))
    (indexFunctor (plainProj (satakeFamily.proj hχ S)))
    (mapHo (pullback.fst _ _ ≫ pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S))
    (indexFunctor (spectralFamily.proj X BG)) (mapHo (spectralFamily.keepColours X BG))
    (mapHo (Φ ≫ pullback.fst _ _)))
  (hη : IsClassifyingStack k Hd η)
  (hcc : ∀ e, IsCoCartesianEdge (plainProj (satakeFamily.proj hχ S)) e →
    IsCoCartesianEdge (plainProj (spectralFamily.proj X BG)) (Φ.app _ e))
  (hcol : AreNaturallyEquivalentOver (representationFamily.proj X BG)
    (Φ ≫ pullback.fst _ _ ≫ spectralFamily.keepColours X BG)
    (pullback.fst _ _ ≫ pullback.snd _ S))
  {j : (QCoh (localSystems X BG) : SSet.{u + 1}) ⟶ fibre (plainProj (spectralFamily.proj X BG))
    (nerveEquiv.symm (PlainOperator.moduleObject 0))}
  (hj : j ≫ (fibre _ _).ι ≫ pullback.fst _ _ = spectralFamily.fromSheaves X BG ≫ (fibre _ _).ι)
  (hF : AreNaturallyEquivalent (i ≫ InfinityCat.fibreMap Φ hΦ _) (c ≫ j))
  (x₀ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)

include hH hη hj hi hcolim hF hcc hcol in
/-- Sheaves of modules with one label, and crystals at a point. -/
theorem PointEmbedding.exists_module_toPullback {z : point k ⟶ tuplesDeRham X (Labels.{u} 0)}
    (E : PointEmbedding L z) :
    ∃ (M : HoHalfTwistedProd L (pointsStack X (Labels.{u} 0)) ⥤
        ColoursQCoh (isCoCartesianFamily_moduleFamilyProj k)
          (localSystemsWithTuples X BG (Labels.{u} 0)))
      (m : labelledModules hS.1 hG 1 ⋙ mapHo (Φ ≫ pullback.fst _ _) ≅
        M ⋙ (spectralReading x₀ BG (isCoCartesianFamily_moduleFamilyProj k)).module 1)
      (ε : E.functor ⟶ hoHalfTwistedFst L (pointsStack X (Labels.{u} 0))),
      (∀ N, (indexFunctor (spectralFamily.proj X BG)).IsHomLift
        (𝟙 (HeckeActionOperad.moduleObject.{u + 1} 1)) (m.hom.app N)) ∧
      ∀ T, IsIso ((colourPullback (atPoint (localSystems X BG) z)).map (M.map (ε.app T))) := by
  obtain ⟨c₁, h, m, hm⟩ := exists_labelledModules_comp_iso hH hS.1 hj hi hΦ hcc hcolim hcol hF
    (leftFibrations_chains (X := X) hH).1 hG
    (Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ)
    (isCoCartesianFamily_moduleFamilyProj k) x₀ 0
  obtain ⟨ε, hε⟩ := E.exists_toPullback (hS := hS) (hG := hG) hH hη
  exact ⟨_, m, ε, hm, hε h (prod.lift_fst _ _) (prod.lift_snd _ _)⟩

variable {i₀ : mapHo (i ≫ (fibre _ _).ι) ⋙ mapHo (Φ ≫ pullback.fst _ _) ≅
    ((mapHo c ⋙ toColours (isCoCartesianFamily_moduleFamilyProj k) (localSystems X BG)) ⋙
      pullbackColourMap _ (forgetTuple X BG (ULift.{u} (Fin 0)))) ⋙
        (spectralReading x₀ BG (isCoCartesianFamily_moduleFamilyProj k)).module 0}
  (hi₀ : ∀ M, (indexFunctor (spectralFamily.proj X BG)).IsHomLift
    (𝟙 (HeckeActionOperad.moduleObject.{u + 1} 0)) (i₀.hom.app M))
  -- the words
  {x : point k ⟶ schemeDeRham X} (hx : IsUniversallyLeftAdjointable x)
  (hx' : SSet.leftFibrations (Hom.points x))
  [∀ n, (colourPullback (prependPoint x n)).IsRightAdjoint] {𝒱 : Type*} [Category* 𝒱]
  [MonoidalCategory 𝒱] {V : 𝒱ᵒᵖ ⥤ sheafColours BG} [V.Monoidal]
  (hV : ∀ U, ∃ A, Nonempty (ExactPairing (V.obj U) A)) {U : 𝒱}
  {W : HoHalfTwisted L ⥤ HoHalfTwisted L} (A : PointWords hS.1 hG x V U W)
  -- the sheaves of modules at the point
  {S₁ : HoHalfTwisted L ⥤ ColoursQCoh (isCoCartesianFamily_moduleFamilyProj k)
    (localSystemsWithTuples X BG (Labels.{u} 0))}
  {m : (A.embedding.functor ⋙ labelledModules hS.1 hG 1) ⋙ mapHo (Φ ≫ pullback.fst _ _) ≅
    S₁ ⋙ (spectralReading x₀ BG (isCoCartesianFamily_moduleFamilyProj k)).module 1}
  (hm : ∀ T, (indexFunctor (spectralFamily.proj X BG)).IsHomLift
    (𝟙 (HeckeActionOperad.moduleObject.{u + 1} 1)) (m.hom.app T))
  {S' : HoHalfTwisted L ⥤ ColoursQCoh (isCoCartesianFamily_moduleFamilyProj k) (localSystems X BG)}
  (γ : S' ≅ S₁ ⋙ colourPullback (atPoint (localSystems X BG) A.tuple))
  {R : ColoursQCoh (isCoCartesianFamily_moduleFamilyProj k) (localSystems X BG) ⥤ HoHalfTwisted L}
  (adjR : S' ⊣ R) (Q : ColoursQCoh (isCoCartesianFamily_moduleFamilyProj k) (localSystems X BG))

include hH hL hI hLS hc adj hj hi hcolim hF hη hcc hcol hx hx' hV

/-- **Words on the right adjoint** of a functor with labels. -/
theorem PointWords.exists_couniversalWords :
    ∃ (D : _) (μ : S₁.obj (R.obj Q) ⟶ D)
      (ι : (colourPullback (atPoint (localSystems X BG) A.tuple)).obj D ≅ Q),
      (colourPullback (atPoint (localSystems X BG) A.tuple)).map μ ≫ ι.hom =
        γ.inv.app (R.obj Q) ≫ adjR.counit.app Q ∧
      ∀ (a : LabelWord x 𝒱) {K}
        {j : (mapHo (Φ ≫ pullback.fst _ _)).obj ((atWord _ a ⋙ A.words.value).obj (R.obj Q)) ≅
          ((spectralReading x₀ BG (isCoCartesianFamily_moduleFamilyProj k)).module
            (a.length + 1)).obj K}
        (hj : (indexFunctor (spectralFamily.proj X BG)).IsHomLift
          (𝟙 (HeckeActionOperad.moduleObject.{u + 1} (a.length + 1))) j.hom)
        {B : StableHomotopy (isStableCategory_qcoh (localSystems X BG))}
        (y : CrystalPair (indexFunctor (plainProj (satakeFamily.proj hχ S)))
          (sheafFamily.pullback_proj (representationPoints X BG).hom rfl rfl)
          (mapHo (pullback.fst _ _ ≫ pullback.snd _ S)) (fullCrystal a) 0
            ((mapHo (i ≫ (fibre _ _).ι)).obj (e.obj B))),
        Function.Bijective fun f : {f : y.object ⟶ (atWord _ a ⋙ A.words.value).obj (R.obj Q) //
            (indexFunctor (plainProj (satakeFamily.proj hχ S))).IsHomLift
              (actingCrystal a.length (Fin.elim0 : Fin 0 → Fin (a.length + 1))) f} =>
          (hC.crystals _).value (spectralCrystals x₀ BG) y (i := i₀.app (e.obj B)) (hi₀ _) f.2 hj ≫
            (hC.sameIso (T := spectralReading x₀ BG _)
              (LabelWord.wordAction A.words a (R.obj Q)) (j := m.app _) (hm _) hj).inv ≫
                (systemRestrict _ X BG a.length).obj (a.colour V) ◁
                  (systemRelabel (firstLabel a.length)).map μ := by
  obtain ⟨M, m₁, ε, hm₁, hε⟩ := A.embedding.exists_module_toPullback (hS := hS) (hG := hG) hH hi hΦ
    hcolim hη hcc hcol hj hF x₀
  obtain ⟨ν, hν⟩ := (spectralReading x₀ BG _).exists_module_iso hm₁ hm
  obtain ⟨D, μ, ι, hμ, h₁⟩ := SatakeTheory.MainEquivalence.exists_couniversalWords hH hL hS hI hLS hc
    adj hi hΦ hcolim hC x₀ hi₀ hm₁ hx hx' A.tuple_comp (prod.lift_fst _ _) (prod.lift_snd _ _) hη
      hcc hcol hε (bijective_map_comp_inv_counit (γ ≪≫ Functor.isoWhiskerRight ν _) adjR Q) hV
  refine ⟨D, ν.hom.app _ ≫ μ, ι, map_hom_app_comp ν _ hμ, fun a K j hj B y => ?_⟩
  refine (congrArg Function.Bijective (funext fun f => congrArg (_ ≫ ·) ?_)).mp
    (h₁ a (LabelWord.wordAction A.words a (R.obj Q)) hj y)
  exact (hC.sameIso_inv_comp (LabelWord.wordAction A.words a (R.obj Q)) (hm _) hj (hm₁ _) (hν _)
    μ).symm

end SatakeTheory.MainEquivalence

end
