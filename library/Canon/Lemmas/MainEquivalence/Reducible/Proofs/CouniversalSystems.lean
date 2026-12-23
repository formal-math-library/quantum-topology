import Canon.Lemmas.MainEquivalence.Commutators.ActionArrows
import Canon.Lemmas.MainEquivalence.Commutators.Proofs.HeckeModules
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.CouniversalSheaves
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.CouniversalValues
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.ComparedActions
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.KeptCrystals
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.SamePairMaps
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.SpectralCrystals
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.SystemMaps

/-!
# Values of colours on couniversal sheaves

A map `Φ` from the family over the sources of a Satake map to the spectral family keeps colours and
colimits.  Let a colour with dualisable labels act on a module that comes from a half-twisted
crystal.  Its value is read as the tensor product with a sheaf.  After a couniversal map to another
sheaf, the actions of crystals on the value are the maps of sheaves to the tensor product.

## Main results

* `SatakeTheory.MainEquivalence.bijective_value_of_isCouniversalOver`: couniversal maps of modules.
* `SatakeTheory.MainEquivalence.exists_iso_couniversalValues`: couniversal maps of sheaves.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Limits MonoidalCategory DerivedGeometry InfinityCat
  LanglandsStatement SSet ClassicalLanglands LanglandsTheory DerivedGeometry.Prestack
  SatakeTheory.ModuleFibre LanglandsSpectral SegalAction LanglandsSpectral.RankOne
  SatakeTheory.CoarseFunctor
open InfinityCat.SegalFibration (mapHo mapHo_comp)
open LanglandsTheory.RanTuples (Labels wholeObj)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  [Quasicategory (DGAlgebra k)]
  (hH : HopfAlgebra.IsReductive k H) (hS : IsSatakeMap P Pd η S) (hη : IsClassifyingStack k Hd η)
  (hLS : IsPerfectArtinStack (localSystems X BG)) {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {Φ : plainPart (satakeFamily.proj hχ S) ⟶ plainPart (spectralFamily.proj X BG)}
  (hΦ : Φ ≫ plainProj (spectralFamily.proj X BG) = plainProj (satakeFamily.proj hχ S))
  (hcc : ∀ e, IsCoCartesianEdge (plainProj (satakeFamily.proj hχ S)) e →
    IsCoCartesianEdge (plainProj (spectralFamily.proj X BG)) (Φ.app _ e))
  (hcolim : ∀ s, SSet.PreservesSmallColimits.{u} (InfinityCat.fibreMap Φ hΦ s))
  (hcol : AreNaturallyEquivalentOver (representationFamily.proj X BG)
    (Φ ≫ pullback.fst _ _ ≫ spectralFamily.keepColours X BG)
    (pullback.fst _ _ ≫ pullback.snd _ S))
  (x₀ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)

include hH hS hη hLS hcc hcolim hcol

/-- **Actions on values of colours with dualisable labels** are maps of sheaves, if the module comes
from a couniversal module without labels. -/
theorem bijective_value_of_isCouniversalOver
    (hC : ColouredFunctor (indexFunctor (representationFamily.proj X BG))
      (indexFunctor (plainProj (satakeFamily.proj hχ S)))
      (mapHo (pullback.fst _ _ ≫ pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S))
      (indexFunctor (spectralFamily.proj X BG)) (mapHo (spectralFamily.keepColours X BG))
      (mapHo Φ ⋙ mapHo (pullback.fst _ _)))
    {n t : ℕ} {l : Fin t → Fin (n + 1)}
    -- the module
    {N₁ : ((truncation 2).obj (plainPart (satakeFamily.proj hχ S))).HomotopyCategory}
    {N₁' : ((truncation 2).obj (plainPart (spectralFamily.proj X BG))).HomotopyCategory}
    {ν₁ : (mapHo Φ).obj N₁ ⟶ N₁'}
    (hν₁ : (indexFunctor (plainProj (spectralFamily.proj X BG))).IsHomLift
      (𝟙 (PlainOperator.moduleObject t)) ν₁)
    {f : PlainOperator.moduleObject.{u + 1} 0 ⟶ PlainOperator.moduleObject t}
    (hf : f = relabelModule ⟨FinPtd.of 0, Fin.elim0⟩ Fin.elim0)
    {N₀ : ((truncation 2).obj (plainPart (satakeFamily.proj hχ S))).HomotopyCategory}
    {N₀' : ((truncation 2).obj (plainPart (spectralFamily.proj X BG))).HomotopyCategory}
    {a : N₀ ⟶ N₁} {b : N₀' ⟶ N₁'}
    (ha : (indexFunctor (plainProj (satakeFamily.proj hχ S))).IsStronglyCocartesian f a)
    (hb : (indexFunctor (plainProj (spectralFamily.proj X BG))).IsStronglyCocartesian f b)
    {ν₀ : (mapHo Φ).obj N₀ ⟶ N₀'}
    (hν₀ : (indexFunctor (plainProj (spectralFamily.proj X BG))).IsHomLift
      (𝟙 (PlainOperator.moduleObject 0)) ν₀) (hab : (mapHo Φ).map a ≫ ν₁ = ν₀ ≫ b)
    (hν : IsCouniversalOver (indexFunctor (plainProj (satakeFamily.proj hχ S)))
      (indexFunctor (plainProj (spectralFamily.proj X BG))) (mapHo Φ)
        (PlainOperator.moduleObject 0) ν₀)
    -- its sheaves
    {D₁ D₁' : ColoursQCoh (isCoCartesianFamily_moduleFamilyProj k)
      (localSystemsWithTuples X BG (ULift.{u} (Fin t)))}
    {i₁ : (mapHo Φ ⋙ mapHo (pullback.fst _ _)).obj N₁ ≅
      ((spectralReading x₀ BG (isCoCartesianFamily_moduleFamilyProj k)).module t).obj D₁}
    (hi₁ : (indexFunctor (spectralFamily.proj X BG)).IsHomLift
      (𝟙 (HeckeActionOperad.moduleObject.{u + 1} t)) i₁.hom)
    {j₁ : (mapHo (pullback.fst _ _)).obj N₁' ≅
      ((spectralReading x₀ BG (isCoCartesianFamily_moduleFamilyProj k)).module t).obj D₁'}
    (hj₁ : (indexFunctor (spectralFamily.proj X BG)).IsHomLift
      (𝟙 (HeckeActionOperad.moduleObject.{u + 1} t)) j₁.hom) {β : D₁ ⟶ D₁'}
    (hβ : i₁.hom ≫ ((spectralReading x₀ BG _).module t).map β =
      (mapHo (pullback.fst _ _)).map ν₁ ≫ j₁.hom)
    -- the value
    {x : Labels.{u} n → sheafColours BG} (hx : ∀ i, ∃ A, Nonempty (ExactPairing (x i) A))
    {D : sheafColours (spreadPrestack X BG (Labels.{u} n))}
    (hD : toSkeleton D = (spreadClass X fun i => toSkeleton (x i)))
    {N : ((truncation 2).obj (plainPart (satakeFamily.proj hχ S))).HomotopyCategory}
    (E : ModuleAction (indexFunctor (representationFamily.proj X BG))
      (indexFunctor (plainProj (satakeFamily.proj hχ S)))
      (mapHo (pullback.fst _ _ ≫ pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S))
      (id : Fin (n + 1) → Fin (n + 1)) l
      (((representationReading X BG (isCoCartesianFamily_moduleFamilyProj k)).colour n).obj D) N₁ N)
    {K} {j : (mapHo Φ ⋙ mapHo (pullback.fst _ _)).obj N ≅ ((spectralReading x₀ BG
      (isCoCartesianFamily_moduleFamilyProj k)).module (n + 1)).obj K}
    (hj : (indexFunctor (spectralFamily.proj X BG)).IsHomLift
      (𝟙 (HeckeActionOperad.moduleObject.{u + 1} (n + 1))) j.hom)
    {A : ColoursQCoh (isCoCartesianFamily_moduleFamilyProj k) (tuplesDeRham X (Labels.{u} n))}
    {s : ℕ} {v} (y : CrystalPair (indexFunctor (plainProj (satakeFamily.proj hχ S)))
      (sheafFamily.pullback_proj (representationPoints X BG).hom rfl rfl)
      (mapHo (pullback.fst _ _ ≫ pullback.snd _ S)) A s v) {M}
    {i : (mapHo Φ ⋙ mapHo (pullback.fst _ _)).obj v ≅
      ((spectralReading x₀ BG (isCoCartesianFamily_moduleFamilyProj k)).module s).obj M}
    (hi : (indexFunctor (spectralFamily.proj X BG)).IsHomLift
      (𝟙 (HeckeActionOperad.moduleObject.{u + 1} s)) i.hom) {q : Fin s → Fin (n + 1)} :
    Function.Bijective fun f : {f : y.object ⟶ N //
        (indexFunctor (plainProj (satakeFamily.proj hχ S))).IsHomLift (actingCrystal n q) f} =>
      (hC.crystals _).value (spectralCrystals x₀ BG) y hi f.2 hj ≫
        (hC.sameIso (T := spectralReading x₀ BG _) E hi₁ hj).inv ≫
          (systemRestrict _ X BG n).obj D ◁ (systemRelabel l).map β := by
  let hm := isCoCartesianFamily_moduleFamilyProj k
  let T₀ := spectralReading x₀ BG hm
  obtain ⟨O, rfl⟩ : ∃ O, (toSheafColours _).obj (hoObj O) = D := by
    obtain ⟨I, -, h⟩ := exists_fromColours (qcohMonoidal hm (spreadPrestack X BG (Labels.{u} n)))
    exact ⟨_, Functor.congr_obj h D⟩
  have hO : sheafClass O = (spreadClass X fun i => toSkeleton (x i)) := hD
  -- the families
  obtain ⟨hL, hG'⟩ := leftFibrations_chains (X := X) hH
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ
  have hR := isCoCartesianFibration_representationFamily X BG
  have hQ := isCoCartesianFibration_satakeFamily hχ hS.1 (hG' L χ hχ) hL hA
  have hB := SpectralFibration.isCoCartesianFibration_spectralFamily X BG
  have hq₁ : IsCoCartesianFibration (plainProj (satakeFamily.proj hχ S)) :=
    .of_isPullback (.of_hasPullback _ _) hQ
  have hq₂ : IsCoCartesianFibration (plainProj (spectralFamily.proj X BG)) :=
    .of_isPullback (.of_hasPullback _ _) hB
  have := hR.1
  have := hB.1
  have := hq₁.1
  have := hq₂.1
  have : Quasicategory (representationFamily X BG) := quasicategory_of_innerFibration
    (representationFamily.proj X BG)
  have : Quasicategory (spectralFamily X BG) := quasicategory_of_innerFibration
    (spectralFamily.proj X BG)
  have : Quasicategory (plainPart (satakeFamily.proj hχ S)) := quasicategory_of_innerFibration
    (plainProj (satakeFamily.proj hχ S))
  have : Quasicategory (plainPart (spectralFamily.proj X BG)) := quasicategory_of_innerFibration
    (plainProj (spectralFamily.proj X BG))
  have hc₁ := isColouring_satakeFamily hχ hS.1 (hG' L χ hχ) hL hA
  have hc₂ := isColouring_mapHo hq₂ hR (plainPart_colours (spectralFamily.keepColours_proj X BG))
    (isCoCartesianEdge_plainPart_colours hB (isCoCartesianEdge_spectralFamily_keepColours X BG))
    fun Y => exists_value_spectralFamily X BG Y.toModule (fun _ => rfl) Function.bijective_id _
  have hΦ' : KeepsLifts (indexFunctor (plainProj (satakeFamily.proj hχ S)))
      (indexFunctor (plainProj (spectralFamily.proj X BG))) (𝟭 _) (mapHo Φ) :=
    keepsLifts_mapHo hq₁ (hΦ.trans (Category.comp_id _).symm) fun {e} he => hcc e he
  have hP := isPullbackFunctor_of_isCoCartesianFibration hB PlainOperator.toHecke
  let F₂ := mapHo (pullback.fst (spectralFamily.proj X BG) (nerveMap PlainOperator.toHecke))
  have hF₂ : KeepsLifts (indexFunctor (plainProj (spectralFamily.proj X BG)))
      (indexFunctor (spectralFamily.proj X BG)) PlainOperator.toHecke F₂ :=
    keepsLifts_mapHo hq₂ pullback.condition fun he => hB.isCoCartesianEdge_app_of_isPullback
      (IsPullback.of_hasPullback _ (nerveMap PlainOperator.toHecke)) he
  -- the values
  let c₂ := mapHo (spectralFamily.keepColours X BG)
  have hc₂' : IsColouring (indexFunctor (representationFamily.proj X BG))
      (indexFunctor (plainProj (spectralFamily.proj X BG))) (F₂ ⋙ c₂) :=
    mapHo_comp (pullback.fst (spectralFamily.proj X BG) (nerveMap PlainOperator.toHecke))
      (spectralFamily.keepColours X BG) ▸ hc₂
  obtain ⟨N', E', v, θ, hv, hθ, hv₁, hv₂, hv₃⟩ := E.exists_hom hc₂' hΦ' (hC.colours.app E.pair)
    (hC.isHomLift_colours E.pair) hν₁
  have hv' : IsIso ((F₂ ⋙ c₂).map v) := by
    rw [(Iso.eq_comp_inv E'.colour).2 hv₁]
    infer_instance
  have hθ' : IsCouniversalOver (indexFunctor (plainProj (satakeFamily.proj hχ S)))
      (indexFunctor (plainProj (spectralFamily.proj X BG))) (mapHo Φ)
        (PlainOperator.moduleObject (n + 1)) θ := by
    have key {c'} (hc' : c' = mapHo (pullback.fst (spectralFamily.proj X BG)
        (nerveMap PlainOperator.toHecke) ≫ spectralFamily.keepColours X BG)) {V'}
        {V₀} (hV₀ : (mapHo (fromSpreadSheaves X BG n ≫ (fibre _ _).ι)).obj (hoObj O) = V₀)
        (E : ModuleAction (indexFunctor (representationFamily.proj X BG))
          (indexFunctor (plainProj (satakeFamily.proj hχ S)))
          (mapHo (pullback.fst _ _ ≫ pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S))
          id l V₀ N₁ N)
        (E' : ModuleAction (indexFunctor (representationFamily.proj X BG))
          (indexFunctor (plainProj (spectralFamily.proj X BG))) c' id l V' N₁' N')
        {v : (mapHo Φ).obj E.pair ⟶ E'.pair}
        (hv : (indexFunctor (plainProj (spectralFamily.proj X BG))).IsHomLift
          (𝟙 (⟨wholeObj.{u} n, t⟩ : PlainOperator)) v) (hv' : IsIso (c'.map v))
        (h₁ : (mapHo Φ).map E.module ≫ ν₁ = v ≫ E'.module)
        (h₂ : (mapHo Φ).map E.value ≫ θ = v ≫ E'.value) :
        IsCouniversalOver (indexFunctor (plainProj (satakeFamily.proj hχ S)))
          (indexFunctor (plainProj (spectralFamily.proj X BG))) (mapHo Φ)
            (PlainOperator.moduleObject (n + 1)) θ := by
      subst hc' hV₀
      exact isCouniversalOver_value hH hS hη hLS hΦ hcc hcolim hcol hx hO E E' hv hv' hν₁ hθ h₁ h₂
        hf ha hb hν₀ hab hν
    exact key (mapHo_comp _ _).symm (Functor.congr_obj (toColours_comp_sheafColour X BG hm n)
      (hoObj O)).symm E E' hv hv' hv₂ hv₃
  -- their sheaves
  have hθ₂ := hF₂.isHomLift hθ
  have hj₂ := @IsHomLift.lift_id_inv _ _ _ _ _ _ _ _ j hj
  obtain ⟨K', j', hj'⟩ := T₀.exists_iso (T := F₂.obj N')
    (@IsHomLift.codomain_eq _ _ _ _ _ _ _ _ _ _ _ hθ₂)
  obtain ⟨κ', hκ', -⟩ := T₀.existsUnique (φ := j.inv ≫ F₂.map θ ≫ j'.hom)
    ((hj'.comp_left_id hθ₂).comp_left_id hj₂)
  replace hκ' : j.hom ≫ (T₀.module (n + 1)).map κ' = F₂.map θ ≫ j'.hom := by
    rw [hκ', j.hom_inv_id_assoc]
  have h₁ := (hC.crystals _).bijective_value_comp (spectralCrystals x₀ BG) y hi hj hj' hc₁ hΦ' hP
    hθ hθ' (l := q) hκ'
  let hC₂ : ColouredFunctor (indexFunctor (representationFamily.proj X BG))
      (indexFunctor (plainProj (spectralFamily.proj X BG))) (F₂ ⋙ c₂)
      (indexFunctor (spectralFamily.proj X BG)) c₂ F₂ :=
    ⟨hF₂, Iso.refl _, fun _ => IsHomLift.id rfl⟩
  have h₂ := hC.sameIso_comp (T := T₀) hC₂ E E' hi₁ hj₁ hj hj'
    (w := F₂.map v) (hF₂.isHomLift hv) (β := β) (κ := κ')
    ((congrArg (c₂.map (F₂.map v) ≫ ·) (Category.id_comp _)).trans hv₁)
    (by
      rw [← F₂.map_comp_assoc, ← hv₂, F₂.map_comp_assoc]
      exact congrArg (F₂.map ((mapHo Φ).map E.module) ≫ ·) hβ.symm)
    (by
      rw [hκ', ← F₂.map_comp_assoc, ← hv₃, F₂.map_comp_assoc]
      rfl)
  have h₃ := (Iso.comp_inv_eq _).2 (((Iso.eq_inv_comp _).2 h₂).trans (Category.assoc _ _ _).symm)
  exact (congrArg Function.Bijective (funext fun f =>
    (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h₃))).mp
      ((hC₂.sameIso (T := T₀) E' hj₁ hj').symm.homToEquiv.bijective.comp h₁)

/-- **Couniversal maps of sheaves without labels** give maps of sheaves with one label.  After them,
the actions on the values of colours with dualisable labels are maps of sheaves. -/
theorem exists_iso_couniversalValues
    {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
    {i : (halfTwisted L : SSet.{u + 1}) ⟶ fibre (plainProj (satakeFamily.proj hχ S))
      (nerveEquiv.symm (PlainOperator.moduleObject 0))}
    (hi : i ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ S =
      globalAutomorphicFamily.fromBunSheaves χ hχ ≫ (fibre _ _).ι)
    {F : ((truncation 2).obj (plainPart (satakeFamily.proj hχ S))).HomotopyCategory ⥤
      ((truncation 2).obj (spectralFamily X BG)).HomotopyCategory}
    (hF : F = mapHo Φ ⋙ mapHo (pullback.fst _ _))
    (hC : ColouredFunctor (indexFunctor (representationFamily.proj X BG))
      (indexFunctor (plainProj (satakeFamily.proj hχ S)))
      (mapHo (pullback.fst _ _ ≫ pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S))
      (indexFunctor (spectralFamily.proj X BG)) (mapHo (spectralFamily.keepColours X BG)) F)
    {b : HoHalfTwisted L ⥤ ColoursQCoh (isCoCartesianFamily_moduleFamilyProj k) (localSystems X BG)}
    {i₀ : mapHo (i ≫ (fibre _ _).ι) ⋙ F ≅
      (b ⋙ pullbackColourMap _ (forgetTuple X BG (ULift.{u} (Fin 0)))) ⋙
        (spectralReading x₀ BG (isCoCartesianFamily_moduleFamilyProj k)).module 0}
    (hi₀ : ∀ M, (indexFunctor (spectralFamily.proj X BG)).IsHomLift
      (𝟙 (HeckeActionOperad.moduleObject.{u + 1} 0)) (i₀.hom.app M))
    {m : HoHalfTwistedProd L (pointsStack X (Labels.{u} 0)) ⥤
      ColoursQCoh (isCoCartesianFamily_moduleFamilyProj k)
        (localSystemsWithTuples X BG (Labels.{u} 0))}
    {e : labelledModules hS.1 hG 1 ⋙ F ≅
      m ⋙ (spectralReading x₀ BG (isCoCartesianFamily_moduleFamilyProj k)).module 1}
    (he : ∀ M, (indexFunctor (spectralFamily.proj X BG)).IsHomLift
      (𝟙 (HeckeActionOperad.moduleObject.{u + 1} 1)) (e.hom.app M)) :
    ∃ γ : (b ⋙ pullbackColourMap _ (forgetTuple X BG (ULift.{u} (Fin 0)))) ⋙
        systemRelabel (Fin.elim0 : Fin 0 → Fin 1) ≅
          hoHalfTwistedFst L (pointsStack X (Labels.{u} 0)) ⋙ m,
      ∀ {T : HoHalfTwisted L} {Q} {κ : b.obj T ⟶ Q}
        (_ : ∀ M, Function.Bijective fun g : M ⟶ T => b.map g ≫ κ) {n : ℕ}
        {x : Labels.{u} n → sheafColours BG} (_ : ∀ i, ∃ A, Nonempty (ExactPairing (x i) A))
        {D : sheafColours (spreadPrestack X BG (Labels.{u} n))}
        (_ : toSkeleton D = (spreadClass X fun i => toSkeleton (x i)))
        {N : ((truncation 2).obj (plainPart (satakeFamily.proj hχ S))).HomotopyCategory}
        (E : ModuleAction (indexFunctor (representationFamily.proj X BG))
          (indexFunctor (plainProj (satakeFamily.proj hχ S)))
          (mapHo (pullback.fst _ _ ≫ pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S))
          (id : Fin (n + 1) → Fin (n + 1)) (fun _ : Fin 1 => (0 : Fin (n + 1)))
          (((representationReading X BG (isCoCartesianFamily_moduleFamilyProj k)).colour n).obj D)
          ((labelledModules hS.1 hG 1).obj ((hoHalfTwistedFst L _).obj T)) N)
        {K} {j : F.obj N ≅ ((spectralReading x₀ BG
          (isCoCartesianFamily_moduleFamilyProj k)).module (n + 1)).obj K}
        (hj : (indexFunctor (spectralFamily.proj X BG)).IsHomLift
          (𝟙 (HeckeActionOperad.moduleObject.{u + 1} (n + 1))) j.hom)
        {A : ColoursQCoh (isCoCartesianFamily_moduleFamilyProj k) (tuplesDeRham X (Labels.{u} n))}
        {s : ℕ} {v} (y : CrystalPair (indexFunctor (plainProj (satakeFamily.proj hχ S)))
          (sheafFamily.pullback_proj (representationPoints X BG).hom rfl rfl)
          (mapHo (pullback.fst _ _ ≫ pullback.snd _ S)) A s v) {M} {i' : F.obj v ≅
            ((spectralReading x₀ BG (isCoCartesianFamily_moduleFamilyProj k)).module s).obj M}
        (hi' : (indexFunctor (spectralFamily.proj X BG)).IsHomLift
          (𝟙 (HeckeActionOperad.moduleObject.{u + 1} s)) i'.hom) {l : Fin s → Fin (n + 1)},
        Function.Bijective fun f : {f : y.object ⟶ N //
            (indexFunctor (plainProj (satakeFamily.proj hχ S))).IsHomLift (actingCrystal n l) f} =>
          (hC.crystals _).value (spectralCrystals x₀ BG) y hi' f.2 hj ≫
            (hC.sameIso (T := spectralReading x₀ BG _) E (j := e.app _) (he _) hj).inv ≫
              (systemRestrict _ X BG n).obj D ◁ (systemRelabel fun _ => 0).map (γ.inv.app T ≫
                  (systemRelabel Fin.elim0).map ((pullbackColourMap _ _).map κ)) := by
  subst hF
  let hm := isCoCartesianFamily_moduleFamilyProj k
  let T₀ := spectralReading x₀ BG hm
  -- the families
  obtain ⟨hL, hG'⟩ := leftFibrations_chains (X := X) hH
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ
  have hQ := isCoCartesianFibration_satakeFamily hχ hS.1 hG hL hA
  have hB := SpectralFibration.isCoCartesianFibration_spectralFamily X BG
  have hq₁ : IsCoCartesianFibration (plainProj (satakeFamily.proj hχ S)) :=
    .of_isPullback (.of_hasPullback _ _) hQ
  have hq₂ : IsCoCartesianFibration (plainProj (spectralFamily.proj X BG)) :=
    .of_isPullback (.of_hasPullback _ _) hB
  have := hB.1
  have := hq₁.1
  have := hq₂.1
  have := quasicategory_of_innerFibration (spectralFamily.proj X BG)
  have := quasicategory_of_innerFibration (plainProj (satakeFamily.proj hχ S))
  have := quasicategory_of_innerFibration (plainProj (spectralFamily.proj X BG))
  have hΦ' : KeepsLifts (indexFunctor (plainProj (satakeFamily.proj hχ S)))
      (indexFunctor (plainProj (spectralFamily.proj X BG))) (𝟭 _) (mapHo Φ) :=
    keepsLifts_mapHo hq₁ (hΦ.trans (Category.comp_id _).symm) fun {e} he => hcc e he
  let F := mapHo (pullback.fst (spectralFamily.proj X BG) (nerveMap PlainOperator.toHecke))
  have hF : KeepsLifts (indexFunctor (plainProj (spectralFamily.proj X BG)))
      (indexFunctor (spectralFamily.proj X BG)) PlainOperator.toHecke F :=
    keepsLifts_mapHo hq₂ pullback.condition fun he => hB.isCoCartesianEdge_app_of_isPullback
      (IsPullback.of_hasPullback _ (nerveMap PlainOperator.toHecke)) he
  -- modules without labels
  let f : PlainOperator.moduleObject.{u + 1} 0 ⟶ PlainOperator.moduleObject 1 :=
    relabelModule ⟨FinPtd.of 0, Fin.elim0⟩ Fin.elim0
  obtain ⟨σ, hσ⟩ := exists_natTrans_labelledModules hS.1 hG hL hA hi f
  let σ' : (b ⋙ pullbackColourMap hm (forgetTuple X BG (ULift.{u} (Fin 0)))) ⋙ T₀.module 0 ⟶
      (hoHalfTwistedFst L (pointsStack X (Labels.{u} 0)) ⋙ m) ⋙ T₀.module 1 :=
    i₀.inv ≫ Functor.whiskerRight σ (mapHo Φ ⋙ F) ≫
      Functor.whiskerLeft (hoHalfTwistedFst L _) e.hom
  have hσ' (M) : (indexFunctor (spectralFamily.proj X BG)).IsStronglyCocartesian
      (CommonSlots.changeLabels.{u} (Fin.elim0 : Fin 0 → Fin 1)).1 (σ'.app M) := by
    have h₁ := @IsHomLift.lift_id_inv _ _ _ _ _ _ _ _ (i₀.app M) (hi₀ M)
    have h₂ := he ((hoHalfTwistedFst L _).obj M)
    have h₃ := @Functor.IsStronglyCocartesian.of_iso _ _ _ _ (indexFunctor
      (spectralFamily.proj X BG)) _ _ _ _ (𝟙 _) (i₀.app M).symm h₁
    have h₄ := @Functor.IsStronglyCocartesian.of_iso _ _ _ _ (indexFunctor
      (spectralFamily.proj X BG)) _ _ _ _ (𝟙 _) (e.app ((hoHalfTwistedFst L _).obj M)) h₂
    exact ((hC.keepsLifts.isStronglyCocartesian (hσ M)).comp_right_id h₄).comp_left_id h₃
  obtain ⟨γ, hγ⟩ := SystemReading.exists_iso_relabel_comp σ' hσ'
  refine ⟨γ, fun {T Q κ} hκ n x hx D hD N E K j hj A s v y M i' hi' l => ?_⟩
  obtain ⟨N₀, ν₀, j₀, hν₀, hj₀, h₀, hν⟩ := exists_isCouniversalOver hH hS.1 hi hΦ' x₀ hi₀ hκ
  have hc₂ := isColouring_mapHo hq₂ (isCoCartesianFibration_representationFamily X BG)
    (plainPart_colours (spectralFamily.keepColours_proj X BG)) (isCoCartesianEdge_plainPart_colours
      hB (isCoCartesianEdge_spectralFamily_keepColours X BG)) fun Y =>
        exists_value_spectralFamily X BG Y.toModule (fun _ => rfl) Function.bijective_id _
  obtain ⟨N₁, b₁, ν₁, β, j₁, hb₁, hν₁, hj₁, h₁, h₂, h₃⟩ := T₀.exists_relabelled_hom
    (φ := (Fin.elim0 : Fin 0 → Fin 1)) hΦ' hF (f := f) rfl (hσ T) (hc₂.exists_lift f
      (IsHomLift.codomain_eq _ (𝟙 (PlainOperator.moduleObject 0)) ν₀)) hν₀ (i₀ := i₀.app T) hj₀
      (i₁ := e.app ((hoHalfTwistedFst L _).obj T)) (he _) h₀ (hσ' T).toIsHomLift
  have h₄ : γ.inv.app T ≫ (systemRelabel Fin.elim0).map ((pullbackColourMap _ _).map κ) = β := by
    refine (congrArg (γ.inv.app T ≫ ·) h₃.symm).trans ?_
    exact (congrArg (γ.inv.app T ≫ · ≫ β) (hγ T).symm).trans (γ.inv_hom_id_app_assoc T β)
  rw [h₄]
  exact bijective_value_of_isCouniversalOver hH hS hη hLS hΦ hcc hcolim hcol x₀ hC hν₁ rfl (hσ T)
    hb₁ hν₀ h₁ hν (i₁ := e.app ((hoHalfTwistedFst L _).obj T)) (he _) hj₁ h₂ hx hD E hj y hi'

end SatakeTheory.MainEquivalence

end
