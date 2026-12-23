import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.ActingColours
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.Proofs.FamilyMap
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.LabelledActions
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.CouniversalLabels
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.HomotopyColours
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.UniversalPairs

/-!
# Universal actions of colours on half-twisted crystals

A colour acts on half-twisted crystals on bundles.  An action with values in the pullbacks of one
crystal to the labels of the colour that is universal stays so after any further labels are added.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.4.

## Main results

* `SatakeTheory.CoarseFunctor.IsColourAction.nonempty_naturalAction`: colours act on homotopy
  categories.
* `SatakeTheory.CoarseFunctor.isCouniversal_of_isUniversal`: universal actions are couniversal.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat LanglandsStatement LanglandsTheory
open InfinityCat.SegalFibration (mapHo mapHo_comp)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory

variable {E R K : SSet.{w}} {q : E ⟶ nerve PlainOperator.{w}}
  {r : R ⟶ nerve FactorisationOperad.{w}} {col : E ⟶ R}

/-- On homotopy categories, the fibre of a map is that of its functor. -/
theorem isFibreEquivalence_mapHo_ι (hq : InnerFibration q) (X : PlainOperator.{w}) :
    IsFibreEquivalence (indexFunctor q) X (mapHo (fibre q (nerveEquiv.symm X)).ι) where
  isHomLift_map f := ((fibreToFiber q (nerveEquiv.symm X)).map f).2
  existsUnique h := by
    have := quasicategory_of_innerFibration q
    exact existsUnique_fibre_map _ h
  exists_iso {v} hv := by
    obtain ⟨k, rfl⟩ := exists_fibre_object (p := q) (s := nerveEquiv.symm X) hv
    exact ⟨k, Iso.refl _, IsHomLift.id hv⟩

namespace CoarseFunctor

open NewLabels

section Actions

variable {Q : NewLabels.{w} 0} {C : (fibre r (nerveEquiv.symm (colour.obj Q)) : SSet.{w}) _⦋0⦌}
  {n k : ℕ}

/-- **Colours that act on modules** do so on homotopy categories. -/
theorem IsColourAction.nonempty_naturalAction (hq : InnerFibration q)
    {f : (⟨colour.obj Q, n⟩ : PlainOperator.{w}) ⟶ PlainOperator.moduleObject k}
    {a : modulesOver q n ⟶ modulesOver q k} (h : IsColourAction q col C f a)
    (x : K ⟶ modulesOver q n) : Nonempty (NaturalAction (indexFunctor r) (indexFunctor q)
      (mapHo col) (HomotopyCategory.mk C.1) f (mapHo (x ≫ (fibre q _).ι))
        (mapHo (x ≫ a) ⋙ mapHo (fibre q _).ι)) := by
  have := quasicategory_of_innerFibration q
  obtain ⟨g, h₁, h₂, h₃⟩ := h
  have := h₂.innerFibration
  have := quasicategory_of_innerFibration r
  have hx := h₁.precomp x
  rw [Category.comp_id] at hx
  have e {K : SSet.{w}} {Z : PlainOperator.{w}} (y : K ⟶ fibre q (nerveEquiv.symm Z)) :
      mapHo (y ≫ (fibre q _).ι) = mapHo y ⋙ mapHo (fibre q _).ι := mapHo_comp _ _
  obtain ⟨τ, hτ⟩ : ∃ τ : mapHo (x ≫ g) ⋙ mapHo (fibre q _).ι ⟶ mapHo (x ≫ (fibre q _).ι),
      ∀ y, (indexFunctor q).IsStronglyCocartesian
        (PlainOperator.toModule ⟨colour.obj Q, n⟩) (τ.app y) := e (x ≫ g) ▸ hx.exists_natTrans_ι hq
  obtain ⟨σ, hσ⟩ : ∃ σ : mapHo (x ≫ g) ⋙ mapHo (fibre q _).ι ⟶
      mapHo (x ≫ a) ⋙ mapHo (fibre q _).ι,
        ∀ y, (indexFunctor q).IsStronglyCocartesian f (σ.app y) :=
    e (x ≫ g) ▸ e (x ≫ a) ▸ (h₃.precomp x).exists_natTrans_ι hq
  obtain ⟨γ, hγ⟩ := exists_natIso_mapHo (CatTransfer.areNaturallyEquivalentOver_comp_left x h₂)
  obtain ⟨γ, hγ⟩ : ∃ γ : (mapHo (x ≫ g) ⋙ mapHo (fibre q _).ι) ⋙ mapHo col ≅
      (Functor.const _).obj (HomotopyCategory.mk C.1),
        ∀ y, (indexFunctor r).IsHomLift (𝟙 (colour.obj Q)) (γ.hom.app y) := by
    have e₁ : mapHo (x ≫ g ≫ (fibre q _).ι ≫ col) =
        (mapHo (x ≫ g) ⋙ mapHo (fibre q _).ι) ⋙ mapHo col := by
      rw [← mapHo_comp, ← mapHo_comp, Category.assoc, Category.assoc]
    have e₂ : mapHo (x ≫ SSet.const C.1) = (Functor.const _).obj (HomotopyCategory.mk C.1) :=
      (congrArg mapHo (comp_const _ _)).trans (mapHomotopyCategory_const _)
    refine e₁ ▸ e₂ ▸ ⟨γ, fun y => ?_⟩
    have h := hγ y
    obtain ⟨y, rfl⟩ := HomotopyCategory.mk_surjective y
    have hC : (indexFunctor r).obj ((mapHo (x ≫ SSet.const C.1)).obj (HomotopyCategory.mk y)) =
        colour.obj Q := congrArg nerveEquiv ((congrArg (r.app _)
      (InfinityCat.const_app_zero C.1 (x.app _ y))).trans (app_fibre_vertex C))
    rwa [(IsHomLift.codomain_eq (indexFunctor r) (𝟙 ((indexFunctor ((x ≫ g ≫ (fibre q _).ι ≫
      col) ≫ r)).obj (HomotopyCategory.mk y))) (γ.hom.app _)).symm.trans hC] at h
  exact ⟨{ pair := mapHo (x ≫ g) ⋙ mapHo (fibre q _).ι
           toModule := τ
           colour := γ
           act := σ
           isHomLift_pair := fun φ => (isFibreEquivalence_mapHo_ι hq _).isHomLift_map _
           isStronglyCocartesian_toModule := hτ
           isHomLift_colour := hγ
           isStronglyCocartesian_act := hσ }⟩

end Actions

/-- Squares that keep couniversal arrows do so on equivalent sources. -/
theorem bijective_of_equivalentSource {V H V' T D : Type*} [Category* V] [Category* H]
    [Category* V'] [Category* T] [Category* D] {Ψ : V ⥤ H} {P : V ⥤ T} {κ : T ⥤ D} {a : H ⥤ D}
    {I : V' ⥤ V} [I.IsEquivalence] {Ψ' : V' ⥤ H} {P' : V' ⥤ T} (sP : P' ≅ I ⋙ P) (s : Ψ' ≅ I ⋙ Ψ)
    (h : ∀ (i : P ⋙ κ ≅ Ψ ⋙ a) {E F} {θ : Ψ.obj E ⟶ F},
      (∀ U, Function.Bijective fun φ : U ⟶ E => Ψ.map φ ≫ θ) →
        ∀ U, Function.Bijective fun φ : U ⟶ P.obj E => κ.map φ ≫ i.hom.app E ≫ a.map θ)
    (i' : P' ⋙ κ ≅ Ψ' ⋙ a) {E F} {θ : Ψ'.obj E ⟶ F}
    (hθ : ∀ U, Function.Bijective fun φ : U ⟶ E => Ψ'.map φ ≫ θ) (U) :
    Function.Bijective fun φ : U ⟶ P'.obj E => κ.map φ ≫ i'.hom.app E ≫ a.map θ :=
  bijective_of_couniversalSquares (J := I.inv) (L := 𝟭 _) (K := 𝟭 _) (M := 𝟭 _) (κ := κ) (κ' := κ)
    (a := a) (a' := a)
    ((Functor.isoWhiskerRight I.asEquivalence.counitIso P).symm ≪≫
      Functor.isoWhiskerLeft I.inv sP.symm) (Iso.refl κ)
    ((Functor.isoWhiskerRight I.asEquivalence.counitIso Ψ).symm ≪≫
      Functor.isoWhiskerLeft I.inv s.symm) (Iso.refl a) h i' hθ U

open AlgebraicGeometry DerivedGeometry ClassicalLanglands LanglandsSpectral DerivedGeometry.Prestack
  ModuleFibre

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S}
  {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  (hH : HopfAlgebra.IsReductive k H) (hI : IsIdentityOnTuples S) {Hd : Type u} [CommRing Hd]
  [HopfAlgebra k Hd] {η : classifyingPoints k Hd ⟶ BG.obj}
  (hU : IsUnitalAt (satakeFamily.proj hχ S)
    (pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S) (IsTrivialColour X η))
  {i : (halfTwisted L : SSet.{u + 1}) ⟶ fibre (plainProj (satakeFamily.proj hχ S))
    (nerveEquiv.symm (PlainOperator.moduleObject 0))}
  (hi : i ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ S =
    globalAutomorphicFamily.fromBunSheaves χ hχ ≫ (fibre _ _).ι)

include hS hG hH hI hU hi in
/-- **Universal actions of colours on half-twisted crystals are couniversal** after further labels
are added. -/
theorem isCouniversal_of_isUniversal
    {B : ((truncation 2).obj (representationFamily X BG)).HomotopyCategory ⥤
      ((truncation 2).obj (plainPart (satakeFamily.proj hχ S))).HomotopyCategory}
    {E : SheafEvaluation (indexFunctor (representationFamily.proj X BG))
      (indexFunctor (plainProj (satakeFamily.proj hχ S))) B (mapHo (i ≫ (fibre _ _).ι))}
    {Q : NewLabels.{u + 1} 0}
    {C : ((truncation 2).obj (representationFamily X BG)).HomotopyCategory}
    {G F : ((truncation 2).obj (halfTwisted L : SSet.{u + 1})).HomotopyCategory}
    (A : ActionArrow E (mapHo (pullback.fst _ _ ≫ pullback.snd _ S)) Q C G F)
    (hA : A.IsUniversal) : A.IsCouniversal := by
  let q := plainProj (satakeFamily.proj hχ S)
  have hL := (leftFibrations_chains (X := X) hH).1
  have hF := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ
  have hQ := isCoCartesianFibration_satakeFamily hχ hS hG hL hF
  have hq : IsCoCartesianFibration q := .of_isPullback (.of_hasPullback _ _) hQ
  have hr := isCoCartesianFibration_representationFamily X BG
  have hcc := isCoCartesianEdge_plainPart_colours hQ
    (isCoCartesianEdge_satakeFamily_colours hχ hS hG hL hF)
  have hc := plainPart_colours (satakeFamily_colours_proj hχ hS)
  have hid (P : PlainOperator.{u + 1}) := exists_value_satakeFamily hχ hS hG hL hF P.toModule
    (fun _ => rfl) Function.bijective_id hc
  have hC : (indexFunctor (representationFamily.proj X BG)).obj C = colour.obj Q :=
    have := A.isHomLift_colour
    IsHomLift.codomain_eq _ (𝟙 (colour.obj Q)) A.colour.hom
  obtain ⟨C, rfl⟩ : ∃ C₀ : (fibre (representationFamily.proj X BG)
      (nerveEquiv.symm (colour.obj Q)) : SSet.{u + 1}) _⦋0⦌, HomotopyCategory.mk C₀.1 = C := by
    obtain ⟨C₀, hC₀⟩ := exists_fibre_object (s := nerveEquiv.symm (colour.obj Q)) hC
    obtain ⟨C₀, rfl⟩ := HomotopyCategory.mk_surjective C₀
    exact ⟨C₀, hC₀⟩
  intro J A' v γ _ ψ hγ hψ
  -- the colour acts before and after the labels `J` are added
  obtain ⟨b, hb⟩ := exists_isColourAction (C := C) hq hr.1 hc hid
    (HeckeActionOperad.heckeMap Q.card)
  obtain ⟨a, ha⟩ := exists_isColourAction (C := C) hq hr.1 hc hid (k := J.card + Q.card + 1 + 1)
    (actBeside.app (J, Q))
  obtain ⟨p, hp⟩ : ∃ p : modulesOver q 0 ⟶ modulesOver q (J.card + 1),
    Carries q (LabelledOperator.toRelabel.app (alone.obj J)) (𝟙 _) p := exists_carries hq _ _
  obtain ⟨t, ht⟩ : ∃ t : modulesOver q (Q.card + 1) ⟶ modulesOver q (J.card + Q.card + 1 + 1),
    Carries q ((addInFront Q).app J) (𝟙 _) t := exists_carries hq _ _
  obtain ⟨β⟩ := hb.nonempty_naturalAction hq.1 i
  obtain ⟨α⟩ := ha.nonempty_naturalAction hq.1 (𝟙 _)
  rw [Category.id_comp, Category.id_comp] at α
  have e {K : SSet.{u + 1}} {P : PlainOperator.{u + 1}} (y : K ⟶ fibre q (nerveEquiv.symm P)) :
      mapHo (y ≫ (fibre _ _).ι) = mapHo y ⋙ mapHo (fibre _ _).ι := mapHo_comp _ _
  obtain ⟨τ, hτ⟩ : ∃ τ : mapHo (i ≫ (fibre _ _).ι) ⟶ mapHo (i ≫ p) ⋙ mapHo (fibre _ _).ι,
      ∀ M, (indexFunctor q).IsStronglyCocartesian
        (LabelledOperator.toRelabel.app (alone.obj J)) (τ.app M) :=
    e (i ≫ p) ▸ (Category.comp_id i ▸ hp.precomp i).exists_natTrans_ι hq.1
  obtain ⟨σ, hσ⟩ : ∃ σ : mapHo (fibre _ _).ι ⟶ mapHo t ⋙ mapHo (fibre _ _).ι,
      ∀ M, (indexFunctor q).IsStronglyCocartesian ((addInFront Q).app J) (σ.app M) :=
    e t ▸ congrArg mapHo (Category.id_comp (fibre q _).ι) ▸ ht.exists_natTrans_ι hq.1
  have : (mapHo i).IsEquivalence :=
    isEquivalence_hoFunctor_map (isEquivalence_of_fromBunSheaves hi hH hS.choose)
  refine hA.existsUnique_pulledAction (isFibreEquivalence_mapHo_ι hq.1 (labelledModule.obj Q)) β
    (isFibreEquivalence_mapHo_ι hq.1 (labelledModule.obj J))
    (isFibreEquivalence_mapHo_ι hq.1 (labelledModule.obj (union.obj (J, Q)))) hτ hσ α
    (fun j M Y κ hκ W => ?_) (isColouring_mapHo hq hr hc hcc hid) A' hγ hψ
  exact bijective_of_equivalentSource (eqToIso (mapHo_comp i p)) (eqToIso (mapHo_comp i b))
    (fun j _ _ _ hκ => isCouniversalAction_satakeFamily hS hG hH hI hU hb hκ J hp ht ha j) j hκ W

end CoarseFunctor

end SatakeTheory
