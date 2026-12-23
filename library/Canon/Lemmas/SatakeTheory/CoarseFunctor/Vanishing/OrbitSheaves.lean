import Canon.Lemmas.LanglandsSpectral.TORI.EquivalentOverCalculus
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.MateWords
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.ColourEvaluation
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.KeptLifts
import Canon.Lemmas.SatakeTheory.Tori.Mates.CarriedWords
import Canon.Lemmas.SatakeTheory.Tori.Orbit.LabelledPairs

/-!
# Universal colours of modules with all sets of labels

The universal colours of an embedding by the orbit of an object, at the pullbacks of modules without
labels to all sets of labels, are sheaves of these modules with an evaluation.

See more: Lurie, *Higher algebra*, Section 7.3.2.

## Main definitions and results

* `SatakeTheory.familyHo`: families with arguments in a category, on homotopy categories.
* `SatakeTheory.OrbitEmbedding.exists_sheafEvaluation`: the sheaves of modules.
-/

universe w

open CategoryTheory Simplicial Limits MonoidalCategory InfinityCat CartesianMonoidalCategory
  LanglandsStatement SSet
open InfinityCat.SegalFibration (mapHo mapHo_comp mapHo_comp_indexFunctor homotopyHo)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory

section Modules

variable {𝒟 𝒳 𝒴 : Type*} [Category* 𝒟] [Category* 𝒳] [Category* 𝒴] {P : 𝒳 ⥤ FactorisationOperad.{w}}
  {P' : 𝒴 ⥤ PlainOperator.{w}} {B : 𝒳 ⥤ 𝒴} {D : 𝒟 ⥤ 𝒴}

/-- The sheaves of modules may be replaced by isomorphic ones. -/
theorem SheafEvaluation.exists_of_iso (V : SheafEvaluation P P' B D)
    (hB : KeepsLifts P P' PlainOperator.besideModule B) {F : 𝒟 × NewLabels.{w} 0 ⥤ 𝒳}
    (e : F ≅ V.sheaf) (he : ∀ Z, P.IsHomLift (𝟙 (NewLabels.colour.obj Z.2)) (e.hom.app Z)) :
    ∃ V' : SheafEvaluation P P' B D, V'.sheaf = F := by
  have hi (Z) : P.IsHomLift (𝟙 (NewLabels.colour.obj Z.2)) (e.inv.app Z) :=
    @IsHomLift.lift_id_inv _ _ _ _ P _ _ _ (e.app Z) (he Z)
  refine ⟨{
    sheaf := F
    pull := V.pull
    toPull := V.toPull
    eval := Functor.whiskerRight e.hom B ≫ V.eval
    isHomLift_sheaf := fun {Z Z'} f => ?_
    isHomLift_pull := V.isHomLift_pull
    isStronglyCocartesian_toPull := V.isStronglyCocartesian_toPull
    isHomLift_eval := fun Z => ?_
    existsUnique := fun Z {K T} f {ψ} hψ => ?_ }, rfl⟩
  · have := V.isHomLift_sheaf f
    have := he Z
    have := hi Z'
    rw [← NatIso.naturality_2 e f]
    infer_instance
  · have h := hB.isHomLift (he Z)
    have := V.isHomLift_eval Z
    rw [CategoryTheory.Functor.map_id] at h
    exact inferInstanceAs (P'.IsHomLift _ (B.map (e.hom.app Z) ≫ V.eval.app Z))
  · obtain ⟨φ, ⟨hφ, eφ⟩, hu⟩ := V.existsUnique Z f hψ
    have := he Z
    have := hi Z
    refine ⟨φ ≫ e.inv.app Z, ⟨inferInstance, ?_⟩, fun φ' ⟨hφ', eφ'⟩ => ?_⟩
    · simp [← B.map_comp_assoc, eφ]
    · rw [← hu (φ' ≫ e.hom.app Z) ⟨inferInstance, by simpa using eφ'⟩]
      simp

end Modules

variable {E R N : SSet.{w}}

section Families

variable {D O : Type w} [Category.{0} D] [Category.{0} O] {p : R ⟶ nerve O} {S : N ⊗ nerve D ⟶ R}
  {F : D ⥤ O}

/-- The functor of a family with arguments in a category, on homotopy categories. -/
abbrev familyHo (S : N ⊗ nerve D ⟶ R) : hoFunctor.obj N × D ⥤ hoFunctor.obj R :=
  (𝟭 _).prod nerveToHo ⋙ hoPair N (nerve D) ⋙ (hoFunctor.map S).toFunctor

/-- A family over the values of a functor, on homotopy categories. -/
theorem familyHo_comp_indexFunctor (h : S ≫ p = snd _ _ ≫ nerveMap F) :
    familyHo S ⋙ indexFunctor p = CategoryTheory.Prod.snd _ _ ⋙ F := by
  have h₁ : nerveToHo ⋙ indexFunctor (nerveMap F) = F :=
    CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ f =>
      indexFunctor_map (nerveMap F) (nerve.edgeMk f)
  have h₂ : mapHo S ⋙ indexFunctor p = mapHo (snd _ _) ⋙ indexFunctor (nerveMap F) := by
    rw [mapHo_comp_indexFunctor, h, mapHo_comp_indexFunctor]
  change (𝟭 _).prod nerveToHo ⋙ hoPair N (nerve D) ⋙ mapHo S ⋙ indexFunctor p = _
  rw [h₂, ← Functor.assoc (hoPair _ _), hoPair_comp_snd]
  exact congrArg (CategoryTheory.Prod.snd _ _ ⋙ ·) h₁

/-- Its arrows lie over those of the arguments. -/
theorem isHomLift_familyHo (h : familyHo S ⋙ indexFunctor p = CategoryTheory.Prod.snd _ _ ⋙ F)
    {Z Z' : hoFunctor.obj N × D} (f : Z ⟶ Z') :
    (indexFunctor p).IsHomLift (F.map f.2) ((familyHo S).map f) := by
  have : (familyHo S ⋙ indexFunctor p).IsHomLift (F.map f.2) f := by
    rw [h]
    exact IsHomLift.map (CategoryTheory.Prod.snd _ _ ⋙ F) f
  exact isHomLift_map_of_comp (familyHo S) (indexFunctor p) _ f

/-- A family that does not depend on its arguments, on homotopy categories. -/
theorem familyHo_fst_comp (i : N ⟶ R) : familyHo (fst N (nerve D) ≫ i) =
    CategoryTheory.Prod.fst _ _ ⋙ (hoFunctor.map i).toFunctor :=
  (congrArg (fun G => (𝟭 _).prod nerveToHo ⋙ hoPair N (nerve D) ⋙ G) (mapHo_comp _ i)).trans
    (congrArg (fun G => (𝟭 _).prod nerveToHo ⋙ G ⋙ mapHo i) (hoPair_comp_fst N (nerve D)))

end Families

variable {q : E ⟶ nerve PlainOperator.{w}} {r : R ⟶ nerve FactorisationOperad.{w}} {col : E ⟶ R}
  {y : (fibre q (nerveEquiv.symm (PlainOperator.moduleObject 0)) : SSet.{w}) _⦋0⦌}
  (Y : OrbitEmbedding q r col y)

/-- What holds for the action of the new colours over the module alone holds for that of colours
with the given labels. -/
theorem NewLabels.actOnModule_induction {J : NewLabels.{w} 0}
    {Q : ∀ c, (PlainOperator.besideModule.obj c ⟶ labelledModule.obj J) → Prop}
    (h : Q _ (LabelledOperator.act.app ((over (PlainOperator.moduleObject 0)).obj J))) :
    Q (colour.obj J) (actOnModule J) := by
  have key {c c' : FactorisationOperad.{w}} (hc : c = c') {a a' : _ ⟶ labelledModule.obj J}
      (ha : PlainOperator.besideModule.map (eqToHom hc) ≫ a = a') (h : Q c' a) : Q c a' := by
    subst hc ha
    simpa using h
  exact key (Functor.congr_obj over_comp_colours J).symm
    (eqToHom_comp_eq_heckeMap (cons_whole.{w} J.card Fin.elim0).symm _ ⟨_, rfl, fun _ => rfl⟩) h

/-- **The universal colours of modules with all sets of labels** are sheaves with an evaluation. -/
theorem OrbitEmbedding.exists_sheafEvaluation (hq : IsCoCartesianFibration q)
    (hr : IsCoCartesianFibration r) {i : N ⟶ E}
    (hi : i ≫ q = SSet.const (nerveEquiv.symm (PlainOperator.moduleObject 0)))
    {S : N ⊗ nerve (NewLabels.{w} 0) ⟶ R}
    (h : AreNaturallyEquivalentOver r
      ((β_ _ _).hom ≫ withLabels hi ≫ Y.restrict ≫ Y.adjoint ≫ pullback.fst _ _) S) :
    ∃ V : SheafEvaluation (indexFunctor r) (indexFunctor q) (hoFunctor.map Y.beside).toFunctor
      (hoFunctor.map i).toFunctor, V.sheaf = familyHo S := by
  have := hq.1
  have := hr.1
  have : Quasicategory E := quasicategory_of_innerFibration q
  have : Quasicategory R := quasicategory_of_innerFibration r
  let X₀ := PlainOperator.moduleObject.{w} 0
  let W := (𝟭 (hoFunctor.obj N)).prod (nerveToHo (C := NewLabels.{w} 0)) ⋙ hoPair N (nerve _)
  -- the modules with labels
  obtain ⟨M, hM⟩ : ∃ M : N ⊗ nerve (NewLabels.{w} 0) ⟶ relabelled q,
      M = ((β_ _ _).hom ≫ withLabels hi) ≫ Y.restrict := ⟨_, rfl⟩
  have hM₁ : M ≫ pullback.snd _ _ = snd _ _ ≫ nerveMap (NewLabels.over X₀) := by
    rw [hM, Category.assoc, Category.assoc, Y.restrict_comp, withLabels_snd,
      braiding_hom_fst_assoc]
  have hM₂ := Functor.congr_obj (familyHo_comp_indexFunctor hM₁)
  have hp : familyHo (M ≫ pullback.fst _ _) ⋙ indexFunctor q =
      CategoryTheory.Prod.snd _ _ ⋙ labelledModule := familyHo_comp_indexFunctor (by
    rw [Category.assoc, pullback.condition, reassoc_of% hM₁]
    rfl)
  -- the pullback to the labels
  obtain ⟨τ, hτ⟩ : ∃ τ : CategoryTheory.Prod.fst _ _ ⋙ (hoFunctor.map i).toFunctor ⟶
      familyHo (M ≫ pullback.fst _ _), ∀ Z, (indexFunctor q).IsStronglyCocartesian
        (LabelledOperator.toRelabel.app ((NewLabels.over X₀).obj Z.2)) (τ.app Z) := by
    have ht := Y.isTransportOf_restrict.comp_left ((β_ _ _).hom ≫ withLabels hi)
    rw [← Y.restrict_comp, Category.assoc _ _ ((matchedPairs _ _).ι ≫ fst _ _), withLabels_fst,
      braiding_hom_snd_assoc, ← Category.assoc _ Y.restrict, ← Category.assoc _ Y.restrict,
      ← hM] at ht
    obtain ⟨τ, hτ⟩ := ht.exists_natTrans
    exact familyHo_fst_comp (D := NewLabels.{w} 0) i ▸
      ⟨Functor.whiskerLeft W τ, fun Z => hM₂ Z ▸ hτ (W.obj Z)⟩
  -- the universal colours
  let S₀ := M ≫ Y.adjoint ≫ pullback.fst _ _
  have hs : familyHo S₀ ⋙ indexFunctor r = CategoryTheory.Prod.snd _ _ ⋙ NewLabels.colour :=
    (familyHo_comp_indexFunctor (F := NewLabels.over X₀ ⋙ LabelledOperator.colours) (by
      rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc Y.adjoint,
        show Y.adjoint ≫ _ = _ from Y.isOver.2.1, reassoc_of% hM₁]
      rfl)).trans (congrArg (CategoryTheory.Prod.snd _ _ ⋙ ·) NewLabels.over_comp_colours)
  obtain ⟨ev, hev⟩ := Y.exists_evaluation hq hr
  obtain ⟨v, hv⟩ : ∃ v : mapHo S₀ ⋙ mapHo Y.beside ⟶ mapHo (M ≫ pullback.fst _ _),
      ∀ x, v.app x = ev.app ((mapHo M).obj x) := by
    refine ⟨eqToHom ?_ ≫ Functor.whiskerLeft (mapHo M) ev ≫ eqToHom (mapHo_comp _ _).symm,
      fun x => ?_⟩
    · rw [← mapHo_comp, Category.assoc, mapHo_comp, Category.assoc]
      rfl
    · exact (congr (congrArg (· ≫ ·) (eqToHom_app _ _))
        (congrArg (_ ≫ ·) (eqToHom_app _ _))).trans
          ((Category.id_comp _).trans (Category.comp_id _))
  let V : SheafEvaluation (indexFunctor r) (indexFunctor q) (hoFunctor.map Y.beside).toFunctor
      (hoFunctor.map i).toFunctor :=
    { sheaf := familyHo S₀
      pull := familyHo (M ≫ pullback.fst _ _)
      toPull := τ
      eval := Functor.whiskerLeft W v
      isHomLift_sheaf := isHomLift_familyHo hs
      isHomLift_pull := isHomLift_familyHo hp
      isStronglyCocartesian_toPull := hτ
      isHomLift_eval := fun Z => NewLabels.actOnModule_induction
        (Q := fun c a => (indexFunctor q).IsHomLift a _) (hv _ ▸ (hev _ (hM₂ Z)).1)
      existsUnique := fun Z {K T} f {ψ} => NewLabels.actOnModule_induction (J := Z.2)
        (Q := fun c a => ∀ (f : T ⟶ c)
          (ψ : (mapHo Y.beside).obj K ⟶ (familyHo (M ≫ pullback.fst _ _)).obj Z),
            (indexFunctor q).IsHomLift (PlainOperator.besideModule.map f ≫ a) ψ →
              ∃! φ : K ⟶ (familyHo S₀).obj Z, (indexFunctor r).IsHomLift f φ ∧
                (mapHo Y.beside).map φ ≫ v.app (W.obj Z) = ψ)
          (hv (W.obj Z) ▸ (hev _ (hM₂ Z)).2 K) f ψ }
  -- the given sheaves
  have h₀ : AreNaturallyEquivalentOver r S₀ S := by simpa only [S₀, hM, Category.assoc] using h
  obtain ⟨H, H₀, H₁, hH, hH'⟩ :=
    (LanglandsSpectral.areNaturallyEquivalentOver_symm h₀).exists_invertibleTransformation
  have he (x) : IsIso ((homotopyHo H H₀ H₁).app x) := by
    obtain ⟨x, rfl⟩ := HomotopyCategory.mk_surjective x
    exact (MapEdge.isInvertibleTransformation_iff H H₀ H₁).1 hH' x
  have : IsIso (homotopyHo H H₀ H₁) := NatIso.isIso_of_isIso_app _
  let e := asIso (homotopyHo H H₀ H₁)
  refine V.exists_of_iso (keepsLifts_mapHo hr Y.beside_comp Y.isCoCartesianEdge_beside)
    (Functor.isoWhiskerLeft W e) fun Z => ?_
  have hl := CoarseFunctor.isHomLift_homotopyHo H₀ H₁ hH (W.obj Z)
  exact ((@IsHomLift.codomain_eq _ _ _ _ (indexFunctor r) _ _ _ _ _ _ hl).symm.trans
    (Functor.congr_obj hs Z)) ▸ hl

end SatakeTheory
