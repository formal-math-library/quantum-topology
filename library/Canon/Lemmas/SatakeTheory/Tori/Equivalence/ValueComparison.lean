import Canon.Lemmas.SatakeTheory.Tori.Equivalence.UniversalColours
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.UniversalValues

/-!
# Values of colours under a map of embedded families

A map between two families that agrees with their maps to the sections of colours is compared with
the values of colours: there is a universal morphism from the value in the second family to the
image of that in the first.  It is invertible as soon as it is when the colours beside the module
are forgotten.

See more: Lurie, *Higher algebra*, Section 4.7.4.

## Main results

* `SatakeTheory.ColourEmbedding.exists_valueComparison`: the universal morphisms.
* `SatakeTheory.ColourEmbedding.isIso_comparison_of_toModuleAlone`: the universal morphism is
  invertible if it is without the colours beside the module.
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat LanglandsStatement LanglandsTheory CategoryTheory.SegalAction
open InfinityCat.SegalFibration (mapHo mapHo_comp mapHo_comp_indexFunctor)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace InfinityCat.Adjunction

variable {D : Type w} [Category.{0} D] {M N : SSet.QCat.{w}} {pM : M.obj ⟶ nerve D}
  {pN : N.obj ⟶ nerve D} {F : M ⟶ N} {G : N ⟶ M} {adj : InfinityCat.Adjunction F G}

/-- The unit lies over identities. -/
theorem IsOver.isHomLift_unit (h : adj.IsOver pM pN)
    (x : ((truncation 2).obj M.obj).HomotopyCategory) :
    (indexFunctor pM).IsHomLift (𝟙 ((indexFunctor pM).obj x))
      (adj.homotopyCategoryAdjunction.unit.app x) := by
  obtain ⟨k, rfl⟩ := HomotopyCategory.mk_surjective x
  have key (k : M.obj _⦋0⦌) : pM.app _ (SSet.yonedaEquiv
      (CartesianMonoidalCategory.lift (SSet.const k) (𝟙 Δ[1]) ≫ adj.unit)) =
        ComposableArrows.mk₁ (𝟙 (nerveEquiv (pM.app _ k))) := by
    rw [← SSet.yonedaEquiv_comp, Category.assoc, h.2.2.1, component_fst_comp]
    exact (mk₁_id_eq _).symm
  exact isHomLift_homMk pM _ _ (key k)

/-- The counit lies over identities. -/
theorem IsOver.isHomLift_counit (h : adj.IsOver pM pN)
    (y : ((truncation 2).obj N.obj).HomotopyCategory) :
    (indexFunctor pN).IsHomLift (𝟙 ((indexFunctor pN).obj y))
      (adj.homotopyCategoryAdjunction.counit.app y) := by
  obtain ⟨k, rfl⟩ := HomotopyCategory.mk_surjective y
  have key (k : N.obj _⦋0⦌) : pN.app _ (SSet.yonedaEquiv
      (CartesianMonoidalCategory.lift (SSet.const k) (𝟙 Δ[1]) ≫ adj.counit)) =
        ComposableArrows.mk₁ (𝟙 (nerveEquiv (pN.app _ k))) := by
    rw [← SSet.yonedaEquiv_comp, Category.assoc, h.2.2.2.1, component_fst_comp]
    exact (mk₁_id_eq _).symm
  exact isHomLift_homMk pN _ _ (key k)

end InfinityCat.Adjunction

namespace SatakeTheory.ColourEmbedding

open LabelledOperator

variable {R : SSet.{w}} {r : R ⟶ nerve FactorisationOperad.{w}}

section Colours

variable {E : SSet.{w}} {q : E ⟶ nerve PlainOperator.{w}} {col : E ⟶ R}

/-- Segal's condition along one arrow for a map over a given family. -/
theorem isTensored_of_eq {D : Type w} [Category.{0} D] {C M : SSet.{w}} {p : C ⟶ nerve D}
    {κ : M ⟶ C} {pM : M ⟶ nerve D} (hκ : κ ≫ p = pM) (hp : IsCoCartesianFibration p)
    (hM : IsCoCartesianFibration pM)
    (hc : ∀ e, IsCoCartesianEdge pM e → IsCoCartesianEdge p (κ.app _ e)) {Y Z : D} (g : Y ⟶ Z)
    {a : (fibre pM (nerveEquiv.symm Y) : SSet.{w}) ⟶ fibre pM (nerveEquiv.symm Z)}
    (ha : IsAssociatedFunctor pM (nerve.edgeMk g) a)
    (h : IsEquivalence (lift (fibreMap κ hκ (nerveEquiv.symm Y)) a)) :
    IsTensored (indexFunctor p) (mapHo κ) Z fun d t => (⟨d, t⟩ : Σ d, d ⟶ Z) = ⟨Y, g⟩ := by
  subst hκ
  exact isTensored_of_arrow hp hM hc g ha h

/-- The colours beside modules with labels. -/
abbrev besideColours (hcol : col ≫ r = q ≫ nerveMap PlainOperator.colours) :
    relabelled q ⟶ pullback r (nerveMap (relabel ⋙ PlainOperator.colours)) :=
  pullback.lift (pullback.fst _ _ ≫ col) (pullback.snd _ _) (by
    rw [Category.assoc, hcol, pullback.condition_assoc]
    rfl)

/-- They lie over the operators. -/
theorem besideColours_snd (hcol : col ≫ r = q ≫ nerveMap PlainOperator.colours) :
    besideColours hcol ≫ pullback.snd _ _ = pullback.snd _ _ :=
  pullback.lift_snd _ _ _

/-- **Modules with labels are pairs** of the colours beside them and a module alone. -/
theorem isTensored_besideColours (hq : IsCoCartesianFibration q) (hr : IsCoCartesianFibration r)
    (hcol : col ≫ r = q ≫ nerveMap PlainOperator.colours)
    (hcc : ∀ e, IsCoCartesianEdge q e → IsCoCartesianEdge r (col.app _ e))
    (hid : ∀ {X : PlainOperator.{w}} {n : ℕ} (f : X ⟶ PlainOperator.moduleObject n),
      (∀ a, HeckeActionOperad.Hom.act f a = none) →
      Function.Bijective (HeckeActionOperad.Hom.label f) →
      ∃ F : (fibre q (nerveEquiv.symm X) : SSet.{w}) ⟶
          fibre q (nerveEquiv.symm (PlainOperator.moduleObject n)),
        IsAssociatedFunctor q (nerve.edgeMk f) F ∧ IsEquivalence (lift (colourMap hcol _) F))
    (T : LabelledOperator.{w}) :
    IsTensored (indexFunctor (pullback.snd r (nerveMap (relabel ⋙ PlainOperator.colours))))
      (mapHo (besideColours hcol)) T.moduleAlone fun d t =>
        (⟨d, t⟩ : Σ d, d ⟶ T.moduleAlone) = ⟨T, T.toModuleAlone⟩ := by
  have sC := IsPullback.of_hasPullback r (nerveMap (relabel.{w} ⋙ PlainOperator.colours))
  have sE := IsPullback.of_hasPullback q (nerveMap relabel.{w})
  have hpE : IsCoCartesianFibration (pullback.snd q (nerveMap relabel)) := .of_isPullback sE hq
  have hpC := hr.of_isPullback sC
  obtain ⟨b, hb⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hpE
    (nerve.edgeMk T.toModuleAlone)
  obtain ⟨F, hF, hcF⟩ := hid (relabel.map T.toModuleAlone) (fun _ => rfl) Function.bijective_id
  have h := isEquivalence_lift_colours_baseChange hq hr hcol sE sC (besideColours_snd hcol)
    (pullback.lift_fst _ _ _) T.toModuleAlone hF hcF hb
  refine isTensored_of_eq (besideColours_snd hcol) hpC hpE (fun e he => .of_isPullback sC ?_)
    T.toModuleAlone hb h
  have : IsCoCartesianEdge r ((pullback.fst q (nerveMap relabel) ≫ col).app _ e) :=
    hcc _ (hq.isCoCartesianEdge_app_of_isPullback sE he)
  rwa [← pullback.lift_fst (f := r) (g := nerveMap (relabel ⋙ PlainOperator.colours))
    (pullback.fst q (nerveMap relabel) ≫ col) (pullback.snd _ _) (by
      rw [Category.assoc, hcol, pullback.condition_assoc]
      rfl)] at this

end Colours

variable {E₁ E₂ : SSet.{w}} {q₁ : E₁ ⟶ nerve PlainOperator.{w}} {q₂ : E₂ ⟶ nerve PlainOperator.{w}}
  {col₁ : E₁ ⟶ R} {col₂ : E₂ ⟶ R}

/-- A map of families on the modules with labels keeps the operators. -/
theorem relabelledMap_snd {Φ : E₁ ⟶ E₂} (hΦ : Φ ≫ q₂ = q₁) :
    relabelledMap Φ hΦ ≫ pullback.snd _ _ = pullback.snd _ _ :=
  pullback.lift_snd _ _ _

/-- A map that keeps coCartesian edges does so on modules with labels. -/
theorem isCoCartesianEdge_relabelledMap (hq₁ : IsCoCartesianFibration q₁) {Φ : E₁ ⟶ E₂}
    (hΦ : Φ ≫ q₂ = q₁) (hc : ∀ e, IsCoCartesianEdge q₁ e → IsCoCartesianEdge q₂ (Φ.app _ e))
    {e : (relabelled q₁) _⦋1⦌} (he : IsCoCartesianEdge (pullback.snd _ _) e) :
    IsCoCartesianEdge (pullback.snd _ _) ((relabelledMap Φ hΦ).app _ e) := by
  refine .of_isPullback (IsPullback.of_hasPullback q₂ (nerveMap relabel)) ?_
  have h : relabelledMap Φ hΦ ≫ pullback.fst _ _ = pullback.fst _ _ ≫ Φ := pullback.lift_fst _ _ _
  change IsCoCartesianEdge q₂ ((relabelledMap Φ hΦ ≫ pullback.fst _ _).app _ e)
  rw [h]
  exact hc _ (hq₁.isCoCartesianEdge_app_of_isPullback (IsPullback.of_hasPullback q₁ _) he)

variable (Y₁ : ColourEmbedding q₁ r col₁) (Y₂ : ColourEmbedding q₂ r col₂)

/-- **The values of colours are compared** by a map between two families that agrees with their maps
to the sections: the comparison lies over identities and is universal. -/
theorem exists_valueComparison (hr : IsCoCartesianFibration r) (hq₁ : IsCoCartesianFibration q₁)
    (hq₂ : IsCoCartesianFibration q₂) (hk₁ : ∀ X : LabelledOperator.{w}, Y₁.Keeps X.toLabelled)
    (hk₂ : ∀ X : LabelledOperator.{w}, Y₂.Keeps X.toLabelled) {Φ : E₁ ⟶ E₂} (hΦ : Φ ≫ q₂ = q₁)
    (hc : ∀ e, IsCoCartesianEdge q₁ e → IsCoCartesianEdge q₂ (Φ.app _ e))
    (h : AreNaturallyEquivalentOver (SectionFamily.proj _ _) (Φ ≫ Y₂.map) Y₁.map) :
    ∃ w : mapHo Y₂.orbit ⟶ mapHo Y₁.orbit ⋙ mapHo (relabelledMap Φ hΦ),
      (∀ V, (indexFunctor (pullback.snd q₂ (nerveMap relabel))).IsHomLift
        (𝟙 ((indexFunctor (pullback.snd r (nerveMap colours))).obj V)) (w.app V)) ∧
      ∀ V z, Function.Bijective fun g : (mapHo Y₁.orbit).obj V ⟶ z =>
        w.app V ≫ (mapHo (relabelledMap Φ hΦ)).map g := by
  have hp : IsCoCartesianFibration (pullback.snd r (nerveMap colours)) :=
    .of_isPullback (IsPullback.of_hasPullback _ _) hr
  have h₁ : IsCoCartesianFibration (pullback.snd q₁ (nerveMap relabel)) :=
    .of_isPullback (IsPullback.of_hasPullback _ _) hq₁
  have h₂ : IsCoCartesianFibration (pullback.snd q₂ (nerveMap relabel)) :=
    .of_isPullback (IsPullback.of_hasPullback _ _) hq₂
  have a₁ : Y₁.adjoint ≫ pullback.snd r (nerveMap colours) = pullback.snd _ _ := Y₁.isOver.2.1
  have a₂ : Y₂.adjoint ≫ pullback.snd r (nerveMap colours) = pullback.snd _ _ := Y₂.isOver.2.1
  obtain ⟨⟨F, i, hi, -⟩, (rfl : F = _)⟩ := exists_linearHom hp (κ := Y₁.adjoint) (γ := Y₂.adjoint)
    (a₁.symm ▸ h₁) (a₂.symm ▸ h₂) (relabelledMap Φ hΦ)
    (equivalent_adjoint hr Y₁ Y₂ hk₁ hk₂ hΦ h) fun e he => by
      rw [a₁] at he
      rw [a₂]
      exact isCoCartesianEdge_relabelledMap hq₁ hΦ hc he
  obtain ⟨w, hw, hw'⟩ := Y₁.adjunction.homotopyCategoryAdjunction.exists_comparison
    Y₂.adjunction.homotopyCategoryAdjunction i
  refine ⟨w, fun V => ?_, hw'⟩
  have e : mapHo Y₂.orbit ⋙ indexFunctor (pullback.snd q₂ (nerveMap relabel)) =
      indexFunctor (pullback.snd r (nerveMap colours)) := by
    rw [mapHo_comp_indexFunctor, Y₂.orbit_comp]
  rw [hw]
  exact Adjunction.isHomLift_comparison _ _ i e (Y₁.isOver.isHomLift_unit V) (hi _)
    (Y₂.isOver.isHomLift_counit _)

/-- The universal comparison is invertible as soon as it is when the colours are forgotten. -/
theorem isIso_comparison_of_toModuleAlone (hr : IsCoCartesianFibration r)
    (hq₁ : IsCoCartesianFibration q₁) (hq₂ : IsCoCartesianFibration q₂)
    (hcol₁ : col₁ ≫ r = q₁ ≫ nerveMap PlainOperator.colours)
    (hcol₂ : col₂ ≫ r = q₂ ≫ nerveMap PlainOperator.colours)
    {T : LabelledOperator.{w}}
    (hT₁ : IsTensored (indexFunctor (pullback.snd r (nerveMap (relabel ⋙ PlainOperator.colours))))
      (mapHo (besideColours hcol₁)) T.moduleAlone fun d t =>
        (⟨d, t⟩ : Σ d, d ⟶ T.moduleAlone) = ⟨T, T.toModuleAlone⟩)
    (hT₂ : IsTensored (indexFunctor (pullback.snd r (nerveMap (relabel ⋙ PlainOperator.colours))))
      (mapHo (besideColours hcol₂)) T.moduleAlone fun d t =>
        (⟨d, t⟩ : Σ d, d ⟶ T.moduleAlone) = ⟨T, T.toModuleAlone⟩)
    {Φ : E₁ ⟶ E₂} (hΦ : Φ ≫ q₂ = q₁)
    (hc : ∀ e, IsCoCartesianEdge q₁ e → IsCoCartesianEdge q₂ (Φ.app _ e))
    (hΦc : AreNaturallyEquivalentOver r (Φ ≫ col₂) col₁)
    {w : mapHo Y₂.orbit ⟶ mapHo Y₁.orbit ⋙ mapHo (relabelledMap Φ hΦ)}
    (hw₀ : ∀ V, (indexFunctor (pullback.snd q₂ (nerveMap relabel))).IsHomLift
      (𝟙 ((indexFunctor (pullback.snd r (nerveMap colours))).obj V)) (w.app V))
    (hw : ∀ V z, Function.Bijective fun g : (mapHo Y₁.orbit).obj V ⟶ z =>
      w.app V ≫ (mapHo (relabelledMap Φ hΦ)).map g)
    {x V : ((truncation 2).obj (newColours r)).HomotopyCategory} (ψ : x ⟶ V)
    (hψ : (indexFunctor (pullback.snd r (nerveMap colours))).IsStronglyCocartesian
      T.toModuleAlone ψ)
    (h : IsIso (w.app V)) : IsIso (w.app x) := by
  have sC := IsPullback.of_hasPullback r (nerveMap (relabel.{w} ⋙ PlainOperator.colours))
  have hpC := hr.of_isPullback sC
  have hpR : IsCoCartesianFibration (pullback.snd r (nerveMap colours)) :=
    .of_isPullback (IsPullback.of_hasPullback _ _) hr
  have h₁ : IsCoCartesianFibration (pullback.snd q₁ (nerveMap relabel)) :=
    .of_isPullback (IsPullback.of_hasPullback _ _) hq₁
  have h₂ : IsCoCartesianFibration (pullback.snd q₂ (nerveMap relabel)) :=
    .of_isPullback (IsPullback.of_hasPullback _ _) hq₂
  have := hpR.1
  have := h₁.1
  have := h₂.1
  have := quasicategory_of_innerFibration (pullback.snd r (nerveMap colours))
  have := quasicategory_of_innerFibration (pullback.snd q₁ (nerveMap relabel))
  have := quasicategory_of_innerFibration (pullback.snd q₂ (nerveMap relabel))
  have b₁ := besideColours_snd hcol₁
  have b₂ := besideColours_snd hcol₂
  have e₁ : mapHo (besideColours hcol₁) ⋙ indexFunctor (pullback.snd r _) =
      indexFunctor (pullback.snd q₁ (nerveMap relabel)) := by
    rw [mapHo_comp_indexFunctor, b₁]
  have e₂ : mapHo (besideColours hcol₂) ⋙ indexFunctor (pullback.snd r _) =
      indexFunctor (pullback.snd q₂ (nerveMap relabel)) := by
    rw [mapHo_comp_indexFunctor, b₂]
  obtain ⟨⟨F, i, hi, hFc⟩, (rfl : F = _)⟩ := exists_linearHom hpC (b₁.symm ▸ h₁) (b₂.symm ▸ h₂)
    (relabelledMap Φ hΦ)
    (areNaturallyEquivalentOver_of_isPullback sC hr
      (by rw [Category.assoc, b₂, b₁, relabelledMap, pullback.lift_snd]) (by
        have h := CatTransfer.areNaturallyEquivalentOver_comp_left
          (pullback.fst q₁ (nerveMap relabel)) hΦc
        simpa only [besideColours, relabelledMap, Category.assoc, pullback.lift_fst,
          pullback.lift_fst_assoc] using h)) fun e he => by
      rw [b₁] at he
      rw [b₂]
      exact isCoCartesianEdge_relabelledMap hq₁ hΦ hc he
  have k₁ := isStronglyCocartesian_map hpR Y₁.orbit Y₁.orbit_comp
    (fun e => Y₁.isCoCartesianEdge_orbit) T.toModuleAlone ψ hψ
  have k₂ := isStronglyCocartesian_map hpR Y₂.orbit Y₂.orbit_comp
    (fun e => Y₂.isCoCartesianEdge_orbit) T.toModuleAlone ψ hψ
  rw [← e₁] at k₁
  rw [← e₂] at k₂
  have hx : (indexFunctor (pullback.snd r (nerveMap colours))).obj x = T :=
    IsHomLift.domain_eq _ T.toModuleAlone ψ
  have hV : (indexFunctor (pullback.snd r (nerveMap colours))).obj V = T.moduleAlone :=
    IsHomLift.codomain_eq _ T.toModuleAlone ψ
  have hwx := hw₀ x
  have hwV := hw₀ V
  rw [← e₂, hx] at hwx
  rw [← e₂, hV] at hwV
  exact isIso_of_universal hT₁ hT₂ ⟨mapHo (relabelledMap Φ hΦ), i, hi, hFc⟩ rfl k₁ k₂ hwx
    (hw x) h hwV (w.naturality ψ)

end SatakeTheory.ColourEmbedding

end
