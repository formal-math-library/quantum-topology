import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.UniversalTransformation

/-!
# Transformations of universal colours and the labels of the module

A module that has no labels, with new labels beside it, and the same module with these labels have
the same universal colours.  So a transformation of universal colours is invertible at the one
exactly if it is so at the other.

See more: Lurie, *Higher algebra*, Section 7.3.2.

## Main results

* `SatakeTheory.CoarseFunctor.isIso_fibre_iff_of_isPullback`: isomorphisms of a fibre of a pullback.
* `SatakeTheory.CoarseFunctor.isIso_mateAt_iff_of_labelled`
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat LanglandsStatement
open InfinityCat.SegalFibration (mapHo homotopyHo)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory.CoarseFunctor

open LabelledOperator ColourEmbedding

attribute [local instance] quasicategory_fibre

/-- An edge of a fibre of a pullback is invertible if it is so before the pullback. -/
theorem isIso_fibre_iff_of_isPullback {X X' S S' : SSet.{w}} {t : X' ⟶ X} {p' : X' ⟶ S'}
    {p : X ⟶ S} {g : S' ⟶ S} [Quasicategory S] [Quasicategory X] [InnerFibration p]
    [InnerFibration p'] (sq : IsPullback t p' p g) {s : S' _⦋0⦌}
    {x y : (fibre p' s : SSet.{w}) _⦋0⦌} (e : Edge x y) :
    IsIso (HomotopyCategory.homMk e.toTruncated) ↔
      IsIso (HomotopyCategory.homMk (e.map ((fibre p' s).ι ≫ t)).toTruncated) := by
  refine ⟨fun _ => isIso_homMk_map _ e, fun h => ?_⟩
  have hc : IsCoCartesianEdge p (t.app _ e.edge.1) := isCoCartesianEdge_of_isInvertibleEdge
    inferInstance (e.map ((fibre p' s).ι ≫ t)) ((isInvertibleEdge_iff_isIso_homMk _).2 h)
  exact isIso_homMk_of_invStruct (IsCoCartesianEdge.invStruct_fibre e (.of_isPullback sq hc)).some

variable {E₁ E₂ R : SSet.{w}} {q₁ : E₁ ⟶ nerve PlainOperator.{w}}
  {q₂ : E₂ ⟶ nerve PlainOperator.{w}} {r : R ⟶ nerve FactorisationOperad.{w}} {col₁ : E₁ ⟶ R}
  {col₂ : E₂ ⟶ R} {Y₁ : ColourEmbedding q₁ r col₁} {Y₂ : ColourEmbedding q₂ r col₂} {Φ : E₁ ⟶ E₂}
  (hΦ : Φ ≫ q₂ = q₁) {T : relabelled q₁ ⊗ Δ[1] ⟶ newColours r} (T₀ : ι₀ ≫ T = Y₁.adjoint)
  (T₁ : ι₁ ≫ T = relabelledMap Φ hΦ ≫ Y₂.adjoint)
  (hT : T ≫ pullback.snd _ _ = fst _ _ ≫ pullback.snd _ _)
  [InnerFibration (pullback.snd r (nerveMap colours))]

/-- **A transformation of universal colours does not see the labels of the module.** -/
theorem isIso_mateAt_iff_of_labelled (hr : IsCoCartesianFibration r)
    (hq₁ : IsCoCartesianFibration q₁)
    (hc : ∀ e, IsCoCartesianEdge q₁ e → IsCoCartesianEdge q₂ (Φ.app _ e))
    (h₁ : ∀ S : LabelledOperator.{w}, Y₁.Keeps S.toLabelled)
    (h₂ : ∀ S : LabelledOperator.{w}, Y₂.Keeps S.toLabelled) {m : ℕ} {l : Fin 0 → Fin (m + 1)}
    {x : (fibre (pullback.snd q₁ (nerveMap relabel))
      (nerveEquiv.symm ⟨PlainOperator.moduleObject 0, m, l⟩) : SSet.{w}) _⦋0⦌}
    {x' : (fibre (pullback.snd q₁ (nerveMap relabel))
      (nerveEquiv.symm (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m)) : SSet.{w}) _⦋0⦌}
    (hx : (pullback.fst q₁ (nerveMap relabel)).app _ x.1 =
      (pullback.fst q₁ (nerveMap relabel)).app _ x'.1) :
    IsIso (mateAt hΦ T₀ T₁ hT x) ↔ IsIso (mateAt hΦ T₀ T₁ hT x') := by
  have := hr.1
  have := hq₁.1
  have := quasicategory_of_innerFibration r
  let P := IsPullback.of_hasPullback r (nerveMap colours)
  let P₁ := IsPullback.of_hasPullback q₁ (nerveMap relabel)
  let P₂ := IsPullback.of_hasPullback q₂ (nerveMap relabel)
  let t := pullback.fst r (nerveMap colours)
  have t₀ : ι₀ ≫ T ≫ t = Y₁.adjoint ≫ t := by rw [← Category.assoc, T₀]
  have t₁ : ι₁ ≫ T ≫ t = (relabelledMap Φ hΦ ≫ Y₂.adjoint) ≫ t := by rw [← Category.assoc, T₁]
  -- the values before the pullback
  have key {S : LabelledOperator.{w}} (z : (fibre (pullback.snd q₁ (nerveMap relabel))
      (nerveEquiv.symm S) : SSet.{w}) _⦋0⦌) : IsIso (mateAt hΦ T₀ T₁ hT z) ↔
        IsIso ((homotopyHo (T ≫ t) t₀ t₁).app (HomotopyCategory.mk z.1)) := by
    refine (isIso_fibre_iff_of_isPullback P (MapEdge.component (fibreTransformation T hT _)
      (ι₀_fibreTransformation hT _ Y₁.isOver.2.1 T₀)
      (ι₁_fibreTransformation_comp hT _ (relabelledMap_snd hΦ) Y₂.isOver.2.1 T₁) z)).trans ?_
    refine iff_of_eq (congrArg (fun e => IsIso (HomotopyCategory.homMk e)) (Truncated.Edge.ext ?_))
    exact congrArg (t.app _) (Adjunction.component_edge_of_comp_ι (fibreTransformation_ι T hT _) z)
  rw [key, key]
  -- the edge between the modules
  let S : LabelledOperator.{w} := ⟨PlainOperator.moduleObject 0, m, l⟩
  let f := nerve.edgeMk (toLabelled S)
  let a := pullback.fst q₁ (nerveMap relabel)
  let b := pullback.snd q₁ (nerveMap relabel)
  have hid : relabel.map (toLabelled S) = 𝟙 (relabel.obj S) := relabelMap_toLabelled S
  have hf : (nerveMap relabel).app _ f.edge = (nerve PlainOperator.{w}).σ 0
      ((nerveMap relabel).app _ (nerveEquiv.symm S)) :=
    (nerveMap_app_mk₁ relabel _).trans ((congrArg ComposableArrows.mk₁ hid).trans
      ((nerve.σ_zero_nerveEquiv_symm (relabel.obj S)).symm.trans
        (congrArg ((nerve PlainOperator.{w}).σ 0) (nerveMap_app_mk₀ relabel S).symm)))
  have hS : b.app _ x.1 = nerveEquiv.symm S := (vertex_mem_fibre_iff _ _ _).1 x.2
  have hS' : b.app _ x'.1 = nerveEquiv.symm (labelled _ m) := (vertex_mem_fibre_iff _ _ _).1 x'.2
  obtain ⟨e, he, he'⟩ := exists_app_of_isPullback P₁ (E₁.σ 0 (a.app _ x.1)) f.edge (by
    have h : q₁.app _ (a.app _ x.1) = (nerveMap relabel).app _ (b.app _ x.1) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app P₁.w _) x.1
    rw [σ_naturality_apply, h, hS]
    exact hf.symm)
  have hec : IsCoCartesianEdge q₁ (a.app _ e) := he ▸ isCoCartesianEdge_σ hq₁.1 _
  let ε : Edge x.1 x'.1 := Edge.mk e
    (app_ext_of_isPullback P₁
      (by rw [δ_naturality_apply, he]; exact δ_comp_σ_succ_apply (0 : Fin 1) _)
      (by rw [δ_naturality_apply, he']; exact f.src_eq.trans hS.symm))
    (app_ext_of_isPullback P₁
      (by rw [δ_naturality_apply, he, ← hx]; exact δ_comp_σ_self_apply (0 : Fin 1) _)
      (by rw [δ_naturality_apply, he']; exact f.tgt_eq.trans hS'.symm))
  -- its values are invertible before the pullback
  have inv {c d : (newColours r) _⦋0⦌} (u : Edge c d)
      (hu : IsCoCartesianEdge (pullback.snd r (nerveMap colours)) u.edge)
      (hf : (pullback.snd r (nerveMap colours)).app _ u.edge = f.edge) :
      IsIso (HomotopyCategory.homMk (u.map t).toTruncated) := by
    obtain ⟨I⟩ := (hr.isCoCartesianEdge_app_of_isPullback P hu).invStruct_of_degenerate
      (s := nerveEquiv.symm (colours.obj S)) (by
        have h := ConcreteCategory.congr_hom (NatTrans.congr_app P.w (op ⦋1⦌)) u.edge
        refine h.trans ((congrArg ((nerveMap colours).app _) hf).trans ?_)
        exact (nerveMap_app_mk₁ colours _).trans ((congrArg ComposableArrows.mk₁
          (colours_map_toLabelled_eq_id S)).trans (nerve.σ_zero_nerveEquiv_symm _).symm))
    exact isIso_homMk_of_invStruct (I.ofEq (hom' := u.map t) rfl)
  have i₁ : IsIso ((mapHo (Y₁.adjoint ≫ t)).map (HomotopyCategory.homMk ε.toTruncated)) := by
    refine inv (ε.map Y₁.adjoint) (h₁ S e he' (.of_isPullback P₁ hec)) ?_
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app Y₁.isOver.2.1 _) e).trans he'
  have i₂ : IsIso ((mapHo ((relabelledMap Φ hΦ ≫ Y₂.adjoint) ≫ t)).map
      (HomotopyCategory.homMk ε.toTruncated)) := by
    have hb : (pullback.snd q₂ (nerveMap relabel)).app _ ((relabelledMap Φ hΦ).app _ e) = f.edge :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app (relabelledMap_snd hΦ) _) e).trans he'
    refine inv ((ε.map (relabelledMap Φ hΦ)).map Y₂.adjoint)
      (h₂ S ((relabelledMap Φ hΦ).app _ e) hb (.of_isPullback P₂ ?_)) ?_
    · have h : relabelledMap Φ hΦ ≫ pullback.fst _ _ = a ≫ Φ := pullback.lift_fst _ _ _
      exact (congrArg (IsCoCartesianEdge q₂)
        (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋1⦌)) e)).mpr (hc _ hec)
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app Y₂.isOver.2.1 _) _).trans hb
  have h := (homotopyHo (T ≫ t) t₀ t₁).naturality (HomotopyCategory.homMk ε.toTruncated)
  rw [← isIso_comp_right_iff _ ((mapHo ((relabelledMap Φ hΦ ≫ Y₂.adjoint) ≫ t)).map
    (HomotopyCategory.homMk ε.toTruncated)), ← h, isIso_comp_left_iff]

end SatakeTheory.CoarseFunctor

end
