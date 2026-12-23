/-
Closing the two punctures of a sphere.
-/
import Canon.Lemmas.DGGPR.PlainCobordism
import Canon.Lemmas.Supplements.CollarDrawings.TwoPoints

/-!
# Closing the two punctures of a sphere

In a cylinder over the sphere with two punctures both may end at a coupon.  Then a drawing in the
solid ball is closed, and the ball is that without a drawing times the value of the closed drawing.

## Main definitions

* `Supplements.BallModel.plainSurface`: the sphere without punctures.
* `Supplements.BallModel.closing`: the cylinder with a coupon.

## Main results

* `Supplements.BallModel.isSkeinRelation_filling`: graphical calculus in the ball.
* `Supplements.BallModel.map_closing`: **the value of a closed drawing.**
-/

universe v u

open BordismB CategoryTheory DGGPR FurtherTheorems.GeneralisedOrbifolds MonoidalCategory RibbonGraphB
  Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace Supplements.BallModel

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] (B : BallModel)

/-- The sphere without punctures. -/
def plainSurface : DecoratedSurface C :=
  B.disc.surface B.sphere (RibbonDiagramB.boundary FreeMonoidalCategory.unit)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem marks_plainSurface : (B.plainSurface (C := C)).marks = ∅ :=
  eq_empty_iff_forall_notMem.2 fun _ ⟨a, _⟩ => a.2.elim

variable {X Y : C}

/-- The cylinder over the sphere in which both punctures end at the coupon `b`. -/
def closing (b : Y ⊗ Xᘁ ⟶ 𝟙_ C) : DecoratedCobordism (B.surface X Y) B.plainSurface where
  toBordismB := .cylinder _
  graph := PlaneDisc.cylinderGraph B.sphere B.disc exists_isCylinderReparam.choose_spec
    (drawing ((RibbonDiagramB.coupon (row X Y) .unit b).comp (.id _)))
  weight := 0

variable {k : Type v} [Field k] [Preadditive C] [Linear k C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **Graphical calculus in the ball.** -/
theorem isSkeinRelation_filling {n : ℕ} (c : Fin n → k)
    (D : Fin n → RibbonDiagramB C (.of (X, true)) (.of (Y, true)))
    (N : RibbonDiagramB C (row X Y) (row X Y)) (h : ∑ i, c i • (D i).eval θ = 0) :
    IsSkeinRelation θ c fun i => (B.filling (D i) N).graph := by
  obtain ⟨β, T, hβ, -, hT⟩ := B.exists_cube X Y
  choose F hF using fun i => (D i).isDrawn
  exact ⟨β, _, _, F, D, hβ, fun i j => (hT (D i) N).2.trans (hT (D j) N).2.symm,
    fun i => (hT (D i) N).1.trans (congrArg _ (hF i).symm), fun i => ⟨F i, .refl _, hF i⟩, h⟩

/-- Skein relations only see the figures of the graphs. -/
theorem _root_.FurtherTheorems.GeneralisedOrbifolds.IsSkeinRelation.congr_figure
    {S S' : DecoratedSurface C} {W : BordismB S.surface S'.surface} {n : ℕ} {c : Fin n → k}
    {R R' : Fin n → CobordismGraph (S := S) (S' := S') W} (h : IsSkeinRelation θ c R)
    (e : ∀ i, (R' i).figure = (R i).figure) : IsSkeinRelation θ c R' := by
  obtain ⟨β, X, Y, D, E, hβ, h₁, h₂, h₃, h₄⟩ := h
  simp only [← e] at h₁ h₂
  exact ⟨β, X, Y, D, E, hβ, h₁, h₂, h₃, h₄⟩

variable {obj : DecoratedSurface C → ModuleCat.{v} k}
  (map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T))
  (u : 𝟙_ (ModuleCat.{v} k) ≅ obj DecoratedSurface.empty)

/-- **The value of a closed drawing.**  In every theory that respects composition and graphical
calculus, the cylinder with a coupon takes a filling to the solid ball without a drawing times the
value of the closed drawing. -/
theorem map_closing
    (hcomp : ∀ {S T U : DecoratedSurface C} (M : DecoratedCobordism S T)
      (N : DecoratedCobordism T U) (P : DecoratedCobordism S U), M.IsGluing N P →
        map P = map M ≫ map N)
    (hcalc : ∀ {S T : DecoratedSurface C} (W : BordismB S.surface T.surface) {n : ℕ} (c : Fin n → k)
      (R : Fin n → CobordismGraph W), IsSkeinRelation θ c R →
        ∑ i, c i • map (⟨W, R i, 0⟩ : DecoratedCobordism S T) = 0)
    {D : RibbonDiagramB C (.of (X, true)) (.of (Y, true))}
    {N : RibbonDiagramB C (row X Y) (row X Y)} {b : Y ⊗ Xᘁ ⟶ 𝟙_ C} {a : k}
    (h : η_ X Xᘁ ≫ (D.eval θ ▷ Xᘁ) ≫ N.eval θ ≫ b = a • 𝟙 (𝟙_ C)) :
    (map (B.closing b)).hom (DefectTQFT.fillingVector map u (B.filling D N)) =
      a • DefectTQFT.fillingVector map u
        (.plain (S := .empty) rfl B.marks_plainSurface B.ball 0) := by
  let o : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit := .id _
  let c : RibbonDiagramB C (row X Y) FreeMonoidalCategory.unit := .coupon _ _ b
  obtain ⟨H, hH⟩ := (drawing (beside (.cup X) D N)).exists_isStack (drawing (c.comp (.id _)))
  have hH' : H.figure = (drawing (beside (.cup X) D N)).figure.map (squeeze false) ⊔
      (drawing (c.comp (.id _))).figure.map (squeeze true) := Prod.ext hH.1 hH.2
  rw [figure_drawing, figure_drawing] at hH'
  have e := hcomp _ _ _ (PlaneDisc.isGluing_collarGraph B.sphere B.disc B.ball
    exists_isCylinderReparam.choose_spec hH 0)
  let P : RibbonDiagramB C FreeMonoidalCategory.unit (row X Y) :=
    (RibbonDiagramB.cup X).comp ((D.tensor (.id _)).comp N)
  have hrel := PlaneDisc.isSkeinRelation_collarGraph (θ := θ) B.sphere B.disc B.ball two_pos
    (X := ![row X Y, .unit]) (![1, -a] : Fin 2 → k)
    (fun i => match i with | 0 => P | 1 => o) (fun i => match i with | 0 => c | 1 => o)
    ![H, drawing ((o.comp o).comp (o.comp o))]
    (Fin.forall_fin_two.2 ⟨hH', figure_drawing _⟩) (by
      have hP : P.eval θ = η_ X Xᘁ ≫ (D.eval θ ▷ Xᘁ) ≫ N.eval θ :=
        congrArg (fun f => η_ X Xᘁ ≫ f ≫ N.eval θ) (tensorHom_id (D.eval θ : X ⟶ Y) Xᘁ)
      have h₁ : (P.comp c).eval θ = a • 𝟙 (𝟙_ C) := by
        refine (congrArg (· ≫ b) hP).trans (Eq.trans ?_ h)
        exact (Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))
      have h₂ : (o.comp o).eval θ = 𝟙 (𝟙_ C) := Category.comp_id _
      rw [Fin.sum_univ_two]
      refine (congrArg₂ (1 • · + -a • ·) h₁ h₂).trans ?_
      show (1 : k) • a • 𝟙 (𝟙_ C) + -a • 𝟙 (𝟙_ C) = 0
      rw [one_smul, neg_smul, add_neg_cancel])
  have hrel' : IsSkeinRelation θ (![1, -a] : Fin 2 → k)
      ![PlaneDisc.collarGraph B.sphere B.disc B.ball two_pos H,
        CobordismGraph.withoutRibbons (S := .empty) rfl B.marks_plainSurface B.ball] := by
    refine hrel.congr_figure (Fin.forall_fin_two.2 ⟨rfl, ?_⟩)
    have ho : o.figure = ⊥ :=
      Prod.ext (eq_empty_iff_forall_notMem.2 fun _ ⟨_, ha, _⟩ => ha.elim) rfl
    have ho' : ((o.comp o).comp (o.comp o)).figure = ⊥ := by
      show ((o.figure.map _ ⊔ o.figure.map _).map _ ⊔ (o.figure.map _ ⊔ o.figure.map _).map _) = ⊥
      simp only [ho, (Figure.map_eq_bot_iff _ _).2, bot_sup_eq]
    refine (CobordismGraph.figure_withoutRibbons (S := .empty) rfl B.marks_plainSurface
      B.ball).trans (Eq.symm ((PlaneDisc.figure_collarGraph ..).trans ?_))
    have h₀ : openPart (drawing ((o.comp o).comp (o.comp o))).figure = ⊥ := by
      rw [figure_drawing, ho']
      exact Prod.ext (sep_empty _) rfl
    refine (congrArg (Figure.image _ _) h₀).trans (Prod.ext (image_empty _) ?_)
    exact eq_empty_iff_forall_notMem.2 fun _ ⟨_, hw, _⟩ => hw
  have hmap := hcalc (S := .empty) (T := B.plainSurface) B.ball _ _ hrel'
  rw [Fin.sum_univ_two] at hmap
  have hfin : map (B.filling D N) ≫ map (B.closing b) =
      a • map (.plain (S := .empty) rfl B.marks_plainSurface B.ball 0) := by
    refine e.symm.trans (sub_eq_zero.1 (Eq.trans ?_ hmap))
    exact (sub_eq_add_neg _ _).trans (congrArg₂ (· + ·) (one_smul k _).symm (neg_smul a _).symm)
  exact congrArg (fun f => (u.hom ≫ f).hom (1 : k)) hfin

end Supplements.BallModel

end
