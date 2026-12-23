/-
Closed ribbons with opposite directions and dual colours.
-/
import Canon.Lemmas.CGP.ReversedRibbons.Drawn

/-!
# Reversed ribbons with dual colours

Some ribbons of a coloured ribbon graph without coupons are reversed, and their colours are replaced
by objects whose duals are isomorphic to them.  The functor of Reshetikhin and Turaev takes the
same value on the new graph, up to these isomorphisms.

The ribbons to be reversed are marked by their colours: the graphs are coloured by a category `W`,
whose objects `V` stand for a colour `k V` with a mark `m V`.  Only the objects of `W` matter.

## Main definitions

* `RibbonGraphB.Turned.turnRow`, `RibbonGraphB.Turned.turnFigure`, `RibbonGraphB.Turned.turnExpr`,
  `RibbonGraphB.Turned.turnDiagram`: rows, figures, expressions and families of closed ribbons with
  the colours `k` and with the marked ribbons reversed.

## Main results

* `RibbonGraphB.Turned.drawsValue_turnExpr`: drawings of expressions with reversed ribbons.
* `RibbonGraphB.Turned.eval_turnExpr_comp_rowIso`: values of expressions with reversed ribbons.
* `RibbonGraphB.Turned.presentedVal_turnDiagram`: reversing closed ribbons keeps the value.
-/

universe v u v' u'

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonDiagramB CGP.ReversedRibbons

noncomputable section

namespace RibbonGraphB.Turned

/-- The sign of an end of a ribbon that is turned if `μ` holds. -/
def turnSign (μ s : Bool) : Bool := cond s (!μ) (!!μ)

theorem turnSign_eq (μ s : Bool) : turnSign μ s = (s ^^ μ) := by
  cases μ <;> cases s <;> rfl

theorem outward_turnSign (μ s : Bool) : outward (turnSign μ s) = outward (!μ) * outward s := by
  cases μ <;> cases s <;> simp [outward, turnSign]

section Rows

variable {W : Type u'} {C : Type u} (k : W → C) (m : W → Bool)

/-- Rows of signed colours with new colours, the signs of the turned ones changed. -/
def turnRow : FreeMonoidalCategory (W × Bool) ⥤ FreeMonoidalCategory (C × Bool) :=
  FreeMonoidalCategory.project fun a => FreeMonoidalCategory.of (k a.1, turnSign (m a.1) a.2)

/-- The points of a turned row. -/
theorem pts_boundary_turnRow : ∀ X : FreeMonoidalCategory (W × Bool),
    (boundary ((turnRow k m).obj X)).pts =
      (fun a => (a.1, a.2.1, k a.2.2.1, turnSign (m a.2.2.1) a.2.2.2)) '' (boundary X).pts
  | .of a => (image_singleton (f := fun a : (ℝ × ℝ) × (ℝ × ℝ) × W × Bool =>
      (a.1, a.2.1, k a.2.2.1, turnSign (m a.2.2.1) a.2.2.2))
        (a := ((1 / 2, 1 / 2), (1, 0), a.1, a.2))).symm
  | .unit => (image_empty _).symm
  | .tensor X Y => by
    change _ '' (boundary ((turnRow k m).obj X)).pts ∪ _ '' (boundary ((turnRow k m).obj Y)).pts = _
    simp only [pts_boundary_turnRow X, pts_boundary_turnRow Y, boundary, Boundary.tensor,
      image_union, image_image]
    rfl

/-- The places and the ends of a turned row. -/
theorem places_ends_turnRow : ∀ X : FreeMonoidalCategory (W × Bool),
    places ((turnRow k m).obj X) = places X ∧
      ends ((turnRow k m).obj X) = (ends X).map fun a => (k a.1, turnSign (m a.1) a.2)
  | .of _ => ⟨rfl, rfl⟩
  | .unit => ⟨rfl, rfl⟩
  | .tensor X Y => ⟨congrArg₂ (fun l l' => l.map Block.lHalf.comp ++ l'.map Block.rHalf.comp)
      (places_ends_turnRow X).1 (places_ends_turnRow Y).1,
    (congrArg₂ (· ++ ·) (places_ends_turnRow X).2 (places_ends_turnRow Y).2).trans
      List.map_append.symm⟩

end Rows

section Figures

variable {W : Type u'} [Category.{v'} W] {C : Type u} [Category.{v} C] (k : W → C) (m : W → Bool)

/-- The ribbons of a figure with new colours, the turned ones with opposite directions. -/
def turnFigure (T : Figure W) : Figure C :=
  ((fun z => (z.1, outward (!m z.2.2.2) • z.2.1, z.2.2.1, k z.2.2.2)) '' T.1, ∅)

theorem turnFigure_map (h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (T : Figure W) :
    (turnFigure k m T).map h = turnFigure k m (T.map h) := by
  simp only [turnFigure, Figure.map, image_image, map_smul, image_empty]

theorem turnFigure_sup (T U : Figure W) :
    turnFigure k m (T ⊔ U) = turnFigure k m T ⊔ turnFigure k m U :=
  Prod.ext (image_union _ _ _) (union_empty _).symm

theorem turnFigure_iSup {ι : Sort*} (T : ι → Figure W) :
    turnFigure k m (⨆ i, T i) = ⨆ i, turnFigure k m (T i) := by
  refine Prod.ext ?_ ?_
  · simp only [turnFigure, Prod.fst_iSup, iSup_eq_iUnion, image_iUnion]
  · simp only [turnFigure, Prod.snd_iSup, iSup_eq_iUnion, iUnion_empty]

/-- The vertical ribbons over a turned row. -/
theorem cylinder_turnRow (X : FreeMonoidalCategory (W × Bool)) :
    (boundary ((turnRow k m).obj X)).cylinder = turnFigure k m (boundary X).cylinder := by
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) rfl
  · rintro ⟨b, hb, t, ht, x, hx, y, hy, w, rfl⟩
    rw [pts_boundary_turnRow] at hb
    obtain ⟨a, ha, rfl⟩ := hb
    exact ⟨_, ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩, by
      simp [outward_turnSign, mul_comm, mul_assoc]⟩
  · rintro ⟨_, ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩, rfl⟩
    exact ⟨_, (pts_boundary_turnRow k m X).ge (mem_image_of_mem _ ha), t, ht, x, hx, y, hy, w, by
      simp [outward_turnSign, mul_comm, mul_assoc]⟩

/-- The tubes over a turned row. -/
theorem tubeFigure_turnRow (X : FreeMonoidalCategory (W × Bool)) (P : ℝ → Block) :
    (boundary ((turnRow k m).obj X)).tubeFigure P =
      turnFigure k m ((boundary X).tubeFigure P) := by
  rw [Boundary.tubeFigure, Boundary.tubeFigure, cylinder_turnRow k m, turnFigure_map]

/-- The arcs over a turned colour. -/
theorem arcsFigure_turned (top : Bool) (V : W) :
    Boundary.arcsFigure top 0 (point (k V, !m V)) =
      turnFigure k m (Boundary.arcsFigure top 0 (point (V, true))) := by
  rw [RibbonDiagramB.arcsFigure_point, RibbonDiagramB.arcsFigure_point]
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) rfl
  · rintro ⟨s, hs, a, ha, b, hb, e, rfl⟩
    exact ⟨_, ⟨s, hs, a, ha, b, hb, e, rfl⟩, by simp [outward, smul_smul, mul_comm]⟩
  · rintro ⟨_, ⟨s, hs, a, ha, b, hb, e, rfl⟩, rfl⟩
    exact ⟨s, hs, a, ha, b, hb, e, by simp [outward, smul_smul, mul_comm]⟩

end Figures

section Values

variable {W : Type u'} [Category.{v'} W] [MonoidalCategory W] [RightRigidCategory W]
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] (k : W → C)
  (m : W → Bool)

/-- The arc over two ends of one colour, the first of which has the given sign. -/
def arcUp (V : C) : ∀ b : Bool, RibbonDiagramB C FreeMonoidalCategory.unit
    ((FreeMonoidalCategory.of (V, b)).tensor (FreeMonoidalCategory.of (V, !b)))
  | true => RibbonDiagramB.cup V
  | false => nestedCup (FreeMonoidalCategory.of (V, false))

/-- The arc below two ends of one colour, the second of which has the given sign. -/
def arcDown (V : C) : ∀ b : Bool, RibbonDiagramB C
    ((FreeMonoidalCategory.of (V, !b)).tensor (FreeMonoidalCategory.of (V, b)))
    FreeMonoidalCategory.unit
  | true => RibbonDiagramB.cap V
  | false => nestedCap (FreeMonoidalCategory.of (V, false))

/-- An expression without coupons with new colours, its turned ribbons with opposite
directions. -/
def turnExpr : {X Y : FreeMonoidalCategory (W × Bool)} → (D : RibbonDiagramB W X Y) → D.IsTangle →
    RibbonDiagramB C ((turnRow k m).obj X) ((turnRow k m).obj Y)
  | _, _, .id X, _ => .id ((turnRow k m).obj X)
  | _, _, .comp f g, h => (turnExpr f h.1).comp (turnExpr g h.2)
  | _, _, .tensor f g, h => (turnExpr f h.1).tensor (turnExpr g h.2)
  | _, _, .struct s, _ => .struct ((turnRow k m).map s)
  | _, _, .crossing X Y, _ => .crossing ((turnRow k m).obj X) ((turnRow k m).obj Y)
  | _, _, .crossingInv X Y, _ => .crossingInv ((turnRow k m).obj X) ((turnRow k m).obj Y)
  | _, _, .twist X, _ => .twist ((turnRow k m).obj X)
  | _, _, .twistInv X, _ => .twistInv ((turnRow k m).obj X)
  | _, _, .cup V, _ => arcUp (k V) !m V
  | _, _, .cap V, _ => arcDown (k V) !m V
  | _, _, .coupon _ _ _, h => h.elim

end Values

section Duals

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X₀ Y₀ X₁ Y₁ : C}
  [p₀ : ExactPairing X₀ Y₀] [ExactPairing X₁ Y₁] (i : X₀ ≅ X₁)

/-- Isomorphic objects have isomorphic duals. -/
def dualPart : Y₀ ≅ Y₁ :=
  rightDualIso p₀ (exactPairingCongrLeft i)

theorem coevaluation_comp_dualPart :
    η_ X₀ Y₀ ≫ (i.hom ⊗ₘ (dualPart (Y₀ := Y₀) (Y₁ := Y₁) i).hom) = η_ X₁ Y₁ := by
  have h : η_ X₀ Y₀ ≫ X₀ ◁ (dualPart (Y₀ := Y₀) (Y₁ := Y₁) i).hom = η_ X₁ Y₁ ≫ i.inv ▷ Y₁ :=
    ExactPairing.coevaluation_whiskerLeft_rightDualIso_hom p₀ (exactPairingCongrLeft i)
  rw [MonoidalCategory.tensorHom_def', reassoc_of% h, ← comp_whiskerRight, Iso.inv_hom_id,
    id_whiskerRight, Category.comp_id]

theorem dualPart_comp_evaluation :
    ((dualPart (Y₀ := Y₀) (Y₁ := Y₁) i).hom ⊗ₘ i.hom) ≫ ε_ X₁ Y₁ = ε_ X₀ Y₀ := by
  have h : (dualPart (Y₀ := Y₀) (Y₁ := Y₁) i).hom ▷ X₀ ≫ Y₁ ◁ i.hom ≫ ε_ X₁ Y₁ = ε_ X₀ Y₀ :=
    ExactPairing.rightDualIso_hom_whiskerRight_evaluation p₀ (exactPairingCongrLeft i)
  rw [MonoidalCategory.tensorHom_def, Category.assoc, h]

end Duals

section Comparison

variable {W : Type u'} [Category.{v'} W] [MonoidalCategory W] [RightRigidCategory W]
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ) {k k' : W → C} {m m' : W → Bool}
  (ι : ∀ V, signedObj (k V, !m V) ≅ signedObj (k' V, !m' V))

/-- The objects of a colour with the two signs are duals of each other. -/
@[instance_reducible]
def signPairing (V : C) : ∀ b : Bool, ExactPairing (signedObj (V, b)) (signedObj (V, !b))
  | true => inferInstanceAs (ExactPairing V Vᘁ)
  | false => objDualRowPairing hθ (FreeMonoidalCategory.of (V, false))

/-- The objects of a signed colour after two changes of colours and directions. -/
def signIso : ∀ a : W × Bool, signedObj (k a.1, turnSign (m a.1) a.2) ≅
    signedObj (k' a.1, turnSign (m' a.1) a.2)
  | (V, true) => ι V
  | (V, false) => @dualPart C _ _ _ _ _ _ (signPairing hθ (k V) !m V) (signPairing hθ (k' V) !m' V)
      (ι V)

/-- The objects of a row after two changes of colours and directions. -/
def rowIso : ∀ X : FreeMonoidalCategory (W × Bool),
    RibbonDiagramB.obj ((turnRow k m).obj X) ≅ RibbonDiagramB.obj ((turnRow k' m').obj X)
  | .of a => signIso hθ ι a
  | .unit => Iso.refl _
  | .tensor X Y => rowIso X ⊗ᵢ rowIso Y

omit [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C] in
/-- Inverse morphisms fit into the inverse square. -/
theorem inv_comp_of_hom_comp {A B A' B' : C} (f : A ≅ B) (f' : A' ≅ B') {a : A ⟶ A'} {b : B ⟶ B'}
    (h : f.hom ≫ b = a ≫ f'.hom) : f.inv ≫ a = b ≫ f'.inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, h, Category.assoc, f'.hom_inv_id, Category.comp_id]

omit [Category.{v'} W] [MonoidalCategory W] [RightRigidCategory W] in
/-- The comparison of the objects of rows is natural for products of rebracketings. -/
theorem project_tensorHom_comp_rowIso {X Y Z U : FreeMonoidalCategory (W × Bool)} (f : X ⟶ Y)
    (g : Z ⟶ U)
    (hf : (FreeMonoidalCategory.project signedObj).map ((turnRow k m).map f) ≫
        (rowIso hθ ι Y).hom = (rowIso hθ ι X).hom ≫
          (FreeMonoidalCategory.project signedObj).map ((turnRow k' m').map f))
    (hg : (FreeMonoidalCategory.project signedObj).map ((turnRow k m).map g) ≫
        (rowIso hθ ι U).hom = (rowIso hθ ι Z).hom ≫
          (FreeMonoidalCategory.project signedObj).map ((turnRow k' m').map g)) :
    (FreeMonoidalCategory.project signedObj).map ((turnRow k m).map (f ⊗ₘ g)) ≫
        (rowIso hθ ι (Y.tensor U)).hom = (rowIso hθ ι (X.tensor Z)).hom ≫
          (FreeMonoidalCategory.project signedObj).map ((turnRow k' m').map (f ⊗ₘ g)) := by
  have e {k : W → C} {m : W → Bool} :
      (FreeMonoidalCategory.project signedObj).map ((turnRow k m).map (f ⊗ₘ g)) =
        (FreeMonoidalCategory.project signedObj).map ((turnRow k m).map f) ⊗ₘ
          (FreeMonoidalCategory.project signedObj).map ((turnRow k m).map g) :=
    (congrArg (FreeMonoidalCategory.project signedObj).map
      (Subsingleton.elim _ ((turnRow k m).map f ⊗ₘ (turnRow k m).map g))).trans
      (project_map_tensorHom _ _)
  rw [e, e]
  exact (tensorHom_comp_tensorHom _ _ _ _).trans ((congrArg₂ (· ⊗ₘ ·) hf hg).trans
    (tensorHom_comp_tensorHom _ _ _ _).symm)

omit [Category.{v'} W] [MonoidalCategory W] [RightRigidCategory W] in
/-- The comparison of the objects of rows is natural for rebracketings. -/
theorem project_comp_rowIso {X Y : FreeMonoidalCategory (W × Bool)} (s : X ⟶ Y) :
    (FreeMonoidalCategory.project signedObj).map ((turnRow k m).map s) ≫ (rowIso hθ ι Y).hom =
      (rowIso hθ ι X).hom ≫
        (FreeMonoidalCategory.project signedObj).map ((turnRow k' m').map s) := by
  have hid (X : FreeMonoidalCategory (W × Bool)) :
      (FreeMonoidalCategory.project signedObj).map ((turnRow k m).map (𝟙 X)) ≫
        (rowIso hθ ι X).hom = (rowIso hθ ι X).hom ≫
          (FreeMonoidalCategory.project signedObj).map ((turnRow k' m').map (𝟙 X)) :=
    (Category.id_comp _).trans (Category.comp_id _).symm
  have hl {A B : C} (a : A ⟶ B) : (λ_ A).hom ≫ a = (𝟙 (𝟙_ C) ⊗ₘ a) ≫ (λ_ B).hom := by simp
  have hr {A B : C} (a : A ⟶ B) : (ρ_ A).hom ≫ a = (a ⊗ₘ 𝟙 (𝟙_ C)) ≫ (ρ_ B).hom := by simp
  induction s using Quotient.inductionOn with
  | _ s =>
    induction s with
    | id X => exact hid X
    | α_hom X Y Z => exact (associator_naturality _ _ _).symm
    | α_inv X Y Z =>
      exact inv_comp_of_hom_comp (α_ _ _ _) (α_ _ _ _) (associator_naturality _ _ _).symm
    | l_hom X => exact hl _
    | l_inv X => exact inv_comp_of_hom_comp (λ_ _) (λ_ _) (hl _)
    | ρ_hom X => exact hr _
    | ρ_inv X => exact inv_comp_of_hom_comp (ρ_ _) (ρ_ _) (hr _)
    | @comp X Y Z f g hf hg =>
      change (FreeMonoidalCategory.project signedObj).map ((turnRow k m).map
          ((⟦f⟧ : X ⟶ Y) ≫ (⟦g⟧ : Y ⟶ Z))) ≫ (rowIso hθ ι Z).hom =
        (rowIso hθ ι X).hom ≫ (FreeMonoidalCategory.project signedObj).map ((turnRow k' m').map
          ((⟦f⟧ : X ⟶ Y) ≫ (⟦g⟧ : Y ⟶ Z)))
      simp only [Functor.map_comp]
      exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hg).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hf).trans (Category.assoc _ _ _))))
    | @whiskerLeft X Y Z f hf =>
      have h := project_tensorHom_comp_rowIso hθ ι (𝟙 X) (⟦f⟧ : Y ⟶ Z) (hid X) hf
      rwa [id_tensorHom] at h
    | @whiskerRight X Y f Z hf =>
      have h := project_tensorHom_comp_rowIso hθ ι (⟦f⟧ : X ⟶ Y) (𝟙 Z) hf (hid Z)
      rwa [tensorHom_id] at h
    | @tensor W X Y Z f g hf hg => exact project_tensorHom_comp_rowIso hθ ι ⟦f⟧ ⟦g⟧ hf hg

/-- The values of an expression after two changes of colours and directions. -/
theorem eval_turnExpr_comp_rowIso {X Y : FreeMonoidalCategory (W × Bool)} (D : RibbonDiagramB W X Y)
    (hD : D.IsTangle) :
    RibbonDiagramB.eval θ (turnExpr k m D hD) ≫ (rowIso hθ ι Y).hom =
      (rowIso hθ ι X).hom ≫ RibbonDiagramB.eval θ (turnExpr k' m' D hD) := by
  have hb {A B A' B' : C} (a : A ⟶ A') (b : B ⟶ B') :
      (β_ A B).hom ≫ (b ⊗ₘ a) = (a ⊗ₘ b) ≫ (β_ A' B').hom :=
    (BraidedCategory.braiding_naturality a b).symm
  have ht {A B : C} (a : A ⟶ B) : θ.hom.app A ≫ a = a ≫ θ.hom.app B := (θ.hom.naturality a).symm
  have hup (V : C) (b : Bool) : RibbonDiagramB.eval θ (arcUp V b) =
      (signPairing hθ V b).coevaluation' := by
    cases b <;> rfl
  have hdown (V : C) (b : Bool) : RibbonDiagramB.eval θ (arcDown V b) =
      (signPairing hθ V b).evaluation' := by
    cases b <;> rfl
  induction D with
  | id X => exact (Category.id_comp _).trans (Category.comp_id _).symm
  | comp f g hf hg =>
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hg hD.2)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hf hD.1)).trans
        (Category.assoc _ _ _))))
  | tensor f g hf hg =>
    exact (tensorHom_comp_tensorHom _ _ _ _).trans ((congrArg₂ (· ⊗ₘ ·) (hf hD.1) (hg hD.2)).trans
      (tensorHom_comp_tensorHom _ _ _ _).symm)
  | struct s => exact project_comp_rowIso hθ ι s
  | crossing X Y => exact hb _ _
  | crossingInv X Y => exact inv_comp_of_hom_comp (β_ _ _) (β_ _ _) (hb _ _)
  | twist X => exact ht _
  | twistInv X => exact inv_comp_of_hom_comp (θ.app _) (θ.app _) (ht _)
  | cup V =>
    refine (congrArg (· ≫ _) (hup (k V) !m V)).trans (Eq.trans ?_
      ((Category.id_comp _).trans (hup (k' V) !m' V)).symm)
    exact @coevaluation_comp_dualPart C _ _ _ _ _ _ (signPairing hθ (k V) !m V)
      (signPairing hθ (k' V) !m' V) (ι V)
  | cap V =>
    refine (congrArg (· ≫ _) (hdown (k V) !m V)).trans (Eq.trans ?_
      (congrArg (_ ≫ ·) (hdown (k' V) !m' V)).symm)
    exact (Category.comp_id _).trans (@dualPart_comp_evaluation C _ _ _ _ _ _
      (signPairing hθ (k V) !m V) (signPairing hθ (k' V) !m' V) (ι V)).symm
  | coupon X Y f => exact hD.elim

end Comparison

section Drawing

variable {W : Type u'} [Category.{v'} W] [MonoidalCategory W] [RightRigidCategory W]
  {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
  [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ)
  (k : W → C) (m : W → Bool)

/-- The drawing of an expression, with new colours and the turned ribbons reversed, has the value
of the turned expression. -/
theorem drawsValue_turnExpr {X Y : FreeMonoidalCategory (W × Bool)} (D : RibbonDiagramB W X Y)
    (hD : D.IsTangle) : DrawsValue hθ (turnFigure k m D.figure) (turnExpr k m D hD) := by
  have tube (X : FreeMonoidalCategory (W × Bool)) (P : ℝ → Block) := tubeFigure_turnRow k m X P
  have hup (V : C) (b : Bool) :
      DrawsValue hθ (Boundary.arcsFigure true 0 (point (V, b))) (arcUp V b) := by
    cases b
    exacts [drawsValue_nestedCup V, drawsValue_of_figure_eq rfl]
  have hdown (V : C) (b : Bool) :
      DrawsValue hθ (Boundary.arcsFigure false 0 (point (V, b))) (arcDown V b) := by
    cases b
    exacts [drawsValue_nestedCap V, drawsValue_of_figure_eq rfl]
  induction D with
  | id X => exact drawsValue_of_figure_eq (cylinder_turnRow k m X)
  | comp f g ihf ihg =>
    have h := (ihf hD.1).comp (ihg hD.2)
    rwa [turnFigure_map, turnFigure_map, ← turnFigure_sup] at h
  | tensor f g ihf ihg =>
    have h := (ihf hD.1).tensor (ihg hD.2)
    rwa [turnFigure_map, turnFigure_map, ← turnFigure_sup] at h
  | @struct X Y s =>
    refine drawsValue_of_figure_eq ?_
    simp only [turnExpr, RibbonDiagramB.figure, (places_ends_turnRow k m X).1,
      (places_ends_turnRow k m Y).1, (places_ends_turnRow k m X).2, List.zip_map_right,
      iSup_mem_map, turnFigure_iSup]
    exact iSup_congr fun z => iSup_congr fun _ => tube (.of z.2) _
  | crossing X Y =>
    refine drawsValue_of_figure_eq ?_
    simp only [turnExpr, RibbonDiagramB.figure, Boundary.braidFigure, turnFigure_sup, tube]
  | crossingInv X Y =>
    refine drawsValue_of_figure_eq ?_
    simp only [turnExpr, RibbonDiagramB.figure, turnFigure_sup, tube]
  | twist X => exact drawsValue_of_figure_eq (tube X _)
  | twistInv X => exact drawsValue_of_figure_eq (tube X _)
  | cup V => exact arcsFigure_turned k m true V ▸ hup (k V) !m V
  | cap V => exact arcsFigure_turned k m false V ▸ hdown (k V) !m V
  | coupon X Y f => exact hD.elim

end Drawing

section Diagrams

open FurtherNotions.CouponTurn

variable {W : Type u'} [Category.{v'} W] [MonoidalCategory W] [RightRigidCategory W]
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  (k : W → C) (m : W → Bool) {T T' : Diagram (Boundary.empty : Boundary W) Boundary.empty}

/-- A family of closed ribbons with new colours and new directions. -/
def withColours (T : Diagram (Boundary.empty : Boundary W) Boundary.empty)
    (h0 : T.graph.coupons = 0) (col : Fin T.graph.ribbons → C) (dir : Fin T.graph.ribbons → Bool) :
    Diagram (Boundary.empty : Boundary C) Boundary.empty where
  graph := { T.graph with dir := dir }
  colouring :=
    { ribbon := col
      coupon := fun c => (Fin.cast h0 c).elim0 }
  strand := T.strand
  framing := T.framing
  plaque := T.plaque
  boundary_covered top a ha := by cases top <;> exact absurd ha (notMem_empty a)
  plaque_upward := T.plaque_upward
  strand_contDiff := T.strand_contDiff
  framing_contDiff := T.framing_contDiff
  plaque_contDiff := T.plaque_contDiff
  framing_independent := T.framing_independent
  plaque_immersion := T.plaque_immersion
  annular_periodic := T.annular_periodic
  strand_injective := T.strand_injective
  plaque_injective := T.plaque_injective
  strand_plaque := T.strand_plaque
  legs_attached := T.legs_attached
  strand_mem_openCube := T.strand_mem_openCube
  plaque_mem_openCube := T.plaque_mem_openCube
  free_end b hb := absurd hb (not_isFree_of_closed T b)

/-- A family of closed ribbons with new colours and new directions has no coupon. -/
theorem figure_withColours_snd (T : Diagram (Boundary.empty : Boundary W) Boundary.empty)
    (h0 : T.graph.coupons = 0) (col : Fin T.graph.ribbons → C) (dir : Fin T.graph.ribbons → Bool) :
    (withColours T h0 col dir).figure.2 = ∅ :=
  Diagram.figure_snd_eq_empty (D := withColours T h0 col dir) h0

/-- A family of closed ribbons with new colours, the turned ribbons with opposite directions. -/
def turnDiagram (T : Diagram (Boundary.empty : Boundary W) Boundary.empty)
    (h0 : T.graph.coupons = 0) : Diagram (Boundary.empty : Boundary C) Boundary.empty :=
  withColours T h0 (fun r => k (T.colouring.ribbon r)) fun r =>
    turnSign (m (T.colouring.ribbon r)) (T.graph.dir r)

/-- The figure of a family of closed ribbons, some of them turned. -/
theorem figure_turnDiagram (h0 : T.graph.coupons = 0) :
    (turnDiagram k m T h0).figure = turnFigure k m T.figure := by
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) (Diagram.figure_snd_eq_empty h0)
  · rintro ⟨r, s, hs, a, ha, b, hb, e, rfl⟩
    exact ⟨_, ⟨r, s, hs, a, ha, b, hb, e, rfl⟩, by
      simp [turnDiagram, withColours, outward_turnSign, smul_smul, mul_left_comm]⟩
  · rintro ⟨_, ⟨r, s, hs, a, ha, b, hb, e, rfl⟩, rfl⟩
    exact ⟨r, s, hs, a, ha, b, hb, e, by
      simp [turnDiagram, withColours, outward_turnSign, smul_smul, mul_left_comm]⟩

/-- Deformations of families of closed ribbons are carried along. -/
theorem isDeformationStep_turnDiagram (h0 : T.graph.coupons = 0) (h0' : T'.graph.coupons = 0)
    (h : T.IsDeformationStep T') :
    (turnDiagram k m T h0).IsDeformationStep (turnDiagram k m T' h0') := by
  obtain ⟨F, hF, hF'⟩ := Diagram.isDeformationStep_iff_exists_family.1 h
  obtain rfl := F.eq_diagram (left_mem_Icc.2 zero_le_one) hF
  obtain rfl := F.eq_diagram (right_mem_Icc.2 zero_le_one) hF'
  exact Diagram.isDeformationStep_iff_exists_family.2 ⟨
    { F with
      graph := (turnDiagram k m _ h0).graph
      colouring := (turnDiagram k m _ h0).colouring
      exists_diagram := fun t ht => ⟨turnDiagram k m (F.diagram t ht) h0, rfl⟩ }, rfl, rfl⟩

/-- Isotopies of families of closed ribbons are carried along. -/
theorem isotopicB_turnDiagram (h0 : T.graph.coupons = 0) (h0' : T'.graph.coupons = 0)
    (h : T.IsotopicB T') : (turnDiagram k m T h0).IsotopicB (turnDiagram k m T' h0') := by
  obtain ⟨H, hH, hH0, hK, hH1, hH2⟩ | ⟨E, E', hE, h, hE'⟩ := h
  swap
  · exact .inr ⟨turnDiagram k m E ((Diagram.coupons_eq_zero_iff_figure E).2
      (hE ▸ Diagram.figure_snd_eq_empty h0)), turnDiagram k m E'
        ((Diagram.coupons_eq_zero_iff_figure E').2 (hE' ▸ Diagram.figure_snd_eq_empty h0')), by
      rw [figure_turnDiagram, figure_turnDiagram, hE], isDeformationStep_turnDiagram k m _ _ h, by
      rw [figure_turnDiagram, figure_turnDiagram, hE']⟩
  refine .inl ⟨H, hH, hH0, hK, fun t ht => ?_, ?_⟩
  · obtain ⟨hinj, E, hE⟩ := hH1 t ht
    have hE0 : E.graph.coupons = 0 := (Diagram.coupons_eq_zero_iff_figure E).2 (by
      rw [hE]
      exact (congrArg _ (Diagram.figure_snd_eq_empty h0)).trans (image_empty _))
    exact ⟨hinj, turnDiagram k m E hE0, by
      rw [figure_turnDiagram, figure_turnDiagram, hE, turnFigure_map]⟩
  · rw [figure_turnDiagram, figure_turnDiagram, turnFigure_map]
    have h := congrArg Prod.fst hH2
    change T'.figure.1 = (T.figure.map (H 1)).1 at h
    exact Prod.ext (congrArg (image _) h) rfl

/-- Isomorphisms of families of closed ribbons are carried along. -/
theorem isomorphic_turnDiagram (h0 : T.graph.coupons = 0) (h0' : T'.graph.coupons = 0)
    (h : T.Isomorphic T') : (turnDiagram k m T h0).Isomorphic (turnDiagram k m T' h0') := by
  induction h with
  | rel x y h => exact .rel _ _ (isotopicB_turnDiagram k m h0 h0' h)
  | refl x => exact .refl _
  | symm x y h ih => exact .symm _ _ (ih h0' h0)
  | trans x y z h h' ih ih' =>
    have hy : y.graph.coupons = 0 := (Diagram.Isomorphic.coupons_eq h).symm.trans h0
    exact .trans _ _ _ (ih h0 hy) (ih' hy h0')

end Diagrams

section Invariance

variable {W : Type u'} [Category.{v'} W] [MonoidalCategory W] [RightRigidCategory W]
  {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
  [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ)
  {k k' : W → C} {m m' : W → Bool}

/-- **Reversing a closed ribbon and replacing its colour by the dual keeps the value** of the
functor of Reshetikhin and Turaev. -/
theorem presentedVal_turnDiagram (ι : ∀ V, signedObj (k V, !m V) ≅ signedObj (k' V, !m' V))
    (T : Diagram (Boundary.empty : Boundary W) Boundary.empty)
    (h0 : T.graph.coupons = 0) :
    (turnDiagram k m T h0).presentedVal hθ Boundary.isCentred_empty Boundary.isCentred_empty =
      (turnDiagram k' m' T h0).presentedVal hθ Boundary.isCentred_empty
        Boundary.isCentred_empty := by
  obtain ⟨D, hD, E, hE, hiso⟩ := Diagram.exists_isomorphic_drawn
    (X := FreeMonoidalCategory.unit) (Y := FreeMonoidalCategory.unit) T h0
  have hE0 : E.graph.coupons = 0 := (Diagram.Isomorphic.coupons_eq hiso).symm.trans h0
  have key (k : W → C) (m : W → Bool) :
      (turnDiagram k m T h0).presentedVal hθ Boundary.isCentred_empty Boundary.isCentred_empty =
        (rowEval FreeMonoidalCategory.unit).hom ≫ RibbonDiagramB.eval θ (turnExpr k m D hD) ≫
          (rowEval FreeMonoidalCategory.unit).inv := by
    obtain ⟨K, hK, hv⟩ := drawsValue_turnExpr hθ k m D hD
    refine Eq.trans ?_ hv
    refine (((isomorphic_turnDiagram k m h0 hE0 hiso).isDeformableTo Boundary.isCentred_empty
      Boundary.isCentred_empty).presentedVal_eq hθ Boundary.isCentred_empty
        Boundary.isCentred_empty).trans ?_
    exact Diagram.presentedVal_eq_of_figure_eq hθ Boundary.isCentred_empty Boundary.isCentred_empty
      ((figure_turnDiagram k m hE0).trans ((congrArg _ hE).trans hK.symm))
  have h : RibbonDiagramB.eval θ (turnExpr k m D hD) =
      RibbonDiagramB.eval θ (turnExpr k' m' D hD) :=
    (Category.comp_id _).symm.trans ((eval_turnExpr_comp_rowIso hθ ι D hD).trans
      (Category.id_comp _))
  exact (key k m).trans ((congrArg (fun f => (rowEval FreeMonoidalCategory.unit).hom ≫ f ≫
    (rowEval FreeMonoidalCategory.unit).inv) h).trans (key k' m').symm)

end Invariance

end RibbonGraphB.Turned
