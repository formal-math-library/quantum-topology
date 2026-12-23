/-
The value of an expression in elementary graphs depends on its figure alone.
-/
import Canon.Lemmas.RibbonDiagram.ElementaryFigure

/-!
# The value of an expression is determined by its drawing

Two expressions in elementary graphs with the same figure in the cube have the same value under
the functor of Reshetikhin and Turaev, for a twist that is the identity on the unit object.
The proof does not use isotopies: the figure of a stack determines the figures of its two parts,
so does the figure of a juxtaposition, a stack with a split figure is a juxtaposition of stacks,
and the elementary graphs are told apart by their figures.

## Main results

* `RibbonDiagramB.figure_eq_of_comp_figure_eq`, `RibbonDiagramB.figure_eq_of_tensor_figure_eq`:
  the parts of stacks and of juxtapositions are determined by the figure.
* `RibbonDiagramB.evalAgrees_of_figure_eq`, `RibbonDiagramB.eval_eq_of_figure_eq`: **equal
  drawings have equal values.**
-/

universe v u

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped ContDiff

noncomputable section

namespace RibbonDiagramB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {X Y Z X' Y' Z' X₁ Y₁ X₂ Y₂ X₁' Y₁' X₂' Y₂' : FreeMonoidalCategory (C × Bool)}

/-- Expressions with one figure have rows with one boundary. -/
theorem boundary_pts_eq_of_figure_eq {D : RibbonDiagramB C X Y} {D' : RibbonDiagramB C X' Y'}
    (h : D.figure = D'.figure) :
    (boundary X).pts = (boundary X').pts ∧ (boundary Y).pts = (boundary Y').pts := by
  have key : ∀ {X Y X' Y' : FreeMonoidalCategory (C × Bool)} (D : RibbonDiagramB C X Y)
      (D' : RibbonDiagramB C X' Y'), D.figure = D'.figure → ∀ top : Bool,
      (boundary (if top then Y else X)).pts ⊆ (boundary (if top then Y' else X')).pts := by
    intro X Y X' Y' D D' h top a ha
    have hl : level top ∈ Icc (0 : ℝ) 1 := by cases top <;> simp [level]
    have hz := (mem_figure_iff_of_height_eq_level D top
      (z := ((a.1.1, a.1.2, level top), ((0 : ℝ), (0 : ℝ), 1 * outward a.2.2.2),
        (1 * a.2.1.1, 1 * a.2.1.2, (0 : ℝ)), a.2.2.1)) rfl).2
      ⟨a, ha, level top, hl, 1, one_pos, 1, one_pos, 0, rfl⟩
    rw [h] at hz
    obtain ⟨b, hb, t, -, x, hx, y, -, w, e⟩ := (mem_figure_iff_of_height_eq_level D' top rfl).1 hz
    simp only [Prod.mk.injEq] at e
    have hd : a.2.2.2 = b.2.2.2 := by
      have h1 := e.2.1.2.2
      revert h1
      cases a.2.2.2 <;> cases b.2.2.2 <;> simp [outward] <;> intro h1 <;> linarith
    have hab : a = b :=
      Prod.ext (Prod.ext e.1.1 e.1.2.1)
        (Prod.ext ((boundary_point_shape ha).2.1.trans (boundary_point_shape hb).2.1.symm)
          (Prod.ext e.2.2.2 hd))
    exact hab ▸ hb
  exact ⟨Subset.antisymm (key D D' h false) (key D' D h.symm false),
    Subset.antisymm (key D D' h true) (key D' D h.symm true)⟩

/-- The figure of a stack determines the figures of its two parts. -/
theorem figure_eq_of_comp_figure_eq {f : RibbonDiagramB C X Z} {g : RibbonDiagramB C Z Y}
    {f' : RibbonDiagramB C X' Z'} {g' : RibbonDiagramB C Z' Y'}
    (h : (f.comp g).figure = (f'.comp g').figure) :
    f.figure = f'.figure ∧ g.figure = g'.figure := by
  have key : ∀ {X Y Z X' Y' Z' : FreeMonoidalCategory (C × Bool)} {f : RibbonDiagramB C X Z}
      {g : RibbonDiagramB C Z Y} {f' : RibbonDiagramB C X' Z'} {g' : RibbonDiagramB C Z' Y'},
      (f.comp g).figure = (f'.comp g').figure →
      (f.figure.1 ⊆ f'.figure.1 ∧ f.figure.2 ⊆ f'.figure.2) ∧
        g.figure.1 ⊆ g'.figure.1 ∧ g.figure.2 ⊆ g'.figure.2 := by
    intro X Y Z X' Y' Z' f g f' g' h
    change f.figure.map (squeeze false) ⊔ g.figure.map (squeeze true) =
      f'.figure.map (squeeze false) ⊔ g'.figure.map (squeeze true) at h
    rw [Figure.map_squeeze, Figure.map_squeeze, Figure.map_squeeze, Figure.map_squeeze] at h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [Prod.fst_sup, Prod.snd_sup, sup_eq_union] at h1 h2
    -- a point over one height that comes from the other part lies on the common face
    have face : ∀ (top : Bool) {A B A' B' : FreeMonoidalCategory (C × Bool)}
        (P : RibbonDiagramB C A B) (Q : RibbonDiagramB C A' B')
        {a b : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C},
        (boundary (if !top then B' else A')).pts = (boundary (if top then B else A)).pts →
        b ∈ Q.figure.1 → b.1.2.2 = level (!top) → a.1.2.2 = level top →
        a.1.1 = b.1.1 → a.1.2.1 = b.1.2.1 → a.2 = b.2 → a ∈ P.figure.1 := by
      intro top A B A' B' P Q a b hpts hb hbl hal hx hy h2
      obtain ⟨c, hc, t, -, x, hx', y, hy', w, rfl⟩ :=
        (mem_figure_iff_of_height_eq_level Q (!top) hbl).1 hb
      refine (mem_figure_iff_of_height_eq_level P top hal).2
        ⟨c, hpts ▸ hc, level top, by cases top <;> simp [level], x, hx', y, hy', w, ?_⟩
      exact Prod.ext (Prod.ext hx (Prod.ext hy hal)) h2
    have inj : ∀ (top : Bool) (a b : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C),
        (squeeze top a.1, squeezeL a.2.1, squeezeL a.2.2.1, a.2.2.2) =
          (squeeze top b.1, squeezeL b.2.1, squeezeL b.2.2.1, b.2.2.2) → a = b := by
      intro top a b e
      simp only [Prod.mk.injEq] at e
      exact Prod.ext (squeeze_injective top e.1) (Prod.ext (squeezeL_injective e.2.1)
        (Prod.ext (squeezeL_injective e.2.2.1) e.2.2.2))
    refine ⟨⟨fun a ha => ?_, fun w hw => ?_⟩, fun a ha => ?_, fun w hw => ?_⟩
    · have hm := (Set.ext_iff.1 h1 _).1 (Or.inl (mem_image_of_mem _ ha))
      rcases hm with ⟨b, hb, e⟩ | ⟨b, hb, e⟩
      · exact inj false b a e ▸ hb
      · simp only [Prod.mk.injEq] at e
        obtain ⟨e1, e2, e3, e4⟩ := e
        simp only [squeeze, level, if_true, Bool.false_eq_true, if_false, Prod.mk.injEq] at e1
        have ha' := (mem_slab_of_mem_figure f ha).2
        have hb' := (mem_slab_of_mem_figure g' hb).2
        exact face true f' g' rfl hb
          (show b.1.2.2 = 0 by linarith [ha'.2, hb'.1]) (show a.1.2.2 = 1 by
            linarith [ha'.2, hb'.1]) e1.1.symm e1.2.1.symm
          (Prod.ext (squeezeL_injective e2).symm
            (Prod.ext (squeezeL_injective e3).symm e4.symm))
    · have hm := (Set.ext_iff.1 h2 _).1 (Or.inl (mem_image_of_mem _ hw))
      rcases hm with ⟨b, hb, e⟩ | ⟨b, hb, e⟩
      · simp only [Prod.mk.injEq] at e
        exact (Prod.ext ((squeeze_injective false).comp_left e.1) e.2 : b = w) ▸ hb
      · exfalso
        let q : unitSquare := ⟨(0, 0), by simp [unitSquare]⟩
        have e1 := congrArg (fun z => (z.1 q).2.2) e
        have hw' := (mem_openCube_of_mem_figure_snd f hw q).2.2
        have hb' := (mem_openCube_of_mem_figure_snd g' hb q).2.1
        simp only [Function.comp_apply, squeeze, level, if_true, Bool.false_eq_true, if_false] at e1
        linarith
    · have hm := (Set.ext_iff.1 h1 _).1 (Or.inr (mem_image_of_mem _ ha))
      rcases hm with ⟨b, hb, e⟩ | ⟨b, hb, e⟩
      · simp only [Prod.mk.injEq] at e
        obtain ⟨e1, e2, e3, e4⟩ := e
        simp only [squeeze, level, if_true, Bool.false_eq_true, if_false, Prod.mk.injEq] at e1
        have ha' := (mem_slab_of_mem_figure g ha).2
        have hb' := (mem_slab_of_mem_figure f' hb).2
        exact face false g' f' rfl hb
          (show b.1.2.2 = 1 by linarith [ha'.1, hb'.2]) (show a.1.2.2 = 0 by
            linarith [ha'.1, hb'.2]) e1.1.symm e1.2.1.symm
          (Prod.ext (squeezeL_injective e2).symm
            (Prod.ext (squeezeL_injective e3).symm e4.symm))
      · exact inj true b a e ▸ hb
    · have hm := (Set.ext_iff.1 h2 _).1 (Or.inr (mem_image_of_mem _ hw))
      rcases hm with ⟨b, hb, e⟩ | ⟨b, hb, e⟩
      · exfalso
        let q : unitSquare := ⟨(0, 0), by simp [unitSquare]⟩
        have e1 := congrArg (fun z => (z.1 q).2.2) e
        have hb' := (mem_openCube_of_mem_figure_snd f' hb q).2.2
        have hw' := (mem_openCube_of_mem_figure_snd g hw q).2.1
        simp only [Function.comp_apply, squeeze, level, if_true, Bool.false_eq_true, if_false] at e1
        linarith
      · simp only [Prod.mk.injEq] at e
        exact (Prod.ext ((squeeze_injective true).comp_left e.1) e.2 : b = w) ▸ hb
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := key h
  obtain ⟨⟨b1, b2⟩, b3, b4⟩ := key h.symm
  exact ⟨Prod.ext (Subset.antisymm a1 b1) (Subset.antisymm a2 b2),
    Prod.ext (Subset.antisymm a3 b3) (Subset.antisymm a4 b4)⟩

/-- The figure of a juxtaposition determines the figures of its two parts. -/
theorem figure_eq_of_tensor_figure_eq {f : RibbonDiagramB C X₁ Y₁} {g : RibbonDiagramB C X₂ Y₂}
    {f' : RibbonDiagramB C X₁' Y₁'} {g' : RibbonDiagramB C X₂' Y₂'}
    (h : (f.tensor g).figure = (f'.tensor g').figure) :
    f.figure = f'.figure ∧ g.figure = g'.figure := by
  have key : ∀ {X₁ Y₁ X₂ Y₂ X₁' Y₁' X₂' Y₂' : FreeMonoidalCategory (C × Bool)}
      {f : RibbonDiagramB C X₁ Y₁} {g : RibbonDiagramB C X₂ Y₂}
      {f' : RibbonDiagramB C X₁' Y₁'} {g' : RibbonDiagramB C X₂' Y₂'},
      (f.tensor g).figure = (f'.tensor g').figure →
      (f.figure.1 ⊆ f'.figure.1 ∧ f.figure.2 ⊆ f'.figure.2) ∧
        g.figure.1 ⊆ g'.figure.1 ∧ g.figure.2 ⊆ g'.figure.2 := by
    intro X₁ Y₁ X₂ Y₂ X₁' Y₁' X₂' Y₂' f g f' g' h
    change f.figure.map (Block.tube fun _ => Block.rect 0 1 0 (1 / 2)) ⊔
        g.figure.map (Block.tube fun _ => Block.rect 0 1 (1 / 2) (1 / 2)) =
      f'.figure.map (Block.tube fun _ => Block.rect 0 1 0 (1 / 2)) ⊔
        g'.figure.map (Block.tube fun _ => Block.rect 0 1 (1 / 2) (1 / 2)) at h
    rw [Figure.map_tube_rect, Figure.map_tube_rect, Figure.map_tube_rect,
      Figure.map_tube_rect] at h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [Prod.fst_sup, Prod.snd_sup, sup_eq_union] at h1 h2
    have inj : ∀ {c : ℝ} {a b : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C},
        (((a.1.1, c + a.1.2.1 / 2, a.1.2.2), (a.2.1.1, a.2.1.2.1 / 2, a.2.1.2.2),
          (a.2.2.1.1, a.2.2.1.2.1 / 2, a.2.2.1.2.2), a.2.2.2) :
            (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) =
        ((b.1.1, c + b.1.2.1 / 2, b.1.2.2), (b.2.1.1, b.2.1.2.1 / 2, b.2.1.2.2),
          (b.2.2.1.1, b.2.2.1.2.1 / 2, b.2.2.1.2.2), b.2.2.2) → a = b := by
      rintro c ⟨⟨a1, a2, a3⟩, ⟨a4, a5, a6⟩, ⟨a7, a8, a9⟩, a10⟩
        ⟨⟨b1, b2, b3⟩, ⟨b4, b5, b6⟩, ⟨b7, b8, b9⟩, b10⟩ e
      simp only [Prod.mk.injEq, add_right_inj, div_left_inj' (two_ne_zero' ℝ)] at e
      simp only [Prod.mk.injEq]
      exact e
    have inj2 : ∀ {c : ℝ} {a b : (unitSquare → ℝ × ℝ × ℝ) × Arrow C},
        (((fun q => ((a.1 q).1, c + (a.1 q).2.1 / 2, (a.1 q).2.2)), a.2) :
          (unitSquare → ℝ × ℝ × ℝ) × Arrow C) =
        ((fun q => ((b.1 q).1, c + (b.1 q).2.1 / 2, (b.1 q).2.2)), b.2) → a = b := by
      intro c a b e
      simp only [Prod.mk.injEq] at e
      refine Prod.ext (funext fun q => ?_) e.2
      have e' := congrFun e.1 q
      simp only [Prod.mk.injEq, add_right_inj, div_left_inj' (two_ne_zero' ℝ)] at e'
      exact Prod.ext e'.1 (Prod.ext e'.2.1 e'.2.2)
    let q : unitSquare := ⟨(0, 0), by simp [unitSquare]⟩
    refine ⟨⟨fun a ha => ?_, fun w hw => ?_⟩, fun a ha => ?_, fun w hw => ?_⟩
    · rcases (Set.ext_iff.1 h1 _).1 (Or.inl (mem_image_of_mem _ ha)) with ⟨b, hb, e⟩ | ⟨b, hb, e⟩
      · exact inj e ▸ hb
      · exfalso
        have e' := congrArg (fun z => z.1.2.1) e
        dsimp only at e'
        linarith [(mem_slab_of_mem_figure f ha).1.2, (mem_slab_of_mem_figure g' hb).1.1]
    · rcases (Set.ext_iff.1 h2 _).1 (Or.inl (mem_image_of_mem _ hw)) with ⟨b, hb, e⟩ | ⟨b, hb, e⟩
      · exact inj2 e ▸ hb
      · exfalso
        have e' := congrArg (fun z => (z.1 q).2.1) e
        dsimp only at e'
        linarith [(mem_openCube_of_mem_figure_snd f hw q).1.2.2,
          (mem_openCube_of_mem_figure_snd g' hb q).1.2.1]
    · rcases (Set.ext_iff.1 h1 _).1 (Or.inr (mem_image_of_mem _ ha)) with ⟨b, hb, e⟩ | ⟨b, hb, e⟩
      · exfalso
        have e' := congrArg (fun z => z.1.2.1) e
        dsimp only at e'
        linarith [(mem_slab_of_mem_figure g ha).1.1, (mem_slab_of_mem_figure f' hb).1.2]
      · exact inj e ▸ hb
    · rcases (Set.ext_iff.1 h2 _).1 (Or.inr (mem_image_of_mem _ hw)) with ⟨b, hb, e⟩ | ⟨b, hb, e⟩
      · exfalso
        have e' := congrArg (fun z => (z.1 q).2.1) e
        dsimp only at e'
        linarith [(mem_openCube_of_mem_figure_snd g hw q).1.2.1,
          (mem_openCube_of_mem_figure_snd f' hb q).1.2.2]
      · exact inj2 e ▸ hb
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := key h
  obtain ⟨⟨b1, b2⟩, b3, b4⟩ := key h.symm
  exact ⟨Prod.ext (Subset.antisymm a1 b1) (Subset.antisymm a2 b2),
    Prod.ext (Subset.antisymm a3 b3) (Subset.antisymm a4 b4)⟩

variable [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- Coupons that draw one figure have one value. -/
theorem evalAgrees_of_figure_eq_coupon {f : obj X ⟶ obj Y} {f' : obj X' ⟶ obj Y'}
    (h : (RibbonDiagramB.coupon X Y f).figure = (RibbonDiagramB.coupon X' Y' f').figure) :
    EvalAgrees θ (RibbonDiagramB.coupon X Y f) (RibbonDiagramB.coupon X' Y' f') := by
  obtain ⟨hX, hY⟩ := boundary_pts_eq_of_figure_eq h
  obtain ⟨a⟩ := nonempty_hom_of_boundary_pts_eq X X' hX
  obtain ⟨b⟩ := nonempty_hom_of_boundary_pts_eq Y Y' hY
  refine evalAgrees_coupon a b f f' ?_
  have hm : (unitSquare.domRestrict square, Arrow.mk ((rowIso X).hom ≫ f ≫ (rowIso Y).inv)) ∈
      (RibbonDiagramB.coupon X Y f).figure.2 := Or.inr rfl
  rw [h] at hm
  rcases hm with (hm | hm) | hm
  · exact ((iSup_legFigure_snd false X').le hm).elim
  · exact ((iSup_legFigure_snd true Y').le hm).elim
  · exact congrArg Prod.snd (show _ = _ from hm)

/-- Elementary graphs that are not upright and draw one figure agree in value. -/
theorem evalAgrees_of_figure_eq_elementary {D : RibbonDiagramB C X Y}
    {D' : RibbonDiagramB C X' Y'} (hD : IsElementary D) (hD' : IsElementary D')
    (hu : ¬IsUprightFigure D.figure) (h : D.figure = D'.figure) : EvalAgrees θ D D' := by
  have hk : kind D = kind D' := by
    rw [← figureKind_figure D hD hu, ← figureKind_figure D' hD' (h ▸ hu), h]
  obtain ⟨hX, hY⟩ := boundary_pts_eq_of_figure_eq h
  cases D with
  | id X => exact absurd (isUprightFigure_id X) hu
  | comp f g => exact hD.elim
  | tensor f g => exact hD.elim
  | struct s => exact absurd (isUprightFigure_struct s) hu
  | coupon X Y f =>
    cases D' with
    | coupon X' Y' f' => exact evalAgrees_of_figure_eq_coupon h
    | _ => simp [kind] at hk
  | cup V =>
    cases D' with
    | cup V' =>
      obtain ⟨e, -⟩ := pts_eq_of_tensor_pts_eq hY
      have hm := e ▸ centre_mem_boundary_of (V, true)
      obtain rfl : V = V' := by
        simp only [boundary, point, mem_singleton_iff, Prod.mk.injEq] at hm
        exact hm.2.2.1
      exact EvalAgrees.refl θ _
    | _ => simp [kind] at hk
  | cap V =>
    cases D' with
    | cap V' =>
      obtain ⟨e, -⟩ := pts_eq_of_tensor_pts_eq hX
      have hm := e ▸ centre_mem_boundary_of (V, false)
      obtain rfl : V = V' := by
        simp only [boundary, point, mem_singleton_iff, Prod.mk.injEq] at hm
        exact hm.2.2.1
      exact EvalAgrees.refl θ _
    | _ => simp [kind] at hk
  | crossing A B =>
    cases D' with
    | crossing A' B' =>
      obtain ⟨h1, h2⟩ := pts_eq_of_tensor_pts_eq hX
      obtain ⟨a⟩ := nonempty_hom_of_boundary_pts_eq A A' h1
      obtain ⟨b⟩ := nonempty_hom_of_boundary_pts_eq B B' h2
      exact evalAgrees_crossing a b
    | _ => simp [kind] at hk
  | crossingInv A B =>
    cases D' with
    | crossingInv A' B' =>
      obtain ⟨h1, h2⟩ := pts_eq_of_tensor_pts_eq hX
      obtain ⟨a⟩ := nonempty_hom_of_boundary_pts_eq B B' h1
      obtain ⟨b⟩ := nonempty_hom_of_boundary_pts_eq A A' h2
      exact evalAgrees_crossingInv b a
    | _ => simp [kind] at hk
  | twist A =>
    cases D' with
    | twist A' =>
      obtain ⟨a⟩ := nonempty_hom_of_boundary_pts_eq _ _ hX
      exact evalAgrees_twist a
    | _ => simp [kind] at hk
  | twistInv A =>
    cases D' with
    | twistInv A' =>
      obtain ⟨a⟩ := nonempty_hom_of_boundary_pts_eq _ _ hX
      exact evalAgrees_twistInv a
    | _ => simp [kind] at hk

/-- **Expressions in elementary graphs that draw one figure agree in value**, when the twist of
the unit object is the identity. -/
theorem evalAgrees_of_figure_eq (hθ : θ.hom.app (𝟙_ C) = 𝟙 (𝟙_ C))
    {X Y X' Y' : FreeMonoidalCategory (C × Bool)} (D : RibbonDiagramB C X Y)
    (D' : RibbonDiagramB C X' Y') (h : D.figure = D'.figure) : EvalAgrees θ D D' := by
  induction hn : numSteps D + numSteps D' using Nat.strong_induction_on
    generalizing X Y X' Y' D D' with
  | h n ih =>
  subst hn
  obtain ⟨hX, -⟩ := boundary_pts_eq_of_figure_eq h
  by_cases hu : IsUprightFigure D.figure
  · obtain ⟨s, hs⟩ := exists_hom_of_isUprightFigure θ hθ D hu
    obtain ⟨s', hs'⟩ := exists_hom_of_isUprightFigure θ hθ D' (h ▸ hu)
    obtain ⟨a⟩ := nonempty_hom_of_boundary_pts_eq X X' hX
    exact EvalAgrees.of_rowMap a hs hs'
  -- a stack against a juxtaposition
  have mixed : ∀ {A B A₁ B₁ A₂ B₂ : FreeMonoidalCategory (C × Bool)} (P : RibbonDiagramB C A B)
      (f : RibbonDiagramB C A₁ B₁) (g : RibbonDiagramB C A₂ B₂),
      numSteps P + numSteps (f.tensor g) ≤ numSteps D + numSteps D' →
      P.figure = (f.tensor g).figure → EvalAgrees θ P (f.tensor g) := by
    intro A B A₁ B₁ A₂ B₂ P f g hle hP
    obtain ⟨Pl, Pr, hl, hr, hf, he⟩ :=
      exists_halves_of_isSplit hθ P (hP ▸ isSplit_tensor f g)
    obtain ⟨e1, e2⟩ := figure_eq_of_tensor_figure_eq (hf.symm.trans hP)
    simp only [numSteps] at hle
    have r1 := ih (numSteps Pl + numSteps f) (by omega) Pl f e1 rfl
    have r2 := ih (numSteps Pr + numSteps g) (by omega) Pr g e2 rfl
    exact he.trans (r1.tensor r2)
  by_cases hD : IsElementary D
  · rcases isUprightFigure_or_not_isMidUpright_and_not_isSplit D hD with hu' | ⟨hm, hs⟩
    · exact absurd hu' hu
    · cases D' with
      | comp f g => exact absurd (h ▸ isMidUpright_comp f g) hm
      | tensor f g => exact absurd (h ▸ isSplit_tensor f g) hs
      | _ => exact evalAgrees_of_figure_eq_elementary hD trivial hu h
  · by_cases hD' : IsElementary D'
    · rcases isUprightFigure_or_not_isMidUpright_and_not_isSplit D' hD' with hu' | ⟨hm, hs⟩
      · exact absurd (h ▸ hu') hu
      · cases D with
        | comp f g => exact absurd (h ▸ isMidUpright_comp f g) hm
        | tensor f g => exact absurd (h ▸ isSplit_tensor f g) hs
        | _ => exact absurd trivial hD
    · cases D with
      | tensor f g =>
        cases D' with
        | tensor f' g' =>
          obtain ⟨e1, e2⟩ := figure_eq_of_tensor_figure_eq h
          exact (ih _ (by simp only [numSteps]; omega) f f' e1 rfl).tensor
            (ih _ (by simp only [numSteps]; omega) g g' e2 rfl)
        | comp f' g' => exact (mixed (f'.comp g') f g (Nat.add_comm _ _).le h.symm).symm
        | _ => exact absurd trivial hD'
      | comp f g =>
        cases D' with
        | tensor f' g' => exact mixed (f.comp g) f' g' le_rfl h
        | comp f' g' =>
          obtain ⟨e1, e2⟩ := figure_eq_of_comp_figure_eq h
          exact (ih _ (by simp only [numSteps]; omega) f f' e1 rfl).comp
            (ih _ (by simp only [numSteps]; omega) g g' e2 rfl)
        | _ => exact absurd trivial hD'
      | _ => exact absurd trivial hD

/-- **Equal drawings have equal values.**  Two expressions in elementary graphs between the same
rows that draw the same figure have the same value under the functor of Reshetikhin and Turaev,
when the twist of the unit object is the identity. -/
theorem eval_eq_of_figure_eq (hθ : θ.hom.app (𝟙_ C) = 𝟙 (𝟙_ C))
    {D D' : RibbonDiagramB C X Y} (h : D.figure = D'.figure) : eval θ D = eval θ D' :=
  (evalAgrees_of_figure_eq hθ D D' h).eval_eq

end RibbonDiagramB

end
