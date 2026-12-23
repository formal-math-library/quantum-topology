/-
Expressions without strands whose coupons are identities.
-/
import Canon.Lemmas.RibbonDiagram.Colours
import Canon.Lemmas.RibbonDiagram.CouponArrows
import Canon.Lemmas.RibbonDiagram.RowComparison

/-!
# Expressions without strands

An expression in elementary graphs that draws no strand has rows without entries, and its coupons are
endomorphisms of the unit object.  If they are identities, they can be left out: the value is that of
an expression that draws nothing.

## Main results

* `RibbonDiagramB.exists_figure_eq_bot`: coupons that are identities can be left out.
* `RibbonDiagramB.eval_eq_id_of_unit_coupons`: such an expression between empty rows has the value one.
-/

universe v u

open CategoryTheory MonoidalCategory Set RibbonGraphB

namespace RibbonDiagramB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] (θ : 𝟭 C ≅ 𝟭 C)

/-- In an expression without strands the coupons that are identities of the unit object can be left
out. -/
theorem exists_figure_eq_bot {X Y : FreeMonoidalCategory (C × Bool)} (T : RibbonDiagramB C X Y)
    (h : T.figure.1 = ∅) (hT : ∀ g ∈ couponArrows T, g = Arrow.mk (𝟙 (𝟙_ C))) :
    ∃ T' : RibbonDiagramB C X Y, T'.figure = ⊥ ∧ eval θ T' = eval θ T := by
  have bot : ∀ {X Y : FreeMonoidalCategory (C × Bool)} (T : RibbonDiagramB C X Y),
      T.figure.1 = ∅ → couponArrows T = ∅ → T.figure = ⊥ := fun T h h' =>
    Prod.ext h (image_eq_empty.1 ((arrows_figure T).trans h'))
  induction T with
  | comp f g ihf ihg =>
    obtain ⟨h1, h2⟩ := union_empty_iff.1 h
    obtain ⟨f', hf, ef⟩ := ihf (image_eq_empty.1 h1) fun a ha => hT a (Or.inl ha)
    obtain ⟨g', hg, eg⟩ := ihg (image_eq_empty.1 h2) fun a ha => hT a (Or.inr ha)
    refine ⟨f'.comp g', ?_, by rw [eval_comp, eval_comp, ef, eg]⟩
    change f'.figure.map _ ⊔ g'.figure.map _ = ⊥
    rw [sup_eq_bot_iff, Figure.map_eq_bot_iff, Figure.map_eq_bot_iff]
    exact ⟨hf, hg⟩
  | tensor f g ihf ihg =>
    obtain ⟨h1, h2⟩ := union_empty_iff.1 h
    obtain ⟨f', hf, ef⟩ := ihf (image_eq_empty.1 h1) fun a ha => hT a (Or.inl ha)
    obtain ⟨g', hg, eg⟩ := ihg (image_eq_empty.1 h2) fun a ha => hT a (Or.inr ha)
    refine ⟨f'.tensor g', ?_, by rw [eval_tensor, eval_tensor, ef, eg]⟩
    change f'.figure.map _ ⊔ g'.figure.map _ = ⊥
    rw [sup_eq_bot_iff, Figure.map_eq_bot_iff, Figure.map_eq_bot_iff]
    exact ⟨hf, hg⟩
  | coupon X Y f =>
    have hc : strandColours (RibbonDiagramB.coupon X Y f) = ∅ :=
      eq_empty_of_forall_notMem fun V hV => by
        obtain ⟨z, hz, -⟩ := strandColours_subset_colours_figure _ hV
        rwa [h] at hz
    have nil : ∀ {Z : FreeMonoidalCategory (C × Bool)}, endColours Z = ∅ → ends Z = [] := fun hZ =>
      List.eq_nil_iff_forall_not_mem.2 fun a ha => hZ.le ⟨a, ha, rfl⟩
    obtain ⟨hX, hY⟩ := union_empty_iff.1 hc
    let s : X ⟶ Y := toUnit X (nil hX) ≫ inv (toUnit Y (nil hY))
    have hs : (RibbonDiagramB.struct s).figure = ⊥ := by
      change (⨆ z ∈ ((places X).zip (places Y)).zip (ends X),
        (point z.2).tubeFigure (Block.slide z.1.1 z.1.2)) = ⊥
      rw [nil hX]
      simp
    refine ⟨RibbonDiagramB.struct s, hs, ?_⟩
    have key : ∀ {A B A' B' : C} (i : A ≅ A') (j : B ≅ B') (p q : A' ⟶ B') (e : A = B),
        i.hom ≫ p = eqToHom e ≫ j.hom → Arrow.mk (i.hom ≫ q ≫ j.inv) = Arrow.mk (𝟙 (𝟙_ C)) →
          p = q := by
      rintro A _ A' B' i j p q rfl hp hq
      obtain rfl : A = 𝟙_ C := congrArg (fun φ : Arrow C => φ.left) hq
      have h1 := Arrow.mk_injective _ _ hq
      rw [← cancel_epi i.hom, hp, ← cancel_mono j.inv, Category.assoc, Category.assoc, h1]
      simp
    exact key _ _ _ _ _ (rowIso_hom_comp_rowMap s) (hT _ rfl)
  | id X => exact ⟨_, bot _ h rfl, rfl⟩
  | struct s => exact ⟨_, bot _ h rfl, rfl⟩
  | crossing X Y => exact ⟨_, bot _ h rfl, rfl⟩
  | crossingInv X Y => exact ⟨_, bot _ h rfl, rfl⟩
  | twist X => exact ⟨_, bot _ h rfl, rfl⟩
  | twistInv X => exact ⟨_, bot _ h rfl, rfl⟩
  | cup V => exact ⟨_, bot _ h rfl, rfl⟩
  | cap V => exact ⟨_, bot _ h rfl, rfl⟩

/-- An expression between empty rows without strands, whose coupons are identities of the unit
object, has the value one. -/
theorem eval_eq_id_of_unit_coupons (hθ : θ.hom.app (𝟙_ C) = 𝟙 (𝟙_ C))
    (T : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit)
    (h : T.figure.1 = ∅) (hT : ∀ g ∈ couponArrows T, g = Arrow.mk (𝟙 (𝟙_ C))) :
    eval θ T = 𝟙 (𝟙_ C) := by
  obtain ⟨T', h', e⟩ := exists_figure_eq_bot θ T h hT
  rw [← e, eval_eq_id_of_figure_eq_bot θ hθ T' h']

end RibbonDiagramB
