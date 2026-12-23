/-
Laws of the 3-morphisms that isomorphisms of 2-cells of a dicategory object give.
-/
import Canon.Lemmas.StatementNotions.Dicategory.Tricategory.CompanionCells
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Laws of squares of companions

The 3-morphisms that fill the squares of isomorphisms of 2-cells are natural and compose in both
directions.

## Main definitions

* `StatementNotions.HomBicategory.Corresponds`: 3-morphisms that correspond along morphisms of
  2-cells.

## Main results

* `StatementNotions.HomBicategory.companionCell_naturality`: squares are natural.
* `StatementNotions.HomBicategory.companionCell_stack`: squares, one above the other.
-/

universe u v

noncomputable section

open CategoryTheory Bicategory FieldTheoryResults FieldTheoryResults.ConcreteTwoCategory FieldTheoryResults.Dicategory

namespace StatementNotions.HomBicategory

variable {K : ConcreteTwoCategory.{u, v}} {C : Dicategory K} {a b : ZeroCell C}
  {D E F G D' E' F' G' D'' E'' F'' G'' : HomBicategory C a b}

/-- The 3-morphisms `x` and `y` correspond along the morphisms `p` and `q` of 2-cells. -/
def Corresponds {f g : D ⟶ E} {f' g' : D' ⟶ E'} (p : f.1 ⟶ f'.1) (q : g.1 ⟶ g'.1) (x : f ⟶ g)
    (y : f' ⟶ g') : Prop :=
  x.1 ≫ q = p ≫ y.1

section

variable {f g h : D ⟶ E} {f' g' h' : D' ⟶ E'} {f'' g'' : D'' ⟶ E''} {p : f.1 ⟶ f'.1}
  {q : g.1 ⟶ g'.1} {r : h.1 ⟶ h'.1} {x : f ⟶ g} {y : f' ⟶ g'}

/-- The corresponding 3-morphism along an isomorphism is unique. -/
theorem Corresponds.unique [IsIso p] {y' : f' ⟶ g'} (h : Corresponds p q x y)
    (h' : Corresponds p q x y') : y = y' :=
  Subtype.ext ((cancel_epi p).1 (h.symm.trans h'))

/-- Equal morphisms may be exchanged. -/
theorem Corresponds.congr {p' : f.1 ⟶ f'.1} {q' : g.1 ⟶ g'.1} {x' : f ⟶ g}
    (h : Corresponds p q x y) (hp : p = p') (hq : q = q') (hx : x = x') : Corresponds p' q' x' y :=
  hp ▸ hq ▸ hx ▸ h

/-- Identities correspond. -/
theorem corresponds_id (p : f.1 ⟶ f'.1) : Corresponds p p (𝟙 f) (𝟙 f') :=
  (Category.id_comp p).trans (Category.comp_id p).symm

/-- A 3-morphism corresponds to itself. -/
theorem corresponds_self (x : f ⟶ g) : Corresponds (𝟙 f.1) (𝟙 g.1) x x :=
  (Category.comp_id x.1).trans (Category.id_comp x.1).symm

/-- Composites correspond. -/
theorem Corresponds.comp (k : Corresponds p q x y) {x' : g ⟶ h} {y' : g' ⟶ h'}
    (k' : Corresponds q r x' y') : Corresponds p r (x ≫ x') (y ≫ y') := by
  have k₁ : x.1 ≫ q = p ≫ y.1 := k
  have k₂ : x'.1 ≫ r = q ≫ y'.1 := k'
  show (x.1 ≫ x'.1) ≫ r = p ≫ y.1 ≫ y'.1
  rw [Category.assoc, k₂, reassoc_of% k₁]

/-- Inverses correspond. -/
theorem Corresponds.symm {x : f ≅ g} {y : f' ≅ g'} (k : Corresponds p q x.hom y.hom) :
    Corresponds q p x.inv y.inv := by
  have k₁ : (toCellIso x).hom ≫ q = p ≫ (toCellIso y).hom := k
  show (toCellIso x).inv ≫ p = q ≫ (toCellIso y).inv
  rw [Iso.inv_comp_eq, ← Category.assoc, k₁, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Correspondence along composites. -/
theorem Corresponds.trans {p' : f'.1 ⟶ f''.1} {q' : g'.1 ⟶ g''.1} {z : f'' ⟶ g''}
    (k : Corresponds p q x y) (k' : Corresponds p' q' y z) :
    Corresponds (p ≫ p') (q ≫ q') x z := by
  have k₁ : x.1 ≫ q = p ≫ y.1 := k
  have k₂ : y.1 ≫ q' = p' ≫ z.1 := k'
  show x.1 ≫ q ≫ q' = (p ≫ p') ≫ z.1
  rw [reassoc_of% k₁, k₂, Category.assoc]

end

section

variable {f g : D ⟶ E} {f' g' : D' ⟶ E'} {p : f.1 ⟶ f'.1} {q : g.1 ⟶ g'.1} {x : f ⟶ g} {y : f' ⟶ g'}

/-- Corresponding 3-morphisms below a 2-morphism. -/
theorem Corresponds.whiskerLeft (k : Corresponds p q x y) {h : F ⟶ D} {h' : F' ⟶ D'}
    {d : h.1 ⟶ h'.1} (w w') : Corresponds (stack d p w) (stack d q w') (h ◁ x) (h' ◁ y) := by
  have k₁ : x.1 ≫ q = p ≫ y.1 := k
  rw [Corresponds, whiskerLeft_val h x ((isOver_id h).composable (isOver_val x)),
    whiskerLeft_val h' y ((isOver_id h').composable (isOver_val y)), stack_comp_stack,
    stack_comp_stack]
  simp only [Category.id_comp, Category.comp_id, k₁]

/-- Corresponding 3-morphisms above a 2-morphism. -/
theorem Corresponds.whiskerRight (k : Corresponds p q x y) {h : E ⟶ F} {h' : E' ⟶ F'}
    {d : h.1 ⟶ h'.1} (w w') : Corresponds (stack p d w) (stack q d w') (x ▷ h) (y ▷ h') := by
  have k₁ : x.1 ≫ q = p ≫ y.1 := k
  rw [Corresponds, whiskerRight_val x h ((isOver_val x).composable (isOver_id h)),
    whiskerRight_val y h' ((isOver_val y).composable (isOver_id h')), stack_comp_stack,
    stack_comp_stack]
  simp only [Category.id_comp, Category.comp_id, k₁]

end

section

variable {f : D ⟶ E} {g : E ⟶ F} {h : F ⟶ G} {f' : D' ⟶ E'} {g' : E' ⟶ F'} {h' : F' ⟶ G'}

/-- Associators correspond. -/
theorem corresponds_associator (p : f.1 ⟶ f'.1) (q : g.1 ⟶ g'.1) (r : h.1 ⟶ h'.1)
    (w : IsEqUpTo (C.t₁.toFunctor.map p) (C.s₁.toFunctor.map q))
    (w' : IsEqUpTo (C.t₁.toFunctor.map q) (C.s₁.toFunctor.map r)) (v v') :
    Corresponds (stack (stack p q w) r v) (stack p (stack q r w') v') (α_ f g h).hom
      (α_ f' g' h').hom :=
  (stack_associator w w' v v').symm

/-- Left unitors correspond. -/
theorem corresponds_leftUnitor (p : f.1 ⟶ f'.1) {φ : D.1 ⟶ D'.1}
    (h : IsEqUpTo (C.s₁.toFunctor.map p) φ) (w) :
    Corresponds (stack (f := 𝟙 D) (f' := 𝟙 D') (C.id₂.toFunctor.map φ) p w) p (λ_ f).hom
      (λ_ f').hom :=
  (stack_leftUnitor h w).symm

/-- Right unitors correspond. -/
theorem corresponds_rightUnitor (p : f.1 ⟶ f'.1) {ψ : E.1 ⟶ E'.1}
    (h : IsEqUpTo (C.t₁.toFunctor.map p) ψ) (w) :
    Corresponds (stack (g := 𝟙 E) (g' := 𝟙 E') p (C.id₂.toFunctor.map ψ) w) p (ρ_ f).hom
      (ρ_ f').hom :=
  (stack_rightUnitor h w).symm

end

/-! ### Squares -/

section

variable {f : D ⟶ E} {g : D' ⟶ E'} {φ : Tight D D'} {ψ : Tight E E'} {p : f.1 ≅ g.1}
  (h : IsOver φ.1.hom ψ.1.hom p.hom)

/-- The square of an isomorphism corresponds to the exchange of identities. -/
theorem corresponds_companionCell : Corresponds (companionBelow f ψ).hom
    (stack φ.arrow.hom p.hom (φ.isOver_arrow.composable h)) ((ρ_ f).hom ≫ (λ_ f).inv)
    (companionCell φ ψ p h).hom := by
  show (toCellIso (ρ_ f ≪≫ (λ_ f).symm)).hom ≫ _ = (companionBelow f ψ).hom ≫
    (companionBelow f ψ).inv ≫ _
  rw [Iso.hom_inv_id_assoc]
  rfl

/-- Squares are natural. -/
theorem companionCell_naturality {f' : D ⟶ E} {g' : D' ⟶ E'} {p' : f'.1 ≅ g'.1}
    (h' : IsOver φ.1.hom ψ.1.hom p'.hom) {x : f ⟶ f'} {y : g ⟶ g'}
    (k : Corresponds p.hom p'.hom x y) : x ▷ ψ.companion ≫ (companionCell φ ψ p' h').hom =
      (companionCell φ ψ p h).hom ≫ φ.companion ◁ y := by
  refine (((corresponds_self x).whiskerRight ((isOver_id f).composable ψ.isOver_arrow)
    ((isOver_id f').composable ψ.isOver_arrow)).comp (corresponds_companionCell h')).unique ?_
  refine ((corresponds_companionCell h).comp (k.whiskerLeft (φ.isOver_arrow.composable h)
    (φ.isOver_arrow.composable h'))).congr rfl rfl ?_
  simp

end

/-- The square of identities. -/
theorem companionCell_idMap (φ : Tight D D') :
    (companionCell φ φ (C.id₂.toFunctor.mapIso φ.1) (isOver_idMap φ.1.hom)).hom =
      (λ_ φ.companion).hom ≫ (ρ_ φ.companion).inv := by
  have h := φ.isOver_arrow
  have h' := isOver_idMap φ.1.hom
  have w := (isOver_idMap (𝟙 D.1)).composable h
  have k := (corresponds_leftUnitor φ.arrow.hom h.1 w).comp
    (Corresponds.symm (corresponds_rightUnitor φ.arrow.hom h.2 (h.composable h')))
  have e : C.id₂.toFunctor.map (𝟙 D.1) = 𝟙 _ := C.id₂.toFunctor.map_id _
  refine (corresponds_companionCell h').unique (k.congr ?_ rfl ?_)
  · simp only [e]
    rfl
  · rw [unitors_equal, unitors_inv_equal]

/-- Squares compose. -/
theorem companionCell_stack {f : D ⟶ E} {g : E ⟶ F} {f' : D' ⟶ E'} {g' : E' ⟶ F'} {φ : Tight D D'}
    {ψ : Tight E E'} {χ : Tight F F'} {p : f.1 ≅ f'.1} {q : g.1 ≅ g'.1}
    (h : IsOver φ.1.hom ψ.1.hom p.hom) (h' : IsOver ψ.1.hom χ.1.hom q.hom) :
    (companionCell φ χ (stackIso p q (h.composable h')) (h.stack h')).hom =
      (α_ f g χ.companion).hom ≫ f ◁ (companionCell ψ χ q h').hom ≫ (α_ f ψ.companion g').inv ≫
        (companionCell φ ψ p h).hom ▷ g' ≫ (α_ φ.companion f' g').hom := by
  have hφ := φ.isOver_arrow
  have hψ := ψ.isOver_arrow
  have hχ := χ.isOver_arrow
  have hf := isOver_id f
  have hg := isOver_id g
  have k₁ := corresponds_associator (𝟙 f.1) (𝟙 g.1) χ.arrow.hom (hf.composable hg)
    (hg.composable hχ) ((hf.stack hg).composable hχ) (hf.composable (hg.stack hχ))
  have k₂ := (corresponds_companionCell h').whiskerLeft (hf.composable (hg.stack hχ))
    (hf.composable (hψ.stack h'))
  have k₃ := Corresponds.symm (corresponds_associator (𝟙 f.1) ψ.arrow.hom q.hom (hf.composable hψ)
    (hψ.composable h') ((hf.stack hψ).composable h') (hf.composable (hψ.stack h')))
  have k₄ := (corresponds_companionCell h).whiskerRight ((hf.stack hψ).composable h')
    ((hφ.stack h).composable h')
  have k₅ := corresponds_associator φ.arrow.hom p.hom q.hom (hφ.composable h) (h.composable h')
    ((hφ.stack h).composable h') (hφ.composable (h.stack h'))
  refine (corresponds_companionCell _).unique
    ((k₁.comp (k₂.comp (k₃.comp (k₄.comp k₅)))).congr ?_ rfl ?_)
  · simp only [stack_id]
    rfl
  · simp only [whiskerLeft_comp, comp_whiskerRight]
    bicategory

end StatementNotions.HomBicategory
