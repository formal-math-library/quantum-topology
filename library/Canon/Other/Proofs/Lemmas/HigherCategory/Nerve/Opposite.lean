import Canon.Other.Proofs.Lemmas.HigherCategory.Nerve.Contraction
import Canon.Other.Proofs.Lemmas.HigherCategory.Nerve.Fibred
import Mathlib.AlgebraicTopology.SimplicialSet.Op

/-!
# Nerves of opposite categories

The nerve of an opposite category is the opposite of the nerve, by reading chains backwards. It is
weakly contractible with the nerve of the category: the twisted arrows map to a category and to
its opposite, by the source and by the target, with contractible categories of structured arrows.

## Main definitions

* `Canon.reverseChain`

## Main statements

* `Canon.isWeakEquivalence_terminalFrom_nerve_op`
-/

open CategoryTheory Limits Opposite Simplicial

namespace Canon

/-- A chain in an opposite category, read backwards. -/
def reverseChain {C : Type*} [Category C] {n : ℕ} (x : ComposableArrows Cᵒᵖ n) :
    ComposableArrows C n where
  obj i := (x.obj i.rev).unop
  map f := (x.map (homOfLE (Fin.rev_le_rev.2 (leOfHom f)))).unop
  map_id i := by rw [show homOfLE _ = 𝟙 i.rev from rfl, x.map_id]; rfl
  map_comp f g := by
    rw [← unop_comp, ← x.map_comp]
    rfl

theorem reverseChain_map {C : Type} [SmallCategory C] {m m' : SimplexCategoryᵒᵖ} (g : m ⟶ m')
    (x : (nerve Cᵒᵖ).obj m) :
    (reverseChain ((nerve Cᵒᵖ).map g x) : (nerve C).obj m') =
      (nerve C).map (SimplexCategory.rev.map g.unop).op (reverseChain x) := by
  let y : ComposableArrows Cᵒᵖ m.unop.len := x
  have key : ∀ {a b a' b' : Fin (m.unop.len + 1)} (f : a ⟶ b) (f' : a' ⟶ b'),
      a = a' → b = b' → HEq (y.map f).unop (y.map f').unop := by
    intro a b a' b' f f' h h'
    subst h h'
    rw [Subsingleton.elim f f']
  refine CategoryTheory.Functor.hext (fun i ↦ ?_) fun i j h ↦ key _ _ ?_ ?_
  · exact congrArg (fun k ↦ (y.obj k).unop) (Fin.rev_rev _).symm
  all_goals exact (Fin.rev_rev _).symm

/-- A chain, read backwards in the opposite category. -/
def opChain {C : Type*} [Category C] {n : ℕ} (x : ComposableArrows C n) :
    ComposableArrows Cᵒᵖ n where
  obj i := op (x.obj i.rev)
  map f := (x.map (homOfLE (Fin.rev_le_rev.2 (leOfHom f)))).op
  map_id i := by rw [show homOfLE _ = 𝟙 i.rev from rfl, x.map_id]; rfl
  map_comp f g := by
    rw [← op_comp, ← x.map_comp]
    rfl

theorem reverseChain_opChain {C : Type*} [Category C] {n : ℕ} (x : ComposableArrows C n) :
    reverseChain (opChain x) = x := by
  have key : ∀ {a b a' b' : Fin (n + 1)} (f : a ⟶ b) (f' : a' ⟶ b'),
      a = a' → b = b' → HEq (x.map f) (x.map f') := by
    intro a b a' b' f f' h h'
    subst h h'
    rw [Subsingleton.elim f f']
  exact CategoryTheory.Functor.hext (fun i ↦ congrArg x.obj (Fin.rev_rev i))
    fun i j h ↦ key _ _ (Fin.rev_rev i) (Fin.rev_rev j)

theorem opChain_map {C : Type} [SmallCategory C] {m m' : SimplexCategoryᵒᵖ} (g : m ⟶ m')
    (x : (nerve C).obj m) :
    (opChain ((nerve C).map g x) : (nerve Cᵒᵖ).obj m') =
      (nerve Cᵒᵖ).map (SimplexCategory.rev.map g.unop).op (opChain x) := by
  let y : ComposableArrows C m.unop.len := x
  have key : ∀ {a b a' b' : Fin (m.unop.len + 1)} (f : a ⟶ b) (f' : a' ⟶ b'),
      a = a' → b = b' → HEq (y.map f).op (y.map f').op := by
    intro a b a' b' f f' h h'
    subst h h'
    rw [Subsingleton.elim f f']
  refine CategoryTheory.Functor.hext (fun i ↦ ?_) fun i j h ↦ key _ _ ?_ ?_
  · exact congrArg (fun k ↦ op (y.obj k)) (Fin.rev_rev _).symm
  all_goals exact (Fin.rev_rev _).symm

/-- An arrow of a category, as an object of the category of twisted arrows. -/
structure TwistedArrow (C : Type) [SmallCategory C] where
  /-- The source. -/
  {left : C}
  /-- The target. -/
  {right : C}
  /-- The arrow. -/
  hom : left ⟶ right

namespace TwistedArrow

variable {C : Type} [SmallCategory C]

instance : SmallCategory (TwistedArrow C) where
  Hom f g := {p : (f.left ⟶ g.left) × (g.right ⟶ f.right) // p.1 ≫ g.hom ≫ p.2 = f.hom}
  id f := ⟨(𝟙 _, 𝟙 _), by simp⟩
  comp {f g h} p q := ⟨(p.1.1 ≫ q.1.1, q.1.2 ≫ p.1.2), by
    have := q.2
    simp only [Category.assoc] at this ⊢
    rw [reassoc_of% this]
    exact p.2⟩

@[ext]
theorem hom_ext {f g : TwistedArrow C} {p q : f ⟶ g} (h₁ : p.1.1 = q.1.1) (h₂ : p.1.2 = q.1.2) :
    p = q :=
  Subtype.ext (Prod.ext h₁ h₂)

/-- The source, functorially. -/
def source : TwistedArrow C ⥤ C where
  obj f := f.left
  map p := p.1.1

/-- The target, functorially. -/
def target : TwistedArrow C ⥤ Cᵒᵖ where
  obj f := op f.right
  map p := p.1.2.op

theorem source_comp {f g : TwistedArrow C} (p : f ⟶ g) {l : C} (a : l ⟶ f.left) {b : l ⟶ g.left}
    (hb : a ≫ p.1.1 = b) : (b ≫ g.hom) ≫ p.1.2 = a ≫ f.hom := by
  subst hb
  rw [Category.assoc, Category.assoc, p.2]

theorem target_comp {f g : TwistedArrow C} (p : f ⟶ g) {l : C} (a : f.right ⟶ l)
    {b : g.right ⟶ l} (hb : p.1.2 ≫ a = b) : p.1.1 ≫ g.hom ≫ b = f.hom ≫ a := by
  subst hb
  exact ((Category.assoc p.1.1 _ _).trans
    (congrArg (p.1.1 ≫ ·) (Category.assoc g.hom _ _))).symm.trans (congrArg (· ≫ a) p.2)

/-- The twisted arrows under an object along the source contract onto its identity. -/
theorem isWeakEquivalence_nerve_structuredArrow_source (l : C) :
    IsWeakEquivalence (terminal.from (nerve (StructuredArrow l (source (C := C))))) := by
  let mk : (Y : StructuredArrow l (source (C := C))) → StructuredArrow l (source (C := C)) :=
    fun Y ↦ StructuredArrow.mk (Y := (⟨Y.hom ≫ Y.right.hom⟩ : TwistedArrow C)) (𝟙 l)
  let G : StructuredArrow l (source (C := C)) ⥤ StructuredArrow l (source (C := C)) :=
    { obj := mk
      map := fun {Y Y'} p ↦ StructuredArrow.homMk
        (⟨(𝟙 l, p.right.1.2), by
          exact (Category.id_comp _).trans
            (source_comp p.right Y.hom (StructuredArrow.w p))⟩ :
            (mk Y).right ⟶ (mk Y').right) (Category.id_comp _)
      map_id := fun Y ↦ StructuredArrow.ext _ _ (hom_ext rfl rfl)
      map_comp := fun p q ↦ StructuredArrow.ext _ _ (hom_ext (Category.id_comp _).symm rfl) }
  refine isWeakEquivalence_terminalFrom_nerve_of_natTrans G
    (StructuredArrow.mk (Y := (⟨𝟙 l⟩ : TwistedArrow C)) (𝟙 l))
    { app := fun Y ↦ StructuredArrow.homMk
        (⟨(Y.hom, 𝟙 _), by
          exact congrArg (CategoryStruct.comp (X := l) (Y := Y.right.left) Y.hom)
            (Category.comp_id Y.right.hom)⟩ : (mk Y).right ⟶ Y.right) (Category.id_comp _)
      naturality := fun Y Y' p ↦ StructuredArrow.ext _ _ (hom_ext ?_ ?_) }
    { app := fun Y ↦ StructuredArrow.homMk
        (⟨(𝟙 l, Y.hom ≫ Y.right.hom), by
          show 𝟙 l ≫ 𝟙 l ≫ Y.hom ≫ Y.right.hom = Y.hom ≫ Y.right.hom
          rw [Category.id_comp, Category.id_comp]⟩ :
            (mk Y).right ⟶ (⟨𝟙 l⟩ : TwistedArrow C)) (Category.id_comp _)
      naturality := fun Y Y' p ↦ StructuredArrow.ext _ _ (hom_ext ?_ ?_) }
  · exact (Category.id_comp _).trans (StructuredArrow.w p).symm
  · exact (Category.id_comp _).trans (Category.comp_id _).symm
  · exact rfl
  · exact (source_comp p.right Y.hom (StructuredArrow.w p)).trans (Category.id_comp _).symm

/-- The twisted arrows under an object along the target contract onto its identity. -/
theorem isWeakEquivalence_nerve_structuredArrow_target (l : Cᵒᵖ) :
    IsWeakEquivalence (terminal.from (nerve (StructuredArrow l (target (C := C))))) := by
  let mk : (Y : StructuredArrow l (target (C := C))) → StructuredArrow l (target (C := C)) :=
    fun Y ↦ StructuredArrow.mk (Y := (⟨Y.right.hom ≫ Y.hom.unop⟩ : TwistedArrow C)) (𝟙 l)
  let G : StructuredArrow l (target (C := C)) ⥤ StructuredArrow l (target (C := C)) :=
    { obj := mk
      map := fun {Y Y'} p ↦ StructuredArrow.homMk
        (⟨(p.right.1.1, 𝟙 l.unop), by
          exact (congrArg (CategoryStruct.comp _) (Category.comp_id _)).trans
            (target_comp p.right Y.hom.unop (congrArg Quiver.Hom.unop (StructuredArrow.w p)))⟩ :
            (mk Y).right ⟶ (mk Y').right) (Category.id_comp _)
      map_id := fun Y ↦ StructuredArrow.ext _ _ (hom_ext rfl rfl)
      map_comp := fun p q ↦ StructuredArrow.ext _ _ (hom_ext rfl (Category.id_comp _).symm) }
  refine isWeakEquivalence_terminalFrom_nerve_of_natTrans G
    (StructuredArrow.mk (Y := (⟨𝟙 l.unop⟩ : TwistedArrow C)) (𝟙 l))
    { app := fun Y ↦ StructuredArrow.homMk
        (⟨(𝟙 _, Y.hom.unop), by
          exact Category.id_comp _⟩ : (mk Y).right ⟶ Y.right) (Category.id_comp _)
      naturality := fun Y Y' p ↦ StructuredArrow.ext _ _ (hom_ext ?_ ?_) }
    { app := fun Y ↦ StructuredArrow.homMk
        (⟨(Y.right.hom ≫ Y.hom.unop, 𝟙 l.unop), by
          exact (congrArg (CategoryStruct.comp _) (Category.comp_id _)).trans
            (Category.comp_id _)⟩ :
            (mk Y).right ⟶ (⟨𝟙 l.unop⟩ : TwistedArrow C)) (Category.id_comp _)
      naturality := fun Y Y' p ↦ StructuredArrow.ext _ _ (hom_ext ?_ ?_) }
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.comp_id _).trans (congrArg Quiver.Hom.unop (StructuredArrow.w p)).symm
  · exact (target_comp p.right Y.hom.unop (congrArg Quiver.Hom.unop (StructuredArrow.w p))).trans
      (Category.comp_id _).symm
  · exact rfl

end TwistedArrow

/-- The nerve of the opposite of a category with a weakly contractible nerve is weakly
contractible. -/
theorem isWeakEquivalence_terminalFrom_nerve_op {C : Type} [SmallCategory C]
    (h : IsWeakEquivalence (terminal.from (nerve C))) :
    IsWeakEquivalence (terminal.from (nerve Cᵒᵖ)) := by
  have hT := isWeakEquivalence_terminalFrom_nerve_of_final (TwistedArrow.source (C := C))
    TwistedArrow.isWeakEquivalence_nerve_structuredArrow_source h
  have key := isWeakEquivalence_nerveMap_of_final (TwistedArrow.target (C := C))
    TwistedArrow.isWeakEquivalence_nerve_structuredArrow_target
  exact key.comp_iff_right.1 (by rw [terminal.comp_from]; exact hT)

end Canon
