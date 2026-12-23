/-
Morphisms of 2-cells of a dicategory object and vertical composition.
-/
import Canon.StatementNotions.Dicategory.Companions

/-!
# Morphisms of 2-cells, one above the other

A morphism of 2-cells of a dicategory object lies over morphisms of their sources and targets. Two
of them with a common one between them compose vertically, compatibly with the constraints of the
bicategories of morphisms.

## Main definitions

* `StatementNotions.HomBicategory.stack`: two morphisms of 2-cells, one above the other.

## Main results

* `StatementNotions.HomBicategory.stack_associator`, `StatementNotions.HomBicategory.stack_leftUnitor`,
  `StatementNotions.HomBicategory.stack_rightUnitor`: naturality of the constraints.
-/

universe u v

noncomputable section

open CategoryTheory Bicategory FieldTheoryResults FieldTheoryResults.ConcreteTwoCategory FieldTheoryResults.Dicategory

namespace StatementNotions.HomBicategory

variable {K : ConcreteTwoCategory.{u, v}} {C : Dicategory K} {a b : ZeroCell C}
  {D E F G D' E' F' G' D'' E'' F'' : HomBicategory C a b}

/-- Two morphisms of 2-cells with one morphism of 1-cells between them, one above the other. -/
def stack {f : D ⟶ E} {g : E ⟶ F} {f' : D' ⟶ E'} {g' : E' ⟶ F'} (p : f.1 ⟶ f'.1) (q : g.1 ⟶ g'.1)
    (w : IsEqUpTo (C.t₁.toFunctor.map p) (C.s₁.toFunctor.map q)) : (f ≫ g).1 ⟶ (f' ≫ g').1 :=
  C.vcomp.toFunctor.map (X := ⟨f.1, g.1, f.2.2.trans g.2.1.symm⟩)
    (Y := ⟨f'.1, g'.1, f'.2.2.trans g'.2.1.symm⟩) ⟨p, q, w.comm _ _⟩

section

variable {f : D ⟶ E} {g : E ⟶ F} {h : F ⟶ G} {f' : D' ⟶ E'} {g' : E' ⟶ F'} {h' : F' ⟶ G'}
  {f'' : D'' ⟶ E''} {g'' : E'' ⟶ F''} {p : f.1 ⟶ f'.1} {q : g.1 ⟶ g'.1} {r : h.1 ⟶ h'.1}

/-- The source of two morphisms, one above the other. -/
theorem source_stack (w : IsEqUpTo (C.t₁.toFunctor.map p) (C.s₁.toFunctor.map q)) :
    IsEqUpTo (C.s₁.toFunctor.map (stack p q w)) (C.s₁.toFunctor.map p) :=
  isEqUpTo_map (congrArg Hom.toFunctor C.vcomp_source) _

/-- The target of two morphisms, one above the other. -/
theorem target_stack (w : IsEqUpTo (C.t₁.toFunctor.map p) (C.s₁.toFunctor.map q)) :
    IsEqUpTo (C.t₁.toFunctor.map (stack p q w)) (C.t₁.toFunctor.map q) :=
  isEqUpTo_map (congrArg Hom.toFunctor C.vcomp_target) _

/-- Identities, one above the other. -/
theorem stack_id (w) : stack (𝟙 f.1) (𝟙 g.1) w = 𝟙 (f ≫ g).1 :=
  C.vcomp.toFunctor.map_id _

/-- Composites, one above the other. -/
@[reassoc]
theorem stack_comp_stack (w) {p' : f'.1 ⟶ f''.1} {q' : g'.1 ⟶ g''.1} (w') :
    stack p q w ≫ stack p' q' w' = stack (p ≫ p') (q ≫ q') (by
      rw [Functor.map_comp, Functor.map_comp]
      exact isEqUpTo_comp w w') :=
  (C.vcomp.toFunctor.map_comp _ _).symm

/-- Equal composites, one above the other. -/
theorem stack_comp (w) {p' : f'.1 ⟶ f''.1} {q' : g'.1 ⟶ g''.1} (w') {p'' : f.1 ⟶ f''.1}
    {q'' : g.1 ⟶ g''.1} (w'') (hp : p ≫ p' = p'') (hq : q ≫ q' = q'') :
    stack p q w ≫ stack p' q' w' = stack p'' q'' w'' := by
  subst hp hq
  exact stack_comp_stack w w'

/-- A 3-morphism above a 2-morphism. -/
theorem whiskerRight_val {f f' : D ⟶ E} (x : f ⟶ f') (g : E ⟶ F) (w) :
    (x ▷ g).1 = stack x.1 (𝟙 g.1) w :=
  rfl

/-- A 3-morphism below a 2-morphism. -/
theorem whiskerLeft_val (f : D ⟶ E) {g g' : E ⟶ F} (x : g ⟶ g') (w) :
    (f ◁ x).1 = stack (𝟙 f.1) x.1 w :=
  rfl

/-- The associator is natural. -/
@[reassoc]
theorem stack_associator (w : IsEqUpTo (C.t₁.toFunctor.map p) (C.s₁.toFunctor.map q))
    (w' : IsEqUpTo (C.t₁.toFunctor.map q) (C.s₁.toFunctor.map r)) (v v') :
    stack (stack p q w) r v ≫ (α_ f' g' h').hom.1 =
      (α_ f g h).hom.1 ≫ stack p (stack q r w') v' := by
  have := naturality_of_isTwoIso C.vassoc_isTwoIso
    (x := ⟨⟨f.1, g.1, f.2.2.trans g.2.1.symm⟩, h.1, g.2.2.trans h.2.1.symm⟩)
    (y := ⟨⟨f'.1, g'.1, f'.2.2.trans g'.2.1.symm⟩, h'.1, g'.2.2.trans h'.2.1.symm⟩)
    { fst := { fst := p, snd := q, w := w.comm _ _ }
      snd := r
      w := w'.comm _ _ }
  exact eq_of_isEqUpTo ((isEqUpTo_comp (isEqUpTo_refl _)
    (TwoCell.isEqUpTo_vassoc rfl rfl rfl)).trans ((isEqUpTo_of_eq this).trans
      (isEqUpTo_comp (TwoCell.isEqUpTo_vassoc rfl rfl rfl) (isEqUpTo_refl _)).symm))

/-- The left unitor is natural. -/
@[reassoc]
theorem stack_leftUnitor {φ : D.1 ⟶ D'.1} (h : IsEqUpTo (C.s₁.toFunctor.map p) φ) (w) :
    stack (f := 𝟙 D) (f' := 𝟙 D') (C.id₂.toFunctor.map φ) p w ≫ (λ_ f').hom.1 =
      (λ_ f).hom.1 ≫ p := by
  refine eq_of_isEqUpTo ((isEqUpTo_comp (f' := C.topIdSrc.toFunctor.map p) ?_
    (TwoCell.isEqUpTo_topId f')).trans ((isEqUpTo_of_eq (naturality_of_isTwoIso C.topId_isTwoIso
      p)).trans (isEqUpTo_comp (TwoCell.isEqUpTo_topId f) (isEqUpTo_refl p)).symm))
  exact (isEqUpTo_strictPullback (F := C.t₁.toFunctor) (G := C.s₁.toFunctor)
    (h.symm.map C.id₂.toFunctor) (isEqUpTo_refl p)).map C.vcomp.toFunctor

/-- The right unitor is natural. -/
@[reassoc]
theorem stack_rightUnitor {ψ : E.1 ⟶ E'.1} (h : IsEqUpTo (C.t₁.toFunctor.map p) ψ) (w) :
    stack (g := 𝟙 E) (g' := 𝟙 E') p (C.id₂.toFunctor.map ψ) w ≫ (ρ_ f').hom.1 =
      (ρ_ f).hom.1 ≫ p := by
  refine eq_of_isEqUpTo ((isEqUpTo_comp (f' := C.bottomIdSrc.toFunctor.map p) ?_
    (TwoCell.isEqUpTo_bottomId f')).trans ((isEqUpTo_of_eq (naturality_of_isTwoIso
      C.bottomId_isTwoIso p)).trans
        (isEqUpTo_comp (TwoCell.isEqUpTo_bottomId f) (isEqUpTo_refl p)).symm))
  exact (isEqUpTo_strictPullback (F := C.t₁.toFunctor) (G := C.s₁.toFunctor)
    (isEqUpTo_refl p) (h.symm.map C.id₂.toFunctor)).map C.vcomp.toFunctor

end

end StatementNotions.HomBicategory
