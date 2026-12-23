/-
The 3-morphisms that isomorphisms of 2-cells of a dicategory object give.
-/
import Canon.Lemmas.StatementNotions.Dicategory.Tricategory.Stacks

/-!
# Squares of companions in a dicategory object

An isomorphism of 2-cells over isomorphisms of 1-cells fills a square of 2-morphisms, whose vertical
sides are the companions of the isomorphisms of 1-cells.

## Main definitions

* `StatementNotions.HomBicategory.companionCell`: the 3-morphism that fills the square of an
  isomorphism of 2-cells.

## Main results

* `StatementNotions.HomBicategory.corresponds_companionCell`: it corresponds to the exchange of
  identities.
-/

universe u v

noncomputable section

open CategoryTheory Bicategory FieldTheoryResults FieldTheoryResults.ConcreteTwoCategory FieldTheoryResults.Dicategory

namespace StatementNotions.HomBicategory

variable {K : ConcreteTwoCategory.{u, v}} {C : Dicategory K} {a b : ZeroCell C}
  {D E F G D' E' F' G' D'' E'' F'' : HomBicategory C a b}

/-- The isomorphism from an identity to a companion. -/
abbrev Tight.arrow (φ : Tight D E) : (𝟙 D : D ⟶ D).1 ≅ φ.companion.1 := φ.chosen.2.1

/-- It is over an identity and the isomorphism of 1-cells. -/
theorem Tight.isOver_arrow (φ : Tight D E) : IsOver (𝟙 D.1) φ.1.hom φ.arrow.hom := φ.chosen.2.2

/-- An isomorphism of 2-cells over identities, as a 3-morphism. -/
def ofCellIso {f g : D ⟶ E} (p : f.1 ≅ g.1) (h : IsOver (𝟙 D.1) (𝟙 E.1) p.hom) : f ≅ g where
  hom := ⟨p.hom, h.1.isEqToHom (IsEqToHom.refl _), h.2.isEqToHom (IsEqToHom.refl _)⟩
  inv := ⟨p.inv, (IsEqUpTo.isoInv (i := C.s₁.toFunctor.mapIso p) (j := Iso.refl D.1) h.1).isEqToHom
    (IsEqToHom.refl _), (IsEqUpTo.isoInv (i := C.t₁.toFunctor.mapIso p) (j := Iso.refl E.1)
      h.2).isEqToHom (IsEqToHom.refl _)⟩
  hom_inv_id := Subtype.ext p.hom_inv_id
  inv_hom_id := Subtype.ext p.inv_hom_id

/-- An isomorphism of 2-morphisms, as one of 2-cells. -/
def toCellIso {f g : D ⟶ E} (x : f ≅ g) : f.1 ≅ g.1 where
  hom := x.hom.1
  inv := x.inv.1
  hom_inv_id := congrArg Subtype.val x.hom_inv_id
  inv_hom_id := congrArg Subtype.val x.inv_hom_id

/-- A 3-morphism is over identities. -/
theorem isOver_val {f g : D ⟶ E} (x : f ⟶ g) : IsOver (𝟙 D.1) (𝟙 E.1) x.1 :=
  ⟨x.2.1.isEqUpTo f.2.1, x.2.2.isEqUpTo f.2.2⟩

/-- An identity is over identities. -/
theorem isOver_id (f : D ⟶ E) : IsOver (𝟙 D.1) (𝟙 E.1) (𝟙 f.1) :=
  isOver_val (𝟙 f)

/-- The identity of an isomorphism is over it. -/
theorem isOver_idMap (φ : D.1 ⟶ D'.1) :
    IsOver (f := 𝟙 D) (f' := 𝟙 D') φ φ (C.id₂.toFunctor.map φ) :=
  ⟨isEqUpTo_map (congrArg Hom.toFunctor C.id₂_source) φ,
    isEqUpTo_map (congrArg Hom.toFunctor C.id₂_target) φ⟩

section

variable {f : D ⟶ E} {f' : D' ⟶ E'} {f'' : D'' ⟶ E''} {g : E ⟶ F} {g' : E' ⟶ F'} {φ : D.1 ⟶ D'.1}
  {ψ : E.1 ⟶ E'.1} {χ : F.1 ⟶ F'.1} {p : f.1 ⟶ f'.1} {q : g.1 ⟶ g'.1}

/-- Morphisms over a common one are composable. -/
theorem IsOver.composable (h : IsOver φ ψ p) (h' : IsOver ψ χ q) :
    IsEqUpTo (C.t₁.toFunctor.map p) (C.s₁.toFunctor.map q) :=
  h.2.trans h'.1.symm

/-- Two morphisms of 2-cells, one above the other, are over the outer ones. -/
theorem IsOver.stack (h : IsOver φ ψ p) (h' : IsOver ψ χ q) :
    IsOver φ χ (HomBicategory.stack p q (h.composable h')) :=
  ⟨(source_stack _).trans h.1, (target_stack _).trans h'.2⟩

/-- Composites are over composites. -/
theorem IsOver.comp (h : IsOver φ ψ p) {φ' : D'.1 ⟶ D''.1} {ψ' : E'.1 ⟶ E''.1} {p' : f'.1 ⟶ f''.1}
    (h' : IsOver φ' ψ' p') : IsOver (φ ≫ φ') (ψ ≫ ψ') (p ≫ p') :=
  ⟨C.s₁.toFunctor.map_comp p p' ▸ isEqUpTo_comp h.1 h'.1,
    C.t₁.toFunctor.map_comp p p' ▸ isEqUpTo_comp h.2 h'.2⟩

/-- The isomorphisms below may be replaced by equal ones. -/
theorem IsOver.congr (h : IsOver φ ψ p) {φ' : D.1 ⟶ D'.1} {ψ' : E.1 ⟶ E'.1} (hφ : φ = φ')
    (hψ : ψ = ψ') : IsOver φ' ψ' p :=
  hφ ▸ hψ ▸ h

end

/-- The inverse of an isomorphism over isomorphisms. -/
theorem IsOver.inv {f : D ⟶ E} {f' : D' ⟶ E'} {φ : D.1 ≅ D'.1} {ψ : E.1 ≅ E'.1} {p : f.1 ≅ f'.1}
    (h : IsOver φ.hom ψ.hom p.hom) : IsOver φ.inv ψ.inv p.inv :=
  ⟨IsEqUpTo.isoInv (i := C.s₁.toFunctor.mapIso p) (j := φ) h.1,
    IsEqUpTo.isoInv (i := C.t₁.toFunctor.mapIso p) (j := ψ) h.2⟩

/-- Two isomorphisms of 2-cells with one isomorphism of 1-cells between them, one above the
other. -/
def stackIso {f : D ⟶ E} {g : E ⟶ F} {f' : D' ⟶ E'} {g' : E' ⟶ F'} (p : f.1 ≅ f'.1) (q : g.1 ≅ g'.1)
    (w : IsEqUpTo (C.t₁.toFunctor.map p.hom) (C.s₁.toFunctor.map q.hom)) :
    (f ≫ g).1 ≅ (f' ≫ g').1 :=
  C.mapV p q w

/-- Two isomorphisms, one above the other, are one. -/
instance isIso_stack {f : D ⟶ E} {g : E ⟶ F} {f' : D' ⟶ E'} {g' : E' ⟶ F'} (p : f.1 ⟶ f'.1)
    (q : g.1 ⟶ g'.1) (w) [IsIso p] [IsIso q] : IsIso (stack p q w) :=
  inferInstanceAs (IsIso (stackIso (asIso p) (asIso q) w).hom)

section

variable {f : D ⟶ E} {g : D' ⟶ E'}

/-- A companion below a 2-morphism, in place of an identity. -/
def companionBelow (f : D ⟶ E) (ψ : Tight E E') : (f ≫ 𝟙 E).1 ≅ (f ≫ ψ.companion).1 :=
  C.mapV (Iso.refl f.1) ψ.arrow ((isOver_id f).composable ψ.isOver_arrow)

/-- It is over an identity and the isomorphism of 1-cells. -/
theorem isOver_companionBelow (f : D ⟶ E) (ψ : Tight E E') :
    IsOver (Iso.refl D.1).hom ψ.1.hom (companionBelow f ψ).hom :=
  (isOver_id f).stack ψ.isOver_arrow

/-- The 3-morphism that fills the square of an isomorphism `p` of 2-cells over `φ` and `ψ`: the
exchange of identities, moved along `p` and the isomorphisms of identities with companions. -/
def companionCell (φ : Tight D D') (ψ : Tight E E') (p : f.1 ≅ g.1)
    (h : IsOver φ.1.hom ψ.1.hom p.hom) : f ≫ ψ.companion ≅ φ.companion ≫ g :=
  ofCellIso ((companionBelow f ψ).symm ≪≫ toCellIso (ρ_ f ≪≫ (λ_ f).symm) ≪≫
    C.mapV φ.arrow p (φ.isOver_arrow.composable h))
    (((isOver_companionBelow f ψ).inv.comp ((isOver_val (ρ_ f ≪≫ (λ_ f).symm).hom).comp
      (φ.isOver_arrow.stack h))).congr (by simp) (by simp))

end

end StatementNotions.HomBicategory
