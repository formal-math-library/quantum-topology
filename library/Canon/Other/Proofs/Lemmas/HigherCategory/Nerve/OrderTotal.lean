import Canon.Other.Proofs.Lemmas.HigherCategory.Nerve.Fibred
import Mathlib.Order.Category.Preord

/-!
# Total categories of families of preorders

A contravariant functor from a category to preorders has a total category over the category. If
every fibre has a weakly contractible nerve, then the projection satisfies the hypothesis of
Quillen's theorem A, so the total category has a weakly contractible nerve as soon as the base
has one.

## Main results

* `Canon.isWeakEquivalence_terminalFrom_nerve_of_monotone`
* `Canon.OrderTotal.isWeakEquivalence_terminalFrom_nerve`
-/

open CategoryTheory Limits Opposite

namespace Canon

/-- Pointwise inequalities between functors to a preorder give a natural transformation. -/
theorem hasNatTrans_of_le {C X : Type} [Category.{0} C] [Preorder X] {F G : C ⥤ X}
    (h : ∀ c, F.obj c ≤ G.obj c) : HasNatTrans F G :=
  ⟨{ app := fun c ↦ homOfLE (h c) }⟩

/-- A monotone map whose upper slices have weakly contractible nerves and whose target has one
has a source with weakly contractible nerve. -/
theorem isWeakEquivalence_terminalFrom_nerve_of_monotone {X Y : Type} [Preorder X] [Preorder Y]
    (f : X →o Y) (h : ∀ y, IsWeakEquivalence (terminal.from (nerve {x // y ≤ f x})))
    (hY : IsWeakEquivalence (terminal.from (nerve Y))) :
    IsWeakEquivalence (terminal.from (nerve X)) := by
  refine isWeakEquivalence_terminalFrom_nerve_of_final f.monotone.functor (fun y ↦ ?_) hY
  let R : StructuredArrow y f.monotone.functor ⥤ {x // y ≤ f x} :=
    { obj := fun a ↦ ⟨a.right, leOfHom a.hom⟩
      map := fun g ↦ homOfLE (show _ ≤ _ from leOfHom g.right) }
  let L : {x // y ≤ f x} ⥤ StructuredArrow y f.monotone.functor :=
    { obj := fun a ↦ StructuredArrow.mk (Y := a.1) (homOfLE a.2)
      map := fun g ↦ StructuredArrow.homMk (homOfLE (show _ ≤ _ from leOfHom g)) }
  have := (isWeakEquivalence_nerveMap_of_eqvGen R L
    (.rel _ _ ⟨{ app := fun a ↦ StructuredArrow.homMk (𝟙 a.right) }⟩)
    (.rel _ _ ⟨{ app := fun a ↦ 𝟙 a }⟩)).comp (h y)
  rwa [terminal.comp_from] at this

variable {A : Type} [Category.{0} A]

/-- The total category of a contravariant family of preorders: an object is an object of the base
with an element over it, and a map is a map of the base under which the first element is below
the pullback of the second. -/
structure OrderTotal (M : Aᵒᵖ ⥤ Preord.{0}) where
  /-- The object of the base. -/
  base : A
  /-- The element over it. -/
  point : M.obj (op base)

namespace OrderTotal

variable {M : Aᵒᵖ ⥤ Preord.{0}}

/-- A map in the total category. -/
@[ext]
structure Hom (X Y : OrderTotal M) where
  /-- The map of the base. -/
  base : X.base ⟶ Y.base
  le : X.point ≤ M.map base.op Y.point

instance : Category (OrderTotal M) where
  Hom := Hom
  id X := ⟨𝟙 _, by simp⟩
  comp {X Y Z} f g := ⟨f.base ≫ g.base, by
    refine f.le.trans ?_
    rw [op_comp, M.map_comp]
    exact (M.map f.base.op).hom.monotone g.le⟩
  id_comp f := Hom.ext (Category.id_comp f.base)
  comp_id f := Hom.ext (Category.comp_id f.base)
  assoc f g h := Hom.ext (Category.assoc f.base g.base h.base)

@[ext]
theorem hom_ext {X Y : OrderTotal M} {f g : X ⟶ Y} (h : f.base = g.base) : f = g :=
  Hom.ext h

/-- The projection to the base. -/
@[simps]
def proj (M : Aᵒᵖ ⥤ Preord.{0}) : OrderTotal M ⥤ A where
  obj X := X.base
  map f := f.base

/-- The slices of the projection have the homotopy types of the fibres. -/
theorem isWeakEquivalence_terminalFrom_nerve_structuredArrow (a : A)
    (h : IsWeakEquivalence (terminal.from (nerve (M.obj (op a))))) :
    IsWeakEquivalence (terminal.from (nerve (StructuredArrow a (proj M)))) := by
  let R : StructuredArrow a (proj M) ⥤ M.obj (op a) :=
    { obj := fun X ↦ M.map X.hom.op X.right.point
      map := fun {X Y} g ↦ homOfLE (by
        rw [← StructuredArrow.w g, op_comp, M.map_comp]
        exact (M.map X.hom.op).hom.monotone (Hom.le g.right)) }
  let L : M.obj (op a) ⥤ StructuredArrow a (proj M) :=
    { obj := fun x ↦ StructuredArrow.mk (S := a) (T := proj M) (Y := (⟨a, x⟩ : OrderTotal M))
        (𝟙 a : a ⟶ (proj M).obj ⟨a, x⟩)
      map := fun {x y} g ↦ StructuredArrow.homMk
        ⟨𝟙 a, show x ≤ M.map (𝟙 a).op y by rw [op_id, M.map_id]; exact leOfHom g⟩
        (Category.id_comp _)
      map_comp := fun f g ↦ StructuredArrow.hom_ext _ _ (hom_ext (Category.id_comp _).symm) }
  have hLR : HasNatTrans (R ⋙ L) (𝟭 _) :=
    ⟨{ app := fun X ↦ StructuredArrow.homMk (⟨X.hom, le_refl _⟩ : ((R ⋙ L).obj X).right ⟶ X.right)
         (Category.id_comp X.hom)
       naturality := fun X Y g ↦ StructuredArrow.hom_ext _ _ (hom_ext
         ((Category.id_comp Y.hom).trans (StructuredArrow.w g).symm)) }⟩
  have := (isWeakEquivalence_nerveMap_of_eqvGen R L (.rel _ _ hLR)
    (.rel _ _ (hasNatTrans_of_le fun x ↦ show M.map (𝟙 a).op x ≤ x by
      rw [op_id, M.map_id]; exact le_refl _))).comp h
  rwa [terminal.comp_from] at this

end OrderTotal

/-- A total category with weakly contractible fibres over a base with weakly contractible nerve
has a weakly contractible nerve. -/
theorem OrderTotal.isWeakEquivalence_terminalFrom_nerve {A : Type} [SmallCategory A]
    (M : Aᵒᵖ ⥤ Preord.{0})
    (h : ∀ a, IsWeakEquivalence (terminal.from (nerve (M.obj (op a)))))
    (hA : IsWeakEquivalence (terminal.from (nerve A))) :
    IsWeakEquivalence (terminal.from (nerve (OrderTotal M))) :=
  isWeakEquivalence_terminalFrom_nerve_of_final (proj M)
    (fun a ↦ isWeakEquivalence_terminalFrom_nerve_structuredArrow a (h a)) hA

end Canon
