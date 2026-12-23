import Canon.Other.Proofs.Lemmas.HigherCategory.Nerve.Contraction
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
import Mathlib.CategoryTheory.MorphismProperty.Basic
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.EqToHom

/-!
# Vertical arrows in a product with a category with an initial object

In a product with a category with an initial object, the vertical arrows into an object off the
slice at the initial object have a terminal one, which is final among all arrows from the slice.
-/

open CategoryTheory Limits Opposite Simplicial

namespace Canon

variable {K T : Type} [SmallCategory K] [SmallCategory T] {t₀ : T}

variable (K t₀) in
/-- A category, as the slice of a product at an object of the second factor. -/
abbrev atObjectFunctor : K ⥤ K × T :=
  Functor.prod' (𝟭 K) ((Functor.const K).obj t₀)

/-- The inclusion at an initial object is full. -/
theorem full_atObjectFunctor (ht : IsInitial t₀) : (atObjectFunctor K t₀).Full :=
  ⟨fun f ↦ ⟨f.1, Prod.ext rfl (ht.hom_ext _ _)⟩⟩

instance : (atObjectFunctor K t₀).Faithful := ⟨fun h ↦ congrArg Prod.fst h⟩

/-- The inclusion at an object is injective on objects. -/
theorem injective_atObjectFunctor_obj : Function.Injective (atObjectFunctor K t₀).obj :=
  fun _ _ h ↦ congrArg Prod.fst h

variable (t₀) in
/-- The arrows out of the slice at `t₀` that are of a class on the slice or lie over identities of
the first factor. -/
def initialVertical (W : MorphismProperty K) : MorphismProperty (K × T) := fun X Y f ↦
  X.2 = t₀ ∧ ((Y.2 = t₀ ∧ W f.1) ∨ ∃ h : X.1 = Y.1, f.1 = eqToHom h)

variable (W : MorphismProperty K)

/-- A vertical arrow starts in the slice at the initial object. -/
theorem mem_range_of_initialVertical {X Y : K × T} (f : X ⟶ Y) (hf : initialVertical t₀ W f) :
    X ∈ Set.range (atObjectFunctor K t₀).obj :=
  ⟨X.1, Prod.ext rfl hf.1.symm⟩

variable {W} {d : K × T} (ht : IsInitial t₀) (hd : d ∉ Set.range (atObjectFunctor K t₀).obj)

include hd in
/-- A vertical arrow leaving the slice lies over an identity of the first factor. -/
theorem exists_fst_eq {x : CostructuredArrow (atObjectFunctor K t₀) d}
    (hx : initialVertical t₀ W x.hom) : ∃ h : x.left = d.1, x.hom.1 = eqToHom h :=
  hx.2.elim (fun h ↦ absurd ⟨d.1, Prod.ext rfl h.1.symm⟩ hd) id

include hd in
/-- Maps between vertical arrows with the same target are vertical. -/
theorem initialVertical_map {x y : CostructuredArrow (atObjectFunctor K t₀) d}
    (hx : initialVertical t₀ W x.hom) (hy : initialVertical t₀ W y.hom) (f : x ⟶ y) :
    initialVertical t₀ W ((atObjectFunctor K t₀).map f.left) := by
  obtain ⟨hx, hx'⟩ := exists_fst_eq hd hx
  obtain ⟨hy, hy'⟩ := exists_fst_eq hd hy
  refine ⟨rfl, Or.inr ⟨hx.trans hy.symm, ?_⟩⟩
  have h : f.left ≫ y.hom.1 = x.hom.1 := congrArg Prod.fst (CostructuredArrow.w f)
  rw [hx', hy'] at h
  show f.left = _
  rw [← cancel_mono (eqToHom hy), h, eqToHom_trans]

/-- The object of the slice at `t₀` below `d`. -/
def belowObject (ht : IsInitial t₀) (d : K × T) : CostructuredArrow (atObjectFunctor K t₀) d :=
  CostructuredArrow.mk (Y := d.1) ((𝟙 d.1, ht.to d.2) : ((atObjectFunctor K t₀).obj d.1) ⟶ d)

/-- Every object of the slice over `d` maps to the one below `d`. -/
def toBelowObject (x : CostructuredArrow (atObjectFunctor K t₀) d) : x ⟶ belowObject ht d :=
  CostructuredArrow.homMk x.hom.1 (Prod.ext (Category.comp_id _) (ht.hom_ext _ _))

/-- The map to the object below is unique. -/
theorem eq_toBelowObject {x : CostructuredArrow (atObjectFunctor K t₀) d}
    (f : x ⟶ belowObject ht d) : f = toBelowObject ht x :=
  CostructuredArrow.hom_ext _ _
    ((Category.comp_id _).symm.trans (congrArg Prod.fst (CostructuredArrow.w f)))

/-- The arrow from the object below is vertical. -/
theorem initialVertical_belowObject : initialVertical t₀ W (belowObject ht d).hom :=
  ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩

include ht in
/-- The vertical arrows to an object form a weakly contractible category. -/
theorem isWeakEquivalence_initialVertical :
    IsWeakEquivalence (terminal.from (nerve (ObjectProperty.FullSubcategory
      (fun x : CostructuredArrow (atObjectFunctor K t₀) d ↦ initialVertical t₀ W x.hom)))) := by
  let T₀ : ObjectProperty.FullSubcategory
      (fun x : CostructuredArrow (atObjectFunctor K t₀) d ↦ initialVertical t₀ W x.hom) :=
    ⟨belowObject ht d, initialVertical_belowObject ht⟩
  exact isWeakEquivalence_terminalFrom_nerve_of_natTrans (𝟭 _) T₀ (𝟙 _)
    { app := fun x ↦ ObjectProperty.homMk (toBelowObject ht x.obj)
      naturality := fun x y f ↦ ObjectProperty.hom_ext _
        ((eq_toBelowObject ht (f.hom ≫ toBelowObject ht y.obj)).trans (Category.comp_id _).symm) }

include ht in
/-- The vertical arrows under an object of the slice form a weakly contractible category. -/
theorem isWeakEquivalence_initialVertical_under (x : CostructuredArrow (atObjectFunctor K t₀) d) :
    IsWeakEquivalence (terminal.from (nerve (StructuredArrow x (ObjectProperty.ι
      (fun x : CostructuredArrow (atObjectFunctor K t₀) d ↦ initialVertical t₀ W x.hom))))) := by
  let P : ObjectProperty (CostructuredArrow (atObjectFunctor K t₀) d) :=
    fun x ↦ initialVertical t₀ W x.hom
  let X₀ : StructuredArrow x P.ι := StructuredArrow.mk
    (Y := (⟨belowObject ht d, initialVertical_belowObject ht⟩ : P.FullSubcategory))
    (toBelowObject ht x)
  exact isWeakEquivalence_terminalFrom_nerve_of_natTrans (𝟭 _) X₀ (𝟙 _)
    { app := fun y ↦ StructuredArrow.homMk (ObjectProperty.homMk (toBelowObject ht y.right.obj))
        (eq_toBelowObject ht _)
      naturality := fun y z f ↦ StructuredArrow.ext _ _ (ObjectProperty.hom_ext _
        ((eq_toBelowObject ht (f.right.hom ≫ toBelowObject ht z.right.obj)).trans
          (Category.comp_id _).symm)) }

end Canon
