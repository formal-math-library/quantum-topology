import Canon.Lemmas.HigherCat.HomotopyLan
import Canon.Lemmas.HigherCat.Proofs.CompletionZigzag
import Canon.Lemmas.Supplements.MoritaObjects.LastDirection

/-!
# Completions in the last direction

A 3-uple simplicial space has a simplicial space in its last direction for every pair of numbers of
intervals in the other two.  Completions of these, value by value, are determined by the diagram up
to natural weak equivalence.

## Main definitions

* `Supplements.lastSlices`: the simplicial spaces in the last direction, naturally.
* `Supplements.splitIndexIso`: together they are the 3-uple simplicial space.

## Main result

* `Supplements.areWeaklyEquivalent_of_isLastCompletion`: completions in the last direction of
  weakly equivalent diagrams are weakly equivalent.
-/

universe u v w

open CategoryTheory Opposite HigherCat
open scoped Prod
open CobordismProgram (AreWeaklyEquivalent)

noncomputable section

namespace Supplements

/-- The multi-indices with fixed first entries, as a functor of these entries. -/
def lastDirections : (Fin 2 → SimplexCategory) ⥤ (Fin 1 → SimplexCategory) ⥤
    (Fin 3 → SimplexCategory) :=
  Functor.curry.obj (CategoryTheory.Prod.swap _ _ ⋙
    (Pi.eval (fun _ : Fin 1 => SimplexCategory) 0).prod (𝟭 _) ⋙ appendEntry)

/-- The simplicial spaces in the last direction, as a functor of the other two indices. -/
def lastSlices : NUpleSimplicialSpace.{u} 3 ⥤
    (Fin 2 → SimplexCategory)ᵒᵖ ⥤ NUpleSimplicialSpace.{u} 1 :=
  (Functor.whiskeringLeft _ _ _).flip ⋙
    (Functor.whiskeringLeft _ _ _).obj (lastDirections.op ⋙ Functor.opHom _ _)

variable {J : Type w} [Category.{v} J]

/-- The simplicial spaces in the last direction of a diagram. -/
abbrev slicesOf (A : J ⥤ NUpleSimplicialSpace.{u} 3) :
    J × (Fin 2 → SimplexCategory)ᵒᵖ ⥤ NUpleSimplicialSpace.{u} 1 :=
  Functor.uncurry.obj (A ⋙ lastSlices)

/-- Every multi-index consists of its last index and the other two. -/
def splitIndex : J × (Fin 3 → SimplexCategory)ᵒᵖ ⥤
    (J × (Fin 2 → SimplexCategory)ᵒᵖ) × (Fin 1 → SimplexCategory)ᵒᵖ where
  obj a := ((a.1, op ((initFunctor 2).obj a.2.unop)), op fun _ => a.2.unop 2)
  map f := ((f.1, ((initFunctor 2).map f.2.unop).op), Quiver.Hom.op fun _ => f.2.unop 2)

/-- A diagram consists of its simplicial spaces in the last direction. -/
def splitIndexIso (A : J ⥤ NUpleSimplicialSpace.{u} 3) :
    splitIndex ⋙ Functor.uncurry.obj (slicesOf A) ≅ Functor.uncurry.obj A :=
  NatIso.ofComponents (fun a => (A.obj a.1).mapIso (relabelLast.app a.2.unop).op) fun {a b} f => by
    have h : appendEntry.map (f.2.unop 2 ×ₘ 𝟙 _) ≫
        appendEntry.map (𝟙 _ ×ₘ (initFunctor 2).map f.2.unop) =
          appendEntry.map (lastEntry.map f.2.unop) :=
      (appendEntry.map_comp _ _).symm.trans (congrArg appendEntry.map
        (Prod.ext (Category.comp_id _) (Category.id_comp _)))
    have key {K L M N P : (Fin 3 → SimplexCategory)ᵒᵖ} (p : K ⟶ L) (q : L ⟶ M) (r : M ⟶ N)
        (r' : K ⟶ P) (s : P ⟶ N) (h : r' ≫ s = (p ≫ q) ≫ r) :
        (((A.map f.1).app K ≫ (A.obj b.1).map p) ≫ (A.obj b.1).map q) ≫ (A.obj b.1).map r =
          (A.obj a.1).map r' ≫ (A.map f.1).app P ≫ (A.obj b.1).map s := by
      rw [NatTrans.naturality_assoc, ← Functor.map_comp, h]
      simp only [Category.assoc, Functor.map_comp]
    exact key _ _ _ _ _ (Quiver.Hom.unop_inj
      ((relabelLast.hom.naturality f.2.unop).trans (congrArg (relabelLast.hom.app _ ≫ ·) h.symm)))

/-- Weakly equivalent diagrams have weakly equivalent simplicial spaces in the last direction. -/
theorem areWeaklyEquivalent_slicesOf {F G : J × (Fin 3 → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
    (h : AreWeaklyEquivalent F G) :
    AreWeaklyEquivalent (Functor.uncurry.obj (slicesOf (Functor.curry.obj F)))
      (Functor.uncurry.obj (slicesOf (Functor.curry.obj G))) := by
  induction h with
  | rel F G h =>
    obtain ⟨τ, hτ⟩ := h
    exact .rel _ _ ⟨Functor.uncurry.map (Functor.uncurry.map (Functor.whiskerRight
      (Functor.curry.map τ) lastSlices)), fun x => hτ _⟩
  | refl => exact .refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans _ _ _ ih'

/-- **Completions of weakly equivalent diagrams in the last direction are weakly equivalent.** -/
theorem areWeaklyEquivalent_of_isLastCompletion
    {A B A' B' : J ⥤ NUpleSimplicialSpace.{u} 3} (a : A ⟶ B) (a' : A' ⟶ B')
    (ha : ∀ j, IsLastCompletion (a.app j)) (ha' : ∀ j, IsLastCompletion (a'.app j))
    (h : AreWeaklyEquivalent (Functor.uncurry.obj A) (Functor.uncurry.obj A')) :
    AreWeaklyEquivalent (Functor.uncurry.obj B) (Functor.uncurry.obj B') := by
  have hA (A : J ⥤ NUpleSimplicialSpace.{u} 3) : AreWeaklyEquivalent
      (Functor.uncurry.obj (slicesOf A)) (Functor.uncurry.obj
        (slicesOf (Functor.curry.obj (Functor.uncurry.obj A)))) :=
    .rel _ _ ⟨Functor.uncurry.map (Functor.uncurry.map (Functor.whiskerRight
      (Functor.currying.unitIso.hom.app A) lastSlices)), fun _ => isWeakEquivalence_id _⟩
  have hB (B : J ⥤ NUpleSimplicialSpace.{u} 3) : AreWeaklyEquivalent
      (splitIndex ⋙ Functor.uncurry.obj (slicesOf B)) (Functor.uncurry.obj B) :=
    .rel _ _ ⟨(splitIndexIso B).hom, fun _ => isWeakEquivalence_of_isIso _⟩
  have key : AreWeaklyEquivalent (Functor.uncurry.obj (slicesOf B))
      (Functor.uncurry.obj (slicesOf B')) :=
    areWeaklyEquivalent_uncurry_of_underlyingSegal (N := 1) (Z := slicesOf A) (Z' := slicesOf A')
      ((hA A).trans _ _ _ ((areWeaklyEquivalent_slicesOf h).trans _ _ _ ((hA A').symm _ _)))
      (fun x K => (ha x.1 x.2.unop).1.1.kanComplex_obj 0 K.unop)
      (fun x K => (ha' x.1 x.2.unop).1.1.kanComplex_obj 0 K.unop)
      (Functor.uncurry.map (Functor.whiskerRight a lastSlices)) (fun x => ha x.1 x.2.unop)
      (Functor.uncurry.map (Functor.whiskerRight a' lastSlices)) (fun x => ha' x.1 x.2.unop)
  exact ((hB B).symm _ _).trans _ _ _ ((key.whiskerLeft splitIndex).trans _ _ _ (hB B'))

end Supplements
