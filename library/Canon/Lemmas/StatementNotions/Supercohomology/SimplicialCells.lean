import Canon.Lemmas.HigherCat.CoherentExhaust
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.CoefficientBar
import Canon.Lemmas.StatementNotions.Supercohomology.SimplicialSuperspaces

/-!
# Cells on the objects of a simplicial category

Let every object of a simplicial category with an involution have a set of cells, which morphisms
carry along and which restrict to the faces.  If compatible cells on the proper faces of an object
always extend to it, then the choice of cells is contractible: the objects with cells form an
equivalent simplicial category.

## Main definitions

* `HigherFusion.SimplicialCells W`: cells on the objects of `W`.
* `HigherFusion.SimplicialCells.total`: the simplicial category of objects with cells.
* `HigherFusion.SimplicialCells.ExtendFromBoundary`: cells extend from the boundary.

## Main results

* `HigherFusion.SimplicialCells.ExtendFromBoundary.isEquivariantWeakEquivalence`: the objects with
  cells are then equivalent to the objects.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat Limits
open FurtherProofs.MultifusionClassification (InvolutiveCat)

namespace HigherFusion

/-- Cells on the objects of a simplicial category with an involution: a set of cells on every
object, functorial in it and fixed by the involution, which restrict to the faces. -/
structure SimplicialCells (W : SimplexCategoryᵒᵖ ⥤ InvolutiveCat.{u}) where
  /-- The cells on an object. -/
  cells {n : SimplexCategoryᵒᵖ} (X : (W.obj n).carrier) : Type u
  /-- The images of cells. -/
  push {n : SimplexCategoryᵒᵖ} {X Y : (W.obj n).carrier} (f : X ⟶ Y) : cells X → cells Y
  /-- Identities carry cells to themselves. -/
  push_id {n : SimplexCategoryᵒᵖ} {X : (W.obj n).carrier} (c : cells X) : push (𝟙 X) c = c
  /-- Composites carry cells along one after the other. -/
  push_comp {n : SimplexCategoryᵒᵖ} {X Y Z : (W.obj n).carrier} (f : X ⟶ Y) (g : Y ⟶ Z)
    (c : cells X) : push (f ≫ g) c = push g (push f c)
  /-- The involution fixes the cells. -/
  push_involution {n : SimplexCategoryᵒᵖ} {X : (W.obj n).carrier} (c : cells X) :
    push ((W.obj n).involution.app X) c = c
  /-- The restriction of cells. -/
  pull {m n : SimplexCategoryᵒᵖ} (φ : m ⟶ n) {X : (W.obj m).carrier} :
    cells X → cells ((W.map φ).1.obj X)
  /-- Restriction commutes with images. -/
  pull_push {m n : SimplexCategoryᵒᵖ} (φ : m ⟶ n) {X Y : (W.obj m).carrier} (f : X ⟶ Y)
    (c : cells X) : pull φ (push f c) = push ((W.map φ).1.map f) (pull φ c)
  /-- The identity restricts cells to themselves. -/
  pull_id {n : SimplexCategoryᵒᵖ} {X : (W.obj n).carrier} (c : cells X) : pull (𝟙 n) c ≍ c
  /-- Composites restrict cells one after the other. -/
  pull_comp {l m n : SimplexCategoryᵒᵖ} (φ : l ⟶ m) (ψ : m ⟶ n) {X : (W.obj l).carrier}
    (c : cells X) : pull (φ ≫ ψ) c ≍ pull ψ (pull φ c)

namespace SimplicialCells

variable {W : SimplexCategoryᵒᵖ ⥤ InvolutiveCat.{u}} (C : SimplicialCells W)

/-- The objects with cells. -/
structure Total (n : SimplexCategoryᵒᵖ) where
  /-- The object. -/
  base : (W.obj n).carrier
  /-- The cells. -/
  cells : C.cells base

variable {C} {n : SimplexCategoryᵒᵖ}

instance : Category (C.Total n) where
  Hom X Y := {f : X.base ⟶ Y.base // C.push f X.cells = Y.cells}
  id X := ⟨𝟙 _, C.push_id _⟩
  comp f g := ⟨f.1 ≫ g.1, by rw [C.push_comp, f.2, g.2]⟩

theorem Total.ext_heq {X Y : C.Total n} (h : X.base = Y.base) (h' : X.cells ≍ Y.cells) : X = Y := by
  obtain ⟨X, c⟩ := X
  obtain ⟨Y, d⟩ := Y
  obtain rfl : X = Y := h
  obtain rfl : c = d := eq_of_heq h'
  rfl

theorem Total.hom_heq {X Y X' Y' : C.Total n} (hX : X = X') (hY : Y = Y') {f : X ⟶ Y}
    {g : X' ⟶ Y'} (h : f.1 ≍ g.1) : f ≍ g := by
  subst hX hY
  exact heq_of_eq (Subtype.ext (eq_of_heq h))

variable (C)

/-- The objects with cells, as a simplicial category with an involution. -/
def total : SimplexCategoryᵒᵖ ⥤ InvolutiveCat.{u} where
  obj n :=
    { carrier := C.Total n
      involution :=
        { app X := ⟨(W.obj n).involution.app X.base, C.push_involution _⟩
          naturality f := Subtype.ext ((W.obj n).involution.naturality f.1)
          square X := Subtype.ext ((W.obj n).involution.square X.base) } }
  map φ := ⟨{ obj := fun X => ⟨(W.map φ).1.obj X.base, C.pull φ X.cells⟩
              map := fun f => ⟨(W.map φ).1.map f.1, by rw [← C.pull_push, f.2]⟩
              map_id := fun X => Subtype.ext ((W.map φ).1.map_id _)
              map_comp := fun f g => Subtype.ext ((W.map φ).1.map_comp _ _) },
    fun X => Subtype.ext ((W.map φ).2 X.base)⟩
  map_id n := by
    have e : (W.map (𝟙 n)).1 = 𝟭 _ := congrArg Subtype.val (W.map_id n)
    have h (X : C.Total n) : (⟨(W.map (𝟙 n)).1.obj X.base, C.pull (𝟙 n) X.cells⟩ : C.Total n) = X :=
      Total.ext_heq (Functor.congr_obj e X.base) (C.pull_id _)
    refine Subtype.ext (Functor.hext h fun X Y f => Total.hom_heq (h X) (h Y) ?_)
    exact Functor.hcongr_hom e f.1
  map_comp φ ψ := by
    have e : (W.map (φ ≫ ψ)).1 = (W.map φ).1 ⋙ (W.map ψ).1 := congrArg Subtype.val (W.map_comp φ ψ)
    have h (X : C.Total _) : (⟨(W.map (φ ≫ ψ)).1.obj X.base, C.pull (φ ≫ ψ) X.cells⟩ : C.Total _) =
        ⟨(W.map ψ).1.obj ((W.map φ).1.obj X.base), C.pull ψ (C.pull φ X.cells)⟩ :=
      Total.ext_heq (Functor.congr_obj e X.base) (C.pull_comp _ _ _)
    refine Subtype.ext (Functor.hext h fun X Y f => Total.hom_heq (h X) (h Y) ?_)
    exact Functor.hcongr_hom e f.1

/-- The projection that forgets the cells. -/
def forget : C.total ⟶ W where
  app n := ⟨{ obj := fun X => X.base, map := fun f => f.1 }, fun _ => rfl⟩

/-- The objects of the levels, as a simplicial set. -/
def objects (W : SimplexCategoryᵒᵖ ⥤ InvolutiveCat.{u}) : SSet.{u} where
  obj n := (W.obj n).carrier
  map φ := ↾(W.map φ).1.obj
  map_id n := by
    ext X
    exact Functor.congr_obj (congrArg Subtype.val (W.map_id n)) X
  map_comp φ ψ := by
    ext X
    exact Functor.congr_obj (congrArg Subtype.val (W.map_comp φ ψ)) X

/-- The projection on objects. -/
def forgetObjects : objects C.total ⟶ objects W where
  app n := ↾fun X => X.base

/-- The first vertices of strings. -/
def firstVertex (W : SimplexCategoryᵒᵖ ⥤ InvolutiveCat.{u}) (r : SimplexCategoryᵒᵖ) :
    (W ⋙ InvolutiveCat.superspace ⋙ Mod.forget _).flip.obj r ⟶ objects W where
  app n := ↾fun x : ComposableArrows _ _ => x.left

variable {C} in
theorem Total.functor_ext {J : Type*} [Category J] {o : J} (h₀ : ∀ j, Nonempty (o ⟶ j))
    {F G : J ⥤ C.Total n} (h : F ⋙ (C.forget.app n).1 = G ⋙ (C.forget.app n).1)
    (ho : F.obj o = G.obj o) : F = G := by
  have e (j : J) : F.obj j = G.obj j := by
    obtain ⟨u⟩ := h₀ j
    refine ext_heq (Functor.congr_obj h j) ?_
    rw [← (F.map u).2, ← (G.map u).2]
    have h₁ : (F.map u).1 ≍ (G.map u).1 := Functor.hcongr_hom h u
    have h₂ : (F.obj j).base = (G.obj j).base := Functor.congr_obj h j
    revert h₁ h₂
    generalize (F.map u).1 = f
    generalize (G.map u).1 = g
    revert f g
    rw [ho]
    generalize (F.obj j).base = Y
    generalize (G.obj j).base = Z
    rintro f g h₁ rfl
    rw [eq_of_heq h₁]
  exact Functor.hext e fun i j u => hom_heq (e i) (e j) (Functor.hcongr_hom h u)

/-- Strings of objects with cells are strings of objects with cells on the first one. -/
theorem isPullback_firstVertex (r : SimplexCategoryᵒᵖ) :
    IsPullback (((flipFunctor _ _ _).map
      (Functor.whiskerRight C.forget (InvolutiveCat.superspace ⋙ Mod.forget _))).app r)
      (firstVertex C.total r) (firstVertex W r) C.forgetObjects := by
  refine IsPullback.of_forall_isPullback_app fun n => (Types.isPullback_iff _ _ _ _).2
    ⟨rfl, ?_, ?_⟩
  · rintro x y ⟨h, h₀⟩
    exact Total.functor_ext (o := 0) (fun j => ⟨homOfLE (Fin.zero_le j)⟩) h h₀
  · rintro x ⟨X, c⟩ (h : x.left = X)
    subst h
    let f (j : Fin (r.unop.len + 1)) : x.left ⟶ x.obj j := x.map (homOfLE (Fin.zero_le j))
    refine ⟨({ obj := fun j => ⟨x.obj j, C.push (f j) c⟩
               map := fun u => ⟨x.map u, by rw [← C.push_comp, ← x.map_comp]; rfl⟩
               map_id := fun _ => Subtype.ext (x.map_id _)
               map_comp := fun _ _ => Subtype.ext (x.map_comp _ _) } :
      ComposableArrows (C.Total n) r.unop.len), rfl, ?_⟩
    exact congrArg (Total.mk _) ((congrArg (C.push · c) (x.map_id 0)).trans (C.push_id c))

/-- Cells *extend from the boundary* if compatible cells on the proper faces of an object are always
the restrictions of cells on it. -/
def ExtendFromBoundary : Prop :=
  ∀ (n : ℕ) (X : (W.obj (op ⦋n⦌)).carrier)
    (c : ∀ {m} (φ : op ⦋n⦌ ⟶ m), ¬ Function.Surjective φ.unop.toOrderHom →
      C.cells ((W.map φ).1.obj X)),
    (∀ {l m} (φ : op ⦋n⦌ ⟶ l) (ψ : l ⟶ m) (h) (h'), C.pull ψ (c φ h) ≍ c (φ ≫ ψ) h') →
      ∃ c₀ : C.cells X, ∀ {m} (φ : op ⦋n⦌ ⟶ m) (h), C.pull φ c₀ = c φ h

theorem pull_cast {l m : SimplexCategoryᵒᵖ} (ψ : l ⟶ m) {X Y : (W.obj l).carrier} (h : X = Y)
    (c : C.cells X) : C.pull ψ (cast (congrArg C.cells h) c) ≍ C.pull ψ c := by
  subst h
  rfl

variable {C}

theorem ExtendFromBoundary.rlp_forgetObjects (h : C.ExtendFromBoundary) :
    SSet.modelCategoryQuillen.I.rlp C.forgetObjects := by
  intro A B i hi
  obtain ⟨n⟩ := hi
  refine ⟨fun {a b} sq => ?_⟩
  let X : (W.obj (op ⦋n⦌)).carrier := SSet.yonedaEquiv b
  let y {m : SimplexCategoryᵒᵖ} (φ : op ⦋n⦌ ⟶ m) (h : ¬ Function.Surjective φ.unop.toOrderHom) :
      C.Total m := a.app m ⟨SSet.stdSimplex.objEquiv.symm φ.unop, h⟩
  have hb {m : SimplexCategoryᵒᵖ} (φ : op ⦋n⦌ ⟶ m) :
      b.app m (SSet.stdSimplex.objEquiv.symm φ.unop) = (W.map φ).1.obj X := by
    refine Eq.trans ?_ (NatTrans.naturality_apply b φ (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n⦌)))
    rw [SSet.stdSimplex.map_objEquiv_symm, Category.comp_id]
  have hy {m : SimplexCategoryᵒᵖ} (φ : op ⦋n⦌ ⟶ m) (h) : (y φ h).base = (W.map φ).1.obj X :=
    (congrArg (fun f => f.app m ⟨SSet.stdSimplex.objEquiv.symm φ.unop, h⟩) sq.w).trans (hb φ)
  have hy' {l m : SimplexCategoryᵒᵖ} (φ : op ⦋n⦌ ⟶ l) (ψ : l ⟶ m) (h) (h') :
      (C.total.map ψ).1.obj (y φ h) = y (φ ≫ ψ) h' :=
    (NatTrans.naturality_apply a ψ _).symm
  obtain ⟨c₀, hc₀⟩ := h n X (fun φ h => cast (congrArg C.cells (hy φ h)) (y φ h).cells)
    fun {l m} φ ψ h h' => by
      have h₁ : C.pull ψ (y φ h).cells ≍ (y (φ ≫ ψ) h').cells := by
        rw [← hy' φ ψ h h']
        rfl
      exact (C.pull_cast ψ (hy φ h) _).trans (h₁.trans (cast_heq _ _).symm)
  refine ⟨⟨⟨SSet.yonedaEquiv.symm (⟨X, c₀⟩ : C.Total _), ?_, ?_⟩⟩⟩
  · ext m ⟨s, hs⟩
    obtain ⟨φ, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective s
    refine Total.ext_heq (hy φ.op hs).symm ?_
    exact (heq_of_eq (hc₀ φ.op hs)).trans (cast_heq _ _)
  · refine SSet.yonedaEquiv.injective ?_
    exact Functor.congr_obj (congrArg Subtype.val (W.map_id _)) X

/-- **Objects with cells are equivalent to objects** if cells extend from the boundary. -/
theorem ExtendFromBoundary.isEquivariantWeakEquivalence (h : C.ExtendFromBoundary) :
    IsEquivariantWeakEquivalence (Superspace.diagonal.map
      (Functor.whiskerRight C.forget InvolutiveCat.superspace)) := by
  refine SatakeTheory.AnimatedEquivalence.isWeakEquivalence_diag_map_of_flip _ fun r => ?_
  refine isWeakEquivalence_of_rlp_monomorphisms ?_
  rw [SSet.rlp_monomorphisms]
  exact MorphismProperty.of_isPullback (C.isPullback_firstVertex r).flip h.rlp_forgetObjects

end SimplicialCells

end HigherFusion
