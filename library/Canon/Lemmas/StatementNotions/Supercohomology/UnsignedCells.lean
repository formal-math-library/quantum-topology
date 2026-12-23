import Canon.Lemmas.StatementNotions.Supercohomology.CellMaps
import Canon.Lemmas.StatementNotions.Supercohomology.SignedMorphisms

/-!
# Cells without signs

Let the objects of a simplicial category with an involution have cells, which are carried along by
morphisms with signs.  If only morphisms whose signs are trivial are allowed, then the simplicial
category of objects with cells stays the same up to weak equivalence.

## Main definitions

* `HigherFusion.forgetInvolution W`: a simplicial category with the trivial involution.
* `HigherFusion.SimplicialCells.unsigned`: the cells, with their images under morphisms of `W`.

## Main results

* `HigherFusion.SimplicialCells.isWeakEquivalence_unsignedι`: both have the same objects with cells,
  up to weak equivalence.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open FurtherProofs.MultifusionClassification (InvolutiveCat trivialInvolution)

namespace HigherFusion

/-- A simplicial category with the trivial involution. -/
def forgetInvolution (W : SimplexCategoryᵒᵖ ⥤ InvolutiveCat.{u}) :
    SimplexCategoryᵒᵖ ⥤ InvolutiveCat.{u} where
  obj n := { carrier := (W.obj n).carrier, involution := trivialInvolution _ }
  map φ := ⟨(W.map φ).1, fun X => (W.map φ).1.map_id X⟩
  map_id n := by
    have h : (W.map (𝟙 n)).1 = 𝟭 _ := congrArg Subtype.val (W.map_id n)
    exact Subtype.ext h
  map_comp φ ψ := by
    have h : (W.map (φ ≫ ψ)).1 = (W.map φ).1 ⋙ (W.map ψ).1 := congrArg Subtype.val (W.map_comp φ ψ)
    exact Subtype.ext h

/-- A functor of simplicial categories with the trivial involutions. -/
def forgetInvolutionMap {V W : SimplexCategoryᵒᵖ ⥤ InvolutiveCat.{u}} (F : V ⟶ W) :
    forgetInvolution V ⟶ forgetInvolution W where
  app n := ⟨(F.app n).1, fun X => (F.app n).1.map_id X⟩
  naturality m n φ := by
    have h : (V.map φ).1 ⋙ (F.app n).1 = (F.app m).1 ⋙ (W.map φ).1 :=
      congrArg Subtype.val (F.naturality φ)
    exact Subtype.ext h

/-- The involution does not matter for the simplicial set. -/
noncomputable def forgetInvolutionIso (W : SimplexCategoryᵒᵖ ⥤ InvolutiveCat.{u}) :
    (Superspace.diagonal.obj (forgetInvolution W ⋙ InvolutiveCat.superspace)).X ≅
      (Superspace.diagonal.obj (W ⋙ InvolutiveCat.superspace)).X :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun _ => rfl

theorem spaceMap_forgetInvolutionMap {V W : SimplexCategoryᵒᵖ ⥤ InvolutiveCat.{u}} (F : V ⟶ W) :
    spaceMap (forgetInvolutionMap F) ≫ (forgetInvolutionIso W).hom =
      (forgetInvolutionIso V).hom ≫ spaceMap F := by
  ext n x
  rfl

theorem isWeakEquivalence_forgetInvolutionMap {V W : SimplexCategoryᵒᵖ ⥤ InvolutiveCat.{u}}
    {F : V ⟶ W} (h : IsWeakEquivalence (spaceMap F)) :
    IsWeakEquivalence (spaceMap (forgetInvolutionMap F)) := by
  refine (isWeakEquivalence_of_isIso (forgetInvolutionIso W).hom).of_comp_right ?_
  rw [spaceMap_forgetInvolutionMap]
  exact (isWeakEquivalence_of_isIso _).comp h

namespace SimplicialCells

section

variable {V : SimplexCategoryᵒᵖ ⥤ InvolutiveCat.{u}} {C : SimplicialCells V} {r : ℕ}
  {n : SimplexCategoryᵒᵖ}

/-- The string of objects with cells over a string of objects, with given cells on the first one. -/
def Total.string (x : ComposableArrows (V.obj n).carrier r) (c : C.cells x.left) :
    ComposableArrows (C.Total n) r where
  obj j := ⟨x.obj j, C.push (x.map (homOfLE (Fin.zero_le j))) c⟩
  map u := ⟨x.map u, (C.push_comp (x.map (homOfLE (Fin.zero_le _))) (x.map u) c).symm.trans
    (congrArg (C.push · c) (x.map_comp (homOfLE (Fin.zero_le _)) u).symm)⟩
  map_id _ := Subtype.ext (x.map_id _)
  map_comp _ _ := Subtype.ext (x.map_comp _ _)

theorem Total.left_string (x : ComposableArrows (V.obj n).carrier r) (c : C.cells x.left) :
    (Total.string x c).left = ⟨x.left, c⟩ :=
  congrArg (Total.mk _) ((congrArg (C.push · c) (x.map_id 0)).trans (C.push_id c))

/-- A string of objects with cells is that over its string of objects. -/
theorem Total.eq_string {y : ComposableArrows (C.Total n) r}
    {x : ComposableArrows (V.obj n).carrier r} {c : C.cells x.left}
    (h : y ⋙ (C.forget.app n).1 = x) (hc : y.left.cells ≍ c) : y = Total.string x c := by
  subst h
  refine Total.functor_ext (o := 0) (fun j => ⟨homOfLE (Fin.zero_le j)⟩) rfl ?_
  exact Eq.trans (congrArg (Total.mk _) (eq_of_heq hc)) (Total.left_string _ c).symm

/-- Strings of objects with cells restrict to strings. -/
theorem Total.string_map {m : SimplexCategoryᵒᵖ} (φ : n ⟶ m)
    (x : ComposableArrows (V.obj n).carrier r) (c : C.cells x.left) :
    Total.string x c ⋙ (C.total.map φ).1 =
      Total.string (n := m) (x ⋙ (V.map φ).1 : ComposableArrows _ r) (C.pull φ c) := by
  refine Total.eq_string rfl ?_
  have h := Total.left_string x c
  exact congr_arg_heq (fun X : C.Total n => C.pull φ X.cells) h

end

variable {W : SimplexCategoryᵒᵖ ⥤ InvolutiveCat.{u}} (C : SimplicialCells (signed W))

/-- Cells with their images under morphisms whose signs are trivial. -/
def unsigned : SimplicialCells (forgetInvolution W) where
  cells {n} X := C.cells (n := n) (⟨X⟩ : Signed W n)
  push {n} {X Y} f := C.push (n := n) (X := ⟨X⟩) (Y := ⟨Y⟩) ((f, 0) : (X ⟶ Y) × _)
  push_id c := C.push_id c
  push_comp {n} {X Y Z} f g c := by
    refine Eq.trans ?_ (C.push_comp (n := n) (X := ⟨X⟩) (Y := ⟨Y⟩) (Z := ⟨Z⟩) (f, 0) (g, 0) c)
    exact congrArg (C.push · c) (Prod.ext rfl (add_zero 0).symm)
  push_involution c := C.push_id c
  pull φ X c := C.pull φ c
  pull_push φ X Y f c := C.pull_push φ (X := ⟨X⟩) (Y := ⟨Y⟩) (f, 0) c
  pull_id c := C.pull_id c
  pull_comp φ ψ X c := C.pull_comp φ ψ c

/-- Objects with cells, with and without signs. -/
def unsignedι : C.unsigned.total ⟶ forgetInvolution C.total where
  app n := ⟨{ obj := fun X => ⟨⟨X.base⟩, X.cells⟩
              map := fun f => ⟨(f.1, 0), f.2⟩
              map_id := fun _ => rfl
              map_comp := fun _ _ => Subtype.ext (Prod.ext rfl (add_zero 0).symm) }, fun _ => rfl⟩

/-- The strings of a fixed length, as a simplicial set. -/
noncomputable abbrev strings (V : SimplexCategoryᵒᵖ ⥤ InvolutiveCat.{u}) (r : SimplexCategoryᵒᵖ) :
    SSet.{u} :=
  (V ⋙ InvolutiveCat.superspace ⋙ Mod.forget _).flip.obj r

variable {n : SimplexCategoryᵒᵖ} {r : ℕ}

/-- The string without signs with the same cells on the first object. -/
def dropSigns (y : ComposableArrows (C.Total n) r) : ComposableArrows (C.unsigned.Total n) r :=
  Total.string (C := C.unsigned)
    (y ⋙ (C.forget.app n).1 ⋙ ((forgetSigns W).app n).1 : ComposableArrows (W.obj n).carrier r)
    y.left.cells

theorem dropSigns_map {m : SimplexCategoryᵒᵖ} (φ : n ⟶ m) (y : ComposableArrows (C.Total n) r) :
    C.dropSigns (y ⋙ (C.total.map φ).1) = C.dropSigns y ⋙ (C.unsigned.total.map φ).1 :=
  (Total.string_map (C := C.unsigned) φ (y ⋙ (C.forget.app n).1 ⋙ ((forgetSigns W).app n).1 :
    ComposableArrows (W.obj n).carrier r) y.left.cells).symm

/-- The string whose signs are multiplied by a function on the vertices, with the same cells on the
first object. -/
def scaleSigns (e : Fin (n.unop.len + 1) → ZMod 2) (y : ComposableArrows (C.Total n) r) :
    ComposableArrows (C.Total n) r :=
  Total.string (y ⋙ (C.forget.app n).1 ⋙ Signed.scale e : ComposableArrows (Signed W n) r)
    y.left.cells

theorem scaleSigns_map {m : SimplexCategoryᵒᵖ} (φ : n ⟶ m) (e : Fin (n.unop.len + 1) → ZMod 2)
    (y : ComposableArrows (C.Total n) r) :
    C.scaleSigns (e ∘ φ.unop.toOrderHom) (y ⋙ (C.total.map φ).1) =
      C.scaleSigns e y ⋙ (C.total.map φ).1 :=
  (Total.string_map (C := C) φ (y ⋙ (C.forget.app n).1 ⋙ Signed.scale e :
    ComposableArrows (Signed W n) r) y.left.cells).symm

theorem scaleSigns_one (y : ComposableArrows (C.Total n) r) : C.scaleSigns 1 y = y := by
  refine (Total.eq_string ?_ HEq.rfl).symm
  exact Functor.hext (fun _ => rfl) fun _ _ f => heq_of_eq (Prod.ext rfl (one_mul _).symm)

theorem dropSigns_comp (y : ComposableArrows (C.Total n) r) :
    C.dropSigns y ⋙ (C.unsignedι.app n).1 = C.scaleSigns 0 y := by
  refine Total.eq_string ?_ ?_
  · exact Functor.hext (fun _ => rfl) fun _ _ f => heq_of_eq (Prod.ext rfl (zero_mul _).symm)
  · have h := Total.left_string (C := C.unsigned) (y ⋙ (C.forget.app n).1 ⋙
      ((forgetSigns W).app n).1 : ComposableArrows (W.obj n).carrier r) y.left.cells
    exact congr_arg_heq (fun X : C.unsigned.Total n => X.cells) h

theorem comp_dropSigns (y : ComposableArrows (C.unsigned.Total n) r) :
    C.dropSigns (y ⋙ (C.unsignedι.app n).1) = y :=
  (Total.eq_string rfl HEq.rfl).symm

/-- The nerves of the levels of a simplicial category. -/
noncomputable abbrev nerves (V : SimplexCategoryᵒᵖ ⥤ InvolutiveCat.{u}) :
    SimplexCategoryᵒᵖ ⥤ SSet.{u} :=
  V ⋙ InvolutiveCat.superspace ⋙ Mod.forget _

open Classical in
/-- The contraction of the signs of strings of a fixed length. -/
noncomputable def contractScale (r : SimplexCategoryᵒᵖ) :
    (nerves (forgetInvolution C.total)).flip.obj r ⊗ Δ[1] ⟶
      (nerves (forgetInvolution C.total)).flip.obj r where
  app n := ↾fun p => C.scaleSigns (n := n) (r := r.unop.len)
    (fun i => if SSet.stdSimplex.asOrderHom p.2 i = 0 then 0 else 1) p.1
  naturality n m φ := by
    ext p
    exact C.scaleSigns_map φ (fun i => if SSet.stdSimplex.asOrderHom p.2 i = 0 then 0 else 1) p.1

/-- **Objects with cells without signs are equivalent to objects with cells.** -/
theorem isWeakEquivalence_unsignedι : IsWeakEquivalence (spaceMap C.unsignedι) := by
  refine SatakeTheory.AnimatedEquivalence.isWeakEquivalence_diag_map_of_flip
    (W := nerves C.unsigned.total) (Z := nerves (forgetInvolution C.total)) _ fun r => ?_
  let ρ : (nerves (forgetInvolution C.total)).flip.obj r ⟶ (nerves C.unsigned.total).flip.obj r :=
    { app := fun n => ↾(C.dropSigns (n := n) (r := r.unop.len))
      naturality := fun n m φ => by
        ext y
        exact C.dropSigns_map φ y }
  refine isWeakEquivalence_of_homotopyInverse _ ρ (congrArg HomotopyClass.mk ?_)
    (HomotopyClass.mk_eq_of_homotopy ?_)
  · ext n y
    exact C.comp_dropSigns y
  · exact
      { h := C.contractScale r
        h₀ := by
          ext n y
          refine Eq.trans ?_ (C.dropSigns_comp y).symm
          exact congrArg (C.scaleSigns · y) (funext fun i => if_pos rfl)
        h₁ := by
          ext n y
          refine Eq.trans ?_ (C.scaleSigns_one y)
          exact congrArg (C.scaleSigns · y) (funext fun i => if_neg one_ne_zero)
        rel := by
          ext _ ⟨⟨_, hx⟩, _⟩
          simp at hx }

variable {C} {D : SimplicialCells (signed W)}

/-- A map of cells, for morphisms whose signs are trivial. -/
def Map.unsigned (α : C.Map D) : C.unsigned.Map D.unsigned where
  app c := α.app c
  push {n X Y} f c := α.push (n := n) (X := ⟨X⟩) (Y := ⟨Y⟩) (f, 0) c
  pull φ _ c := α.pull φ c

theorem Map.unsigned_comp (α : C.Map D) :
    α.unsigned.total ≫ D.unsignedι = C.unsignedι ≫ forgetInvolutionMap α.total :=
  rfl

theorem Map.isWeakEquivalence_unsigned {α : C.Map D} (h : IsWeakEquivalence (spaceMap α.total)) :
    IsWeakEquivalence (spaceMap α.unsigned.total) := by
  have h' := C.isWeakEquivalence_unsignedι.comp (isWeakEquivalence_forgetInvolutionMap h)
  refine D.isWeakEquivalence_unsignedι.of_comp_right ?_
  rw [← spaceMap_comp] at h' ⊢
  rwa [α.unsigned_comp]

end SimplicialCells

end HigherFusion
