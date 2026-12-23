import Canon.Lemmas.StatementNotions.Supercohomology.SimplicialCells
import Mathlib.Data.Fin.Tuple.Sort

/-!
# One cell for each tuple of vertices

Let every object of a simplicial category `W` with an involution have a set of cells for each tuple
of vertices of a fixed positive length, such as pairs or triples.  If none of these sets is empty,
then the choice of one cell for each tuple is contractible: the objects with such cells form an
equivalent simplicial category.

## Main definitions

* `HigherFusion.Tuples`: tuples of a fixed positive length.
* `HigherFusion.TupleCells J W`: cells on the objects of `W` for each tuple of vertices.
* `HigherFusion.TupleCells.simplicialCells`: the choices of one cell for each tuple.

## Main results

* `HigherFusion.TupleCells.extendFromBoundary`: these choices extend from the boundary.
-/

universe u

open CategoryTheory Simplicial Opposite Limits
open FurtherProofs.MultifusionClassification (InvolutiveCat)

namespace HigherFusion

/-- Tuples of a fixed positive length, such as pairs or triples. -/
structure Tuples where
  /-- The tuples of elements of a type. -/
  obj : Type → Type
  /-- The image of a tuple. -/
  map {V V' : Type} : (V → V') → obj V → obj V'
  /-- The largest index of an entry. -/
  last : ℕ
  /-- The tuple with given entries. -/
  ofEntries {V : Type} : (Fin (last + 1) → V) ≃ obj V
  /-- The entries of an image. -/
  map_ofEntries {V V' : Type} (φ : V → V') (s : Fin (last + 1) → V) :
    map φ (ofEntries s) = ofEntries (φ ∘ s)

namespace Tuples

/-- Pairs. -/
def pairs : Tuples where
  obj V := V × V
  map φ s := (φ s.1, φ s.2)
  last := 1
  ofEntries :=
    { toFun s := (s 0, s 1)
      invFun s := ![s.1, s.2]
      left_inv s := by
        ext i
        fin_cases i <;> rfl
      right_inv _ := rfl }
  map_ofEntries _ _ := rfl

/-- Triples. -/
def triples : Tuples where
  obj V := V × V × V
  map φ s := (φ s.1, φ s.2.1, φ s.2.2)
  last := 2
  ofEntries :=
    { toFun s := (s 0, s 1, s 2)
      invFun s := ![s.1, s.2.1, s.2.2]
      left_inv s := by
        ext i
        fin_cases i <;> rfl
      right_inv _ := rfl }
  map_ofEntries _ _ := rfl

/-- Quadruples. -/
def quadruples : Tuples where
  obj V := V × V × V × V
  map φ s := (φ s.1, φ s.2.1, φ s.2.2.1, φ s.2.2.2)
  last := 3
  ofEntries :=
    { toFun s := (s 0, s 1, s 2, s 3)
      invFun s := ![s.1, s.2.1, s.2.2.1, s.2.2.2]
      left_inv s := by
        ext i
        fin_cases i <;> rfl
      right_inv _ := rfl }
  map_ofEntries _ _ := rfl

variable (J : Tuples)

theorem map_injective {V V' : Type} {φ : V → V'} (hφ : φ.Injective) : (J.map φ).Injective := by
  intro s t h
  obtain ⟨s, rfl⟩ := J.ofEntries.surjective s
  obtain ⟨t, rfl⟩ := J.ofEntries.surjective t
  rw [map_ofEntries, map_ofEntries] at h
  exact congrArg _ (hφ.comp_left (J.ofEntries.injective h))

theorem map_id {V : Type} (t : J.obj V) : J.map id t = t := by
  obtain ⟨s, rfl⟩ := J.ofEntries.surjective t
  exact J.map_ofEntries id s

theorem map_map {V V' V'' : Type} (φ : V → V') (φ' : V' → V'') (t : J.obj V) :
    J.map φ' (J.map φ t) = J.map (φ' ∘ φ) t := by
  obtain ⟨s, rfl⟩ := J.ofEntries.surjective t
  simp only [map_ofEntries, Function.comp_assoc]

/-- The entries of a tuple of vertices in increasing order. -/
def sorted {k : ℕ} {n : SimplexCategory} (s : Fin (k + 1) → Fin (n.len + 1)) : ⦋k⦌ ⟶ n :=
  SimplexCategory.Hom.mk ⟨s ∘ Tuple.sort s, Tuple.monotone_sort s⟩

theorem sorted_comp {k : ℕ} {m n : SimplexCategory} (t : Fin (k + 1) → Fin (m.len + 1))
    (φ : m ⟶ n) : sorted t ≫ φ = sorted (φ.toOrderHom ∘ t) :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (Tuple.comp_sort_eq_comp_iff_monotone
    (f := φ.toOrderHom ∘ t).2 (φ.toOrderHom.monotone.comp (Tuple.monotone_sort t))))

variable {J} {n : SimplexCategory} {D : J.obj (Fin (n.len + 1)) → Type u}
  (d : ∀ {m : SimplexCategory} (φ : m ⟶ n), ¬ Function.Surjective φ.toOrderHom →
    ∀ t : J.obj (Fin (m.len + 1)), D (J.map φ.toOrderHom t))

theorem exists_sorted
    (hd : ∀ {l m : SimplexCategory} (ψ : l ⟶ m) (φ : m ⟶ n) (h) (h') (t),
      d φ h (J.map ψ.toOrderHom t) ≍ d (ψ ≫ φ) h' t)
    {m : SimplexCategory} (φ : m ⟶ n) (h) (t) {s : Fin (J.last + 1) → Fin (n.len + 1)}
    (hs : J.map φ.toOrderHom t = J.ofEntries s) :
    ∃ h', ∃ t' : J.obj _, J.map (image.ι (sorted s)).toOrderHom t' = J.ofEntries s ∧
      d φ h t ≍ d (image.ι (sorted s)) h' t' := by
  obtain ⟨t, rfl⟩ := J.ofEntries.surjective t
  rw [map_ofEntries] at hs
  obtain rfl := J.ofEntries.injective hs
  have e : factorThruImage (sorted (φ.toOrderHom ∘ t)) ≫ image.ι _ = sorted t ≫ φ := by
    rw [image.fac, sorted_comp]
  have h₀ : ¬ Function.Surjective (sorted t ≫ φ).toOrderHom := fun h' =>
    h (Function.Surjective.of_comp (g := (sorted t).toOrderHom) h')
  have h' : ¬ Function.Surjective (image.ι (sorted (φ.toOrderHom ∘ t))).toOrderHom := by
    intro h'
    refine h₀ ?_
    rw [← e]
    exact h'.comp (SimplexCategory.epi_iff_surjective.1 inferInstance)
  have ht : J.ofEntries t = J.map (sorted t).toOrderHom (J.ofEntries (Tuple.sort t).symm) := by
    rw [map_ofEntries]
    refine congrArg _ (funext fun i => ?_)
    exact (congrArg t ((Tuple.sort t).apply_symm_apply i)).symm
  have hc {m : SimplexCategory} {f g : m ⟶ n} (hf) (hg) (hfg : f = g) (x) :
      d f hf x ≍ d g hg x := by
    subst hfg
    rfl
  refine ⟨h', J.map (factorThruImage (sorted (φ.toOrderHom ∘ t))).toOrderHom
    (J.ofEntries (Tuple.sort t).symm), ?_, ?_⟩
  · rw [map_map]
    refine (congrArg (fun f : ⦋J.last⦌ ⟶ n => J.map f.toOrderHom _) e).trans ?_
    rw [← map_ofEntries, ht, map_map]
    rfl
  · rw [ht]
    exact (hd _ _ _ h₀ _).trans ((hc _ (e ▸ h₀) e.symm _).trans (hd _ _ _ _ _).symm)

/-- Elements for the tuples of all proper faces come from elements for all tuples. -/
theorem exists_of_faces (hD : ∀ s, Nonempty (D s))
    (hd : ∀ {l m : SimplexCategory} (ψ : l ⟶ m) (φ : m ⟶ n) (h) (h') (t),
      d φ h (J.map ψ.toOrderHom t) ≍ d (ψ ≫ φ) h' t) :
    ∃ e : ∀ s, D s, ∀ {m : SimplexCategory} (φ : m ⟶ n) (h) (t),
      e (J.map φ.toOrderHom t) = d φ h t := by
  have h₁ {m m' : SimplexCategory} (φ : m ⟶ n) (φ' : m' ⟶ n) (h) (h') (t t')
      (e : J.map φ.toOrderHom t = J.map φ'.toOrderHom t') : d φ h t ≍ d φ' h' t' := by
    obtain ⟨s, hs⟩ := J.ofEntries.surjective (J.map φ.toOrderHom t)
    obtain ⟨i, x, hx, h₁⟩ := exists_sorted d hd φ h t hs.symm
    obtain ⟨i', x', hx', h₂⟩ := exists_sorted d hd φ' h' t' (hs.trans e).symm
    obtain rfl : x = x' := J.map_injective
      (SimplexCategory.mono_iff_injective.1 inferInstance) (hx.trans hx'.symm)
    exact h₁.trans h₂.symm
  have h₂ (s) : ∃ x : D s, ∀ {m : SimplexCategory} (φ : m ⟶ n) (h) (t),
      J.map φ.toOrderHom t = s → x ≍ d φ h t := by
    by_cases hs : ∃ (m : SimplexCategory) (φ : m ⟶ n) (t : _),
      ¬ Function.Surjective φ.toOrderHom ∧ J.map φ.toOrderHom t = s
    · obtain ⟨m, φ, t, h, rfl⟩ := hs
      exact ⟨d φ h t, fun φ' h' t' e => h₁ φ φ' h h' t t' e.symm⟩
    · obtain ⟨x⟩ := hD s
      exact ⟨x, fun φ h t e => (hs ⟨_, φ, t, h, e⟩).elim⟩
  choose e he using h₂
  exact ⟨e, fun φ h t => eq_of_heq (he _ φ h t rfl)⟩

end Tuples

/-- Cells for tuples of vertices on the objects of a simplicial category with an involution: for
every object and every tuple of vertices a nonempty set, functorial in the object and fixed by the
involution, which depends only on the face with these vertices. -/
structure TupleCells (J : Tuples) (W : SimplexCategoryᵒᵖ ⥤ InvolutiveCat.{u}) where
  /-- The cells of an object for a tuple of vertices. -/
  cells {n : SimplexCategoryᵒᵖ} (X : (W.obj n).carrier) (s : J.obj (Fin (n.unop.len + 1))) : Type u
  /-- There are cells for every tuple. -/
  nonempty {n : SimplexCategoryᵒᵖ} (X : (W.obj n).carrier) (s) : Nonempty (cells X s)
  /-- The images of cells. -/
  push {n : SimplexCategoryᵒᵖ} {X Y : (W.obj n).carrier} (f : X ⟶ Y) {s} : cells X s → cells Y s
  /-- Identities carry cells to themselves. -/
  push_id {n : SimplexCategoryᵒᵖ} {X : (W.obj n).carrier} {s} (c : cells X s) : push (𝟙 X) c = c
  /-- Composites carry cells along one after the other. -/
  push_comp {n : SimplexCategoryᵒᵖ} {X Y Z : (W.obj n).carrier} (f : X ⟶ Y) (g : Y ⟶ Z) {s}
    (c : cells X s) : push (f ≫ g) c = push g (push f c)
  /-- The involution fixes the cells. -/
  push_involution {n : SimplexCategoryᵒᵖ} {X : (W.obj n).carrier} {s} (c : cells X s) :
    push ((W.obj n).involution.app X) c = c
  /-- The cells of a face. -/
  pull {m n : SimplexCategoryᵒᵖ} (φ : m ⟶ n) {X : (W.obj m).carrier} (s) :
    cells X (J.map φ.unop.toOrderHom s) ≃ cells ((W.map φ).1.obj X) s
  /-- Restriction commutes with images. -/
  pull_push {m n : SimplexCategoryᵒᵖ} (φ : m ⟶ n) {X Y : (W.obj m).carrier} (f : X ⟶ Y) {s}
    (c : cells X (J.map φ.unop.toOrderHom s)) :
    pull φ s (push f c) = push ((W.map φ).1.map f) (pull φ s c)
  /-- The identity restricts cells to themselves. -/
  pull_id {n : SimplexCategoryᵒᵖ} {X : (W.obj n).carrier} {s}
    (c : cells X (J.map (𝟙 n : n ⟶ n).unop.toOrderHom s)) : pull (𝟙 n) s c ≍ c
  /-- Composites restrict cells one after the other. -/
  pull_comp {l m n : SimplexCategoryᵒᵖ} (φ : l ⟶ m) (ψ : m ⟶ n) {X : (W.obj l).carrier} {s}
    (c : cells X (J.map (φ ≫ ψ).unop.toOrderHom s))
    (c' : cells X (J.map φ.unop.toOrderHom (J.map ψ.unop.toOrderHom s))) (h : c ≍ c') :
    pull (φ ≫ ψ) s c ≍ pull ψ s (pull φ _ c')

namespace TupleCells

variable {J : Tuples} {W : SimplexCategoryᵒᵖ ⥤ InvolutiveCat.{u}} (C : TupleCells J W)

theorem heq_iff {n : SimplexCategoryᵒᵖ} {X Y : (W.obj n).carrier} (h : X = Y)
    {c : ∀ s, C.cells X s} {d : ∀ s, C.cells Y s} : c ≍ d ↔ ∀ s, c s ≍ d s := by
  subst h
  simp only [heq_eq_eq, funext_iff]

/-- The choices of one cell for each tuple of vertices. -/
def simplicialCells : SimplicialCells W where
  cells X := ∀ s, C.cells X s
  push f c s := C.push f (c s)
  push_id c := funext fun s => C.push_id (c s)
  push_comp f g c := funext fun s => C.push_comp f g (c s)
  push_involution c := funext fun s => C.push_involution (c s)
  pull φ _ c s := C.pull φ s (c _)
  pull_push φ _ _ f c := funext fun s => C.pull_push φ f (c _)
  pull_id {n X} c := by
    refine (C.heq_iff (Functor.congr_obj (congrArg Subtype.val (W.map_id n)) X)).2 fun s => ?_
    exact (C.pull_id _).trans (congr_arg_heq c (J.map_id s))
  pull_comp φ ψ X c := by
    refine (C.heq_iff (Functor.congr_obj (congrArg Subtype.val (W.map_comp φ ψ)) X)).2 fun s => ?_
    exact C.pull_comp φ ψ _ _ (congr_arg_heq c
      (J.map_map ψ.unop.toOrderHom φ.unop.toOrderHom s).symm)

theorem extendFromBoundary : C.simplicialCells.ExtendFromBoundary := by
  intro n X c hc
  obtain ⟨e, he⟩ := Tuples.exists_of_faces (D := C.cells X)
    (fun φ h t => (C.pull φ.op t).symm (c φ.op h t)) (C.nonempty X) fun {l m} ψ φ h h' t => by
      have e := congrArg (C.cells X) (J.map_map ψ.toOrderHom φ.toOrderHom t)
      refine (cast_heq e _).symm.trans (heq_of_eq ((C.pull (ψ ≫ φ).op t).injective (eq_of_heq ?_)))
      refine (C.pull_comp φ.op ψ.op _ _ (cast_heq e _)).trans ?_
      rw [Equiv.apply_symm_apply]
      refine (heq_of_eq (congrArg (C.pull ψ.op t) ((C.pull φ.op _).apply_symm_apply _))).trans ?_
      exact (C.heq_iff (Functor.congr_obj (congrArg Subtype.val (W.map_comp φ.op ψ.op)) X).symm).1
        (hc φ.op ψ.op h h') t
  refine ⟨e, fun {m} φ h => funext fun t => ?_⟩
  exact (congrArg (C.pull φ t) (he φ.unop h t)).trans ((C.pull φ t).apply_symm_apply _)

end TupleCells

end HigherFusion
