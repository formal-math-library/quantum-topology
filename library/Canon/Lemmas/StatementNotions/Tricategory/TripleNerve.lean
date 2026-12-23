/-
The nerve of the triple delooping of an abelian group.
-/
import Canon.CategoryTheory.Bicategory.Transformation
import Canon.CobordismLurie.LabelledSimplex.Category
import Canon.Lemmas.StatementNotions.Tricategory.CellMap
import Canon.StatementNotions.Trifunctor
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Subgroup.Defs

/-!
# The nerve of the triple delooping of an abelian group

* `StatementNotions.strings M n`: the strings of `n` elements of an abelian group `M`, together with
  their sums.
* `StatementNotions.tripleNerve M`: the tricategory with one object, one 1-morphism, one 2-morphism
  and the elements of `M` as 3-morphisms, in Segal form.
* `StatementNotions.isSegal_tripleNerve`: it satisfies the Segal condition.
-/

universe a b

open CategoryTheory Opposite CobordismLurie Bicategory Bicategory.DoubleDeloop

namespace StatementNotions

/-- The strings of `n` elements of an abelian group, together with their sums. -/
def strings (M : Type a) [AddCommGroup M] (n : ℕ) :
    AddSubgroup (Fin (n + 1) → Fin (n + 1) → M) where
  carrier := {x | ∀ i j k, x i j + x j k = x i k}
  add_mem' {x y} hx hy i j k := by
    simp only [Pi.add_apply, ← hx i j k, ← hy i j k]
    abel
  zero_mem' _ _ _ := add_zero 0
  neg_mem' {x} hx i j k := by
    simp only [Pi.neg_apply, ← hx i j k, neg_add]

/-- An additive map, as a function of the 2-cells of double deloopings. -/
def cellMap {M : Type a} [AddCommGroup M] {N : Type b} [AddCommGroup N] (f : M →+ N) :
    CellMap (DoubleDeloop M) N where
  toFun η := f (val M η)
  map_comp _ _ := map_add f _ _
  map_whiskerLeft _ _ _ _ := rfl
  map_whiskerRight _ _ := rfl
  map_associator _ _ _ := map_zero f
  map_leftUnitor _ := map_zero f
  map_rightUnitor _ := map_zero f

variable (M : Type a) [AddCommGroup M]

/-- The nerve of the triple delooping of an abelian group. -/
def tripleNerve : (LabelledSimplex PUnit.{1})ᵒᵖ ⥤ Bicat.{a, 0, 0} where
  obj s := Bicat.of (DoubleDeloop (strings M s.unop.len))
  map {_ t} f := (cellMap
    { toFun x := (⟨fun i j => x.1 (LabelledSimplex.pos f.unop i) (LabelledSimplex.pos f.unop j),
        fun _ _ _ => x.2 _ _ _⟩ : strings M t.unop.len)
      map_zero' := rfl
      map_add' _ _ := rfl }).toPseudofunctor
  map_id _ := ext_of_val (fun _ => rfl) (fun _ => rfl) fun _ _ => rfl
  map_comp _ _ := ext_of_val (fun _ => rfl) (fun _ => (add_zero (0 : strings M _)).symm)
    fun _ _ => (add_zero (0 : strings M _)).symm

/-- The strings of elements, together with their sums, are the families of elements. -/
theorem bijective_strings (n : ℕ) :
    Function.Bijective fun (x : strings M n) (t : Fin n) => x.1 t.castSucc t.succ := by
  constructor
  · intro x y h
    have h₀ (k : Fin (n + 1)) : x.1 0 k = y.1 0 k := by
      induction k using Fin.induction with
      | zero => exact (add_eq_left.1 (x.2 0 0 0)).trans (add_eq_left.1 (y.2 0 0 0)).symm
      | succ t ih =>
        rw [← x.2 0 t.castSucc, ← y.2 0 t.castSucc, ih]
        exact congrArg (y.1 0 t.castSucc + ·) (congrFun h t)
    refine Subtype.ext (funext fun i => funext fun j => ?_)
    rw [← add_right_inj (x.1 0 i), x.2, h₀ i, y.2, h₀]
  · intro f
    exact ⟨⟨fun i j => Fin.partialSum f j - Fin.partialSum f i,
      fun _ _ _ => sub_add_sub_cancel' _ _ _⟩, funext fun t => by simp [Fin.partialSum_succ]⟩

/-- The nerve of the triple delooping satisfies the Segal condition. -/
theorem isSegal_tripleNerve : Trifunctor.IsSegal (tripleNerve M) := fun s => by
  have h := bijective_strings M s.len
  constructor
  · intro a b
    refine ⟨⟨fun {f g η θ} e => h.1 (funext fun t => ?_)⟩, ⟨fun {f g} η => ?_⟩,
      ⟨fun f => ⟨⟨⟩, ⟨Iso.refl f⟩⟩⟩⟩
    · exact congrArg (fun x : strings M 1 => x.1 0 1) (congrFun e t)
    · obtain ⟨x, hx⟩ := h.2 fun t => (η t : strings M 1).1 0 1
      refine ⟨x, funext fun t => (bijective_strings M 1).1 (funext fun i => ?_)⟩
      obtain rfl := Subsingleton.elim i 0
      exact congrFun hx t
  · exact fun b => ⟨⟨⟩, fun i => ⟨𝟙 _, 𝟙 _, ⟨(λ_ (𝟙 _)).symm⟩, ⟨λ_ (𝟙 _)⟩⟩⟩

end StatementNotions
