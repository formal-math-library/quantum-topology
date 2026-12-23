import Canon.InfinityCat.Equivalence
import Mathlib.AlgebraicTopology.Quasicategory.Basic

/-!
# A quasicategory with different homotopic edges

In the simplicial set `InfinityCat.edgeBits` with one vertex an edge is a bit and any three edges
bound a triangle.  Every map from a part of a simplicial set to it extends, so it is a
quasicategory.  Its two edges are homotopic and invertible.  In the nerve of a category homotopic
edges are equal.

## Main definitions and results

* `InfinityCat.edgeBits`, `InfinityCat.edgeBit`: the quasicategory and its two edges.
* `InfinityCat.edgeBits_exists_extension`: maps to it extend.
* `InfinityCat.edgeBits_nonempty_compStruct`: any three edges bound a triangle.
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

/-- The simplicial set with one vertex in which an edge is a bit and any three edges bound a
triangle: a simplex has a bit for each pair of vertices `i < j`. -/
def edgeBits : SSet.{u} where
  obj n := ULift.{u} {f : Fin (n.unop.len + 1) → Fin (n.unop.len + 1) → Bool //
    ∀ i j, j ≤ i → f i j = false}
  map φ := ↾fun f => ⟨fun i j => f.down.1 (φ.unop i) (φ.unop j),
    fun _ _ h => f.down.2 _ _ (φ.unop.toOrderHom.monotone h)⟩

section Extension

variable {B : SSet.{u}} {A : B.Subcomplex} (f : (A : SSet.{u}) ⟶ edgeBits.{u})

open Classical in
/-- The bit of the image of an edge, `false` for an edge outside `A`. -/
private noncomputable def value (e : B _⦋1⦌) : Bool :=
  if h : e ∈ A.obj (op ⦋1⦌) then (f.app (op ⦋1⦌) ⟨e, h⟩).down.1 0 1 else false

private theorem value_map {m : SimplexCategoryᵒᵖ} (a : B.obj m) (ha : a ∈ A.obj m)
    (φ : ⦋1⦌ ⟶ m.unop) :
    value f (B.map φ.op a) = (f.app m ⟨a, ha⟩).down.1 (φ 0) (φ 1) :=
  (dif_pos (A.map φ.op ha)).trans (congrArg (fun t : edgeBits.{u} _⦋1⦌ => t.down.1 0 1)
    (NatTrans.naturality_apply f φ.op (⟨a, ha⟩ : (A : SSet.{u}).obj m)))

private theorem value_map_of_eq {m : SimplexCategoryᵒᵖ} (b : B.obj m) (φ : ⦋1⦌ ⟶ m.unop)
    (h : φ 0 = φ 1) : value f (B.map φ.op b) = false := by
  by_cases hb : B.map φ.op b ∈ A.obj (op ⦋1⦌)
  · have e : B.map φ.op b = B.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0).op (B.map φ.op b) := by
      refine Eq.trans (congrArg (fun ψ : ⦋1⦌ ⟶ m.unop => B.map ψ.op b) ?_)
        (Functor.map_comp_apply B _ _ b)
      ext l
      fin_cases l
      · rfl
      · exact congrArg Fin.val h.symm
    rw [e, value_map f _ hb]
    exact (f.app (op ⦋1⦌) ⟨_, hb⟩).down.2 _ _ le_rfl
  · exact dif_neg hb

/-- The bits of the images of the edges of a simplex. -/
private noncomputable def values {m : SimplexCategoryᵒᵖ} (b : B.obj m)
    (i j : Fin (m.unop.len + 1)) : Bool :=
  if h : i < j then value f (B.map (SimplexCategory.mkOfLe i j h.le).op b) else false

private theorem values_of_le {m : SimplexCategoryᵒᵖ} (b : B.obj m) {i j : Fin (m.unop.len + 1)}
    (h : j ≤ i) : values f b i j = false := dif_neg h.not_gt

private theorem values_apply {m : SimplexCategoryᵒᵖ} (b : B.obj m) (φ : ⦋1⦌ ⟶ m.unop) :
    values f b (φ 0) (φ 1) = value f (B.map φ.op b) := by
  by_cases h : φ 0 < φ 1
  · refine (dif_pos h).trans (congrArg (fun ψ : ⦋1⦌ ⟶ m.unop => value f (B.map ψ.op b)) ?_)
    ext l
    fin_cases l <;> rfl
  · refine (dif_neg h).trans (value_map_of_eq f b φ (le_antisymm ?_ (not_lt.1 h))).symm
    exact φ.toOrderHom.monotone (Fin.zero_le 1)

/-- Every map from a part of a simplicial set to `edgeBits` extends to the whole. -/
theorem edgeBits_exists_extension : ∃ g : B ⟶ edgeBits.{u}, f = A.ι ≫ g := by
  refine ⟨{ app := fun m => ↾fun b => ⟨values f b, fun _ _ => values_of_le f b⟩
            naturality := ?_ }, ?_⟩
  · intro m n φ
    ext b
    refine ULift.ext _ _ (Subtype.ext (funext fun i => funext fun j => ?_))
    change values f (B.map φ b) i j = values f b (φ.unop i) (φ.unop j)
    rcases le_or_gt j i with h | h
    · exact (values_of_le f _ h).trans (values_of_le f b (φ.unop.toOrderHom.monotone h)).symm
    · refine (values_apply f (B.map φ b) (SimplexCategory.mkOfLe i j h.le)).trans
        (Eq.trans ?_ (values_apply f b (SimplexCategory.mkOfLe i j h.le ≫ φ.unop)).symm)
      exact congrArg (value f) (Functor.map_comp_apply B φ _ b).symm
  · ext m a
    refine ULift.ext _ _ (Subtype.ext (funext fun i => funext fun j => ?_))
    change (f.app m a).down.1 i j = values f a.1 i j
    rcases le_or_gt j i with h | h
    · rw [values_of_le f _ h, (f.app m a).down.2 i j h]
    · exact ((values_apply f a.1 (SimplexCategory.mkOfLe i j h.le)).trans
        (value_map f a.1 a.2 (SimplexCategory.mkOfLe i j h.le))).symm

end Extension

instance : Quasicategory edgeBits.{u} := ⟨fun _ _ f _ _ => edgeBits_exists_extension f⟩

/-- The vertex of `edgeBits`. -/
def edgeBitsPoint : edgeBits.{u} _⦋0⦌ := ⟨fun _ _ => false, fun _ _ _ => rfl⟩

/-- `edgeBits` has one vertex. -/
theorem edgeBits_vertex_eq (x y : edgeBits.{u} _⦋0⦌) : x = y :=
  ULift.ext _ _ (Subtype.ext (funext fun i => funext fun j =>
    (x.down.2 i j (Subsingleton.elim (α := Fin 1) j i).le).trans
      (y.down.2 i j (Subsingleton.elim (α := Fin 1) j i).le).symm))

/-- An edge is determined by its bit. -/
theorem edgeBits_edge_ext {s t : edgeBits.{u} _⦋1⦌} (h : s.down.1 0 1 = t.down.1 0 1) : s = t :=
  ULift.ext _ _ (Subtype.ext (funext fun (i : Fin 2) => funext fun (j : Fin 2) => by
    fin_cases i <;> fin_cases j <;>
      first | exact h | exact (s.down.2 _ _ (by decide)).trans (t.down.2 _ _ (by decide)).symm))

/-- The edge with a given bit. -/
def edgeBit (a : Bool) : Edge edgeBitsPoint.{u} edgeBitsPoint :=
  Edge.mk ⟨![![false, a], ![false, false]], by decide +revert⟩ (edgeBits_vertex_eq _ _)
    (edgeBits_vertex_eq _ _)

/-- The two edges differ. -/
theorem edgeBit_true_ne_false : (edgeBit.{u} true).edge ≠ (edgeBit false).edge := fun h =>
  Bool.noConfusion (congrArg (fun f : edgeBits.{u} _⦋1⦌ => f.down.1 0 1) h)

/-- Any three edges of `edgeBits` bound a triangle. -/
theorem edgeBits_nonempty_compStruct {x y z : edgeBits.{u} _⦋0⦌} (a : Edge x y) (b : Edge y z)
    (c : Edge x z) : Nonempty (Edge.CompStruct a b c) :=
  ⟨{  simplex := ⟨![![false, a.edge.down.1 0 1, c.edge.down.1 0 1],
        ![false, false, b.edge.down.1 0 1], ![false, false, false]], fun i j h => by
          fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)⟩
      d₂ := edgeBits_edge_ext rfl
      d₀ := edgeBits_edge_ext rfl
      d₁ := edgeBits_edge_ext rfl }⟩

/-- Every edge of `edgeBits` is invertible. -/
theorem edgeBits_isInvertibleEdge {x y : edgeBits.{u} _⦋0⦌} (a : Edge x y) :
    IsInvertibleEdge a := by
  obtain rfl := edgeBits_vertex_eq x y
  exact ⟨a, a, edgeBits_nonempty_compStruct _ _ _, edgeBits_nonempty_compStruct _ _ _⟩

end InfinityCat
