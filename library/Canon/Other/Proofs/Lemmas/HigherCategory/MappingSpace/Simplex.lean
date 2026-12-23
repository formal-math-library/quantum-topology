import Canon.Other.Proofs.HigherCategory.Quasicategory.OverVertex
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve

/-!
# Mapping simplices of families of subcomplexes

A family of subcomplexes `F t` of `K` at the vertices `t` of `T` has a mapping simplex: the pairs
of simplices of `T` and `K` with the second in `F t` at every vertex `t` of the first. For a
monotone family only the first vertex matters, and then this models the colimit of the family.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace SSet

variable {T K K' : SSet.{u}} (F : T _⦋0⦌ → K.Subcomplex)

/-- The part of `T` on the vertices at which the family contains a simplex. -/
abbrev indexPart {m : SimplexCategoryᵒᵖ} (x : K.obj m) : T.Subcomplex :=
  T.fullSubcomplex_o fun t ↦ x ∈ (F t).obj m

/-- The mapping simplex of a family of subcomplexes indexed by the vertices of `T`. -/
def mappingSimplex : (T ⊗ K).Subcomplex where
  obj m := {p | p.1 ∈ (indexPart F p.2).obj m}
  map φ := fun p hp i ↦ (F _).map φ ((indexPart F p.2).map φ hp i)

namespace mappingSimplex

/-- The mapping simplex of a family of preimages is the preimage of the mapping simplex. -/
theorem preimage_eq (q : K' ⟶ K) :
    mappingSimplex (fun t ↦ (F t).preimage q) = (mappingSimplex F).preimage (T ◁ q) :=
  rfl

/-- The value of the family at a vertex, over that vertex. -/
noncomputable def fibre (t : T _⦋0⦌) : (F t : SSet.{u}) ⟶ (mappingSimplex F : SSet.{u}) :=
  Subcomplex.lift (lift (const t) (F t).ι) (by
    rintro m - ⟨x, rfl⟩ i
    change x.1 ∈ (F (T.map _ (T.map _ t))).obj m
    rw [← T.map_comp_apply, ← op_comp,
      Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) (_ ≫ _) (𝟙 _), op_id, T.map_id_apply]
    exact x.2)

variable {F}

/-- For a monotone family the first vertex of a simplex has the smallest value. -/
theorem le_vertex (hF : ∀ e : T _⦋1⦌, F (T.δ 1 e) ≤ F (T.δ 0 e)) {m : SimplexCategoryᵒᵖ}
    (t : T.obj m) (i : Fin (m.unop.len + 1)) :
    F (T.map (SimplexCategory.const ⦋0⦌ m.unop 0).op t) ≤
      F (T.map (SimplexCategory.const ⦋0⦌ m.unop i).op t) := by
  have key : ∀ (j : Fin 2) (v : Fin (m.unop.len + 1)), ![i, 0] j = v →
      T.δ j (T.map (SimplexCategory.mkOfLe 0 i (Fin.zero_le i)).op t) =
        T.map (SimplexCategory.const ⦋0⦌ m.unop v).op t := fun j v hv ↦ by
    have e : SimplexCategory.δ j ≫ SimplexCategory.mkOfLe 0 i (Fin.zero_le i) =
        SimplexCategory.const ⦋0⦌ m.unop v := by
      refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k ↦ ?_))
      fin_cases k
      fin_cases j <;> exact hv
    rw [← e, op_comp, T.map_comp_apply]
    rfl
  have := hF (T.map (SimplexCategory.mkOfLe 0 i (Fin.zero_le i)).op t)
  rwa [key 1 0 rfl, key 0 i rfl] at this

/-- For a monotone family a pair lies in the mapping simplex as soon as the family contains the
second simplex at the first vertex of the first. -/
theorem mem_of_first (hF : ∀ e : T _⦋1⦌, F (T.δ 1 e) ≤ F (T.δ 0 e)) {m : SimplexCategoryᵒᵖ}
    {p : (T ⊗ K).obj m}
    (h : p.2 ∈ (F (T.map (SimplexCategory.const ⦋0⦌ m.unop 0).op p.1)).obj m) :
    p ∈ (mappingSimplex F).obj m :=
  fun i ↦ le_vertex hF p.1 i m h

/-- For a monotone family a simplex of `T` and one of the value at its first vertex give a family
of simplices of the mapping simplex over the faces of the first. -/
theorem mem_of_first_map (hF : ∀ e : T _⦋1⦌, F (T.δ 1 e) ≤ F (T.δ 0 e)) {n : ℕ} (t : T _⦋n⦌)
    {l : SimplexCategoryᵒᵖ} (p : (Δ[n] : SSet.{u}).obj l) {x : K.obj l}
    (hx : x ∈ (F (T.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op t)).obj l) :
    ((T.map (stdSimplex.objEquiv p).op t, x) : (T ⊗ K).obj l) ∈ (mappingSimplex F).obj l := by
  refine mem_of_first hF ?_
  rw [show T.map (SimplexCategory.const ⦋0⦌ l.unop 0).op (T.map (stdSimplex.objEquiv p).op t) =
      T.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ ((stdSimplex.objEquiv p).toOrderHom 0)).op t by
    rw [← T.map_comp_apply]; rfl]
  exact le_vertex hF t _ l hx

/-- Off the boundary of a simplex the first vertex is that of the simplex. -/
theorem first_eq_of_notMem_boundary {n : ℕ} (t : T _⦋n⦌) {l : SimplexCategoryᵒᵖ}
    {p : (Δ[n] : SSet.{u}).obj l} (hp : p ∉ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).obj l) :
    T.map (SimplexCategory.const ⦋0⦌ l.unop 0).op (T.map (stdSimplex.objEquiv p).op t) =
      T.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op t := by
  have hs : Function.Surjective (stdSimplex.objEquiv p).toOrderHom := not_not.1 hp
  obtain ⟨i, hi⟩ := hs 0
  have h0 : (stdSimplex.objEquiv p).toOrderHom 0 = 0 :=
    Fin.le_zero_iff.1 (((stdSimplex.objEquiv p).toOrderHom.monotone (Fin.zero_le i)).trans_eq hi)
  rw [← T.map_comp_apply, ← h0]
  rfl

variable (F)

/-- The projection of the mapping simplex to a subcomplex containing the family. -/
noncomputable def toUnion (L : K.Subcomplex) (hL : ∀ t, F t ≤ L) :
    (mappingSimplex F : SSet.{u}) ⟶ (L : SSet.{u}) :=
  Subcomplex.lift ((mappingSimplex F).ι ≫ snd _ _) (by
    rintro m - ⟨p, rfl⟩
    exact hL _ m (p.2 0))

end mappingSimplex

section Nerve

variable {P : Type} [Category.{0} P]

/-- A functorially monotone family on objects is monotone along the edges of the nerve. -/
theorem le_of_edge_nerve (F : P → K.Subcomplex) (hF : ∀ {U V : P}, (U ⟶ V) → F U ≤ F V)
    (e : (uliftFunctor.{u, 0}.obj (nerve P)) _⦋1⦌) :
    F (((uliftFunctor.{u, 0}.obj (nerve P)).δ 1 e).down.obj 0) ≤
      F (((uliftFunctor.{u, 0}.obj (nerve P)).δ 0 e).down.obj 0) :=
  hF e.down.hom

variable (Q : ObjectProperty P)

/-- The nerve of a full subcategory is the full subcomplex on its objects. -/
noncomputable def fullSubcategoryNerveIso :
    uliftFunctor.{u, 0}.obj (nerve Q.FullSubcategory) ≅
      ((uliftFunctor.{u, 0}.obj (nerve P)).fullSubcomplex_o fun t ↦ Q (t.down.obj 0) : SSet.{u}) where
  hom :=
    { app := fun m ↦ ↾fun x ↦ ⟨(uliftFunctor.{u, 0}.map (nerveMap Q.ι)).app m x,
        fun i ↦ (x.down.obj i).property⟩
      naturality := fun _ _ _ ↦ rfl }
  inv :=
    { app := fun _ ↦ ↾fun x ↦ ULift.up (Q.lift x.1.down x.2)
      naturality := fun _ _ _ ↦ rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

end Nerve

end SSet
