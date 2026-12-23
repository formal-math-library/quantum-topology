import Canon.AlgebraicTopology.Quasicategory.Ambidexterity.BeckChevalley

/-!
# The full simplicial subset on a vertex

`SSet.Subcomplex.fullAt v` consists of the simplices of `X` all of whose vertices are `v`; for
the nerve of a category it is the nerve of the monoid of endomorphisms of `v`. A simplex of `X`
lies in it as soon as its vertices do, and all vertices of `Δ[n + 2]` lie in the horn
`Λ[n + 2, 0]`, so every edge of `fullAt v` is coCartesian for the inclusion into `X`
(`SSet.Subcomplex.isCocartesianEdge_fullAt_ι`).
-/

universe u

open CategoryTheory Simplicial Opposite

namespace SSet.Subcomplex

variable {X : SSet.{u}}

/-- The simplices of `X` all of whose vertices are `v`. -/
def fullAt (v : X _⦋0⦌) : X.Subcomplex where
  obj n := {s | ∀ φ : ⦋0⦌ ⟶ n.unop, X.map φ.op s = v}
  map f s hs φ := by
    have h := hs (φ ≫ f.unop)
    rwa [op_comp, Functor.map_comp_apply] at h

/-- A simplex lies in `fullAt v` exactly when all its vertices are `v`. -/
theorem mem_fullAt_iff (v : X _⦋0⦌) {n : SimplexCategoryᵒᵖ} (s : X.obj n) :
    s ∈ (fullAt v).obj n ↔ ∀ φ : ⦋0⦌ ⟶ n.unop, X.map φ.op s = v :=
  Iff.rfl

/-- The only vertex of `fullAt v` is `v`. -/
theorem fullAt_vertex (v : X _⦋0⦌) (w : (fullAt v : SSet.{u}) _⦋0⦌) : w.1 = v := by
  have h := w.2 (𝟙 _)
  rwa [op_id, Functor.map_id_apply] at h

/-- Every edge of `fullAt v` is coCartesian for the inclusion into `X`: a simplex of `X` whose
left horn lies in `fullAt v` has all its vertices equal to `v`. -/
theorem isCocartesianEdge_fullAt_ι (v : X _⦋0⦌) (e : (fullAt v : SSet.{u}) _⦋1⦌) :
    IsCocartesianEdge (fullAt v).ι e := by
  intro n σ τ _ sq
  have hτ : Subcomplex.range τ ≤ fullAt v := by
    rintro k _ ⟨x, rfl⟩ φ
    induction k using Opposite.rec with | _ k => ?_
    have hx : (Δ[n + 2] : SSet.{u}).map φ.op x =
        (horn.const n 0 (((Δ[n + 2] : SSet.{u}).map φ.op x) 0) (op ⦋0⦌)).1 :=
      stdSimplex.ext _ _ fun j => by fin_cases j; rfl
    have h₁ : X.map φ.op (τ.app _ x) = τ.app _ ((Δ[n + 2] : SSet.{u}).map φ.op x) :=
      (NatTrans.naturality_apply τ φ.op x).symm
    rw [h₁, hx]
    have h₂ := congrArg (fun f => f.app (op ⦋0⦌)
      (horn.const n 0 (((Δ[n + 2] : SSet.{u}).map φ.op x) 0) (op ⦋0⦌))) sq.w
    exact h₂.symm.trans (fullAt_vertex v _)
  exact ⟨⟨{ l := Subcomplex.lift τ hτ
            fac_left := (cancel_mono (fullAt v).ι).1 (by
              rw [Category.assoc, Subcomplex.lift_ι, sq.w])
            fac_right := Subcomplex.lift_ι _ _ }⟩⟩

end SSet.Subcomplex
