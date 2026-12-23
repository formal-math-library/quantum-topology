/-
Vertices of the simplicial set of arrows of a simplicial set.
-/
import Canon.AlgebraicTopology.Quasicategory.Operad.Basic

/-!
# Vertices of the simplicial set of arrows

For a simplicial set `X`, the vertices of `Fun(Δ¹, X)` are the edges of `X`.  This file records
the bijection, the values of the two evaluation maps `Fun(Δ¹, X) ⟶ X` on vertices (the source
and the target of the edge), and the vertices of the largest subcomplex whose vertices satisfy a
given condition, as well as the vertices of a pullback.

## Main results

* `SSet.ArrowVertex.ofEdge`, `SSet.ArrowVertex.equivEdge`: the vertex of `Fun(Δ¹, X)` named by
  an edge, and the bijection between the vertices of `Fun(Δ¹, X)` and the edges of `X`.
* `SSet.ArrowVertex.evalAt_zero_app`, `SSet.ArrowVertex.evalAt_one_app`: evaluation at the
  vertex `0` of `Δ¹` gives the source of the edge, evaluation at `1` its target.
* `SSet.ArrowVertex.mem_largestWith_zero`: a vertex lies in the largest subcomplex whose
  vertices satisfy `R` exactly when it satisfies `R`.
* `SSet.ArrowVertex.pullbackMk`, `SSet.ArrowVertex.pullback_vertex_ext`: the vertices of a
  pullback of simplicial sets are the pairs of vertices with the same image.
* `SSet.ArrowVertex.const_app`: a constant map sends every vertex to its value.
-/

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite

noncomputable section

namespace SSet

namespace ArrowVertex

variable {X : SSet.{u}}

/-- The vertex of `Fun(Δ¹, X)` named by an edge of `X`. -/
def ofEdge (e : X _⦋1⦌) : ((ihom Δ[1]).obj X) _⦋0⦌ :=
  yonedaEquiv (curry (fst Δ[1] Δ[0] ≫ yonedaEquiv.symm e))

/-- The edge of the vertex named by an edge is that edge. -/
theorem edgeOfArrowVertex_ofEdge (e : X _⦋1⦌) : edgeOfArrowVertex (ofEdge e) = e := by
  simp [edgeOfArrowVertex, ofEdge, uncurry_curry]

/-- Every vertex of `Fun(Δ¹, X)` is the vertex named by its edge. -/
theorem ofEdge_edgeOfArrowVertex (v : ((ihom Δ[1]).obj X) _⦋0⦌) :
    ofEdge (edgeOfArrowVertex v) = v := by
  have h : fst Δ[1] Δ[0] ≫ lift (𝟙 Δ[1]) (stdSimplex.isTerminalObj₀.from Δ[1]) =
      𝟙 (Δ[1] ⊗ Δ[0]) :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [ofEdge, edgeOfArrowVertex, Equiv.symm_apply_apply, reassoc_of% h, curry_uncurry,
    Equiv.apply_symm_apply]

/-- The vertices of `Fun(Δ¹, X)` are the edges of `X`. -/
def equivEdge : ((ihom Δ[1]).obj X) _⦋0⦌ ≃ X _⦋1⦌ where
  toFun := edgeOfArrowVertex
  invFun := ofEdge
  left_inv := ofEdge_edgeOfArrowVertex
  right_inv := edgeOfArrowVertex_ofEdge

/-- The value at a vertex of the evaluation of `Fun(Δ¹, X)` at a vertex `k` of `Δ¹`, as a map
from `Δ⁰`: the vertex `k` followed by the edge. -/
theorem yonedaEquiv_symm_evalAt_app (k : Δ[1] _⦋0⦌) (v : ((ihom Δ[1]).obj X) _⦋0⦌) :
    yonedaEquiv.symm ((evalAt X k).app _ v) =
      yonedaEquiv.symm k ≫ yonedaEquiv.symm (edgeOfArrowVertex v) := by
  have h : lift (const k) (yonedaEquiv.symm v) =
      yonedaEquiv.symm k ≫ lift (𝟙 Δ[1]) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
        (Δ[1] ◁ yonedaEquiv.symm v) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [lift_fst, Category.assoc, whiskerLeft_fst, lift_fst, Category.comp_id]
      apply yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, yonedaEquiv_const]
    · simp only [lift_snd, Category.assoc, whiskerLeft_snd, lift_snd_assoc]
      rw [← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext
        (yonedaEquiv.symm k ≫ stdSimplex.isTerminalObj₀.from Δ[1]) (𝟙 _), Category.id_comp]
  rw [← yonedaEquiv_symm_comp, evalAt, ← Category.assoc, comp_lift, Category.comp_id,
    comp_const, h, edgeOfArrowVertex, Equiv.symm_apply_apply, uncurry_eq]
  simp only [Category.assoc]

/-- Evaluation at the vertex `0` of `Δ¹` sends a vertex of `Fun(Δ¹, X)` to the source of its
edge. -/
theorem evalAt_zero_app (v : ((ihom Δ[1]).obj X) _⦋0⦌) :
    (evalAt X (stdSimplex.obj₀Equiv.symm (0 : Fin 2))).app _ v = X.δ 1 (edgeOfArrowVertex v) := by
  have h : stdSimplex.obj₀Equiv.symm (0 : Fin 2) =
      (stdSimplex.objEquiv (n := ⦋1⦌) (m := op ⦋0⦌)).symm (SimplexCategory.δ 1) := by
    apply stdSimplex.ext
    intro j
    fin_cases j
    rfl
  apply yonedaEquiv.symm.injective
  rw [yonedaEquiv_symm_evalAt_app, SSet.yonedaEquiv_symm_comp, h]
  rfl

/-- Evaluation at the vertex `1` of `Δ¹` sends a vertex of `Fun(Δ¹, X)` to the target of its
edge. -/
theorem evalAt_one_app (v : ((ihom Δ[1]).obj X) _⦋0⦌) :
    (evalAt X (stdSimplex.obj₀Equiv.symm (1 : Fin 2))).app _ v = X.δ 0 (edgeOfArrowVertex v) := by
  have h : stdSimplex.obj₀Equiv.symm (1 : Fin 2) =
      (stdSimplex.objEquiv (n := ⦋1⦌) (m := op ⦋0⦌)).symm (SimplexCategory.δ 0) := by
    apply stdSimplex.ext
    intro j
    fin_cases j
    rfl
  apply yonedaEquiv.symm.injective
  rw [yonedaEquiv_symm_evalAt_app, SSet.yonedaEquiv_symm_comp, h]
  rfl

/-- A vertex lies in the largest subcomplex all of whose vertices satisfy `R` exactly when it
satisfies `R`. -/
theorem mem_largestWith_zero {R : X _⦋0⦌ → Prop} {v : X _⦋0⦌} :
    v ∈ (Subcomplex.largestWith X 0 R).obj (op ⦋0⦌) ↔ R v := by
  constructor
  · intro h
    rw [Subcomplex.largestWith, Subfunctor.sSup_obj, Set.sSup_eq_sUnion, Set.mem_sUnion] at h
    obtain ⟨_, ⟨A, hA, rfl⟩, hs⟩ := h
    exact hA v hs
  · intro h
    let A : X.Subcomplex :=
      { obj := fun U => {t | ∀ g : ⦋0⦌ ⟶ U.unop, R (X.map g.op t)}
        map := fun {U V} f t ht g => by
          have := ht (g ≫ f.unop)
          rwa [op_comp, Quiver.Hom.op_unop, Functor.map_comp_apply] at this }
    have hA : A ∈ Set.ofPred fun B : X.Subcomplex => ∀ t ∈ B.obj (op ⦋0⦌), R t := fun t ht => by
      simpa using ht (𝟙 _)
    refine (le_sSup hA : A ≤ Subcomplex.largestWith X 0 R) (op ⦋0⦌) fun g => ?_
    rw [Subsingleton.elim g (𝟙 _)]
    simpa using h

/-- The vertex of a pullback of simplicial sets with given components. -/
def pullbackMk {A B C : SSet.{u}} {f : A ⟶ C} {g : B ⟶ C} (a : A _⦋0⦌) (b : B _⦋0⦌)
    (h : f.app _ a = g.app _ b) : (pullback f g) _⦋0⦌ :=
  yonedaEquiv (pullback.lift (yonedaEquiv.symm a) (yonedaEquiv.symm b) (by
    rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, h]))

/-- The first component of the vertex of a pullback with given components. -/
theorem fst_pullbackMk {A B C : SSet.{u}} {f : A ⟶ C} {g : B ⟶ C} (a : A _⦋0⦌) (b : B _⦋0⦌)
    (h : f.app _ a = g.app _ b) : (pullback.fst f g).app _ (pullbackMk a b h) = a := by
  rw [pullbackMk, ← yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]

/-- The second component of the vertex of a pullback with given components. -/
theorem snd_pullbackMk {A B C : SSet.{u}} {f : A ⟶ C} {g : B ⟶ C} (a : A _⦋0⦌) (b : B _⦋0⦌)
    (h : f.app _ a = g.app _ b) : (pullback.snd f g).app _ (pullbackMk a b h) = b := by
  rw [pullbackMk, ← yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]

/-- A vertex of a pullback of simplicial sets is determined by its two components. -/
theorem pullback_vertex_ext {A B C : SSet.{u}} {f : A ⟶ C} {g : B ⟶ C}
    {v w : (pullback f g) _⦋0⦌} (h₁ : (pullback.fst f g).app _ v = (pullback.fst f g).app _ w)
    (h₂ : (pullback.snd f g).app _ v = (pullback.snd f g).app _ w) : v = w := by
  apply yonedaEquiv.symm.injective
  refine pullback.hom_ext ?_ ?_
  · rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, h₁]
  · rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, h₂]

/-- The two components of a vertex of a pullback of simplicial sets have the same image. -/
theorem pullback_vertex_condition {A B C : SSet.{u}} {f : A ⟶ C} {g : B ⟶ C}
    (v : (pullback f g) _⦋0⦌) :
    f.app _ ((pullback.fst f g).app _ v) = g.app _ ((pullback.snd f g).app _ v) :=
  congrArg (fun k => k.app (op ⦋0⦌) v) (pullback.condition (f := f) (g := g))

/-- A constant map of simplicial sets sends every vertex to its value. -/
theorem const_app {A Y : SSet.{u}} (y : Y _⦋0⦌) (a : A _⦋0⦌) :
    (const y : A ⟶ Y).app (op ⦋0⦌) a = y := by
  have h : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := by
    ext j : 3
    exact Subsingleton.elim (α := Fin 1) _ _
  show Y.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op y = y
  rw [h]
  simp

end ArrowVertex

end SSet
