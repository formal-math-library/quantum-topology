/-
Constant paths and images of paths among the invertible paths of a simplicial set.
-/
import Canon.Export.Higher.MappingPathSpace
import Canon.Lemmas.SSet.ArrowVertex

/-!
# The simplicial subset of invertible paths

The two evaluations of the simplicial set of arrows on constant arrows and on images of arrows, and
the fact that constant paths and images of invertible paths are invertible.

## Main results

* `Published3.constArrow_comp_evalArrow`: both ends of a constant arrow are its point.
* `Published3.constArrow_comp_map`, `Published3.map_comp_evalArrow`: constant arrows and evaluation
  of arrows are natural.
* `Published3.range_constArrow_le`: constant paths are invertible.
* `Published3.range_invertiblePaths_map_le`: images of invertible paths are invertible.
* `Published3.exists_mappingPathSpace_vertex`: a vertex `x` and an invertible edge out of `f x` are
  a vertex of the mapping path object.
-/

universe u

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial Opposite

namespace Published3

variable {X Y : SSet.{u}}

/-- Both ends of a constant arrow are its point. -/
theorem constArrow_comp_evalArrow (X : SSet.{u}) (i : Fin 2) :
    SSet.constArrow X ≫ SSet.evalArrow X i = 𝟙 X := by
  have h : SSet.constArrow X ≫ lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) (𝟙 _) =
      lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) (𝟙 X) ≫ (Δ[1] ◁ SSet.constArrow X) := by
    ext : 1 <;> simp [SSet.comp_const]
  have h' : (Δ[1] ◁ SSet.constArrow X) ≫ (ihom.ev Δ[1]).app X = snd Δ[1] X :=
    (uncurry_eq _).symm.trans (uncurry_curry _)
  rw [SSet.evalArrow, ← Category.assoc, h, Category.assoc, h', lift_snd]

/-- Constant arrows are natural. -/
theorem constArrow_comp_map (g : X ⟶ Y) :
    SSet.constArrow X ≫ (ihom Δ[1]).map g = g ≫ SSet.constArrow Y := by
  rw [SSet.constArrow, SSet.constArrow, ← curry_natural_right, ← curry_natural_left,
    whiskerLeft_snd]

/-- Evaluation of arrows at an end is natural. -/
theorem map_comp_evalArrow (g : X ⟶ Y) (i : Fin 2) :
    (ihom Δ[1]).map g ≫ SSet.evalArrow Y i = SSet.evalArrow X i ≫ g := by
  rw [SSet.evalArrow, SSet.evalArrow, Category.assoc, ← ihom.ev_naturality, ← Category.assoc,
    ← Category.assoc]
  rfl

/-- The edge of a constant arrow is degenerate. -/
theorem edgeOfArrowVertex_constArrow (x : X _⦋0⦌) :
    SSet.edgeOfArrowVertex ((SSet.constArrow X).app (op ⦋0⦌) x) = X.σ 0 x := by
  rw [SSet.edgeOfArrowVertex, ← SSet.yonedaEquiv_symm_comp, uncurry_natural_left,
    SSet.constArrow, uncurry_curry, whiskerLeft_snd, lift_snd_assoc,
    SSet.stdSimplex.isTerminalObj₀.hom_ext (SSet.stdSimplex.isTerminalObj₀.from Δ[1])
      (SSet.stdSimplex.map (SimplexCategory.σ 0)), SSet.yonedaEquiv_symm_naturality_left,
    Equiv.apply_symm_apply]
  rfl

/-- The edge of a vertex of the arrows is natural. -/
theorem edgeOfArrowVertex_map (g : X ⟶ Y) (v : ((ihom Δ[1]).obj X) _⦋0⦌) :
    SSet.edgeOfArrowVertex (((ihom Δ[1]).map g).app _ v) =
      g.app _ (SSet.edgeOfArrowVertex v) := by
  rw [SSet.edgeOfArrowVertex, SSet.edgeOfArrowVertex, ← SSet.yonedaEquiv_symm_comp,
    uncurry_natural_right, ← Category.assoc, SSet.yonedaEquiv_comp]

/-- Constant paths are invertible. -/
theorem range_constArrow_le (X : SSet.{u}) :
    SSet.Subcomplex.range (SSet.constArrow X) ≤ Export.invertiblePaths X := by
  rintro U _ ⟨x, rfl⟩ g
  rw [← NatTrans.naturality_apply, Set.mem_ofPred_eq, edgeOfArrowVertex_constArrow]
  exact ⟨(SSet.Edge.InvStruct.invStructId _).ofEq rfl⟩

/-- Images of invertible paths are invertible. -/
theorem range_invertiblePaths_map_le (g : X ⟶ Y) :
    SSet.Subcomplex.range ((Export.invertiblePaths X).ι ≫ (ihom Δ[1]).map g) ≤
      Export.invertiblePaths Y := by
  rintro U _ ⟨⟨x, hx⟩, rfl⟩ f
  obtain ⟨I⟩ := hx f
  refine ⟨(I.map g).ofEq (((congrArg SSet.edgeOfArrowVertex ?_).trans
    (edgeOfArrowVertex_map g _)).symm)⟩
  exact (NatTrans.naturality_apply ((ihom Δ[1]).map g) f.op x).symm

/-- A vertex `x` and an invertible edge out of `f x` are a vertex of the mapping path object. -/
theorem exists_mappingPathSpace_vertex (f : X ⟶ Y) (x : X _⦋0⦌) (e : Y _⦋1⦌)
    (he : Y.IsInvertibleEdge e) (hx : Y.δ 1 e = f.app _ x) :
    ∃ v : (Export.mappingPathSpace f) _⦋0⦌, (Export.mappingPathSpace.start f).app _ v = x ∧
      SSet.edgeOfArrowVertex ((Limits.pullback.snd f
        ((Export.invertiblePaths Y).ι ≫ SSet.evalArrow Y 0)).app _ v).1 = e := by
  have hm : SSet.ArrowVertex.ofEdge e ∈ (Export.invertiblePaths Y).obj (op ⦋0⦌) := fun g ↦ by
    rw [show g = 𝟙 _ from Subsingleton.elim _ _, op_id, Functor.map_id_apply, Set.mem_ofPred_eq,
      SSet.ArrowVertex.edgeOfArrowVertex_ofEdge]
    exact he
  have hc : f.app _ x = ((Export.invertiblePaths Y).ι ≫ SSet.evalArrow Y 0).app _ ⟨_, hm⟩ :=
    hx.symm.trans ((SSet.ArrowVertex.evalAt_zero_app (SSet.ArrowVertex.ofEdge e)).trans
      (congrArg (Y.δ 1) (SSet.ArrowVertex.edgeOfArrowVertex_ofEdge e))).symm
  exact ⟨SSet.ArrowVertex.pullbackMk x ⟨_, hm⟩ hc, SSet.ArrowVertex.fst_pullbackMk x _ hc,
    (congrArg (fun z : (Export.invertiblePaths Y : SSet.{u}) _⦋0⦌ ↦ SSet.edgeOfArrowVertex z.1)
      (SSet.ArrowVertex.snd_pullbackMk x _ hc)).trans (SSet.ArrowVertex.edgeOfArrowVertex_ofEdge e)⟩

end Published3
