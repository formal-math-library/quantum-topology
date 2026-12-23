import Canon.Models.ChaoticNerve.Zero

universe u

noncomputable section

namespace SSet.ChaoticNerve

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite

/-- A vertex of the chaotic nerve is the vertex at its object. -/
theorem pt_obj {S : Type u} (x : (chaotic S) _⦋0⦌) : pt (x.obj 0).as = x :=
  nerve.ext_of_isThin (C := Codiscrete S) (funext fun i => by
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    rfl)

/-- The map into `N(Codiscrete S)^A` named by a function on vertices (data, built directly). -/
def ihomLift {A W : SSet.{u}} {S : Type u} (ψ : W _⦋0⦌ → ((ihom A).obj (chaotic S)) _⦋0⦌) :
    W ⟶ (ihom A).obj (chaotic S) :=
  curry (ofVertices fun x : (A ⊗ W) _⦋0⦌ =>
    ((((ihom.ev A).app (chaotic S)).app _ (x.1, ψ x.2)).obj 0).as)

/-- `ihomLift ψ` sends a vertex `w` to `ψ w`. -/
theorem ihomLift_app_zero {A W : SSet.{u}} {S : Type u}
    (ψ : W _⦋0⦌ → ((ihom A).obj (chaotic S)) _⦋0⦌) (w : W _⦋0⦌) :
    (ihomLift ψ).app _ w = ψ w := by
  refine ihom_vertex_ext (isChaotic_chaotic S) fun a => ?_
  have := congrArg (fun m : A ⊗ W ⟶ chaotic S => m.app _ (a, w))
    (uncurry_curry (ofVertices fun x : (A ⊗ W) _⦋0⦌ =>
      ((((ihom.ev A).app (chaotic S)).app _ (x.1, ψ x.2)).obj 0).as))
  rw [uncurry_eq] at this
  exact this.trans ((ofVertices_app_zero _ _).trans (pt_obj _))

/-- The edge of `N(Codiscrete S)^A` from `v` to `w` (data, built directly). -/
def ihomEdge {A : SSet.{u}} {S : Type u} (v w : ((ihom A).obj (chaotic S)) _⦋0⦌) :
    ((ihom A).obj (chaotic S)) _⦋1⦌ :=
  yonedaEquiv (ihomLift fun x : (Δ[1] : SSet.{u}) _⦋0⦌ =>
    if stdSimplex.obj₀Equiv x = 0 then v else w)

/-- The source of `ihomEdge v w` is `v`. -/
theorem ihomEdge_δ_one {A : SSet.{u}} {S : Type u} (v w : ((ihom A).obj (chaotic S)) _⦋0⦌) :
    ((ihom A).obj (chaotic S)).δ 1 (ihomEdge v w) = v := by
  change ((ihom A).obj (chaotic S)).map (SimplexCategory.δ 1).op (ihomEdge v w) = v
  rw [ihomEdge, yonedaEquiv_naturality, yonedaEquiv_comp, yonedaEquiv_map, ihomLift_app_zero]
  exact if_pos rfl

/-- The target of `ihomEdge v w` is `w`. -/
theorem ihomEdge_δ_zero {A : SSet.{u}} {S : Type u} (v w : ((ihom A).obj (chaotic S)) _⦋0⦌) :
    ((ihom A).obj (chaotic S)).δ 0 (ihomEdge v w) = w := by
  change ((ihom A).obj (chaotic S)).map (SimplexCategory.δ 0).op (ihomEdge v w) = w
  rw [ihomEdge, yonedaEquiv_naturality, yonedaEquiv_comp, yonedaEquiv_map, ihomLift_app_zero,
    if_neg (by decide)]

/-- The constant map `N(Codiscrete Unit) ⟶ N(Codiscrete Bool)` at `b` (data, built directly). -/
def constMap (b : Bool) : chaotic PUnit.{u + 1} ⟶ chaotic (ULift.{u} Bool) :=
  nerveMap (Codiscrete.functor fun _ => ULift.up b)

/-- The two constant maps are distinct. -/
theorem constMap_ne : constMap.{u} false ≠ constMap true := fun h => by
  have := congrArg (fun F : chaotic PUnit.{u + 1} ⟶ chaotic (ULift.{u} Bool) =>
    (nerveEquiv (F.app (op ⦋0⦌) (pt PUnit.unit))).as.down) h
  exact Bool.false_ne_true this

end SSet.ChaoticNerve
