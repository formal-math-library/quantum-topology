import Canon.Lemmas.HigherCat.HoCat
import Canon.Lemmas.HigherCat.HoPullbackLift
import Canon.Published3.SegalSpace.Composition

/-!
# Compositions in a Segal space and the homotopy category

The class of the result of a composition is the composite of the classes, and the class of an
identity arrow is an identity.

## Main results

* `Published3.SegalSpace.arrowClass_eq`: the class is that of the arrow in the homotopy fibre.
* `Published3.SegalSpace.Composition.arrowClass_comp`
* `Published3.SegalSpace.arrowClass_id`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

namespace Published3.SegalSpace

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)}

/-- A chain through given objects, taken in the homotopy fibre with constant paths, is the map from
the point given by the chain itself. -/
theorem objMap_toVertexFibre {a : ℕ} (x : Fin (a + 1) → X.Obj) (k : (chainSpace X x).Obj) :
    objMap (toVertexFibre x) k = SSet.yonedaEquiv (SSet.const k ≫
      hoPullback.lift (isPullback_chainSpace x (op (zeroIndex n))).w) :=
  (SSet.yonedaEquiv_const _).symm.trans (congrArg SSet.yonedaEquiv
    (SSet.const_comp k ((toVertexFibre x).app (op (zeroIndex n)))).symm)

/-- The class of an arrow is the class of its image in the homotopy fibre. -/
theorem arrowClass_eq {x y : X.Obj} (f : (mappingSpace X x y).Obj) :
    arrowClass f = hoCat.homMk (objMap (toVertexFibre ![x, y]) f) := by
  refine congrArg hoCat.homMk ((objMap_toVertexFibre ![x, y] f).trans
    (congrArg SSet.yonedaEquiv ?_)).symm
  refine (hoPullback.comp_lift (isPullback_chainSpace ![x, y] (op (zeroIndex n))).w _).trans ?_
  exact HigherCat.hoPullback.lift_congr _ (SSet.const_comp f ((chainSpace.ι ![x, y]).app _))
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- The restriction of a chain, in the homotopy fibre. -/
theorem objMap_toVertexFibre_restrict {a b : ℕ} (θ : ⦋b⦌ ⟶ ⦋a⦌) {x : Fin (a + 1) → X.Obj}
    {y : Fin (b + 1) → X.Obj} (h : ∀ i, x (θ.toOrderHom i) = y i) (k : (chainSpace X x).Obj) :
    objMap (toVertexFibre y) (objMap (chainSpace.restrict θ h) k) =
      objMap (X.vertexFibreMap θ fun i => (h i).symm) (objMap (toVertexFibre x) k) :=
  congrArg (fun α => objMap α k) (restrict_comp_toVertexFibre θ h)

/-- The class of the result of a composition is the composite of the classes. -/
theorem Composition.arrowClass_comp {x y z : X.Obj} {f : (mappingSpace X x y).Obj}
    {g : (mappingSpace X y z).Obj} {h : (mappingSpace X x z).Obj} (k : Composition f g h) :
    arrowClass f ≫ arrowClass g = arrowClass h := by
  obtain ⟨k, rfl, rfl, rfl⟩ := k
  have e₂ := (arrowClass_eq (x := x) (y := y) _).trans (congrArg (hoCat.homMk (x := x) (y := y))
    (objMap_toVertexFibre_restrict (SimplexCategory.δ 2) (Fin.forall_fin_two.2 ⟨rfl, rfl⟩) k))
  have e₀ := (arrowClass_eq (x := y) (y := z) _).trans (congrArg (hoCat.homMk (x := y) (y := z))
    (objMap_toVertexFibre_restrict (SimplexCategory.δ 0) (Fin.forall_fin_two.2 ⟨rfl, rfl⟩) k))
  have e₁ := (arrowClass_eq (x := x) (y := z) _).trans (congrArg (hoCat.homMk (x := x) (y := z))
    (objMap_toVertexFibre_restrict (SimplexCategory.δ 1) (Fin.forall_fin_two.2 ⟨rfl, rfl⟩) k))
  exact (congrArg₂ (· ≫ ·) e₂ e₀).trans
    ((hoCat.homMk_comp (objMap (toVertexFibre ![x, y, z]) k)).trans e₁.symm)

/-- The class of an identity arrow is an identity. -/
theorem arrowClass_id (x : X.Obj) : arrowClass (mappingSpace.id X x) = 𝟙 (hoCat.mk x) := by
  refine Eq.trans (congrArg hoCat.homMk (congrArg SSet.yonedaEquiv ?_)) (hoCat.homMk_idHom x)
  exact HigherCat.hoPullback.lift_congr _
    (SSet.const_comp (objectImage X x _) ((X.curry.σ (0 : Fin 1)).app _)).symm rfl

end Published3.SegalSpace
