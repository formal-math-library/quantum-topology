import Canon.ClassicalLanglands.VectorFieldAlgebra
import Canon.Lemmas.ClassicalLanglands.TopForm.Transpose

/-!
# The Lie derivative of top forms is a right action of operators

The Lie derivative represents the bracket of vector fields, and on a smooth scheme over a field of
characteristic zero `L_{aθ} η = L_θ (a η)` for top forms. So `η ↦ -L_θ η` makes the canonical bundle
a right module over the differential operators.

## Main results

* `ClassicalLanglands.lieDerivative_bracket`: `L_[θ,ψ] = [L_θ, L_ψ]`.
* `ClassicalLanglands.lieDerivative_smul_eq`: `L_{aθ} η = L_θ (a η)`.
-/

universe u

noncomputable section

namespace ClassicalLanglands

open AlgebraicGeometry CategoryTheory DerivedGeometry TopologicalSpace

attribute [local instance] sectionsAlgebra

/-- Moving one argument and then another one, in both orders. -/
theorem sum_update_sub_sum_update {ι V A : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup A]
    (ω : (ι → V) → A) (b b' : V → V) (v : ι → V) :
    (∑ i, ∑ j, ω (Function.update (Function.update v i (b (v i))) j
        (b' (Function.update v i (b (v i)) j)))) -
      ∑ i, ∑ j, ω (Function.update (Function.update v i (b' (v i))) j
        (b (Function.update v i (b' (v i)) j))) =
      ∑ i, (ω (Function.update v i (b' (b (v i)))) - ω (Function.update v i (b (b' (v i))))) := by
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun i j => ω (Function.update (Function.update v i (b' (v i))) j
      (b (Function.update v i (b' (v i)) j)))), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [Function.update_of_ne hj, Function.update_of_ne hj.symm, Function.update_comm hj.symm,
      sub_self]
  · simp

section Bracket

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} {U : X.left.Opens}

/-- The Lie derivative represents the bracket of vector fields. -/
theorem lieDerivative_bracket (θ ψ : vectorFields X U) (η : TopForm X U) :
    TopForm.lieDerivative (vectorFieldBracket θ ψ) η =
      TopForm.lieDerivative θ (TopForm.lieDerivative ψ η) -
        TopForm.lieDerivative ψ (TopForm.lieDerivative θ η) := by
  refine TopForm.ext fun m W v => ?_
  change _ = (TopForm.lieDerivative θ (TopForm.lieDerivative ψ η)).eval m W v -
    (TopForm.lieDerivative ψ (TopForm.lieDerivative θ η)).eval m W v
  have h := sum_update_sub_sum_update (fun w => η.eval m W w)
    (vectorFieldBracket (restrictToPart θ W)) (vectorFieldBracket (restrictToPart ψ W)) v
  have hb (i : Fin m) : η.eval m W (Function.update v i
      (vectorFieldBracket (restrictToPart (vectorFieldBracket θ ψ) W) (v i))) =
      η.eval m W (Function.update v i (vectorFieldBracket (restrictToPart θ W)
        (vectorFieldBracket (restrictToPart ψ W) (v i)))) -
      η.eval m W (Function.update v i (vectorFieldBracket (restrictToPart ψ W)
        (vectorFieldBracket (restrictToPart θ W) (v i)))) :=
    (congrArg (fun w => η.eval m W (Function.update v i w))
      (lie_lie (restrictToPart θ W) (restrictToPart ψ W) (v i))).trans
        (AlternatingMap.map_update_sub _ _ _ _ _)
  have ha (a : Γ(X.left, W.1)) : vectorFieldApply (restrictToPart (vectorFieldBracket θ ψ) W) a =
      vectorFieldApply (restrictToPart θ W) (vectorFieldApply (restrictToPart ψ W) a) -
        vectorFieldApply (restrictToPart ψ W) (vectorFieldApply (restrictToPart θ W) a) := rfl
  simp only [TopForm.eval_lieDerivative, map_sub, map_sum, Finset.sum_sub_distrib, hb, ha] at h ⊢
  linear_combination -h

end Bracket

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  {U : X.left.Opens}

/-- Lie derivatives of top forms along multiples of a vector field. -/
theorem lieDerivative_smul_eq (a : Γ(X.left, U)) (θ : vectorFields X U) (η : TopForm X U) :
    TopForm.lieDerivative (a • θ) η = TopForm.lieDerivative θ (a • η) := by
  refine TopForm.ext_nhds fun x hx => ?_
  obtain ⟨m, V, hV, hxV, hVa, ⟨c⟩⟩ := exists_coordinateChart (k := k) hx
  have hVU : V ≤ U := hV.trans inf_le_left
  refine ⟨V, hVU, hxV, ?_⟩
  change TopForm.lieDerivative (restrictVectorField hVU (a • θ)) (TopForm.restrict hVU η) =
    TopForm.lieDerivative (restrictVectorField hVU θ) (TopForm.restrict hVU (a • η))
  rw [TopForm.restrict_smul, restrictVectorField_smul]
  exact lieDerivative_smul_left hVa c (hV.trans inf_le_right) le_rfl _ _ _

end ClassicalLanglands
