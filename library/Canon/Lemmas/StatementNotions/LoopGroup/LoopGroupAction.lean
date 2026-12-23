/-
The smooth group of loops, its gauge action on connections and the invariant two-form, pointwise.
-/
import Canon.Lemmas.Geometry.Manifold.LoopGroup.IntrinsicAction
import Canon.Lemmas.Geometry.Manifold.LoopGroup.IntrinsicDerivative

/-!
# The loop group and its two-form, value by value

The evaluation of loops at a point of the circle is a smooth surjection onto the group.  The gauge
action is an action under which the holonomy is conjugated by the value of the loop at the base
point.  The two-form on the connections is invariant, and its exterior derivative is minus the
pullback of the Cartan three-form; both are stated here on tangent vectors.

## Main results

* `StatementNotions.LoopGroup.surjective_evalHom`, `StatementNotions.LoopGroup.isLoopGroup`.
* `StatementNotions.LoopGroup.gaugeAction_and_holonomy`.
* `StatementNotions.LoopGroup.loopConnectionForm_gaugeAction`,
  `StatementNotions.LoopGroup.extDeriv_loopConnectionForm_apply`.
-/

noncomputable section

open Function LieGroup
open scoped Manifold ContDiff

namespace StatementNotions.LoopGroup

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] [CompactSpace G]
  [T2Space G] [ConnectedSpace G] {s : ℝ} [Fact (1 / 2 < s)]

/-- Every element of the group is the value at a given point of some loop, namely a constant
one. -/
theorem surjective_evalHom (x : AddCircle (1 : ℝ)) :
    Surjective (SobolevLoop.evalHom (E := E) (G := G) (s := s) x) := fun k => by
  obtain ⟨c, -, hc⟩ := SobolevLoop.exists_constLoop (E := E) (G := G) (s := s)
  exact ⟨c k, hc k x⟩

/-- A map into the loop group is smooth exactly when its compositions with the smooth functions on
the group are, and the evaluation at the base point is a smooth surjection. -/
theorem isLoopGroup :
    (∀ (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] (N : Type) [TopologicalSpace N]
      [ChartedSpace P N] (φ : N → SobolevLoop E G s),
      ContMDiff 𝓘(ℝ, P) 𝓘(ℝ, LoopAlgebra E s) ∞ φ ↔
        ∀ (n : ℕ) (f : G → Fin n → ℝ) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Fin n → ℝ) ∞ f),
          ContMDiff (M' := LoopAlgebra (Fin n → ℝ) s) 𝓘(ℝ, P) 𝓘(ℝ, LoopAlgebra (Fin n → ℝ) s) ∞
            fun p => (φ p).comp f hf) ∧
      Surjective (SobolevLoop.evalHom (E := E) (G := G) (s := s) (0 : AddCircle (1 : ℝ))) ∧
      ContMDiff 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, E) ∞
        (SobolevLoop.evalHom (E := E) (G := G) (s := s) (0 : AddCircle (1 : ℝ))) :=
  ⟨fun _ _ _ _ _ _ _ => SobolevLoop.contMDiff_iff_forall_comp, surjective_evalHom 0,
    SobolevLoop.contMDiff_evalHom 0⟩

/-- The gauge action is an action of the loop group, and it conjugates the holonomy by the value of
the loop at the base point. -/
theorem gaugeAction_and_holonomy (γ δ : SobolevLoop E G s) (A : LoopConnection E s) :
    (1 : SobolevLoop E G s).gaugeAction A = A ∧
      (γ * δ).gaugeAction A = γ.gaugeAction (δ.gaugeAction A) ∧
      (loopHolonomy (γ.gaugeAction A) 1 : G) =
        γ (0 : AddCircle (1 : ℝ)) * loopHolonomy A 1 * (γ (0 : AddCircle (1 : ℝ)))⁻¹ :=
  ⟨SobolevLoop.gaugeAction_one A, SobolevLoop.gaugeAction_mul γ δ A, loopHolonomy_gaugeAction γ A⟩

variable (m : OrthogonalStructure 𝓘(ℝ, E) G)

/-- The two-form on the connections is invariant under the gauge action. -/
theorem loopConnectionForm_gaugeAction (γ : SobolevLoop E G s) (A : LoopConnection E s)
    (v : Fin 2 → LoopConnection E s) :
    loopConnectionForm m (γ.gaugeAction A) (fun i =>
      mfderiv 𝓘(ℝ, LoopConnection E s) 𝓘(ℝ, LoopConnection E s) γ.gaugeAction A (v i)) =
      loopConnectionForm m A v :=
  congrArg (fun f : LoopConnection E s [⋀^Fin 2]→L[ℝ] ℝ => f v)
    (congrFun (pullback_gaugeAction_loopConnectionForm m γ) A)

/-- The exterior derivative of the two-form on the connections is minus the pullback of the Cartan
three-form along the holonomy. -/
theorem extDeriv_loopConnectionForm_apply (A : LoopConnection E s)
    (v : Fin 3 → LoopConnection E s) :
    Manifold.extDeriv 𝓘(ℝ, LoopConnection E s) (loopConnectionForm (s := s) m) A v =
      -m.cartanThreeForm (loopHolonomy A 1) (fun i => mfderiv 𝓘(ℝ, LoopConnection E s) 𝓘(ℝ, E)
        (fun A : LoopConnection E s => (loopHolonomy A 1 : G)) A (v i)) :=
  congrArg (fun f : LoopConnection E s [⋀^Fin 3]→L[ℝ] ℝ => f v)
    (congrFun (extDeriv_loopConnectionForm m) A)

end StatementNotions.LoopGroup
