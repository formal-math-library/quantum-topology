/-
The constant family of a propagator.
-/
import Canon.Lemmas.Manifold3.KKT.Families.Slice

/-!
# Constant families

A propagator, pulled back to the product with the line, is a family of propagators with the constant
framing.

## Main definitions

* `Published5.constantFamily η`: the form `η` at all times, without component along the time.

## Main results

* `Published5.slice_constantFamily`: at each time it is `η`.
* `Published5.isFamily_constantFamily`: for a propagator it is a family.
-/

open Set Manifold Manifold3.KKT
open scoped ContDiff

noncomputable section

namespace Published5

/-- Three-space. -/
private abbrev E : Type := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-- The form `η` at all times, without component along the time. -/
def constantFamily (η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ) :
    (q : ℝ × M × M) → TangentSpace familyModel q [⋀^Fin 2]→L[ℝ] ℝ :=
  pullback familyModel ((𝓡 3).prod (𝓡 3)) Prod.snd η

variable {η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ}

/-- The values of the constant family. -/
theorem constantFamily_apply (q : ℝ × M × M) (v w : ℝ × E × E) :
    constantFamily η q ![v, w] = η q.2 ![v.2, w.2] := by
  refine (pullback_apply Prod.snd η q ![v, w]).trans (congrArg (η q.2) (funext fun i => ?_))
  rw [mfderiv_snd]
  fin_cases i <;> rfl

/-- The constant family interpolates between the form and itself. -/
theorem constantFamily_eq_interpolation : constantFamily η = interpolation η η 0 := by
  funext q
  refine ContinuousAlternatingMap.ext_fin_two (E := ℝ × E × E) fun v w => ?_
  refine (constantFamily_apply q v w).trans ((interpolation_apply q.1 q.2 v w).trans ?_).symm
  simp

/-- At each time the constant family is the given form. -/
theorem slice_constantFamily (t : ℝ) : slice (constantFamily η) t = η := by
  funext p
  exact ContinuousAlternatingMap.ext_fin_two (E := E × E) fun v w =>
    (slice_apply _ t p v w).trans (constantFamily_apply _ _ _)

variable [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : E → M} {r : ℝ}
  {τ : (p : M) → E ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The zero form vanishes on all faces. -/
theorem vanishesOnFaces_zero {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {k : ℕ}
    (Q : P → M × M) (dom : Set P) (depth : Fin k → P →L[ℝ] ℝ) :
    VanishesOnFaces (0 : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 1]→L[ℝ] ℝ)
      Q dom depth :=
  ⟨0, contDiffOn_const, fun _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩

/-- The constant family of a propagator is a family for the constant framing. -/
theorem isFamily_constantFamily [T2Space M] (h : IsPropagator o e r τ η) :
    IsFamily o e r τ directionForm (constantFamily η) := by
  rw [constantFamily_eq_interpolation]
  refine isFamily_interpolation h h ⟨isSmoothFormOn_zero, fun p _ _ _ => ?_,
    fun _ _ _ _ _ _ _ => ?_, fun _ => vanishesOnFaces_zero _ _ _,
    fun _ => vanishesOnFaces_zero _ _ _, vanishesOnFaces_zero _ _ _, vanishesOnFaces_zero _ _ _⟩
  · refine Eq.trans ?_ (sub_self (η p)).symm
    simpa using congrFun (Manifold.extDeriv_smul (I := (𝓡 3).prod (𝓡 3)) 0
      (0 : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 1]→L[ℝ] ℝ)) p
  · exact (neg_zero (G := ℝ)).symm

end Published5
