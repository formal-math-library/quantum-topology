/-
The linearised equation of a holomorphic curve is linear.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.NormalField
import Canon.Lemmas.SeibergWitten.VortexSurface.VortexError

/-!
# Linear combinations of normal fields

The linearised equation of a holomorphic curve is linear in the normal field, and the normal fields
depend linearly on their values on the curve.

## Main results

* `SeibergWitten.VortexSurface.curveOperator_add`, `SeibergWitten.VortexSurface.curveOperator_smul`
* `SeibergWitten.VortexSurface.curveOperator_sum`
-/

open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {σ P B η η' : ℝ → Y → ℍ[ℝ]}
  {d : ℝ} {foot : ℝ × Y → ℝ × Y} {t : ℝ} {y : Y}

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The normal vectors are additive. -/
theorem normalVector_add (w w' : ℍ[ℝ]) :
    normalVector e σ t y (w + w') = normalVector e σ t y w + normalVector e σ t y w' := by
  simp only [normalVector, inner_add_right, add_smul, Finset.sum_add_distrib]

/-- **The linearised equation** of a curve is additive. -/
theorem curveOperator_add
    (hη : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun p : ℝ × Y => η p.1 p.2) (t, y))
    (hη' : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun p : ℝ × Y => η' p.1 p.2)
      (t, y)) : curveOperator he u P B σ (fun s z => η s z + η' s z) t y =
        curveOperator he u P B σ η t y + curveOperator he u P B σ η' t y := by
  rw [curveOperator, pathDirac_add hη hη', normalVector_add, star_add, add_mul]
  exact add_sub_add_comm _ _ _ _

/-- The linearised equation of a multiple. -/
theorem curveOperator_smul (c : ℝ)
    (hη : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun p : ℝ × Y => η p.1 p.2) (t, y)) :
    curveOperator he u P B σ (fun s z => c • η s z) t y = c • curveOperator he u P B σ η t y := by
  have h1 : pathGradient e (fun _ _ => c) t y = 0 := by simp [pathGradient, pathDeriv_const]
  rw [curveOperator, pathDirac_smul (c := fun _ _ => c) mdifferentiableAt_const hη, h1, star_zero,
    zero_mul, zero_add, normalVector_smul, Quaternion.star_smul, smul_mul_assoc, ← smul_sub]
  rfl

/-- The linearised equation of a difference. -/
theorem curveOperator_sub
    (hη : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun p : ℝ × Y => η p.1 p.2) (t, y))
    (hη' : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun p : ℝ × Y => η' p.1 p.2)
      (t, y)) : curveOperator he u P B σ (fun s z => η s z - η' s z) t y =
        curveOperator he u P B σ η t y - curveOperator he u P B σ η' t y := by
  have h1 := curveOperator_add (he := he) (u := u) (P := P) (B := B) (σ := σ)
    (η := fun s z => η s z - η' s z) (hη.sub hη') hη'
  simp only [sub_add_cancel] at h1
  exact eq_sub_of_add_eq h1.symm

/-- The linearised equation of a finite sum. -/
theorem curveOperator_sum {ι : Type*} [Fintype ι] {η : ι → ℝ → Y → ℍ[ℝ]}
    (hη : ∀ j, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => η j p.1 p.2) :
    curveOperator he u P B σ (fun s z => ∑ j, η j s z) t y =
      ∑ j, curveOperator he u P B σ (η j) t y := by
  classical
  suffices h : ∀ s : Finset ι, curveOperator he u P B σ (fun r z => ∑ j ∈ s, η j r z) t y =
    ∑ j ∈ s, curveOperator he u P B σ (η j) t y from h _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using curveOperator_zero
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    rw [curveOperator_add ((hη j).mdifferentiable (by simp) _)
      ((ContMDiff.sum fun i _ => hη i).mdifferentiable (by simp) _), ih]

/-- Normal fields of a finite sum. -/
theorem normalField_sum {ι : Type*} [Fintype ι] {η : ι → ℝ → Y → ℍ[ℝ]} :
    normalField he u v σ d foot (fun s z => ∑ j, η j s z) t y =
      ∑ j, normalField he u v σ d foot (η j) t y :=
  (congrArg (alphaMap _ _) Finset.smul_sum).trans (map_sum _ _ _)

/-- Normal fields of a difference. -/
theorem normalField_sub : normalField he u v σ d foot (fun s z => η s z - η' s z) t y =
    normalField he u v σ d foot η t y - normalField he u v σ d foot η' t y :=
  (congrArg (alphaMap _ _) (smul_sub _ _ _)).trans (map_sub _ _ _)

/-- Normal fields of a multiple. -/
theorem normalField_smul (c : ℝ) : normalField he u v σ d foot (fun s z => c • η s z) t y =
    c • normalField he u v σ d foot η t y :=
  (congrArg (alphaMap _ _) (smul_comm _ _ _)).trans (map_smul _ _ _)

end SeibergWitten.VortexSurface
