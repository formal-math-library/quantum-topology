/-
The periods of the curvature forms of the pillowcase field of the flat three-torus.
-/
import Canon.Lemmas.SeibergWitten.PillowField
import Canon.Lemmas.SeibergWitten.RestrictedPerturbationsRotation

/-!
# The periods of the curvature forms of the pillowcase field

On the flat three-torus, for the spin-c structure of the pillowcase field, the curvature forms
of all gauge fields of class `L²_1` have the same periods.

* `SeibergWitten.curvature_self`: the curvature of a gauge field vanishes on a pair of equal
  frame fields.
* `SeibergWitten.integral_curvature_pillowField`: the component of `F_A / i` on the coordinate
  fields `e (i + 1), e (i + 2)` is integrable, with integral zero for `i = 0, 1` and minus the
  integral of the Jacobian of the direction of the field for `i = 2`.
* `SeibergWitten.zero_mem_restrictedPerturbations_pillowField_torusFrame`: the zero form lies
  off the wall.
-/

open Set Manifold MeasureTheory Manifold.FlatTorus
open scoped Manifold ContDiff

noncomputable section

namespace SeibergWitten

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The curvature of the gauge field `A₀ + i a` vanishes on a pair of equal frame fields. -/
theorem curvature_self (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (x : M) (a : Fin 3 → ℝ) (da : Fin 3 → Fin 3 → ℝ) (k : Fin 3) :
    curvature he u x a da k k = 0 := by
  have h := curvature_swap he u x a da k k
  linarith

end General

/-- **The periods of the curvature forms of the pillowcase field.**  On the flat three-torus,
for the spin-c structure of the pillowcase field and every gauge field `A₀ + i a` with `a` of
class `L²_1`, the component of `F_A / i` on the coordinate fields `e (i + 1), e (i + 2)` is
integrable, and its integral is minus the integral of the Jacobian of the direction of the
field for `i = 2`, and zero for `i = 0, 1`: the derivatives of the components of `a` have
integral zero. -/
theorem integral_curvature_pillowField
    (a : ↥(frameSobolevJets (Fin 3 → ℝ) (isLocalFrameOn_torusFrame (d := 3)))) (i : Fin 3) :
    Integrable (fun q => curvature isLocalFrameOn_torusFrame pillowField q (a.1 q).1 (a.1 q).2
        (i + 1) (i + 2)) (frameVolume (torusFrame (d := 3))) ∧
      ∫ q, curvature isLocalFrameOn_torusFrame pillowField q (a.1 q).1 (a.1 q).2 (i + 1) (i + 2)
          ∂frameVolume (torusFrame (d := 3)) =
        if i = 2 then -∫ q, pillowJacobian q ∂haar 3 else 0 := by
  have key := integral_frameSobolevJets_snd_apply_torusFrame a
  have hJ : Integrable (fun q => if i = 2 then pillowJacobian q else 0)
      (frameVolume (torusFrame (d := 3))) := by
    rw [frameVolume_torusFrame_eq_haar]
    by_cases hi : i = 2
    · simp only [hi, if_true]
      exact continuous_pillowJacobian.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    · simp only [hi, if_false]
      exact integrable_zero _ _ _
  have hd : Integrable (fun q => (a.1 q).2 (i + 1) (i + 2) - (a.1 q).2 (i + 2) (i + 1))
      (frameVolume (torusFrame (d := 3))) := (key _ _).1.sub (key _ _).1
  simp only [curvature_pillowField]
  refine ⟨hd.sub hJ, ?_⟩
  rw [integral_sub hd hJ, integral_sub (key _ _).1 (key _ _).1, (key _ _).2, (key _ _).2,
    sub_zero, zero_sub]
  by_cases hi : i = 2
  · simp only [hi, if_true, frameVolume_torusFrame_eq_haar]
  · simp only [hi, if_false, integral_zero, neg_zero]

/-- On the flat three-torus, for the spin-c structure of the pillowcase field, the zero form is
a restricted perturbation: no gauge field of class `L²_1` is flat. -/
theorem zero_mem_restrictedPerturbations_pillowField_torusFrame (k : ℕ) :
    (0 : (x : FlatTorus 3) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ) ∈
      restrictedPerturbations (isLocalFrameOn_torusFrame (d := 3)) pillowField k := by
  have hmem : (0 : ℝ) • frameTwoForm (isLocalFrameOn_torusFrame (d := 3)) pillowCurvature ∈
      restrictedPerturbations (isLocalFrameOn_torusFrame (d := 3)) pillowField k :=
    ⟨⟨memFrameL2Sobolev_smul_frameTwoForm_pillowCurvature k 0, fun _ hw hcs =>
        integral_sum_frameDeriv_mul_smul_frameTwoForm_pillowCurvature 0 hw hcs⟩,
      fun h2 => absurd ((exists_curvature_pillowField_add_smul_frameTwoForm_iff 0).1 h2)
        (by norm_num)⟩
  rwa [zero_smul] at hmem

end SeibergWitten
