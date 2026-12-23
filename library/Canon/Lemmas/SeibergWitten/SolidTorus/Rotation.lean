/-
Functions invariant under the flow along the core and under a translation along it.
-/
import Canon.Lemmas.SeibergWitten.SolidTorus.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-!
# Invariance along the first field

For `s ℓ / 2 π` irrational a function of period `ℓ` along the core constant along `e 0` depends
on `σ` only.

## Main results

* `SeibergWitten.SolidTorus.eq_radial_of_frameD_zero`: this statement.
* `SeibergWitten.SolidTorus.fderiv_fderiv_two_of_radial`: the second derivative across the radius.
-/

open scoped ContDiff
open Set Filter Topology

noncomputable section

namespace SeibergWitten.SolidTorus

/-- The translation by `t` along the core combined with the rotation by `θ`. -/
def coreMotion (t θ : ℝ) (y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![y 0 + t, Real.cos θ * y 1 + Real.sin θ * y 2, -(Real.sin θ * y 1) + Real.cos θ * y 2]

theorem coreMotion_coreMotion (t t' θ θ' : ℝ) (y : Fin 3 → ℝ) :
    coreMotion t θ (coreMotion t' θ' y) = coreMotion (t + t') (θ + θ') y := by
  funext i
  fin_cases i <;> simp [coreMotion, Real.cos_add, Real.sin_add] <;> ring

theorem coreMotion_two_pi (y : Fin 3 → ℝ) : coreMotion 0 (2 * Real.pi) y = y := by
  funext i
  fin_cases i <;> simp [coreMotion]

theorem coreMotion_zero (y : Fin 3 → ℝ) : coreMotion 0 0 y = y := by
  funext i
  fin_cases i <;> simp [coreMotion]

theorem coreMotion_translation (t : ℝ) (y : Fin 3 → ℝ) :
    coreMotion t 0 y = y + Pi.single 0 t := by
  funext i
  fin_cases i <;> simp [coreMotion]

variable {q : ℝ → ℝ} {s ℓ : ℝ} {F : (Fin 3 → ℝ) → ℝ}

/-- A function constant along the first field is constant on its flow lines. -/
theorem apply_coreMotion_of_frameD_zero (hF : Differentiable ℝ F)
    (h0 : ∀ y, frameD q s 0 F y = 0) (t : ℝ) (y : Fin 3 → ℝ) :
    F (coreMotion t (s * t) y) = F y := by
  have hd : ∀ τ, HasDerivAt (fun τ => F (coreMotion τ (s * τ) y)) 0 τ := fun τ => by
    have hs : HasDerivAt (fun τ => s * τ) s τ := by simpa using (hasDerivAt_id τ).const_mul s
    have hp : HasDerivAt (fun τ => coreMotion τ (s * τ) y)
        (frameField q s 0 (coreMotion τ (s * τ) y)) τ := by
      refine hasDerivAt_pi.2 fun i => ?_
      fin_cases i
      · simpa [coreMotion, frameField] using (hasDerivAt_id τ).const_add (y 0)
      · refine (((hs.cos).mul_const (y 1)).add ((hs.sin).mul_const (y 2))).congr_deriv ?_
        simp [coreMotion, frameField]
        ring
      · refine (((hs.sin).mul_const (y 1)).neg.add ((hs.cos).mul_const (y 2))).congr_deriv ?_
        simp [coreMotion, frameField]
        ring
    exact ((hF _).hasFDerivAt.comp_hasDerivAt τ hp).congr_deriv (h0 _)
  have := is_const_of_deriv_eq_zero (fun τ => (hd τ).differentiableAt) (fun τ => (hd τ).deriv) t 0
  simpa [coreMotion_zero] using this

/-- **Radial functions**: a periodic function constant along `e 0`, with irrational rotation,
depends on `σ` only. -/
theorem eq_radial_of_frameD_zero (hs : Irrational (s * ℓ / (2 * Real.pi))) (hF : Differentiable ℝ F)
    (hper : ∀ y, F (y + Pi.single 0 ℓ) = F y) (h0 : ∀ y, frameD q s 0 F y = 0) (y : Fin 3 → ℝ) :
    F y = F ![0, Real.sqrt (coreDistSq y), 0] := by
  let G : AddSubgroup ℝ :=
    { carrier := {θ | ∀ y, F (coreMotion 0 θ y) = F y}
      zero_mem' := fun y => by rw [coreMotion_zero]
      add_mem' := fun {θ θ'} h h' y => by
        rw [← add_zero (0 : ℝ), ← coreMotion_coreMotion, h, h']
      neg_mem' := fun {θ} h y => by
        rw [← h (coreMotion 0 (-θ) y), coreMotion_coreMotion, add_zero, add_neg_cancel,
          coreMotion_zero] }
  have hs' : s * ℓ ∈ G := fun y => by
    have h := apply_coreMotion_of_frameD_zero hF h0 ℓ y
    rw [show coreMotion ℓ (s * ℓ) y = coreMotion ℓ 0 (coreMotion 0 (s * ℓ) y) by
      rw [coreMotion_coreMotion, add_zero, zero_add], coreMotion_translation, hper] at h
    exact h
  have hpi : 2 * Real.pi ∈ G := fun y => by rw [coreMotion_two_pi]
  have hclosed : IsClosed (G : Set ℝ) := by
    show IsClosed {θ | ∀ y, F (coreMotion 0 θ y) = F y}
    rw [ofPred_forall]
    exact isClosed_iInter fun y =>
      isClosed_eq (hF.continuous.comp (by unfold coreMotion; fun_prop)) continuous_const
  have huniv : ∀ θ, θ ∈ G := fun θ => by
    have hd : Dense (G : Set ℝ) := (dense_addSubgroupClosure_pair_iff.2 hs).mono
      ((AddSubgroup.closure_le G).2 (by simp [insert_subset_iff, hs', hpi]))
    have := hd.closure_eq
    rw [hclosed.closure_eq] at this
    exact Set.eq_univ_iff_forall.1 this θ
  have hmove : F (coreMotion (-y 0) 0 y) = F y := by
    have h := huniv (s * y 0) (coreMotion (-y 0) (s * -y 0) y)
    rw [coreMotion_coreMotion, apply_coreMotion_of_frameD_zero hF h0] at h
    rwa [zero_add, show s * y 0 + s * -y 0 = 0 by ring] at h
  set z : ℂ := ⟨y 1, y 2⟩
  rw [← hmove, ← huniv z.arg (coreMotion (-y 0) 0 y), coreMotion_coreMotion]
  congr 1
  have hn : Real.sqrt (coreDistSq y) = ‖z‖ := by
    rw [Complex.norm_def, Complex.normSq_mk]
    congr 1
    unfold coreDistSq
    ring
  have hre : ‖z‖ * Real.cos z.arg = y 1 := Complex.norm_mul_cos_arg z
  have him : ‖z‖ * Real.sin z.arg = y 2 := Complex.norm_mul_sin_arg z
  clear_value z
  funext i
  fin_cases i
  · simp [coreMotion]
  · simp [coreMotion, hn]
    linear_combination ‖z‖ * Real.cos_sq_add_sin_sq z.arg - Real.cos z.arg * hre -
      Real.sin z.arg * him
  · simp [coreMotion]
    linear_combination Real.sin z.arg * hre - Real.cos z.arg * him

/-- Across the radius the second derivative is the first along it, divided by the radius. -/
theorem fderiv_fderiv_two_of_radial (hs : s ≠ 0) (hF : ContDiff ℝ 2 F)
    (hrad : ∀ y, F y = F ![0, Real.sqrt (coreDistSq y), 0]) (h0 : ∀ y, frameD q s 0 F y = 0)
    (t : ℝ) :
    t * fderiv ℝ (fderiv ℝ F) ![0, t, 0] (Pi.single 2 1) (Pi.single 2 1) =
      fderiv ℝ F ![0, t, 0] (Pi.single 1 1) := by
  have hFd : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hx : ∀ y, fderiv ℝ F y (Pi.single 0 1) = 0 := fun y => by
    have hline : HasDerivAt (fun τ : ℝ => F (y + τ • Pi.single 0 1))
        (fderiv ℝ F y (Pi.single 0 1)) 0 := by
      have h1 : HasDerivAt (fun τ : ℝ => y + τ • (Pi.single 0 1 : Fin 3 → ℝ))
          (Pi.single 0 1) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single 0 1 : Fin 3 → ℝ)).const_add y
      have := (hFd _).hasFDerivAt.comp_hasDerivAt 0 h1
      simpa [Function.comp_def] using this
    refine hline.unique ((hasDerivAt_const (0 : ℝ) (F y)).congr_of_eventuallyEq
      (.of_forall fun τ => ?_))
    show F (y + τ • Pi.single 0 1) = F y
    rw [hrad, hrad y]
    simp [coreDistSq]
  have hrel : ∀ y : Fin 3 → ℝ,
      y 2 * fderiv ℝ F y (Pi.single 1 1) - y 1 * fderiv ℝ F y (Pi.single 2 1) = 0 := fun y => by
    have h := h0 y
    have he : frameField q s 0 y = Pi.single 0 1 + (s * y 2) • (Pi.single 1 1 : Fin 3 → ℝ) -
        (s * y 1) • (Pi.single 2 1 : Fin 3 → ℝ) := by
      funext i
      fin_cases i <;> simp [frameField]
    rw [frameD, he, map_sub, map_add, map_smul, map_smul, hx, zero_add, smul_eq_mul,
      smul_eq_mul] at h
    refine mul_left_cancel₀ hs (by linarith)
  have hD : DifferentiableAt ℝ (fderiv ℝ F) (![0, t, 0] : Fin 3 → ℝ) :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) _
  have hdk : ∀ j, HasFDerivAt (fun y => fderiv ℝ F y (Pi.single j 1))
      ((ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1 : Fin 3 → ℝ)) ∘L
        fderiv ℝ (fderiv ℝ F) ![0, t, 0]) ![0, t, 0] := fun j =>
    (ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1 : Fin 3 → ℝ)).hasFDerivAt.comp _ hD.hasFDerivAt
  have h := (((hasFDerivAt_apply 2 _).mul (hdk 1)).sub
    ((hasFDerivAt_apply 1 _).mul (hdk 2))).unique
      ((hasFDerivAt_const (0 : ℝ) _).congr_of_eventuallyEq (.of_forall hrel))
  have := DFunLike.congr_fun h (Pi.single 2 1)
  simp at this
  linarith

end SeibergWitten.SolidTorus

end
