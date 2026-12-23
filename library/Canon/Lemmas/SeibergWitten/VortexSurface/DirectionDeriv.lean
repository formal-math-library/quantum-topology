/-
The derivatives of the direction of a moving field.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.FieldDeriv

/-!
# The direction of a moving field

Where a field has length one, its direction changes at most as fast as the field itself. This holds
for the covariant derivatives, and for the derivative in the time if the field moves. So the term of
the geometry in the linearised Seiberg-Witten equations is bounded by the derivatives of the field.

## Main results

* `SeibergWitten.VortexSurface.norm_fieldDeriv_le_of_smul`: **the derivatives of the direction.**
* `SeibergWitten.VortexSurface.norm_deriv_le_of_smul`: the same for a vector that moves.
-/

open Manifold SeibergWitten.LargeField Set Topology
open scoped ContDiff Matrix Quaternion

noncomputable section

namespace SeibergWitten

/-- The part of a vector that is orthogonal to the unit vector `v`. -/
private theorem norm_imQ_le {a v : Fin 3 → ℝ} (hv : v ⬝ᵥ a = 0) {m : ℝ} (hm : m ^ 2 = 1) (c : ℝ) :
    ‖imQ a‖ ≤ ‖imQ (m • a + c • v)‖ := by
  refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
  have h1 : (m • a + c • v) ⬝ᵥ (m • a + c • v) = a ⬝ᵥ a + c ^ 2 * (v ⬝ᵥ v) := by
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_comm a v, hv]
    linear_combination (a ⬝ᵥ a) * hm
  rw [norm_imQ_sq, norm_imQ_sq, h1]
  exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg c) (Finset.sum_nonneg fun _ _ =>
    mul_self_nonneg _))

private theorem exists_hasFDerivAt_dotProduct_self (w : Fin 3 → ℝ) : ∃ L : (Fin 3 → ℝ) →L[ℝ] ℝ,
    HasFDerivAt (fun w : Fin 3 → ℝ => w ⬝ᵥ w) L w ∧ ∀ a, L a = 2 * (w ⬝ᵥ a) := by
  refine ⟨_, HasFDerivAt.fun_sum fun k _ => (hasFDerivAt_apply k w).mul (hasFDerivAt_apply k w),
    fun a => ?_⟩
  simp [dotProduct, Fin.sum_univ_three]
  ring

namespace VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {m : Y → ℝ} {v : Y → Fin 3 → ℝ}
  {y : Y}

/-- Covariant derivatives depend on the field and on the frame near the point only. -/
theorem fieldDeriv_congr {e' : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ} {s : Set Y} (hs : IsOpen s)
    {v' : Y → Fin 3 → ℝ} (h : ∀ x ∈ s, v' x = v x ∧ ∀ k, e' k x = e k x) (hy : y ∈ s) (i : Fin 3) :
    fieldDeriv he' v' y i = fieldDeriv he v y i := by
  have hj : IsFrameIdentification e' e (OpenPartialHomeomorph.ofSet s hs) := by
    refine ⟨contMDiff_id.contMDiffOn, contMDiff_id.contMDiffOn, fun x hx k => ?_⟩
    change mfderiv (𝓡 3) (𝓡 3) id x (e' k x) = e k x
    rw [mfderiv_id]
    exact (h x hx).2 k
  have h1 (i j k : Fin 3) : structureFunction he' i j k y = structureFunction he i j k y :=
    hj.structureFunction_eq (he := he) hy i j k
  have h2 : v' =ᶠ[𝓝 y] v := (hs.eventually_mem hy).mono fun x hx => (h x hx).1
  simp only [fieldDeriv, frameLeviCivitaCoeff, h1, frameDeriv, h2.mfderiv_eq, (h y hy).1,
    (h y hy).2]
  rfl

/-- Covariant derivatives of multiples. -/
theorem fieldDeriv_smul (hm : MDifferentiableAt (𝓡 3) 𝓘(ℝ) m y)
    (hv : MDifferentiableAt (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) v y) (i : Fin 3) :
    fieldDeriv he (fun y => m y • v y) y i =
      m y • fieldDeriv he v y i + frameDeriv e i m y • v y := by
  rw [fieldDeriv, fieldDeriv, frameDeriv_fun_smul e i hm hv]
  funext k
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum]
  rw [add_right_comm]
  congr 2
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The derivatives of a unit field are orthogonal to it. -/
theorem dotProduct_fieldDeriv (hv : MDifferentiableAt (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) v y)
    (h : ∀ᶠ x in 𝓝 y, v x ⬝ᵥ v x = 1) (i : Fin 3) : v y ⬝ᵥ fieldDeriv he v y i = 0 := by
  obtain ⟨L, hL, hL'⟩ := exists_hasFDerivAt_dotProduct_self (v y)
  have h1 := (HasMFDerivAt.comp y hL.hasMFDerivAt hv.hasMFDerivAt).mfderiv
  have h2 : (fun w : Fin 3 → ℝ => w ⬝ᵥ w) ∘ v =ᶠ[𝓝 y] fun _ => 1 := h
  rw [h2.mfderiv_eq, mfderiv_const] at h1
  have h3 : v y ⬝ᵥ frameDeriv e i v y = 0 := by
    have h3 := congrArg (fun A : TangentSpace (𝓡 3) y →L[ℝ] ℝ => A (e i y)) h1
    have h4 : (0 : ℝ) = L (frameDeriv e i v y) := h3
    rw [hL'] at h4
    linarith
  have h4 (j k : Fin 3) : frameLeviCivitaCoeff he i j k y = -frameLeviCivitaCoeff he i k j y := by
    have h5 (i j k : Fin 3) := structureFunction_swap he i j k y
    simp only [frameLeviCivitaCoeff]
    linarith [h5 i j k, h5 i k j, h5 j k i]
  have h5 (j : Fin 3) : frameLeviCivitaCoeff he i j j y = 0 := by linarith [h4 j j]
  rw [fieldDeriv, dotProduct_add, h3, zero_add]
  simp only [dotProduct, Fin.sum_univ_three, h5, h4 1 0, h4 2 0, h4 2 1]
  ring

/-- **The direction of a field** changes at most as fast as the field, where this has length one. -/
theorem norm_fieldDeriv_le_of_smul {F : Y → Fin 3 → ℝ} (hm : MDifferentiableAt (𝓡 3) 𝓘(ℝ) m y)
    (hv : MDifferentiableAt (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) v y) (h : ∀ᶠ x in 𝓝 y, v x ⬝ᵥ v x = 1)
    (hF : F =ᶠ[𝓝 y] fun x => m x • v x) (h1 : F y ⬝ᵥ F y = 1) (i : Fin 3) :
    ‖imQ (fieldDeriv he v y i)‖ ≤ ‖imQ (fieldDeriv he F y i)‖ := by
  have h2 : fieldDeriv he F y i = fieldDeriv he (fun x => m x • v x) y i := by
    rw [fieldDeriv, fieldDeriv, frameDeriv, hF.mfderiv_eq, hF.self_of_nhds]
    rfl
  rw [h2, fieldDeriv_smul hm hv]
  refine norm_imQ_le (dotProduct_fieldDeriv hv h i) ?_ _
  rw [hF.self_of_nhds, smul_dotProduct, dotProduct_smul, h.self_of_nhds] at h1
  simpa [sq] using h1

/-- The direction of a vector that moves. -/
theorem norm_deriv_le_of_smul {v F : ℝ → Fin 3 → ℝ} {m : ℝ → ℝ} {t : ℝ}
    (hm : DifferentiableAt ℝ m t) (hv : DifferentiableAt ℝ v t)
    (h : ∀ᶠ s in 𝓝 t, v s ⬝ᵥ v s = 1) (hF : F =ᶠ[𝓝 t] fun s => m s • v s)
    (h1 : F t ⬝ᵥ F t = 1) : ‖imQ (deriv v t)‖ ≤ ‖imQ (deriv F t)‖ := by
  obtain ⟨L, hL, hL'⟩ := exists_hasFDerivAt_dotProduct_self (v t)
  have h2 := hL.comp_hasDerivAt t hv.hasDerivAt
  have h3 : (fun w : Fin 3 → ℝ => w ⬝ᵥ w) ∘ v =ᶠ[𝓝 t] fun _ => 1 := h
  have h4 := h2.deriv.symm.trans (h3.deriv_eq.trans (deriv_const t _))
  rw [hL'] at h4
  rw [hF.deriv_eq, deriv_fun_smul hm hv]
  refine norm_imQ_le (by linarith) ?_ _
  rw [hF.self_of_nhds, smul_dotProduct, dotProduct_smul, h.self_of_nhds] at h1
  simpa [sq] using h1

end VortexSurface

end SeibergWitten
