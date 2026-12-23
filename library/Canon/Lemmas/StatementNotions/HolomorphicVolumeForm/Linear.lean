import Mathlib.LinearAlgebra.Determinant
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Module.Alternating.Basic

/-!
# Complex linear alternating forms on `ℂ³`

* `StatementNotions.HolomorphicVolumeForm.eq_mul_det`: a real alternating form on `ℂ³` that is complex
  linear in its first argument is a multiple of the determinant.
* `StatementNotions.HolomorphicVolumeForm.sum_mul_det_eq_zero_iff`: the alternating sum of a real linear
  form and the determinant vanishes exactly for complex linear forms.
-/

open Function Complex

noncomputable section

namespace StatementNotions.HolomorphicVolumeForm

/-- A real alternating form on `ℂ³` that is complex linear in its first argument is complex linear
in each. -/
theorem map_update_I_smul {Φ : (Fin 3 → ℂ) [⋀^Fin 3]→L[ℝ] ℂ}
    (h : ∀ w : Fin 3 → Fin 3 → ℂ, Φ (update w 0 (I • w 0)) = I * Φ w) (i : Fin 3)
    (m : Fin 3 → Fin 3 → ℂ) (a : Fin 3 → ℂ) :
    Φ (update m i (I • a)) = I * Φ (update m i a) := by
  have h0 : ∀ m : Fin 3 → Fin 3 → ℂ, Φ (update m 0 (I • a)) = I * Φ (update m 0 a) := fun m => by
    simpa using h (update m 0 a)
  by_cases hi : i = 0
  · rw [hi, h0]
  · have hs : ∀ b, Φ (update m i b) = -Φ (update (m ∘ Equiv.swap 0 i) 0 b) := fun b => by
      have := Φ.toAlternatingMap.map_swap (update m i b) (Ne.symm hi)
      rw [update_comp_equiv, Equiv.symm_swap, Equiv.swap_apply_right] at this
      exact (neg_eq_iff_eq_neg.2 this).symm
    rw [hs, hs, h0, mul_neg]

/-- **A real alternating form on `ℂ³` that is complex linear in its first argument is a multiple of
the determinant.** -/
theorem eq_mul_det {Φ : (Fin 3 → ℂ) [⋀^Fin 3]→L[ℝ] ℂ}
    (h : ∀ w : Fin 3 → Fin 3 → ℂ, Φ (update w 0 (I • w 0)) = I * Φ w) (w : Fin 3 → Fin 3 → ℂ) :
    Φ w = Φ (Pi.basisFun ℂ (Fin 3)) * Matrix.det (Matrix.of w) := by
  let G : (Fin 3 → ℂ) [⋀^Fin 3]→ₗ[ℂ] ℂ :=
    { MultilinearMap.mk' (R := ℂ) (M₁ := fun _ : Fin 3 => Fin 3 → ℂ) (M₂ := ℂ) (fun w => Φ w)
        (fun m i a b => Φ.map_update_add m i a b) (fun m i c a => by
          have hc : c • a = c.re • a + c.im • (I • a) := funext fun k => by
            simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, real_smul]
            linear_combination (-a k) * re_add_im c
          rw [hc, Φ.map_update_add, Φ.map_update_smul, Φ.map_update_smul, map_update_I_smul h,
            smul_eq_mul, real_smul, real_smul]
          linear_combination Φ (update m i a) * re_add_im c) with
      map_eq_zero_of_eq' := fun v i j hv hij => Φ.map_eq_zero_of_eq v hv hij }
  have hG : ∀ w, G w = Φ w := fun _ => rfl
  have := DFunLike.congr_fun (AlternatingMap.eq_smul_basis_det (Pi.basisFun ℂ (Fin 3)) G) w
  rw [AlternatingMap.smul_apply, Pi.basisFun_det_apply] at this
  exact this

/-- A vector of `ℂ³` by the real and imaginary parts of its coordinates. -/
theorem eq_sum_re_im (a : Fin 3 → ℂ) : a = ∑ k, ((a k).re • (Pi.single k 1 : Fin 3 → ℂ) +
    (a k).im • I • (Pi.single k 1 : Fin 3 → ℂ)) := by
  funext j
  simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, real_smul]
  rw [Finset.sum_eq_single j (fun k _ hk => by simp [Ne.symm hk]) (by simp)]
  simp only [if_true, mul_one]
  exact (re_add_im (a j)).symm

/-- A real linear form on `ℂ³` that is complex linear on the coordinate vectors. -/
theorem eq_sum_mul {l : (Fin 3 → ℂ) →L[ℝ] ℂ}
    (h : ∀ k, l (I • (Pi.single k 1 : Fin 3 → ℂ)) = I * l (Pi.single k 1)) (a : Fin 3 → ℂ) :
    l a = ∑ k, a k * l (Pi.single k 1) := by
  conv_lhs => rw [eq_sum_re_im a]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_add, map_smul, map_smul, h, real_smul, real_smul]
  linear_combination l (Pi.single k 1) * re_add_im (a k)

/-- **The alternating sum of a real linear form and the determinant** on `ℂ³` vanishes exactly when
the form is complex linear. -/
theorem sum_mul_det_eq_zero_iff (l : (Fin 3 → ℂ) →L[ℝ] ℂ) :
    (∀ w : Fin 4 → Fin 3 → ℂ, ∑ i : Fin 4, (-1 : ℤ) ^ (i : ℕ) •
      (l (w i) * Matrix.det (Matrix.of (i.removeNth w))) = 0) ↔ ∀ a, l (I • a) = I * l a := by
  constructor
  · intro h
    have hk : ∀ k, l (I • (Pi.single k 1 : Fin 3 → ℂ)) = I * l (Pi.single k 1) := fun k => by
      have := h ![I • Pi.single k 1, Pi.single k 1, Pi.single (k + 1) 1, Pi.single (k + 2) 1]
      fin_cases k <;>
        simp [Fin.sum_univ_succ, Matrix.det_fin_three, Fin.removeNth, Fin.succAbove] at this ⊢ <;>
        linear_combination this
    intro a
    rw [eq_sum_mul hk, eq_sum_mul hk a, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [Pi.smul_apply, smul_eq_mul, mul_assoc]
  · intro h w
    have hw := fun i => eq_sum_mul (fun k => h (Pi.single k 1)) (w i)
    simp only [hw]
    simp [Fin.sum_univ_succ, Matrix.det_fin_three, Fin.removeNth, Fin.succAbove]
    ring

/-- A real linear form that commutes with `i` is complex linear. -/
theorem exists_restrictScalars_eq {l : (Fin 3 → ℂ) →L[ℝ] ℂ} (h : ∀ a, l (I • a) = I * l a) :
    ∃ g : (Fin 3 → ℂ) →L[ℂ] ℂ, g.restrictScalars ℝ = l :=
  ⟨{ toFun := l
     map_add' := map_add l
     map_smul' := fun c a => by
       rw [eq_sum_mul (fun k => h _), eq_sum_mul (fun k => h _) a, RingHom.id_apply, smul_eq_mul,
         Finset.mul_sum]
       exact Finset.sum_congr rfl fun k _ => by rw [Pi.smul_apply, smul_eq_mul, mul_assoc]
     cont := l.continuous }, rfl⟩

end StatementNotions.HolomorphicVolumeForm
