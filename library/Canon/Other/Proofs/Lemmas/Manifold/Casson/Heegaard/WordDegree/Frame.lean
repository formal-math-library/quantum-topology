import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.WordDegree.Quaternion

/-!
# The sign of a determinant in quaternion frames

At a tuple `x` of unit quaternions the vectors `xⱼ` and `xⱼ e`, `e` a unit `i`, `j` or `k`, are a
positively oriented basis of the tuples of quaternions. A linear map taking the radial vectors
at `x` to those at `y` and tangent vectors by a matrix `M` has the sign of `det M`.

## Main results

* `Canon.CassonHeegaard.sign_det_of_frames`
-/

noncomputable section

open Matrix Quaternion
open scoped Quaternion

namespace Canon.CassonHeegaard

variable {ι : Type*}

/-- Tuples of quaternions as their real parts and their imaginary coordinates. -/
def splitCoords : (ι → ℍ[ℝ]) ≃ₗ[ℝ] (ι → ℝ) × (ι × Fin 3 → ℝ) where
  toFun v := (fun i => (v i).re, fun p => imCoords (v p.1) p.2)
  invFun a i := (a.1 i : ℍ[ℝ]) + imQuaternion fun l => a.2 (i, l)
  map_add' v w := Prod.ext (funext fun _ => rfl) (funext fun p => by simp)
  map_smul' c v := Prod.ext (funext fun _ => rfl) (funext fun p => by simp)
  left_inv v := funext fun i => re_add_imQuaternion (v i)
  right_inv a := Prod.ext (funext fun i => by simp)
    (funext fun p => by rcases p with ⟨i, l⟩; fin_cases l <;> simp [imCoords])

/-- Left multiplication in each member. -/
def mulLeftEach (x : ι → ℍ[ℝ]) : (ι → ℍ[ℝ]) →ₗ[ℝ] (ι → ℍ[ℝ]) :=
  LinearMap.pi fun j => LinearMap.mulLeft ℝ (x j) ∘ₗ LinearMap.proj j

theorem det_mulLeftEach_pos [Fintype ι] {x : ι → ℍ[ℝ]} (hx : ∀ j, ‖x j‖ = 1) :
    0 < LinearMap.det (mulLeftEach x) := by
  rw [mulLeftEach, LinearMap.det_pi]
  exact Finset.prod_pos fun j _ => det_mulLeft_pos (hx j)

variable [Fintype ι] [DecidableEq ι]

theorem sign_det_of_frames (T : (ι → ℍ[ℝ]) →ₗ[ℝ] (ι → ℍ[ℝ])) {x y : ι → ℍ[ℝ]}
    (hx : ∀ j, ‖x j‖ = 1) (hy : ∀ j, ‖y j‖ = 1) (M : Matrix (ι × Fin 3) (ι × Fin 3) ℝ)
    (hrad : ∀ j, T (Pi.single j (x j)) = Pi.single j (y j))
    (htan : ∀ j l, T (Pi.single j (x j * imQuaternion (Pi.single l 1))) =
      fun i => y i * imQuaternion fun m => M (i, m) (j, l)) :
    SignType.sign (LinearMap.det T) = SignType.sign M.det := by
  set S : (ι → ℍ[ℝ]) →ₗ[ℝ] (ι → ℍ[ℝ]) :=
    (splitCoords (ι := ι)).symm.toLinearMap ∘ₗ
      LinearMap.prodMap LinearMap.id (Matrix.toLin' M) ∘ₗ splitCoords.toLinearMap with hS
  have hTS : T ∘ₗ mulLeftEach x = mulLeftEach y ∘ₗ S := by
    refine LinearMap.pi_ext fun j q => ?_
    have hq : q = q.re • (1 : ℍ[ℝ]) + ∑ l, imCoords q l • imQuaternion (Pi.single l 1) := by
      have e : ∑ l, imCoords q l • imQuaternion (Pi.single l 1) = imQuaternion (imCoords q) := by
        conv_rhs => rw [← Finset.univ_sum_single (imCoords q), map_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
      rw [e, ← Algebra.algebraMap_eq_smul_one]
      exact (re_add_imQuaternion q).symm
    rw [hq, Pi.single_add, map_add, map_add, Pi.single_smul, map_smul, map_smul]
    congr 1
    · congr 1
      have e1 : mulLeftEach x (Pi.single j 1) = Pi.single j (x j) := funext fun i => by
        rcases eq_or_ne i j with rfl | h <;> simp [mulLeftEach, *]
      have e2 : S (Pi.single j 1) = Pi.single j 1 := funext fun i => by
        have h0 : (fun p : ι × Fin 3 => imCoords ((Pi.single j (1 : ℍ[ℝ]) : ι →
          ℍ[ℝ]) p.1) p.2) = 0 :=
          funext fun p => by
            rcases eq_or_ne p.1 j with h | h <;> rcases p with ⟨i, l⟩ <;>
              fin_cases l <;> simp_all [imCoords]
        rcases eq_or_ne i j with rfl | h
        · simp [hS, splitCoords, h0, ← Pi.zero_def]
        · simp [hS, splitCoords, h0, h, ← Pi.zero_def]
      rw [LinearMap.comp_apply, LinearMap.comp_apply, e1, hrad, e2]
      funext i
      rcases eq_or_ne i j with rfl | h <;> simp [mulLeftEach, *]
    · rw [← LinearMap.single_apply ℝ (fun _ : ι => ℍ[ℝ]), map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_smul, map_smul, map_smul]
      congr 1
      have e1 : mulLeftEach x (Pi.single j (imQuaternion (Pi.single l 1))) =
          Pi.single j (x j * imQuaternion (Pi.single l 1)) := funext fun i => by
        rcases eq_or_ne i j with rfl | h <;> simp [mulLeftEach, *]
      have e2 : splitCoords (Pi.single j (imQuaternion (Pi.single l (1 : ℝ)))) =
          (0, Pi.single (j, l) 1) := by
        refine Prod.ext (funext fun i => ?_) (funext fun p => ?_)
        · rcases eq_or_ne i j with rfl | h <;> simp [splitCoords, *]
        · rcases p with ⟨i, m⟩
          rcases eq_or_ne i j with rfl | h
          · simp [splitCoords, imCoords_imQuaternion, Pi.single_apply]
          · simp [splitCoords, h]
      rw [LinearMap.single_apply, LinearMap.comp_apply, LinearMap.comp_apply, e1, htan, hS]
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, e2]
      funext i
      simp [mulLeftEach, splitCoords, Matrix.col_def]
  have hdetS : LinearMap.det S = M.det := by
    rw [hS]
    exact (LinearMap.det_conj _ (splitCoords (ι := ι)).symm).trans
      (by rw [LinearMap.det_prodMap, LinearMap.det_id, LinearMap.det_toLin', one_mul])
  have h := congrArg (fun f => SignType.sign (LinearMap.det f)) hTS
  simp only [LinearMap.det_comp, sign_mul, sign_pos (det_mulLeftEach_pos hx),
    sign_pos (det_mulLeftEach_pos hy), one_mul, mul_one, hdetS] at h
  exact h

end Canon.CassonHeegaard

end
