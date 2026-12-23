/-
Frames adapted to the boundary of a solid torus turn an odd number of times around a meridian.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.AdaptedData.Frame

/-!
# The turns of an adapted frame around a meridian

Around the boundary of a disc the frame of the polar angle and the radius makes one turn about
the normal of the disc, a loop of rotations which is not null homotopic.  So a frame on the solid
torus which on the boundary is that frame turned `l` times about the radius has `l` odd.

## Main definitions

* `SeibergWitten.Cylinder.normalQuat`: rotations about the first axis.

## Main results

* `SeibergWitten.Cylinder.eq_of_spinLift_disc`: a loop of rotations which extends over the plane
  lifts to a loop of unit quaternions.
* `SeibergWitten.Cylinder.exists_specialOrthogonal_eq`: smooth matrices of positive determinant
  are continuously deformed to rotations, fixed where they already are.
* `SeibergWitten.Cylinder.odd_of_meridian`: the number of turns is odd.
-/

open scoped Manifold ContDiff Quaternion Matrix
open Set Gauge Matrix

noncomputable section

namespace SeibergWitten.Cylinder

/-- A rotation by the angle `t` about the first axis, as a unit quaternion. -/
def normalQuat (t : ℝ) : ℍ[ℝ] := ⟨Real.cos (t / 2), Real.sin (t / 2), 0, 0⟩

@[simp] theorem re_normalQuat (t : ℝ) : (normalQuat t).re = Real.cos (t / 2) := rfl

@[simp] theorem imI_normalQuat (t : ℝ) : (normalQuat t).imI = Real.sin (t / 2) := rfl

@[simp] theorem imJ_normalQuat (t : ℝ) : (normalQuat t).imJ = 0 := rfl

@[simp] theorem imK_normalQuat (t : ℝ) : (normalQuat t).imK = 0 := rfl

theorem norm_normalQuat (t : ℝ) : ‖normalQuat t‖ = 1 :=
  norm_eq_one_of_normSq_eq_one (by
    rw [Quaternion.normSq_def']
    simp [normalQuat])

theorem rotationMatrix_normalQuat (t : ℝ) :
    rotationMatrix (normalQuat t) =
      !![1, 0, 0; 0, Real.cos t, -Real.sin t; 0, Real.sin t, Real.cos t] := by
  have hc : Real.cos t = Real.cos (t / 2) ^ 2 - Real.sin (t / 2) ^ 2 := by
    rw [← Real.cos_two_mul', mul_div_cancel₀ t two_ne_zero]
  have hs : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
    rw [← Real.sin_two_mul, mul_div_cancel₀ t two_ne_zero]
  have h1 := Real.sin_sq_add_cos_sq (t / 2)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotationMatrix, normalQuat, hc, hs] <;> linarith

theorem continuous_normalQuat : Continuous normalQuat := by
  have h : normalQuat = fun t => Real.cos (t / 2) • (⟨1, 0, 0, 0⟩ : ℍ[ℝ]) +
      Real.sin (t / 2) • ⟨0, 1, 0, 0⟩ := funext fun t => by ext <;> simp [normalQuat]
  rw [h]
  exact (((Real.continuous_cos.comp (continuous_id.div_const 2)).smul continuous_const).add
    ((Real.continuous_sin.comp (continuous_id.div_const 2)).smul continuous_const))

theorem normalQuat_add_two_pi (t : ℝ) : normalQuat (t + 2 * Real.pi) = -normalQuat t := by
  have h : (t + 2 * Real.pi) / 2 = t / 2 + Real.pi := by ring
  ext <;> simp [h, Real.cos_add_pi, Real.sin_add_pi]

/-- **A loop of rotations which extends over the plane lifts to a loop.** -/
theorem eq_of_spinLift_disc {B : ℂ → Matrix (Fin 3) (Fin 3) ℝ} (hB : Continuous B)
    (hB' : ∀ z, B z ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) {g : ℝ → ℍ[ℝ]}
    (hg : Continuous g) (hg1 : ∀ t, ‖g t‖ = 1)
    (h : ∀ t, B (Circle.exp t) = rotationMatrix (g t)) : g (2 * Real.pi) = g 0 := by
  obtain ⟨q, hq, hq1, hr⟩ := exists_continuous_spinLift hB hB'
  set p : ℝ → ℍ[ℝ] := fun t => q (Circle.exp t) with hp
  have hpm : ∀ t, g t = p t ∨ g t = -p t := fun t =>
    (rotationMatrix_eq_iff (hq1 _) (hg1 t)).1 ((hr _).trans (h t))
  let f : ℝ → ℝ := fun t => (g t * star (p t)).re
  have hf : Continuous f := Quaternion.continuous_re.comp
    (hg.mul (continuous_star.comp (hq.comp (by fun_prop))))
  have hone : ∀ t, p t * star (p t) = 1 := fun t => by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hq1]
    simp
  have hval : ∀ t, (g t = p t ∧ f t = 1) ∨ (g t = -p t ∧ f t = -1) := fun t => by
    rcases hpm t with hh | hh
    · exact Or.inl ⟨hh, by simp only [f, hh, hone, Quaternion.re_one]⟩
    · exact Or.inr ⟨hh, by simp only [f, hh, neg_mul, hone, Quaternion.re_neg, Quaternion.re_one]⟩
  have hper : p (2 * Real.pi) = p 0 := by simp [hp]
  have hne : ∀ t, f t ≠ 0 := fun t => by
    rcases hval t with ⟨-, hh⟩ | ⟨-, hh⟩ <;> simp [hh]
  have hsame : ¬ (f 0 < 0 ∧ 0 < f (2 * Real.pi) ∨ f (2 * Real.pi) < 0 ∧ 0 < f 0) := by
    rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
    · obtain ⟨s, hs⟩ := mem_range_of_exists_le_of_exists_ge hf ⟨0, h0.le⟩ ⟨_, h1.le⟩
      exact hne s hs
    · obtain ⟨s, hs⟩ := mem_range_of_exists_le_of_exists_ge hf ⟨_, h0.le⟩ ⟨0, h1.le⟩
      exact hne s hs
  rcases hval 0 with ⟨h0, h0'⟩ | ⟨h0, h0'⟩ <;>
    rcases hval (2 * Real.pi) with ⟨h1, h1'⟩ | ⟨h1, h1'⟩
  · rw [h0, h1, hper]
  · exact absurd (Or.inr ⟨by rw [h1']; norm_num, by rw [h0']; norm_num⟩) hsame
  · exact absurd (Or.inl ⟨by rw [h0']; norm_num, by rw [h1']; norm_num⟩) hsame
  · rw [h0, h1, hper]

/-- **Smooth matrices of positive determinant are continuously replaced by rotations**, equal to
them where they are rotations. -/
theorem exists_specialOrthogonal_eq {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {A : P → Matrix (Fin 3) (Fin 3) ℝ} (hA : ∀ i j, ContDiff ℝ ∞ fun z => A z i j)
    (hdet : ∀ z, 0 < (A z).det) :
    ∃ B : P → Matrix (Fin 3) (Fin 3) ℝ, Continuous B ∧
      (∀ z, B z ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) ∧
      ∀ z, A z ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ → B z = A z := by
  have hrow : ∀ z, A z 0 ⬝ᵥ (A z 1 ⨯₃ A z 2) = (A z).det := fun z => by
    rw [triple_product_eq_det]
    congr 1
    ext i j
    fin_cases i <;> rfl
  obtain ⟨o, ho, hon, hcr, htri, hpos, hdo⟩ := Manifold.exists_contMDiff_orthonormal_triangular
    𝓘(ℝ, P) (a := fun i z => A z i)
    (fun i => (contDiff_pi.2 (hA i)).contMDiff) fun z => (hrow z).symm ▸ hdet z
  refine ⟨fun z => Matrix.of fun i => o i z, continuous_matrix fun i j =>
    (continuous_apply j).comp (ho i).continuous, fun z => ?_, fun z hz => ?_⟩
  · refine Matrix.mem_specialOrthogonalGroup_iff.2
      ⟨(Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).2 ?_, ?_⟩
    · ext i j
      rw [Matrix.mul_apply, Matrix.one_apply]
      exact hon z i j
    · rw [← hdo z, triple_product_eq_det]
      congr 1
      ext i j
      fin_cases i <;> rfl
  · obtain ⟨hO, -⟩ := Matrix.mem_specialOrthogonalGroup_iff.1 hz
    have hAA : ∀ i j, A z i ⬝ᵥ A z j = if i = j then 1 else 0 := fun i j => by
      have h := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).1 hO) i) j
      rw [Matrix.mul_apply, Matrix.one_apply] at h
      exact h
    have hsum : ∀ i, A z i = ∑ j, (o j z ⬝ᵥ A z i) • o j z := fun i =>
      (Manifold.sum_dotProduct_smul_of_orthonormal (hon z) (A z i)).symm
    have hcoef : ∀ i, o i z = A z i := by
      have h01 := htri z 0 1 (by decide)
      have h02 := htri z 0 2 (by decide)
      have h12 := htri z 1 2 (by decide)
      have e0 : A z 0 = (o 0 z ⬝ᵥ A z 0) • o 0 z := by
        conv_lhs => rw [hsum 0, Fin.sum_univ_three, h01, h02, zero_smul, zero_smul, add_zero,
          add_zero]
      have one : ∀ {i : Fin 3} {c : ℝ} {k : Fin 3}, A z i = c • o k z → 0 < c → o k z = A z i :=
          fun {i c k} he hc => by
        have h := hAA i i
        rw [he, smul_dotProduct, dotProduct_smul, hon z k k, if_pos rfl, if_pos rfl] at h
        have : c = 1 := by
          simp only [smul_eq_mul, mul_one] at h
          nlinarith
        rw [he, this, one_smul]
      have q0 : o 0 z = A z 0 := one e0 (hpos z 0)
      have h10 : o 0 z ⬝ᵥ A z 1 = 0 := by rw [q0, hAA, if_neg (by decide)]
      have e1 : A z 1 = (o 1 z ⬝ᵥ A z 1) • o 1 z := by
        conv_lhs => rw [hsum 1, Fin.sum_univ_three, h10, h12, zero_smul, zero_smul, add_zero,
          zero_add]
      have q1 : o 1 z = A z 1 := one e1 (hpos z 1)
      have h20 : o 0 z ⬝ᵥ A z 2 = 0 := by rw [q0, hAA, if_neg (by decide)]
      have h21 : o 1 z ⬝ᵥ A z 2 = 0 := by rw [q1, hAA, if_neg (by decide)]
      have e2 : A z 2 = (o 2 z ⬝ᵥ A z 2) • o 2 z := by
        conv_lhs => rw [hsum 2, Fin.sum_univ_three, h20, h21, zero_smul, zero_smul, zero_add,
          zero_add]
      have q2 : o 2 z = A z 2 := one e2 (hpos z 2)
      intro i
      fin_cases i
      exacts [q0, q1, q2]
    ext i j
    exact congrFun (hcoef i) j

/-- **The turns around a meridian are odd.**  A smooth field of matrices of positive determinant
on the plane which on the unit circle is the frame of the normal, the angle and the inward radius
turned `l` times about the last has `l` odd. -/
theorem odd_of_meridian {A : ℂ → Matrix (Fin 3) (Fin 3) ℝ}
    (hA : ∀ i j, ContDiff ℝ ∞ fun z => A z i j) (hdet : ∀ z, 0 < (A z).det) {l : ℤ} {a : ℝ}
    (h : ∀ t : ℝ, A (Circle.exp t) =
      rotationMatrix (normalQuat (t + Real.pi / 2)) * axisRotation (l * t + a)) : Odd l := by
  obtain ⟨B, hB, hB', hBA⟩ := exists_specialOrthogonal_eq hA hdet
  let g : ℝ → ℍ[ℝ] := fun t => normalQuat (t + Real.pi / 2) * axisQuat (l * t + a)
  have haq : Continuous axisQuat := by
    have h : axisQuat = fun t => Real.cos (t / 2) • (⟨1, 0, 0, 0⟩ : ℍ[ℝ]) +
        Real.sin (t / 2) • ⟨0, 0, 0, 1⟩ := funext fun t => by ext <;> simp [axisQuat]
    rw [h]
    exact (((Real.continuous_cos.comp (continuous_id.div_const 2)).smul continuous_const).add
      ((Real.continuous_sin.comp (continuous_id.div_const 2)).smul continuous_const))
  have hg : Continuous g :=
    (continuous_normalQuat.comp (by fun_prop)).mul (haq.comp (by fun_prop))
  have hg1 : ∀ t, ‖g t‖ = 1 := fun t => by
    rw [norm_mul, norm_normalQuat, norm_axisQuat, one_mul]
  have hgB : ∀ t, B (Circle.exp t) = rotationMatrix (g t) := fun t => by
    have e : A (Circle.exp t) = rotationMatrix (g t) := by
      rw [h t, rotationMatrix_mul]
      rfl
    rw [hBA _ (e ▸ rotationMatrix_mem_specialOrthogonalGroup (hg1 t)), e]
  have h2 := eq_of_spinLift_disc hB hB' hg hg1 hgB
  by_contra hl
  rw [Int.not_odd_iff_even] at hl
  have e : g (2 * Real.pi) = -g 0 := by
    simp only [g]
    rw [show 2 * Real.pi + Real.pi / 2 = 0 + Real.pi / 2 + 2 * Real.pi by ring,
      normalQuat_add_two_pi, show (l : ℝ) * (2 * Real.pi) + a = (l : ℝ) * 0 + a + l * (2 * Real.pi)
        by ring, axisQuat_add _ (l * (2 * Real.pi)), axisQuat_int_mul_two_pi, hl.neg_one_zpow]
    simp
  rw [e] at h2
  have h0 : g 0 = 0 := by
    have h3 : (2 : ℝ) • g 0 = 0 := by
      rw [two_smul]
      exact neg_eq_iff_add_eq_zero.1 h2
    exact (smul_eq_zero.1 h3).resolve_left two_ne_zero
  exact zero_ne_one ((norm_zero (E := ℍ[ℝ])).symm.trans (h0 ▸ hg1 0))

end SeibergWitten.Cylinder

end
