import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.IdealGluing.Basic

/-!
# Cross ratios of the vertices of ideal tetrahedra

Four null vectors whose cross ratio is not real have independent null forms, and the sign of a
coordinate of a further null form is read off imaginary parts of cross ratios. The dihedral angle
at an edge is the absolute argument of the cross ratio along it.

## Main results

* `Canon.IdealTetrahedron.isIndependent_of_crossRatio`
* `Canon.IdealTetrahedron.coord_neg_of_crossRatio`
* `Canon.IdealGluing.angle_eq_abs_arg_crossRatio`
-/

noncomputable section

open Matrix
open scoped ComplexConjugate

namespace Canon.IdealTetrahedron

open IdealGluing (direction)

/-- The cross ratio of four vectors, seen from the first two. -/
def crossRatio (a b c d : Fin 2 → ℂ) : ℂ :=
  vecDet a c * vecDet b d / (vecDet b c * vecDet a d)

/-- The ratio of two directions along an edge is a positive multiple of the cross ratio. -/
theorem direction_div {a b c d : Fin 2 → ℂ} (hc : vecDet b c ≠ 0) (hd : vecDet b d ≠ 0) :
    direction a b c / direction a b d =
      ((Complex.normSq (vecDet b c) / Complex.normSq (vecDet b d) : ℝ) : ℂ) *
        crossRatio a b c d := by
  by_cases ha : vecDet a d = 0
  · simp [direction, crossRatio, ha]
  have hc' : conj (vecDet b c) ≠ 0 := by simpa using hc
  have hd' : conj (vecDet b d) ≠ 0 := by simpa using hd
  rw [direction, direction, crossRatio, Complex.ofReal_div,
    Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_conj_mul_self]
  field_simp

/-- The linear function on forms that gives the direction of a vector seen along an edge. -/
theorem sum_smul_direction (a b : Fin 2 → ℂ) (v : Fin 4 → Fin 2 → ℂ) (c : Fin 4 → ℝ) :
    ∑ k, (c k : ℂ) * direction a b (v k) =
      a 0 * conj (b 0) * nullSum v c 1 1 - a 0 * conj (b 1) * nullSum v c 1 0 -
        a 1 * conj (b 0) * nullSum v c 0 1 + a 1 * conj (b 1) * nullSum v c 0 0 := by
  simp only [nullSum_apply, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [direction, vecDet]
  ring

/-- Four vectors with a cross ratio that is not real have independent null forms. -/
theorem isIndependent_of_crossRatio {v : Fin 4 → Fin 2 → ℂ} (h₀₁ : vecDet (v 0) (v 1) ≠ 0)
    (h₁₂ : vecDet (v 1) (v 2) ≠ 0) (h₁₃ : vecDet (v 1) (v 3) ≠ 0)
    (h₀₃ : vecDet (v 0) (v 3) ≠ 0)
    (h : (crossRatio (v 0) (v 1) (v 2) (v 3)).im ≠ 0) : IsIndependent v := by
  refine Fintype.linearIndependent_iff.2 fun c hc => ?_
  change nullSum v c = 0 at hc
  have key : ∀ a b, ∑ k, (c k : ℂ) * direction a b (v k) = 0 := fun a b => by
    simp [sum_smul_direction, hc]
  have h10 : vecDet (v 1) (v 0) ≠ 0 := fun h => h₀₁ (by
    simp only [vecDet] at h ⊢
    linear_combination -h)
  have hD : direction (v 0) (v 1) (v 3) ≠ 0 := mul_ne_zero h₀₃ (by simpa using h₁₃)
  have e := key (v 0) (v 1)
  simp only [Fin.sum_univ_four, show direction (v 0) (v 1) (v 0) = 0 by simp [direction],
    show direction (v 0) (v 1) (v 1) = 0 by simp [direction], mul_zero, zero_add] at e
  have e' : (c 2 : ℂ) * (direction (v 0) (v 1) (v 2) / direction (v 0) (v 1) (v 3)) + c 3 = 0 := by
    field_simp
    linear_combination e
  rw [direction_div h₁₂ h₁₃] at e'
  have hi := congrArg Complex.im e'
  have hr := congrArg Complex.re e'
  simp [h, h₁₂, h₁₃] at hi
  simp [hi] at hr
  have e1 := key (v 1) (v 1)
  have e0 := key (v 0) (v 0)
  simp [Fin.sum_univ_four, direction, hi, hr, h10] at e1
  simp [Fin.sum_univ_four, direction, hi, hr, h₀₁] at e0
  intro k
  fin_cases k <;> assumption

/-- If a further vector and a vertex lie on different sides of the opposite face, the coordinate
of the null form of the former at the latter is negative. -/
theorem coord_neg_of_crossRatio {v : Fin 4 → Fin 2 → ℂ} (hv : IsIndependent v) {x : Fin 2 → ℂ}
    (τ : Equiv.Perm (Fin 4)) (hx : vecDet (v (τ 1)) x ≠ 0)
    (h : (crossRatio (v (τ 0)) (v (τ 1)) (v (τ 2)) (v (τ 3))).im *
      (crossRatio (v (τ 0)) (v (τ 1)) x (v (τ 3))).im < 0) :
    coord v (nullForm x) (τ 2) < 0 := by
  have hH : (nullForm x).IsHermitian := by
    ext a b
    simp [nullForm_apply, mul_comm]
  set c := coord v (nullForm x)
  have hn : nullSum v c = nullForm x := nullSum_coord hv hH
  have e := sum_smul_direction (v (τ 0)) (v (τ 1)) v c
  rw [hn, ← Equiv.sum_comp τ] at e
  simp [Fin.sum_univ_four, nullForm_apply] at e
  have h₁₂ := vecDet_ne_zero hv (τ.injective.ne (show (1 : Fin 4) ≠ 2 by decide))
  have h₁₃ := vecDet_ne_zero hv (τ.injective.ne (show (1 : Fin 4) ≠ 3 by decide))
  have h₀₃ := vecDet_ne_zero hv (τ.injective.ne (show (0 : Fin 4) ≠ 3 by decide))
  have hD : direction (v (τ 0)) (v (τ 1)) (v (τ 3)) ≠ 0 := mul_ne_zero h₀₃ (by simpa using h₁₃)
  have hs0 : direction (v (τ 0)) (v (τ 1)) (v (τ 0)) = 0 := by simp [direction]
  have hs1 : direction (v (τ 0)) (v (τ 1)) (v (τ 1)) = 0 := by simp [direction]
  have hxe : direction (v (τ 0)) (v (τ 1)) x =
      c (τ 2) * direction (v (τ 0)) (v (τ 1)) (v (τ 2)) +
        c (τ 3) * direction (v (τ 0)) (v (τ 1)) (v (τ 3)) := by
    simp [hs0, hs1] at e
    rw [e]
    simp [direction, vecDet]
    ring
  have e' := congrArg (fun z => (z / direction (v (τ 0)) (v (τ 1)) (v (τ 3))).im) hxe
  simp only [add_div, mul_div_assoc, div_self hD, mul_one, direction_div hx h₁₃,
    direction_div h₁₂ h₁₃] at e'
  simp only [Complex.add_im, Complex.ofReal_im, add_zero, Complex.im_ofReal_mul] at e'
  have p₁ := div_pos (Complex.normSq_pos.2 h₁₂) (Complex.normSq_pos.2 h₁₃)
  have p₂ := div_pos (Complex.normSq_pos.2 hx) (Complex.normSq_pos.2 h₁₃)
  set A := Complex.normSq (vecDet (v (τ 1)) (v (τ 2))) / Complex.normSq (vecDet (v (τ 1)) (v (τ 3)))
  set B := Complex.normSq (vecDet (v (τ 1)) x) / Complex.normSq (vecDet (v (τ 1)) (v (τ 3)))
  set X := (crossRatio (v (τ 0)) (v (τ 1)) (v (τ 2)) (v (τ 3))).im
  set Y := (crossRatio (v (τ 0)) (v (τ 1)) x (v (τ 3))).im
  by_contra hcon
  push Not at hcon
  have : 0 ≤ B * (X * Y) := by
    calc 0 ≤ c (τ 2) * A * (X * X) := mul_nonneg (mul_nonneg hcon p₁.le) (mul_self_nonneg X)
      _ = B * (X * Y) := by linear_combination -X * e'
  nlinarith

end Canon.IdealTetrahedron

namespace Canon.IdealGluing

open IdealTetrahedron

variable {ι : Type*} (D : IdealGluing ι)

/-- The dihedral angle at the edge of a flag is the absolute argument of the cross ratio. -/
theorem angle_eq_abs_arg_crossRatio (F : Flag ι)
    (hc : vecDet (D.vertex F.1 (F.2 1)) (D.vertex F.1 (F.2 2)) ≠ 0)
    (hd : vecDet (D.vertex F.1 (F.2 1)) (D.vertex F.1 (F.2 3)) ≠ 0) :
    D.angle F = |(crossRatio (D.vertex F.1 (F.2 0)) (D.vertex F.1 (F.2 1))
      (D.vertex F.1 (F.2 2)) (D.vertex F.1 (F.2 3))).arg| := by
  rw [angle, flagRatio, direction_div hc hd,
    Complex.arg_real_mul _ (div_pos (Complex.normSq_pos.2 hc) (Complex.normSq_pos.2 hd))]

end Canon.IdealGluing

end
