import Canon.Lemmas.QuantumGroup.SixJ.TaylorWoodward.ActionReal
import Canon.Lemmas.QuantumGroup.SixJ.TaylorWoodward.GaussianVolume
import Canon.Lemmas.QuantumGroup.SixJ.TaylorWoodward.Quadrant

/-!
# The Schläfli formula and the value at the saddle

Along the segment of Gram matrices the Gaussian volume `V` of the cone of a shape satisfies
`dV = -π ∑ a dθ`, hence the critical value is `i (∑ a θ + V / π)`.
-/

noncomputable section

open Matrix Tetrahedron Filter Topology

namespace QuantumGroup.SixJAsymptotic

variable {a : Fin 6 → ℝ}

/-- The renumbering of the vertices behind `edgeMove`. -/
def vertexMove : Fin 6 → Fin 4 → Fin 4 :=
  ![id, ![1, 2, 0, 3], ![1, 2, 0, 3] ∘ ![1, 2, 0, 3], ![1, 0, 3, 2], ![1, 2, 0, 3] ∘ ![1, 0, 3, 2],
    ![1, 2, 0, 3] ∘ ![1, 2, 0, 3] ∘ ![1, 0, 3, 2]]

theorem shapeGram_comp_edgeMove (a : Fin 6 → ℝ) (e : Fin 6) :
    shapeGram (a ∘ edgeMove e) = (shapeGram a).submatrix (vertexMove e) (vertexMove e) := by
  fin_cases e
  · exact ((shapeGram a).submatrix_id_id).symm
  · exact shapeGram_comp_edgeCycle a
  · show shapeGram ((a ∘ edgeCycle) ∘ edgeCycle) = _
    rw [shapeGram_comp_edgeCycle, shapeGram_comp_edgeCycle, submatrix_submatrix]
    rfl
  · exact shapeGram_comp_edgeSwap a
  · show shapeGram ((a ∘ edgeCycle) ∘ edgeSwap) = _
    rw [shapeGram_comp_edgeSwap, shapeGram_comp_edgeCycle, submatrix_submatrix]
    rfl
  · show shapeGram (((a ∘ edgeCycle) ∘ edgeCycle) ∘ edgeSwap) = _
    rw [shapeGram_comp_edgeSwap, shapeGram_comp_edgeCycle, shapeGram_comp_edgeCycle,
      submatrix_submatrix, submatrix_submatrix]
    rfl

theorem inv_shapeGram_comp_edgeMove (a : Fin 6 → ℝ) (e : Fin 6) (i j : Fin 4) :
    (shapeGram (a ∘ edgeMove e))⁻¹ i j = (shapeGram a)⁻¹ (vertexMove e i) (vertexMove e j) := by
  have hb : Function.Bijective (vertexMove e) := by revert e; decide
  rw [shapeGram_comp_edgeMove]
  exact congrFun (congrFun (inv_submatrix_equiv (shapeGram a) (Equiv.ofBijective _ hb)
    (Equiv.ofBijective _ hb)) i) j

theorem adjugate_shapeGram (a : Fin 6 → ℝ) :
    (shapeGram a).adjugate 0 3 = oppCofactor (fun i => Real.cos (2 * Real.pi * a i)) ∧
      (shapeGram a).adjugate 0 0 = oppFace a ∧
      (shapeGram a).adjugate 3 3 = faceGram (Real.cos (2 * Real.pi * a 0))
        (Real.cos (2 * Real.pi * a 1)) (Real.cos (2 * Real.pi * a 2)) := by
  simp only [adjugate_fin_succ_eq_det_submatrix, det_fin_three]
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [shapeGram, edgeGram, oppCofactor, oppFace, faceGram, Fin.succAbove] <;> ring

namespace IsShape

/-- The angle at the edge `0` from the inverse Gram matrix. -/
theorem edgeAngle_eq_inv (h : IsShape a) :
    edgeAngle a = Real.arccos ((shapeGram a)⁻¹ 0 3 /
      √((shapeGram a)⁻¹ 0 0 * (shapeGram a)⁻¹ 3 3)) ∧
    (shapeGram a)⁻¹ 0 0 * (shapeGram a)⁻¹ 3 3 - (shapeGram a)⁻¹ 0 3 ^ 2 =
      Real.sin (2 * Real.pi * a 0) ^ 2 / (shapeGram a).det := by
  have hd := h.det_pos
  obtain ⟨e1, e2, e3⟩ := adjugate_shapeGram a
  have hinv : ∀ i j, (shapeGram a)⁻¹ i j = (shapeGram a).adjugate i j / (shapeGram a).det :=
    fun i j => by rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
      div_eq_inv_mul]
  simp only [hinv, e1, e2, e3]
  constructor
  · rw [edgeAngle, div_mul_div_comm, Real.sqrt_div' _ (mul_self_nonneg _),
      Real.sqrt_mul_self hd.le, div_div_div_cancel_right₀ hd.ne']
  · have := oppCofactor_sq_add a
    field_simp
    linarith

theorem edgeAngle_move_eq (h : IsShape a) (e : Fin 6) :
    edgeAngle (a ∘ edgeMove e) = Real.arccos ((shapeGram a)⁻¹ (vertexMove e 0) (vertexMove e 3) /
      √((shapeGram a)⁻¹ (vertexMove e 0) (vertexMove e 0) *
        (shapeGram a)⁻¹ (vertexMove e 3) (vertexMove e 3))) ∧
    (shapeGram a)⁻¹ (vertexMove e 0) (vertexMove e 0) *
        (shapeGram a)⁻¹ (vertexMove e 3) (vertexMove e 3) -
      (shapeGram a)⁻¹ (vertexMove e 0) (vertexMove e 3) ^ 2 =
      Real.sin (2 * Real.pi * a e) ^ 2 / (shapeGram a).det := by
  have := (h.comp_edgeMove e).edgeAngle_eq_inv
  simpa only [inv_shapeGram_comp_edgeMove, det_shapeGram_comp_edgeMove, Function.comp_apply,
    edgeMove_zero] using this

theorem shapePath_eventually (h : IsShape a) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ∀ᶠ u in 𝓝 (0 : ℝ), IsShape (shapePath a (s + u)) ∧
      shapeGram (shapePath a (s + u)) = shapeGram (shapePath a s) + u • (shapeGram a - 1) := by
  have h1 : ∀ᶠ u in 𝓝 (0 : ℝ), ∀ i, -1 ≤ (s + u) * Real.cos (2 * Real.pi * a i) ∧
      (s + u) * Real.cos (2 * Real.pi * a i) ≤ 1 := eventually_all.2 fun i => by
    have hc : ContinuousAt (fun u => (s + u) * Real.cos (2 * Real.pi * a i)) 0 := by fun_prop
    obtain ⟨p, q⟩ := h.abs_mul_cos_lt_one hs i
    exact ((hc.eventually (eventually_gt_nhds (by simpa using p))).and
      (hc.eventually (eventually_lt_nhds (by simpa using q)))).mono fun u hu => ⟨hu.1.le, hu.2.le⟩
  have h2 : ∀ᶠ u in 𝓝 (0 : ℝ), IsShape (shapePath a (s + u)) :=
    ((continuous_shapePath a).comp (continuous_const_add s)).continuousAt.eventually_mem
      (isOpen_setOf_isShape.mem_nhds (by simpa using h.shapePath_mem hs))
  filter_upwards [h1, h2] with u hu hu2
  refine ⟨hu2, ?_⟩
  have hc : ∀ i, Real.cos (2 * Real.pi * shapePath a (s + u) i) =
      (s + u) * Real.cos (2 * Real.pi * a i) := fun i => by
    rw [shapePath, mul_div_cancel₀ _ Real.two_pi_pos.ne', Real.cos_arccos (hu i).1 (hu i).2]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [shapeGram, edgeGram, hc, cos_shapePath a hs] <;> ring

theorem isHermitian_shapeGram_sub_one (a : Fin 6 → ℝ) : (shapeGram a - 1).IsHermitian :=
  (edgeGram_isHermitian _).sub Matrix.isHermitian_one

/-- The derivative of an exterior angle along the segment. -/
theorem hasDerivAt_edgeAngle_move (h : IsShape a) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (e : Fin 6) :
    let H := (shapeGram (shapePath a s))⁻¹
    let H' := -(H * (shapeGram a - 1) * H)
    let k := vertexMove e 0
    let l := vertexMove e 3
    HasDerivAt (fun u => edgeAngle (shapePath a (s + u) ∘ edgeMove e))
      (-(√(shapeGram (shapePath a s)).det / Real.sin (2 * Real.pi * shapePath a s e) *
        (H' k l - H k l / 2 * (H' k k / H k k + H' l l / H l l)))) 0 := by
  intro H H' k l
  have hS := h.shapePath_mem hs
  have hd := hS.det_pos
  have hsin := hS.sin_two_pi_pos e
  have hkk : 0 < H k k := hS.posDef.inv.diag_pos
  have hll : 0 < H l l := hS.posDef.inv.diag_pos
  have hent := fun i j => hasDerivAt_inv_line hS.posDef (shapeGram a - 1) i j
  have hmin := (hS.edgeAngle_move_eq e).2
  have hP : 0 < H k k * H l l := mul_pos hkk hll
  have hsq : 1 - (H k l / √(H k k * H l l)) ^ 2 =
      Real.sin (2 * Real.pi * shapePath a s e) ^ 2 / (shapeGram (shapePath a s)).det /
        (H k k * H l l) := by
    rw [← hmin, div_pow, Real.sq_sqrt hP.le, sub_div, div_self hP.ne']
  have hlt : 0 < 1 - (H k l / √(H k k * H l l)) ^ 2 := by rw [hsq]; positivity
  have hne : H k l / √(H k k * H l l) ≠ -1 ∧ H k l / √(H k k * H l l) ≠ 1 :=
    ⟨fun hh => by simp [hh] at hlt, fun hh => by simp [hh] at hlt⟩
  have e0 : shapeGram (shapePath a s) + (0 : ℝ) • (shapeGram a - 1) = shapeGram (shapePath a s) := by
    simp
  have hx : HasDerivAt (fun u : ℝ => (shapeGram (shapePath a s) + u • (shapeGram a - 1))⁻¹ k l /
      √((shapeGram (shapePath a s) + u • (shapeGram a - 1))⁻¹ k k *
        (shapeGram (shapePath a s) + u • (shapeGram a - 1))⁻¹ l l))
      ((H' k l - H k l / 2 * (H' k k / H k k + H' l l / H l l)) / √(H k k * H l l)) 0 := by
    refine ((hent k l).div (((hent k k).fun_mul (hent l l)).sqrt ?_) ?_).congr_deriv ?_
    · rw [e0]; exact hP.ne'
    · rw [e0]; exact (Real.sqrt_pos.2 hP).ne'
    · simp only [e0]
      have hr : √(H k k * H l l) ≠ 0 := (Real.sqrt_pos.2 hP).ne'
      have hr2 : √(H k k * H l l) ^ 2 = H k k * H l l := Real.sq_sqrt hP.le
      have hk0 := hkk.ne'
      have hl0 := hll.ne'
      simp only [H', Matrix.neg_apply, H] at hr hr2 hk0 hl0 ⊢
      field_simp
      rw [hr2]
      ring
  have hcomp := HasDerivAt.comp (h := fun u : ℝ =>
      (shapeGram (shapePath a s) + u • (shapeGram a - 1))⁻¹ k l /
        √((shapeGram (shapePath a s) + u • (shapeGram a - 1))⁻¹ k k *
          (shapeGram (shapePath a s) + u • (shapeGram a - 1))⁻¹ l l)) (h₂ := Real.arccos) 0
    (Real.hasDerivAt_arccos (by rw [e0]; exact hne.1) (by rw [e0]; exact hne.2)) hx
  refine (hcomp.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [h.shapePath_eventually hs] with u hu
    simp only [Function.comp_def, ← hu.2]
    exact (hu.1.edgeAngle_move_eq e).1
  · rw [e0, hsq, Real.sqrt_div' _ hP.le, Real.sqrt_div' _ hd.le, Real.sqrt_sq hsin.le]
    field_simp

/-- The mass of a face of codimension two. -/
theorem orthantMass_face_face (h : IsShape a) (i : Fin 4) (k : Fin 3) :
    orthantMass (faceMatrix (faceMatrix (shapeGram a) i) k) =
      Real.arccos (shapeGram a (i.succAbove (k.succAbove 0)) (i.succAbove (k.succAbove 1))) /
        √(1 - shapeGram a (i.succAbove (k.succAbove 0)) (i.succAbove (k.succAbove 1)) ^ 2) := by
  have hd : ∀ m, shapeGram a m m = 1 := fun m => by fin_cases m <;> simp [shapeGram, edgeGram]
  exact orthantMass_two (faceMatrix_posDef (faceMatrix_posDef h.posDef i) k) (hd _) (hd _)

/-- **The Schläfli formula along the segment.** -/
theorem hasDerivAt_gaussVolume_shapePath (h : IsShape a) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (fun u => gaussVolume (shapeGram (shapePath a u)) / Real.pi +
        ∑ e, shapePath a u e * edgeAngle (shapePath a u ∘ edgeMove e))
      (∑ e, shapeVelocity a s e * edgeAngle (shapePath a s ∘ edgeMove e)) s := by
  have hS := h.shapePath_mem hs
  set M := shapeGram (shapePath a s) with hMdef
  set H := M⁻¹ with hHdef
  set H' := -(H * (shapeGram a - 1) * H) with hH'def
  have hV : HasDerivAt (fun u => gaussVolume (shapeGram (shapePath a (s + u))))
      (√M.det / 4 * ∑ i, ∑ k, orthantMass (faceMatrix (faceMatrix M i) k) *
        (H' i (i.succAbove k) - H' i i * H i (i.succAbove k) / H i i)) 0 := by
    refine ((hasDerivAt_gaussVolume hS.posDef (isHermitian_shapeGram_sub_one a)).congr_of_eventuallyEq
      ?_).congr_deriv ?_
    · filter_upwards [h.shapePath_eventually hs] with u hu
      rw [hu.2]
    · simp [H', H, M]
  have hl : ∀ e, Real.arccos (Real.cos (2 * Real.pi * shapePath a s e)) /
      √(1 - Real.cos (2 * Real.pi * shapePath a s e) ^ 2) =
      2 * Real.pi * shapePath a s e / Real.sin (2 * Real.pi * shapePath a s e) := fun e => by
    rw [Real.arccos_cos (by have := hS.pos e; positivity)
      (by nlinarith [Real.pi_pos, hS.lt_half e]), ← Real.sin_sq, Real.sqrt_sq (hS.sin_two_pi_pos e).le]
  have hH : ∀ i j, H i j = H j i := fun i j => by simpa using hS.posDef.inv.isHermitian.apply j i
  have hH's : ∀ i j, H' i j = H' j i := fun i j => by
    have ht : H'.IsHermitian := by
      have h1 := isHermitian_conjTranspose_mul_mul H (isHermitian_shapeGram_sub_one a)
      rw [hS.posDef.inv.isHermitian.eq] at h1
      exact h1.neg
    simpa using ht.apply j i
  have hJ : ∀ (i : Fin 4) (k : Fin 3), orthantMass (faceMatrix (faceMatrix M i) k) =
      (fun e => 2 * Real.pi * shapePath a s e / Real.sin (2 * Real.pi * shapePath a s e))
        (![![5, 4, 0], ![5, 3, 1], ![4, 3, 2], ![0, 1, 2]] i k) := fun i k => by
    simp only [← hl]
    rw [hS.orthantMass_face_face i k]
    fin_cases i <;> fin_cases k <;> rfl
  have hsum : √M.det / 4 * ∑ i : Fin 4, ∑ k : Fin 3, orthantMass (faceMatrix (faceMatrix M i) k) *
        (H' i (i.succAbove k) - H' i i * H i (i.succAbove k) / H i i) =
      Real.pi * ∑ e, shapePath a s e * (√M.det / Real.sin (2 * Real.pi * shapePath a s e) *
        (H' (vertexMove e 0) (vertexMove e 3) - H (vertexMove e 0) (vertexMove e 3) / 2 *
          (H' (vertexMove e 0) (vertexMove e 0) / H (vertexMove e 0) (vertexMove e 0) +
            H' (vertexMove e 3) (vertexMove e 3) / H (vertexMove e 3) (vertexMove e 3)))) := by
    simp only [hJ, Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_six]
    simp [Fin.succAbove, vertexMove, hH 1 0, hH 2 0, hH 3 0, hH 2 1, hH 3 1,
      hH 3 2, hH's 1 0, hH's 2 0, hH's 3 0, hH's 2 1, hH's 3 1, hH's 3 2]
    ring
  have hθ : ∀ e, HasDerivAt (fun u => edgeAngle (shapePath a (s + u) ∘ edgeMove e))
      (-(√M.det / Real.sin (2 * Real.pi * shapePath a s e) *
        (H' (vertexMove e 0) (vertexMove e 3) - H (vertexMove e 0) (vertexMove e 3) / 2 *
          (H' (vertexMove e 0) (vertexMove e 0) / H (vertexMove e 0) (vertexMove e 0) +
            H' (vertexMove e 3) (vertexMove e 3) / H (vertexMove e 3) (vertexMove e 3))))) 0 :=
    fun e => h.hasDerivAt_edgeAngle_move hs e
  have hp : ∀ e, HasDerivAt (fun u => shapePath a (s + u) e) (shapeVelocity a s e) 0 := fun e =>
    (show HasDerivAt (fun v => shapePath a v e) (shapeVelocity a s e) (s + 0) by
      rw [add_zero]; exact hasDerivAt_pi.1 (hasDerivAt_shapePath h hs) e).comp_const_add s 0
  have key : HasDerivAt (fun u => gaussVolume (shapeGram (shapePath a (s + u))) / Real.pi +
      ∑ e, shapePath a (s + u) e * edgeAngle (shapePath a (s + u) ∘ edgeMove e))
      (∑ e, shapeVelocity a s e * edgeAngle (shapePath a s ∘ edgeMove e)) 0 := by
    refine ((hV.div_const Real.pi).add (HasDerivAt.fun_sum fun e (_ : e ∈ Finset.univ) =>
      (hp e).fun_mul (hθ e))).congr_deriv ?_
    rw [hsum, mul_div_cancel_left₀ _ Real.pi_ne_zero, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ => by rw [add_zero]; ring
  rw [← sub_self s] at key
  simpa using key.comp_sub_const s s

end IsShape

end QuantumGroup.SixJAsymptotic
