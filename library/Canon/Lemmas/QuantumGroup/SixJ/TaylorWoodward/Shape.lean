import Canon.Geometry.Tetrahedron
import Canon.Lemmas.QuantumGroup.SixJ.TaylorWoodward.Phase
import Mathlib.Analysis.Matrix.PosDef

/-!
# Shapes of spherical tetrahedra and their marks

Six numbers in `(0, 1/2)` with positive definite Gram matrix `edgeGram (2 π a)` satisfy the strict
triangle inequalities in every face and have face perimeters less than one, so that the four face
sums and the three sums over pairs of opposite edges, completed by `1`, form a `MarkConfig`.
-/

noncomputable section

open Real Tetrahedron Matrix Filter Topology

namespace QuantumGroup.SixJAsymptotic

variable {a : Fin 6 → ℝ}

/-- The face sums. -/
def markTau (a : Fin 6 → ℝ) : Fin 4 → ℝ :=
  ![a 0 + a 1 + a 2, a 0 + a 4 + a 5, a 3 + a 1 + a 5, a 3 + a 4 + a 2]

/-- The sums over two pairs of opposite edges, completed by `1`. -/
def markKappa (a : Fin 6 → ℝ) : Fin 4 → ℝ :=
  ![a 0 + a 1 + a 3 + a 4, a 0 + a 2 + a 3 + a 5, a 1 + a 2 + a 4 + a 5, 1]

/-- The Gram matrix of the shape. -/
def shapeGram (a : Fin 6 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ := edgeGram fun i => 2 * π * a i

/-- Edge lengths, in units of `2 π`, of a non-degenerate spherical tetrahedron. -/
structure IsShape (a : Fin 6 → ℝ) : Prop where
  pos : ∀ i, 0 < a i
  lt_half : ∀ i, a i < 1 / 2
  posDef : (shapeGram a).PosDef

/-- The Gram determinant of three unit vectors with inner products `x`, `y`, `z`. -/
def faceGram (x y z : ℝ) : ℝ := 1 - x ^ 2 - y ^ 2 - z ^ 2 + 2 * x * y * z

/-- The product formula for the Gram determinant of a spherical triangle. -/
theorem faceGram_cos (p q s : ℝ) :
    faceGram (cos (2 * π * p)) (cos (2 * π * q)) (cos (2 * π * s)) =
      4 * sin (π * (p + q + s)) * sin (π * (p + q - s)) *
        sin (π * (p - q + s)) * sin (π * (-p + q + s)) := by
  have h1 : cos (2 * π * s) - cos (2 * π * p + 2 * π * q) =
      2 * (sin (π * (p + q + s)) * sin (π * (p + q - s))) := by
    rw [cos_sub_cos, show π * (p + q + s) = (2 * π * s + (2 * π * p + 2 * π * q)) / 2 by ring,
      show π * (p + q - s) = -((2 * π * s - (2 * π * p + 2 * π * q)) / 2) by ring, sin_neg]
    ring
  have h2 : cos (2 * π * p - 2 * π * q) - cos (2 * π * s) =
      2 * (sin (π * (p - q + s)) * sin (π * (-p + q + s))) := by
    rw [cos_sub_cos, show π * (p - q + s) = (2 * π * p - 2 * π * q + 2 * π * s) / 2 by ring,
      show π * (-p + q + s) = -((2 * π * p - 2 * π * q - 2 * π * s) / 2) by ring, sin_neg]
    ring
  rw [cos_add] at h1
  rw [cos_sub] at h2
  have h3 := sin_sq_add_cos_sq (2 * π * p)
  have h4 := sin_sq_add_cos_sq (2 * π * q)
  rw [faceGram]
  linear_combination (cos (2 * π * p) * cos (2 * π * q) + sin (2 * π * p) * sin (2 * π * q) -
      cos (2 * π * s)) * h1 +
    2 * (sin (π * (p + q + s)) * sin (π * (p + q - s))) * h2 -
    sin (2 * π * q) ^ 2 * h3 - (1 - cos (2 * π * p) ^ 2) * h4

theorem shapeGram_submatrix_det (a : Fin 6 → ℝ) :
    ((shapeGram a).submatrix ![0, 1, 2] ![0, 1, 2]).det =
      faceGram (cos (2 * π * a 0)) (cos (2 * π * a 1)) (cos (2 * π * a 2)) := by
  rw [det_fin_three]
  simp [shapeGram, edgeGram, faceGram]
  ring

/-- The cyclic renumbering of the edges, induced by the vertices `0 → 1 → 2 → 0`. -/
def edgeCycle : Fin 6 → Fin 6 := ![1, 2, 0, 4, 5, 3]

/-- The renumbering of the edges induced by the vertices `0 ↔ 1`, `2 ↔ 3`. -/
def edgeSwap : Fin 6 → Fin 6 := ![3, 4, 2, 0, 1, 5]

/-- A renumbering of the vertices moves every edge to the edge `0`. -/
def edgeMove : Fin 6 → Fin 6 → Fin 6 :=
  ![id, edgeCycle, edgeCycle ∘ edgeCycle, edgeSwap, edgeCycle ∘ edgeSwap,
    edgeCycle ∘ edgeCycle ∘ edgeSwap]

theorem edgeMove_zero (e : Fin 6) : edgeMove e 0 = e := by
  fin_cases e <;> rfl

/-- What is kept by the two generators is kept by every move. -/
theorem edgeMove_induction {P : (Fin 6 → ℝ) → Prop} (hc : ∀ b, P b → P (b ∘ edgeCycle))
    (hs : ∀ b, P b → P (b ∘ edgeSwap)) (h : P a) (e : Fin 6) : P (a ∘ edgeMove e) := by
  fin_cases e
  exacts [h, hc _ h, hc _ (hc _ h), hs _ h, hs _ (hc _ h), hs _ (hc _ (hc _ h))]

theorem shapeGram_comp_edgeCycle (a : Fin 6 → ℝ) :
    shapeGram (a ∘ edgeCycle) = (shapeGram a).submatrix ![1, 2, 0, 3] ![1, 2, 0, 3] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shapeGram, edgeGram, edgeCycle]

theorem shapeGram_comp_edgeSwap (a : Fin 6 → ℝ) :
    shapeGram (a ∘ edgeSwap) = (shapeGram a).submatrix ![1, 0, 3, 2] ![1, 0, 3, 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shapeGram, edgeGram, edgeSwap]

theorem det_shapeGram_comp_edgeCycle (a : Fin 6 → ℝ) :
    (shapeGram (a ∘ edgeCycle)).det = (shapeGram a).det := by
  rw [shapeGram_comp_edgeCycle]
  exact det_submatrix_equiv_self (Equiv.ofBijective ![1, 2, 0, 3] (by decide)) _

theorem det_shapeGram_comp_edgeSwap (a : Fin 6 → ℝ) :
    (shapeGram (a ∘ edgeSwap)).det = (shapeGram a).det := by
  rw [shapeGram_comp_edgeSwap]
  exact det_submatrix_equiv_self (Equiv.ofBijective ![1, 0, 3, 2] (by decide)) _

theorem det_shapeGram_comp_edgeMove (a : Fin 6 → ℝ) (e : Fin 6) :
    (shapeGram (a ∘ edgeMove e)).det = (shapeGram a).det :=
  edgeMove_induction (P := fun b => (shapeGram b).det = (shapeGram a).det)
    (fun b h => (det_shapeGram_comp_edgeCycle b).trans h)
    (fun b h => (det_shapeGram_comp_edgeSwap b).trans h) rfl e

namespace IsShape

theorem comp_edgeCycle (h : IsShape a) : IsShape (a ∘ edgeCycle) :=
  ⟨fun _ => h.pos _, fun _ => h.lt_half _,
    shapeGram_comp_edgeCycle a ▸ h.posDef.submatrix (by decide)⟩

theorem comp_edgeSwap (h : IsShape a) : IsShape (a ∘ edgeSwap) :=
  ⟨fun _ => h.pos _, fun _ => h.lt_half _,
    shapeGram_comp_edgeSwap a ▸ h.posDef.submatrix (by decide)⟩

theorem comp_edgeMove (h : IsShape a) (e : Fin 6) : IsShape (a ∘ edgeMove e) :=
  edgeMove_induction (fun _ => comp_edgeCycle) (fun _ => comp_edgeSwap) h e

theorem det_pos (h : IsShape a) : 0 < (shapeGram a).det := h.posDef.det_pos

theorem faceGram_pos (h : IsShape a) :
    0 < faceGram (cos (2 * π * a 0)) (cos (2 * π * a 1)) (cos (2 * π * a 2)) :=
  shapeGram_submatrix_det a ▸ (h.posDef.submatrix (e := ![0, 1, 2]) (by decide)).det_pos

/-- The face of the edges `0, 1, 2`. -/
theorem face₀ (h : IsShape a) :
    a 0 + a 1 + a 2 < 1 ∧ 0 < a 0 + a 1 - a 2 ∧ 0 < a 0 - a 1 + a 2 ∧ 0 < -a 0 + a 1 + a 2 := by
  have hf := h.faceGram_pos
  rw [faceGram_cos] at hf
  have p0 := h.pos 0; have p1 := h.pos 1; have p2 := h.pos 2
  have l0 := h.lt_half 0; have l1 := h.lt_half 1; have l2 := h.lt_half 2
  have hs : ∀ x, 0 < x → x < 1 → 0 < sin (π * x) := fun x hx hx' =>
    sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [pi_pos])
  have hn : ∀ x, -1 ≤ x → x ≤ 0 → sin (π * x) ≤ 0 := fun x hx hx' =>
    sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith [pi_pos]) (by nlinarith [pi_pos])
  have key : 0 < a 0 + a 1 - a 2 ∧ 0 < a 0 - a 1 + a 2 ∧ 0 < -a 0 + a 1 + a 2 := by
    refine ⟨?_, ?_, ?_⟩ <;> by_contra hc <;> push Not at hc
    · have := mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (mul_nonneg (hs (a 0 + a 1 + a 2) (by linarith) (by linarith)).le
          (hs (a 0 - a 1 + a 2) (by linarith) (by linarith)).le)
          (hs (-a 0 + a 1 + a 2) (by linarith) (by linarith)).le)
        (hn (a 0 + a 1 - a 2) (by linarith) hc)
      linarith
    · have := mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (mul_nonneg (hs (a 0 + a 1 + a 2) (by linarith) (by linarith)).le
          (hs (a 0 + a 1 - a 2) (by linarith) (by linarith)).le)
          (hs (-a 0 + a 1 + a 2) (by linarith) (by linarith)).le)
        (hn (a 0 - a 1 + a 2) (by linarith) hc)
      linarith
    · have := mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (mul_nonneg (hs (a 0 + a 1 + a 2) (by linarith) (by linarith)).le
          (hs (a 0 + a 1 - a 2) (by linarith) (by linarith)).le)
          (hs (a 0 - a 1 + a 2) (by linarith) (by linarith)).le)
        (hn (-a 0 + a 1 + a 2) (by linarith) hc)
      linarith
  refine ⟨?_, key⟩
  by_contra hc
  push Not at hc
  have hu : sin (π * (a 0 + a 1 + a 2)) ≤ 0 := by
    have := sin_nonneg_of_nonneg_of_le_pi (x := π * (a 0 + a 1 + a 2) - π)
      (by nlinarith [pi_pos]) (by nlinarith [pi_pos])
    rw [sin_sub_pi] at this
    linarith
  have := mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (mul_nonneg (hs (a 0 + a 1 - a 2) key.1 (by linarith)).le
      (hs (a 0 - a 1 + a 2) key.2.1 (by linarith)).le)
      (hs (-a 0 + a 1 + a 2) key.2.2 (by linarith)).le) hu
  linarith

/-- The four faces. -/
theorem faces (h : IsShape a) :
    (a 0 + a 1 + a 2 < 1 ∧ a 0 + a 4 + a 5 < 1 ∧ a 3 + a 1 + a 5 < 1 ∧ a 3 + a 4 + a 2 < 1) ∧
      (0 < a 0 + a 1 - a 2 ∧ 0 < a 0 - a 1 + a 2 ∧ 0 < -a 0 + a 1 + a 2) ∧
      (0 < a 0 + a 4 - a 5 ∧ 0 < a 0 - a 4 + a 5 ∧ 0 < -a 0 + a 4 + a 5) ∧
      (0 < a 3 + a 1 - a 5 ∧ 0 < a 3 - a 1 + a 5 ∧ 0 < -a 3 + a 1 + a 5) ∧
      (0 < a 3 + a 4 - a 2 ∧ 0 < a 3 - a 4 + a 2 ∧ 0 < -a 3 + a 4 + a 2) := by
  have h0 := h.face₀
  have h1 := h.comp_edgeSwap.face₀
  have h2 := h.comp_edgeCycle.comp_edgeSwap.face₀
  have h3 := h.comp_edgeCycle.comp_edgeCycle.comp_edgeSwap.face₀
  simp only [Function.comp_apply, edgeSwap, edgeCycle, Matrix.cons_val] at h1 h2 h3
  obtain ⟨u0, v0⟩ := h0
  obtain ⟨u1, p1, q1, r1⟩ := h1
  obtain ⟨u2, p2, q2, r2⟩ := h2
  obtain ⟨u3, p3, q3, r3⟩ := h3
  refine ⟨⟨u0, ?_, ?_, u1⟩, v0, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, p1, q1, r1⟩ <;> linarith

/-- The marks of a shape. -/
def marks (h : IsShape a) : MarkConfig where
  τ := markTau a
  κ := markKappa a
  sum_eq := by simp [Fin.sum_univ_four, markTau, markKappa]; ring
  lt i j := by
    obtain ⟨⟨u0, u1, u2, u3⟩, ⟨p0, q0, r0⟩, ⟨p1, q1, r1⟩, ⟨p2, q2, r2⟩, ⟨p3, q3, r3⟩⟩ := h.faces
    fin_cases i <;> fin_cases j <;> simp [markTau, markKappa] <;> linarith
  lt_add_one i j := by
    have l0 := h.lt_half 0; have l1 := h.lt_half 1; have l2 := h.lt_half 2
    have l3 := h.lt_half 3; have l4 := h.lt_half 4; have l5 := h.lt_half 5
    have p0 := h.pos 0; have p1 := h.pos 1; have p2 := h.pos 2
    have p3 := h.pos 3; have p4 := h.pos 4; have p5 := h.pos 5
    fin_cases i <;> fin_cases j <;> simp [markTau, markKappa] <;> linarith

theorem markTau_pos (h : IsShape a) (i : Fin 4) : 0 < markTau a i ∧ markTau a i < 1 := by
  have := h.marks.lt i 3
  have p0 := h.pos 0; have p1 := h.pos 1; have p2 := h.pos 2
  have p3 := h.pos 3; have p4 := h.pos 4; have p5 := h.pos 5
  refine ⟨?_, by simpa [marks, markKappa] using this⟩
  fin_cases i <;> simp [markTau] <;> linarith

end IsShape

/-- Positive definiteness of a real matrix is an open condition among symmetric matrices. -/
theorem eventually_posDef {ι n : Type*} [Fintype n] {l : Filter ι} {M : ι → Matrix n n ℝ}
    {N : Matrix n n ℝ} (hN : N.PosDef) (hM : Tendsto M l (𝓝 N))
    (hs : ∀ i, (M i).IsHermitian) : ∀ᶠ i in l, (M i).PosDef := by
  have hK : IsCompact {x : n → ℝ | x ⬝ᵥ x = 1} := by
    refine Metric.isCompact_of_isClosed_isBounded
      (isClosed_eq (by unfold dotProduct; fun_prop) continuous_const)
      (isBounded_iff_forall_norm_le.2 ⟨1, fun x hx => (pi_norm_le_iff_of_nonneg zero_le_one).2
        fun i => ?_⟩)
    have : x i * x i ≤ x ⬝ᵥ x :=
      Finset.single_le_sum (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
    rw [Real.norm_eq_abs]
    nlinarith [Set.mem_ofPred.1 hx, abs_mul_abs_self (x i), abs_nonneg (x i)]
  have hev : ∀ᶠ A : Matrix n n ℝ in 𝓝 N, ∀ x ∈ {x : n → ℝ | x ⬝ᵥ x = 1}, 0 < x ⬝ᵥ A *ᵥ x :=
    hK.eventually_forall_of_forall_eventually fun x hx =>
      (by unfold dotProduct mulVec; fun_prop :
        Continuous fun p : Matrix n n ℝ × (n → ℝ) => p.2 ⬝ᵥ p.1 *ᵥ p.2).continuousAt.eventually
        (eventually_gt_nhds (by
          simpa using hN.dotProduct_mulVec_pos (x := x) fun h => by simp [h] at hx))
  filter_upwards [hM.eventually hev] with i hi
  refine posDef_iff_dotProduct_mulVec.2 ⟨hs i, fun x hx => ?_⟩
  have hp : 0 < x ⬝ᵥ x := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i))
    fun h => hx (dotProduct_self_eq_zero.1 h.symm)
  have hc := hi ((√(x ⬝ᵥ x))⁻¹ • x) (by
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
    field_simp
    rw [sq_sqrt hp.le])
  simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, ← mul_assoc] at hc
  rw [star_trivial]
  exact pos_of_mul_pos_right hc (mul_self_nonneg _)

theorem edgeGram_isHermitian (l : Fin 6 → ℝ) : (edgeGram l).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem continuous_shapeGram : Continuous shapeGram := by
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [shapeGram, edgeGram] <;> fun_prop

theorem isOpen_setOf_isShape : IsOpen {a : Fin 6 → ℝ | IsShape a} := by
  refine isOpen_iff_mem_nhds.2 fun a (ha : IsShape a) => ?_
  have h1 : ∀ᶠ b in 𝓝 a, ∀ i, 0 < b i ∧ b i < 1 / 2 := eventually_all.2 fun i =>
    ((continuous_apply i).continuousAt.eventually (eventually_gt_nhds (ha.pos i))).and
      ((continuous_apply i).continuousAt.eventually (eventually_lt_nhds (ha.lt_half i)))
  filter_upwards [h1, eventually_posDef ha.posDef (continuous_shapeGram.tendsto a)
    fun _ => edgeGram_isHermitian _] with b hb hb'
  exact ⟨fun i => (hb i).1, fun i => (hb i).2, hb'⟩

end QuantumGroup.SixJAsymptotic
