/-
Quasiconvexity of finitely generated subgroups of groups of the hyperbolic plane.
-/
import Canon.Lemmas.LowDimensionalTopology.Lerf.ScottSwarup.AxisPeriod
import Canon.Lemmas.LowDimensionalTopology.Lerf.ScottSwarup.Core.Quasiconvex
import Mathlib.Analysis.Complex.UpperHalfPlane.ProperAction

/-!
# Segments between orbit points of a finitely generated subgroup

For a group of isometries of the hyperbolic plane given by matrices of determinant one, in which
every nontrivial element has an axis, the segments between the orbit points of a finitely
generated subgroup stay near the orbit of the subgroup.

## Main results

* `LowDimensionalTopology.Lerf.mem_segment_of_dist_add`: geodesic segments are straight in the model.
* `LowDimensionalTopology.Lerf.two_lt_abs_trace_of_isAxis`: a matrix with an axis is hyperbolic.
* `LowDimensionalTopology.Lerf.exists_dist_orbit_le_of_between`: the quasiconvexity.
-/

open Set Filter Topology Matrix
open scoped MatrixGroups UpperHalfPlane

noncomputable section

namespace LowDimensionalTopology.Lerf

/-- The hyperbolic cosine of the distance in the coordinates of the model. -/
theorem cosh_dist_parabolaPoint (z w : ℍ) :
    Real.cosh (dist z w) = ((parabolaPoint z).2 + (parabolaPoint w).2 -
      2 * (parabolaPoint z).1 * (parabolaPoint w).1) / (2 * z.im * w.im) := by
  have hd : dist (z : ℂ) w ^ 2 = (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2 := by
    rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply]
    simp [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]; ring
  rw [UpperHalfPlane.cosh_dist, hd]
  simp only [parabolaPoint]
  have := z.im_pos.ne'
  have := w.im_pos.ne'
  field_simp
  ring

/-- In the plane of signature `(1, 2)`, a vector whose products with two timelike unit vectors and
with itself are those of a combination of the two is that combination. -/
theorem combination_of_products {α β C c d : ℝ} {x a b : ℝ × ℝ × ℝ}
    (hxx : x.2.2 * x.1 - x.2.1 ^ 2 = 1) (haa : a.2.2 * a.1 - a.2.1 ^ 2 = 1)
    (hbb : b.2.2 * b.1 - b.2.1 ^ 2 = 1) (ha0 : 0 < a.1)
    (hxa : x.2.2 * a.1 + x.1 * a.2.2 - 2 * x.2.1 * a.2.1 = 2 * c)
    (hxb : x.2.2 * b.1 + x.1 * b.2.2 - 2 * x.2.1 * b.2.1 = 2 * d)
    (hab : a.2.2 * b.1 + a.1 * b.2.2 - 2 * a.2.1 * b.2.1 = 2 * C)
    (i1 : c = α + β * C) (i2 : d = α * C + β) (i3 : α * c + β * d = 1) :
    x.1 = α * a.1 + β * b.1 ∧ x.2.1 = α * a.2.1 + β * b.2.1 ∧ x.2.2 = α * a.2.2 + β * b.2.2 := by
  obtain ⟨x0, x1, x2⟩ := x
  obtain ⟨a0, a1, a2⟩ := a
  obtain ⟨b0, b1, b2⟩ := b
  dsimp only at *
  obtain ⟨e0, he0⟩ : ∃ e, e = x0 - α * a0 - β * b0 := ⟨_, rfl⟩
  obtain ⟨e1, he1⟩ : ∃ e, e = x1 - α * a1 - β * b1 := ⟨_, rfl⟩
  obtain ⟨e2, he2⟩ : ∃ e, e = x2 - α * a2 - β * b2 := ⟨_, rfl⟩
  have pa : e2 * a0 + e0 * a2 - 2 * e1 * a1 = 0 := by
    rw [he0, he1, he2]
    linear_combination hxa - 2 * α * haa - β * hab + 2 * i1
  have hnull : e2 * e0 - e1 ^ 2 = 0 := by
    rw [he0, he1, he2]
    linear_combination hxx + α ^ 2 * haa + β ^ 2 * hbb - α * hxa - β * hxb + α * β * hab -
      i3 - (α * i1 + β * i2)
  have h2 : (e1 * a0 - e0 * a1) ^ 2 + e0 ^ 2 = 0 := by
    linear_combination e0 * a0 * pa - a0 ^ 2 * hnull - e0 ^ 2 * haa
  have h0 : e0 = 0 := by nlinarith [sq_nonneg (e1 * a0 - e0 * a1), sq_nonneg e0]
  have h1 : e1 = 0 := by
    rw [h0] at h2
    have : e1 * a0 = 0 := by nlinarith
    exact (mul_eq_zero.1 this).resolve_right ha0.ne'
  have h2' : e2 = 0 := by
    rw [h0, h1] at pa
    exact (mul_eq_zero.1 (show e2 * a0 = 0 by linarith)).resolve_right ha0.ne'
  exact ⟨by linarith, by linarith, by linarith⟩

/-- A point between two points is the combination of them with the hyperbolic sines of its
distances as weights, in the coordinates of the hyperboloid. -/
theorem sinh_combination_of_dist_add {a b x : ℍ} (h : dist a x + dist x b = dist a b)
    (hab : a ≠ b) :
    1 / x.im = Real.sinh (dist x b) / Real.sinh (dist a b) / a.im +
        Real.sinh (dist a x) / Real.sinh (dist a b) / b.im ∧
      (parabolaPoint x).1 / x.im =
        Real.sinh (dist x b) / Real.sinh (dist a b) / a.im * (parabolaPoint a).1 +
        Real.sinh (dist a x) / Real.sinh (dist a b) / b.im * (parabolaPoint b).1 ∧
      (parabolaPoint x).2 / x.im =
        Real.sinh (dist x b) / Real.sinh (dist a b) / a.im * (parabolaPoint a).2 +
        Real.sinh (dist a x) / Real.sinh (dist a b) / b.im * (parabolaPoint b).2 := by
  have hS : Real.sinh (dist a b) ≠ 0 := (Real.sinh_pos_iff.2 (dist_pos.2 hab)).ne'
  have hS' : Real.sinh (dist a x + dist x b) ≠ 0 := by rwa [h]
  set vec : ℍ → ℝ × ℝ × ℝ := fun z =>
    (1 / z.im, (parabolaPoint z).1 / z.im, (parabolaPoint z).2 / z.im) with hvec
  have hprod : ∀ z w : ℍ, (vec z).2.2 * (vec w).1 + (vec z).1 * (vec w).2.2 -
      2 * (vec z).2.1 * (vec w).2.1 = 2 * Real.cosh (dist z w) := fun z w => by
    rw [cosh_dist_parabolaPoint, hvec]
    have := z.im_pos.ne'
    have := w.im_pos.ne'
    field_simp
  have hone : ∀ z : ℍ, (vec z).2.2 * (vec z).1 - (vec z).2.1 ^ 2 = 1 := fun z => by
    have := hprod z z
    rw [dist_self, Real.cosh_zero] at this
    nlinarith
  have i1 : Real.cosh (dist a x) = Real.sinh (dist x b) / Real.sinh (dist a b) +
      Real.sinh (dist a x) / Real.sinh (dist a b) * Real.cosh (dist a b) := by
    rw [← h]
    field_simp
    rw [Real.sinh_add, Real.cosh_add]
    linear_combination Real.sinh (dist x b) * Real.cosh_sq (dist a x)
  have i2 : Real.cosh (dist x b) = Real.sinh (dist x b) / Real.sinh (dist a b) *
      Real.cosh (dist a b) + Real.sinh (dist a x) / Real.sinh (dist a b) := by
    rw [← h]
    field_simp
    rw [Real.sinh_add, Real.cosh_add]
    linear_combination Real.sinh (dist a x) * Real.cosh_sq (dist x b)
  have i3 : Real.sinh (dist x b) / Real.sinh (dist a b) * Real.cosh (dist a x) +
      Real.sinh (dist a x) / Real.sinh (dist a b) * Real.cosh (dist x b) = 1 := by
    rw [← h]
    field_simp
    rw [Real.sinh_add]
    ring
  obtain ⟨r0, r1, r2⟩ := combination_of_products (hone x) (hone a) (hone b)
    (one_div_pos.2 a.im_pos) (show _ = 2 * Real.cosh (dist a x) by rw [dist_comm]; exact hprod x a)
    (hprod x b) (hprod a b) i1 i2 i3
  simp only [hvec] at r0 r1 r2
  refine ⟨?_, ?_, ?_⟩
  · rw [r0]; ring
  · rw [r1]; ring
  · rw [r2]; ring

/-- A point between two points lies on the straight segment between them in the model. -/
theorem mem_segment_of_dist_add {a b x : ℍ} (h : dist a x + dist x b = dist a b) :
    parabolaPoint x ∈ segment ℝ (parabolaPoint a) (parabolaPoint b) := by
  rcases eq_or_ne a b with rfl | hab
  · have : dist a x = 0 := by linarith [dist_self a, dist_comm x a, dist_nonneg (x := a) (y := x)]
    rw [← dist_eq_zero.1 this]
    exact left_mem_segment _ _ _
  obtain ⟨h0, h1, h2⟩ := sinh_combination_of_dist_add h hab
  have hs : 0 < Real.sinh (dist a b) := Real.sinh_pos_iff.2 (dist_pos.2 hab)
  set A := Real.sinh (dist x b) / Real.sinh (dist a b) / a.im with hA
  set B := Real.sinh (dist a x) / Real.sinh (dist a b) / b.im with hB
  have hxy := x.im_pos
  refine ⟨A * x.im, B * x.im, ?_, ?_, ?_, ?_⟩
  · exact mul_nonneg (div_nonneg (div_nonneg (Real.sinh_nonneg_iff.2 dist_nonneg) hs.le)
      a.im_pos.le) hxy.le
  · exact mul_nonneg (div_nonneg (div_nonneg (Real.sinh_nonneg_iff.2 dist_nonneg) hs.le)
      b.im_pos.le) hxy.le
  · rw [← add_mul, ← h0, one_div, inv_mul_cancel₀ hxy.ne']
  · refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]
    · rw [div_eq_iff hxy.ne'] at h1; linarith
    · rw [div_eq_iff hxy.ne'] at h2; linarith

/-- A matrix that fixes every point is `±1`. -/
theorem eq_one_or_eq_neg_one_of_forall_smul_eq {M : SL(2, ℝ)} (h : ∀ z : ℍ, M • z = z) :
    M = 1 ∨ M = -1 := by
  have key : ∀ y : ℝ, 0 < y → M 1 0 * y ^ 2 + M 0 1 = 0 ∧ M 0 0 = M 1 1 := fun y hy => by
    have h1 := congrArg (fun z : ℍ => (z : ℂ)) (h (UpperHalfPlane.mk ⟨0, y⟩ hy))
    simp only [UpperHalfPlane.coe_specialLinearGroup_apply] at h1
    rw [div_eq_iff] at h1
    · obtain ⟨e1, e2⟩ := Complex.ext_iff.1 h1
      simp at e1 e2
      exact ⟨by linarith, by nlinarith⟩
    · intro h0
      obtain ⟨e1, e2⟩ := Complex.ext_iff.1 h0
      simp at e1 e2
      rcases e2 with e2 | e2
      · have := Matrix.det_fin_two (M : Mat₂) ▸ M.2
        simp [e1, e2] at this
      · exact hy.ne' e2
  obtain ⟨h1, h2⟩ := key 1 one_pos
  obtain ⟨h3, -⟩ := key 2 two_pos
  have hc : M 1 0 = 0 := by linarith
  have hb : M 0 1 = 0 := by simpa [hc] using h1
  have hd : M 0 0 * M 1 1 = 1 := by
    have := Matrix.det_fin_two (M : Mat₂) ▸ M.2
    simpa [hc, hb] using this
  rw [← h2] at hd
  rcases mul_self_eq_one_iff.1 hd with ha | ha
  · left; ext i j; fin_cases i <;> fin_cases j <;> simp [hb, hc, ha, ← h2]
  · right; ext i j; fin_cases i <;> fin_cases j <;> simp [hb, hc, ha, ← h2]

/-- A unipotent upper triangular matrix is a translation of the plane. -/
theorem cosh_dist_smul_of_triangular (Q : SL(2, ℝ)) (h10 : Q 1 0 = 0) (hd : Q 0 0 = Q 1 1)
    (w : ℍ) : Real.cosh (dist w (Q • w)) = 1 + (Q 0 1 / Q 0 0) ^ 2 / (2 * w.im ^ 2) := by
  have ha : Q 0 0 ≠ 0 := by
    intro h
    have hdet : Q 0 0 * Q 1 1 - Q 0 1 * Q 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact Q.2
    rw [h, h10] at hdet; simp at hdet
  have hc : ((Q • w : ℍ) : ℂ) = (w : ℂ) + ((Q 0 1 / Q 0 0 : ℝ) : ℂ) := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp [h10, ← hd]
    field_simp [Complex.ofReal_ne_zero.2 ha]
  have him : (Q • w).im = w.im := by rw [← UpperHalfPlane.coe_im, hc]; simp
  rw [UpperHalfPlane.cosh_dist, him, hc, dist_self_add_right, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, sq w.im, mul_assoc]

/-- The hyperbolic cosine outgrows every quadratic. -/
theorem exists_quadratic_lt_cosh (ℓ K : ℝ) (hℓ : 0 < ℓ) (hK : 0 ≤ K) :
    ∃ n : ℕ, 1 + (n : ℝ) ^ 2 * K < Real.cosh (n * ℓ) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (12 * (1 + K) / ℓ ^ 3)
  rw [div_lt_iff₀ (pow_pos hℓ 3)] at hn
  have hn1 : (1 : ℝ) ≤ n := by
    rcases n with _ | k
    · simp at hn; linarith
    · simp
  refine ⟨n, ?_⟩
  have h := Real.pow_div_factorial_le_exp ((n : ℝ) * ℓ) (mul_nonneg n.cast_nonneg hℓ.le) 3
  simp [Nat.factorial] at h
  rw [Real.cosh_eq]
  have h2 : (n : ℝ) ^ 2 * (12 * (1 + K)) < (n : ℝ) ^ 2 * ((n : ℝ) * ℓ ^ 3) :=
    mul_lt_mul_of_pos_left hn (by positivity)
  nlinarith [Real.exp_pos (-((n : ℝ) * ℓ)), pow_le_pow_left₀ zero_le_one hn1 2]

/-- A matrix that translates along a line is hyperbolic. -/
theorem two_lt_abs_trace_of_isAxis {f : ℍ ≃ᵢ ℍ} {γ : ℝ → ℍ} {ℓ : ℝ} (hf : IsAxis f γ ℓ)
    {M : SL(2, ℝ)} (hM : ∀ z, f z = M • z) : 2 < |(M : Mat₂).trace| := by
  have hpow : ∀ (n : ℕ) z, (f ^ n) z = M ^ n • z := by
    intro n
    induction n with
    | zero => simp
    | succ k ih => intro z; rw [pow_succ, IsometryEquiv.mul_apply, hM, ih, pow_succ, mul_smul]
  have hd : ∀ n : ℕ, dist (γ 0) (M ^ n • γ 0) = n * ℓ := fun n => by
    rw [← hpow, hf.pow_apply, hf.dist_eq, zero_add, zero_sub, abs_neg,
      abs_of_nonneg (mul_nonneg n.cast_nonneg hf.pos.le)]
  by_contra hle
  set τ := (M : Mat₂).trace
  rcases lt_or_eq_of_le (not_lt.1 hle) with hlt | heq
  · -- elliptic: the powers are bounded
    obtain ⟨C, hC⟩ := GarsideBaxter.HigherTeichmuller.exists_bound_pow_of_trace_sq_lt M
      (by nlinarith [abs_nonneg τ, sq_abs τ])
    have hb : Bornology.IsBounded (range fun n : ℕ => dist (γ 0) (M ^ n • γ 0)) := by
      refine ((GarsideBaxter.HigherTeichmuller.isCompact_setOf_abs_le C).image
        (f := fun g : SL(2, ℝ) => dist (γ 0) (g • γ 0))
        (continuous_const.dist (continuous_id.smul continuous_const))).isBounded.subset ?_
      rintro _ ⟨n, rfl⟩
      exact ⟨M ^ n, hC n, rfl⟩
    obtain ⟨K, hK⟩ := hb.exists_norm_le
    obtain ⟨n, hn⟩ := exists_nat_gt (K / ℓ)
    have := hK _ ⟨n, rfl⟩
    simp only [hd] at this
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg n.cast_nonneg hf.pos.le)] at this
    rw [div_lt_iff₀ hf.pos] at hn
    linarith
  · -- parabolic: the displacement of the powers grows too slowly
    obtain ⟨P, l₀, b₀, -, hP⟩ := GarsideBaxter.HigherTeichmuller.exists_frame_upperTriangular M
      (by rw [← sq_abs, heq]; norm_num)
    obtain ⟨N, hN⟩ : ∃ N, N = P⁻¹ * M * P := ⟨_, rfl⟩
    rw [← hN] at hP
    have hN0 : N 1 0 = 0 := by rw [hP]; simp
    have hdet : N 0 0 * N 1 1 = 1 := by
      have : N 0 0 * N 1 1 - N 0 1 * N 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact N.2
      rwa [hN0, mul_zero, sub_zero] at this
    have htr : N 0 0 + N 1 1 = τ := by
      rw [← Matrix.trace_fin_two, hN, Matrix.SpecialLinearGroup.coe_mul,
        Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_cycle,
        ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one,
        Matrix.one_mul]
    have hd' : N 0 0 = N 1 1 := by
      have h4 : (N 0 0 - N 1 1) ^ 2 = 0 := by
        have : (N 0 0 + N 1 1) ^ 2 = 4 := by rw [htr, ← sq_abs, heq]; norm_num
        linear_combination this - 4 * hdet
      exact eq_of_sub_eq_zero ((pow_eq_zero_iff two_ne_zero).1 h4)
    have hne : N 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hdet
    have hNn : ∀ n : ℕ, (N ^ n) 1 0 = 0 ∧ (N ^ n) 0 0 = (N ^ n) 1 1 ∧
        (N ^ n) 0 1 / (N ^ n) 0 0 = n * (N 0 1 / N 0 0) ∧ (N ^ n) 0 0 ≠ 0 := by
      intro n
      induction n with
      | zero => simp
      | succ k ih =>
        obtain ⟨j1, j2, j3, j4⟩ := ih
        rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul]
        simp only [mul_apply_two, j1, hN0, ← hd', ← j2, mul_zero, zero_mul, add_zero, zero_add]
        refine ⟨trivial, trivial, ?_, mul_ne_zero j4 hne⟩
        rw [div_eq_iff j4] at j3
        rw [j3]; push_cast
        field_simp
        ring
    obtain ⟨w, hw⟩ : ∃ w, w = P⁻¹ • γ 0 := ⟨_, rfl⟩
    have hconj : ∀ n : ℕ, N ^ n = P⁻¹ * M ^ n * P := fun n => by
      induction n with
      | zero => simp
      | succ k ih => rw [pow_succ, ih, hN, pow_succ]; group
    have hdist : ∀ n : ℕ, Real.cosh (n * ℓ) =
        1 + (n : ℝ) ^ 2 * ((N 0 1 / N 0 0) ^ 2 / (2 * w.im ^ 2)) := fun n => by
      obtain ⟨j1, j2, j3, -⟩ := hNn n
      rw [← hd, ← dist_smul P⁻¹, show P⁻¹ • M ^ n • γ 0 = (N ^ n) • w by
        rw [hconj, hw, mul_smul, mul_smul, smul_inv_smul], ← hw,
        cosh_dist_smul_of_triangular _ j1 j2 w, j3]
      ring
    obtain ⟨n, hn⟩ := exists_quadratic_lt_cosh ℓ ((N 0 1 / N 0 0) ^ 2 / (2 * w.im ^ 2)) hf.pos
      (by positivity)
    rw [hdist] at hn
    exact lt_irrefl _ hn

/-- **Quasiconvexity.**  A finitely generated subgroup of a group of isometries of the hyperbolic
plane given by matrices, acting properly with an axis for every nontrivial element, has the
straight segments between its orbit points in the model within a bounded distance of its orbit. -/
theorem exists_dist_orbit_le_of_straight {S : Type*} [Group S] (ρ : S →* (ℍ ≃ᵢ ℍ))
    (hSL : ∀ s, ∃ M : SL(2, ℝ), ∀ z, ρ s z = M • z)
    (haxis : ∀ s, s ≠ 1 → ∃ γ ℓ, IsAxis (ρ s) γ ℓ) (p : ℍ)
    (hfin : ∀ r : ℝ, {s : S | dist p (ρ s p) ≤ r}.Finite) {B : Subgroup S} (hB : B.FG) :
    ∃ R, ∀ a ∈ B, ∀ b ∈ B, ∀ x : ℍ,
      parabolaPoint x ∈ segment ℝ (parabolaPoint (ρ a p)) (parabolaPoint (ρ b p)) →
        ∃ c ∈ B, dist x (ρ c p) ≤ R := by
  classical
  choose lift hlift using hSL
  let C : Subgroup SL(2, ℝ) :=
    { carrier := {M | ∃ b ∈ B, ∀ z, ρ b z = M • z}
      mul_mem' := by
        rintro M N ⟨b, hb, h⟩ ⟨c, hc, h'⟩
        exact ⟨b * c, B.mul_mem hb hc, fun z => by
          rw [map_mul, IsometryEquiv.mul_apply, h', h, mul_smul]⟩
      one_mem' := ⟨1, B.one_mem, fun z => by simp⟩
      inv_mem' := by
        rintro M ⟨b, hb, h⟩
        refine ⟨b⁻¹, B.inv_mem hb, fun z => ?_⟩
        rw [map_inv, eq_inv_smul_iff, ← h, IsometryEquiv.apply_inv_self] }
  have hmemC : ∀ M : SL(2, ℝ), M ∈ C ↔ ∃ b ∈ B, ∀ z, ρ b z = M • z := fun _ => Iff.rfl
  -- lifts differ by a sign
  have huniq : ∀ (b : S) (M : SL(2, ℝ)), (∀ z, ρ b z = M • z) → M = lift b ∨ M = -lift b := by
    intro b M h
    have h1 : ∀ z : ℍ, ((lift b)⁻¹ * M) • z = z := fun z => by
      rw [mul_smul, ← h, hlift, inv_smul_smul]
    rcases eq_one_or_eq_neg_one_of_forall_smul_eq h1 with h2 | h2
    · exact Or.inl (inv_mul_eq_one.1 h2).symm
    · exact Or.inr (by rw [show M = lift b * ((lift b)⁻¹ * M) by group, h2, mul_neg_one])
  have hCfg : C.FG := by
    obtain ⟨T, hT⟩ := hB
    refine ⟨insert (-1) (T.image lift), le_antisymm ((Subgroup.closure_le C).2 ?_) fun M hM => ?_⟩
    · rw [Finset.coe_insert, Finset.coe_image]
      rintro M (rfl | ⟨s, hs, rfl⟩)
      · exact ⟨1, B.one_mem, fun z => by rw [Teichmuller.neg_one_smul_eq]; simp⟩
      · exact ⟨s, hT ▸ Subgroup.subset_closure hs, hlift s⟩
    · obtain ⟨b, hb, h⟩ := hM
      set D := Subgroup.closure ((insert (-1) (T.image lift) : Finset SL(2, ℝ)) : Set SL(2, ℝ))
      have hneg : (-1 : SL(2, ℝ)) ∈ D := Subgroup.subset_closure (Finset.mem_insert_self _ _)
      have key : ∀ b ∈ Subgroup.closure (T : Set S), ∃ L ∈ D, ∀ z, ρ b z = L • z := by
        intro b hb
        induction hb using Subgroup.closure_induction with
        | mem s hs =>
          exact ⟨lift s, Subgroup.subset_closure (Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem _ hs)), hlift s⟩
        | one => exact ⟨1, D.one_mem, fun z => by simp⟩
        | mul u v _ _ hu hv =>
          obtain ⟨L, hL, h⟩ := hu
          obtain ⟨L', hL', h'⟩ := hv
          exact ⟨L * L', D.mul_mem hL hL', fun z => by
            rw [map_mul, IsometryEquiv.mul_apply, h', h, mul_smul]⟩
        | inv u _ hu =>
          obtain ⟨L, hL, h⟩ := hu
          exact ⟨L⁻¹, D.inv_mem hL, fun z => by
            rw [map_inv, eq_inv_smul_iff, ← h, IsometryEquiv.apply_inv_self]⟩
      obtain ⟨L, hL, hL'⟩ := key b (hT ▸ hb)
      have h1 : ∀ z : ℍ, (L⁻¹ * M) • z = z := fun z => by
        rw [mul_smul, ← h, hL', inv_smul_smul]
      rw [show M = L * (L⁻¹ * M) by group]
      rcases eq_one_or_eq_neg_one_of_forall_smul_eq h1 with h2 | h2 <;> rw [h2]
      · exact D.mul_mem hL D.one_mem
      · exact D.mul_mem hL hneg
  have hChyp : ∀ M ∈ C, M = 1 ∨ M = -1 ∨ 2 < |(M : Mat₂).trace| := by
    rintro M ⟨b, hb, h⟩
    rcases eq_or_ne b 1 with rfl | hne
    · exact (eq_one_or_eq_neg_one_of_forall_smul_eq fun z => by rw [← h]; simp).imp_right Or.inl
    · obtain ⟨γ, ℓ, hγ⟩ := haxis b hne
      exact Or.inr (Or.inr (two_lt_abs_trace_of_isAxis hγ h))
  have hCfin : ∀ r : ℝ, {M : SL(2, ℝ) | M ∈ C ∧ dist (M • p) p ≤ r}.Finite := fun r => by
    refine ((hfin r).biUnion fun s _ => (toFinite {lift s, -lift s})).subset ?_
    rintro M ⟨⟨b, hb, h⟩, hd⟩
    exact mem_biUnion (show dist p (ρ b p) ≤ r by rw [h, dist_comm]; exact hd) (huniq b M h)
  obtain ⟨R, hR⟩ := exists_dist_orbit_le_of_mem_segment hCfg hChyp p hCfin
  refine ⟨R, fun a ha b hb x hx => ?_⟩
  obtain ⟨L, hL, hd⟩ := hR (lift a) ⟨a, ha, hlift a⟩ (lift b) ⟨b, hb, hlift b⟩ x
    (by rw [← hlift, ← hlift]; exact hx)
  obtain ⟨c, hc, hcL⟩ := (hmemC L).1 hL
  exact ⟨c, hc, by rwa [hcL]⟩

/-- **Quasiconvexity.**  The segments between the orbit points of such a subgroup stay within a
bounded distance of its orbit. -/
theorem exists_dist_orbit_le_of_between {S : Type*} [Group S] (ρ : S →* (ℍ ≃ᵢ ℍ))
    (hSL : ∀ s, ∃ M : SL(2, ℝ), ∀ z, ρ s z = M • z)
    (haxis : ∀ s, s ≠ 1 → ∃ γ ℓ, IsAxis (ρ s) γ ℓ) (p : ℍ)
    (hfin : ∀ r : ℝ, {s : S | dist p (ρ s p) ≤ r}.Finite) {B : Subgroup S} (hB : B.FG) :
    ∃ R, ∀ a ∈ B, ∀ b ∈ B, ∀ x : ℍ,
      dist (ρ a p) x + dist x (ρ b p) = dist (ρ a p) (ρ b p) →
        ∃ c ∈ B, dist x (ρ c p) ≤ R :=
  let ⟨R, hR⟩ := exists_dist_orbit_le_of_straight ρ hSL haxis p hfin hB
  ⟨R, fun a ha b hb x hx => hR a ha b hb x (mem_segment_of_dist_add hx)⟩

end LowDimensionalTopology.Lerf
