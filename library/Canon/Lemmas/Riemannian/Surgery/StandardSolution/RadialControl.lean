/-
The radial direction of a standard solution near infinity.
-/
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.FarBound
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.MetricDecrease

/-!
# The radial direction far out along a standard solution

On the cylindrical end the Ricci tensor of the cap vanishes on the radial vector `y`. In dimension
three with non-negative sectional curvature `Ric(y, y)` then grows at most exponentially from a
source made of `|∇²Rm|`, which decays at infinity. So `Ric(y, ·)` is small far out, the product of
`y` with a vector hardly changes, and the flow never shortens the radial direction by much:
`|⟪y, v⟫| ≤ |y|² |v|`, uniformly far out.

* `Riemannian.ThreeDim.sum_ric_reaction_le`: the reaction of `Ric(v, v)` is at most `3 R Ric(v, v)`.
* `Riemannian.IsStandardSolution.exists_sum_ric_radial_le`: `Ric(y, y) ≤ A e^{-ρ/2}`.
* `Riemannian.IsStandardSolution.exists_abs_inner_le`: the comparison of the radial direction.
-/

open scoped ContDiff Topology RealInnerProductSpace
open Set Finset Matrix

set_option maxSynthPendingDepth 3

namespace Riemannian

/-- The discriminant of a non-negative quadratic polynomial. -/
theorem sq_le_mul_of_forall_nonneg {a b c : ℝ} (h : ∀ t : ℝ, 0 ≤ a + 2 * b * t + c * t ^ 2) :
    b ^ 2 ≤ a * c := by
  have := discrim_le_zero (a := c) (b := 2 * b) (c := a) fun t => by linarith [h t]
  rw [discrim] at this
  linarith

namespace Coord

variable {n : ℕ} {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U : Set (Space n)} {y : Space n}

/-- The Laplacian of the Ricci tensor is the trace of its second covariant derivative. -/
theorem lap2_ric_eq_trace₂ (g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) (a : Fin 2 → Fin n)
    (y : Space n) :
    lap2 g (ric g) (a 0) (a 1) y = trace₂ g (covIter g 2 (ricComp g)) a y := by
  have e1 : ∀ b : Fin 3 → Fin n, cov g (ricComp g) b = cov2 g (ric g) (b 0) (b 1) (b 2) :=
    fun b => funext fun z => by
      simp [cov, cov2, ricComp, Fin.sum_univ_two, Fin.tail, Function.update, sub_sub]
      rfl
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  congr 1
  show _ = cov g (cov g (ricComp g)) (Fin.cons i (Fin.cons l a)) y
  have hc : (Fin.cons l a : Fin 3 → Fin n) 2 = a 1 := rfl
  simp [cov.eq_def g (cov g (ricComp g)), cov3, e1, Fin.sum_univ_three, Fin.tail,
    Function.update, sub_sub, add_assoc, hc]

/-- The Laplacian of the Ricci tensor on a vector is bounded by `|∇²Rm|`. -/
theorem abs_sum_lap2_ric_le (hg : IsMetricOn g U) (hy : y ∈ U) (v : Space n) :
    |∑ i, ∑ j, v i * v j * lap2 g (ric g) i j y| ≤
      (n : ℝ) ^ 2 * √(derivSq g 2 y) * g y v v := by
  have hpos : 0 ≤ g y v v := by
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · exact (hg.pos y hy v hv).le
  have hC : compSq g (fun (a : Fin 2 → Fin n) y => lap2 g (ric g) (a 0) (a 1) y) y ≤
      ((n : ℝ) ^ 2) ^ 2 * derivSq g 2 y := by
    rw [compSq_congr fun a => lap2_ric_eq_trace₂ g a y]
    refine (compSq_trace₂_le hg hy _).trans ?_
    rw [pow_two ((n : ℝ) ^ 2), mul_assoc]
    exact mul_le_mul_of_nonneg_left (compSq_covIter_ricComp_le hg hy 2) (by positivity)
  have h := sq_sum_le hg hy (fun (a : Fin 2 → Fin n) y => lap2 g (ric g) (a 0) (a 1) y) fun _ => v
  simp only [Fin.prod_univ_two, sum_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  refine (Real.abs_le_sqrt (h.trans (mul_le_mul_of_nonneg_right hC
    (mul_nonneg hpos hpos)))).trans (le_of_eq ?_)
  rw [Real.sqrt_mul' _ (mul_nonneg hpos hpos), Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by positivity), Real.sqrt_mul_self hpos]

end Coord

namespace ThreeDim

open Coord

variable {g : Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ} {U : Set (Space 3)} {y : Space 3}

/-- **The reaction of `Ric(v, v)`** where the sectional curvature is non-negative. -/
theorem sum_ric_reaction_le (hg : IsMetricOn g U) (hy : y ∈ U)
    (hsec : ∀ u v, 0 ≤ g y (curvature g y u v v) u) (v : Space 3) :
    ∑ j, ∑ k, v j * v k * (riemRic g j k y + riemRic g k j y - 2 * ricSq g j k y) ≤
      3 * scal g y * ∑ j, ∑ k, v j * v k * ric g j k y := by
  set G := gram g y
  set S := ricMatrix g y
  set R := (G⁻¹ * S).trace
  set N := ((G⁻¹ * S) ^ 2).trace
  have hR : scal g y = R := scal_eq_trace hg hy
  have hN : 2 * N ≤ R ^ 2 := by
    rw [← hR]
    refine le_of_eq_of_le ?_ (two_mul_tensorInner_ric_le hg hy hsec)
    rw [← compInner_two]
    exact congrArg (2 * ·) (compSq_ricComp_eq_trace hg hy).symm
  have hq : ∀ j k, ricSq g j k y = (S * G⁻¹ * S) j k := fun j k => by
    simp only [ricSq, Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by
      change _ = ric g j q y * ginv g q p y * ric g p k y
      ring
  set Q := S * G⁻¹ * S
  have e : ∀ j k, v j * v k * (riemRic g j k y + riemRic g k j y - 2 * ricSq g j k y) =
      (N - R ^ 2 / 2) * (v j * v k * G j k) + (N - R ^ 2 / 2) * (v j * v k * G k j) +
        3 / 2 * R * (v j * v k * S j k) + 3 / 2 * R * (v j * v k * S k j) -
        4 * (v j * v k * Q j k) - 2 * (v j * v k * Q k j) := fun j k => by
    rw [riemRic_eq hg hy, riemRic_eq hg hy, hq]
    ring
  have hsw : ∀ A : Matrix (Fin 3) (Fin 3) ℝ,
      ∑ j, ∑ k, v j * v k * A k j = ∑ j, ∑ k, v j * v k * A j k := fun A => by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  have hsum : ∑ j, ∑ k, v j * v k * (riemRic g j k y + riemRic g k j y - 2 * ricSq g j k y) =
      2 * (N - R ^ 2 / 2) * ∑ j, ∑ k, v j * v k * G j k +
        3 * R * ∑ j, ∑ k, v j * v k * S j k -
        6 * ∑ j, ∑ k, v j * v k * Q j k := by
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsw G, hsw S,
      hsw Q]
    ring
  have hG : 0 ≤ ∑ j, ∑ k, v j * v k * G j k := by
    have hv : 0 ≤ g y v v := by
      rcases eq_or_ne v 0 with rfl | hv
      · simp
      · exact (hg.pos y hy v hv).le
    rw [eq_tensorMap g y, tensorMap_apply] at hv
    exact hv
  have hQ : 0 ≤ ∑ j, ∑ k, v j * v k * (S * G⁻¹ * S) j k := by
    have h := ((posDef_gram hg hy).inv.posSemidef.conjTranspose_mul_mul_same S).dotProduct_mulVec_nonneg
      (fun j => v j)
    rw [show Sᴴ = S by rw [conjTranspose_eq_transpose_of_trivial]; exact isSymm_ricMatrix hg hy] at h
    refine h.trans_eq ?_
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply, star_trivial]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  rw [hsum, hR]
  show _ ≤ 3 * R * ∑ j, ∑ k, v j * v k * S j k
  nlinarith [mul_nonneg (sub_nonneg.2 hN) hG]

end ThreeDim

namespace IsStandardSolution

open Coord StandardCap

/-- On the cylindrical end the Ricci tensor of the cap vanishes on the radial vector. -/
theorem sum_ric_capCoord_radial {y : Space 3} (hy : 1 < ‖y‖) :
    ∑ i, ∑ j, y i * y j * ric capCoord i j y = 0 := by
  have hs : 1 < ‖y‖ ^ 2 := one_lt_pow₀ hy two_ne_zero
  have hsum : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  have hs0 : ‖y‖ ≠ 0 := (one_pos.trans hy).ne'
  simp only [ric_capCoord, rate_of_one_le hs.le, deriv_rate_of_one_lt hs, Fin.sum_univ_three]
  simp
  field_simp
  rw [hsum]
  ring

variable {G : ℝ → Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ} {T τ K : ℝ}

/-- A bound of `|Rm|²` bounds the scalar curvature. -/
theorem abs_scal_le_of_derivSq_le {m : Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ} {y : Space 3}
    (hm : IsMetricOn m univ) (hK : derivSq m 0 y ≤ K) : |scal m y| ≤ 9 * √K := by
  refine (Real.abs_le_sqrt ((sq_scal_le_derivSq_zero hm (mem_univ y)).trans
    (mul_le_mul_of_nonneg_left hK (by positivity)))).trans (le_of_eq ?_)
  rw [Real.sqrt_mul (by positivity), show ((3 : ℕ) : ℝ) ^ 4 = 9 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9)]

/-- The radial vector is no longer than on the cylinder. -/
theorem apply_radial_le (h : IsStandardSolution G T) {t : ℝ} (ht : t ∈ Icc 0 τ) (hτ : τ < T)
    {y : Space 3} (hy : 1 ≤ ‖y‖) : G t y y y ≤ 2 := by
  refine ((h.isFlowOn_Icc hτ).apply_le_apply (mem_univ y)
    (fun r hr => h.nonneg r (Icc_subset_Ico_right hτ hr) y) (left_mem_Icc.2 (ht.1.trans ht.2)) ht
    ht.1 y).trans (le_of_eq ?_)
  rw [h.initial, capCoord_of_one_le hy, real_inner_self_eq_norm_sq,
    div_mul_cancel₀ _ (pow_ne_zero 2 (one_pos.trans_le hy).ne')]

/-- **The Ricci tensor becomes small on the radial vector** far out. -/
theorem exists_sum_ric_radial_le (K τ : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (G : ℝ → Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ) (T : ℝ),
      IsStandardSolution G T → τ < T → (∀ t ∈ Icc 0 τ, ∀ y, derivSq (G t) 0 y ≤ K) →
      ∀ t ∈ Icc 0 τ, ∀ y : Space 3, 1 < ‖y‖ →
        ∑ i, ∑ j, y i * y j * ric (G t) i j y ≤ A * Real.exp (-(2⁻¹ * radius y)) := by
  obtain ⟨A₂, hA₂⟩ := exists_derivSq_two_le_exp K τ
  set Λ := 27 * √K with hΛ
  refine ⟨18 * √A₂ * |τ| * Real.exp (Λ * |τ|), by positivity, fun G T h hτT hK t ht y hy => ?_⟩
  set ε := 18 * √A₂ * Real.exp (-(2⁻¹ * radius y))
  have hsub : Icc 0 τ ⊆ Ico 0 T := Icc_subset_Ico_right hτT
  have hε : 0 ≤ ε := by positivity
  have hΛ0 : 0 ≤ Λ := by positivity
  set p : ℝ → ℝ := fun s => ∑ i, ∑ j, y i * y j * ric (G s) i j y with hp
  set p' : ℝ → ℝ := fun s => ∑ i, ∑ j, y i * y j * ricRate (G s) i j y
  have hd : ∀ s ∈ Icc 0 τ, HasDerivWithinAt p (p' s) (Icc 0 τ) s := fun s hs =>
    HasDerivWithinAt.fun_sum fun i _ => HasDerivWithinAt.fun_sum fun j _ =>
      ((h.isFlowOn.hasDerivWithinAt_ric ordConnected_Ico h.nontrivial_Ico (hsub hs) (mem_univ y)
        i j).mono hsub).const_mul _
  have hle : ∀ s ∈ Icc 0 τ, p' s ≤ Λ * p s + ε := fun s hs => by
    have hg := h.isFlowOn.isMetricOn s
    have hsec := h.nonneg s (hsub hs) y
    have h1 := (le_abs_self _).trans (abs_sum_lap2_ric_le hg (mem_univ y) y)
    have h2 := ThreeDim.sum_ric_reaction_le hg (mem_univ y) hsec y
    have h3 : 3 * scal (G s) y * p s ≤ Λ * p s := by
      refine mul_le_mul_of_nonneg_right ?_ (hg.sum_ric_nonneg_of_apply (mem_univ y) hsec y)
      rw [hΛ]
      linarith [(abs_le.1 (abs_scal_le_of_derivSq_le (h.isFlowOn.isMetricOn s) (hK s hs y))).2]
    have h4 : ((3 : ℕ) : ℝ) ^ 2 * √(derivSq (G s) 2 y) * G s y y y ≤ ε := by
      have h5 : √(derivSq (G s) 2 y) ≤ √A₂ * Real.exp (-(2⁻¹ * radius y)) := by
        refine (Real.sqrt_le_sqrt (hA₂ G T h hτT hK s hs y)).trans (le_of_eq ?_)
        rw [Real.sqrt_mul' _ (Real.exp_pos _).le, ← Real.exp_half]
        congr 2
        ring
      refine (mul_le_mul (mul_le_mul_of_nonneg_left h5 (sq_nonneg _))
        (h.apply_radial_le hs hτT hy.le) ?_ (by positivity)).trans (le_of_eq ?_)
      · exact (hg.pos y (mem_univ y) y fun h0 => by simp [h0] at hy; linarith).le
      · simp only [ε]
        push_cast
        ring
    have e : p' s = (∑ i, ∑ j, y i * y j * lap2 (G s) (ric (G s)) i j y) +
        ∑ i, ∑ j, y i * y j *
          (riemRic (G s) i j y + riemRic (G s) j i y - 2 * ricSq (G s) i j y) := by
      simp only [p', ricRate, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [e]
    linarith
  set q : ℝ → ℝ := fun s => p s * Real.exp (-(Λ * s)) - ε * s
  have hq : ∀ s ∈ Icc 0 τ, HasDerivWithinAt q
      ((p' s - Λ * p s) * Real.exp (-(Λ * s)) - ε) (Icc 0 τ) s := fun s hs => by
    refine (((hd s hs).mul (((hasDerivAt_id s).const_mul Λ).neg.exp.hasDerivWithinAt)).sub
      ((hasDerivAt_id s).const_mul ε).hasDerivWithinAt).congr_deriv ?_
    simp
    ring
  have hanti : AntitoneOn q (Icc 0 τ) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 τ) (fun s hs => (hq s hs).continuousWithinAt)
      (fun s hs => (hq s (interior_subset hs)).mono interior_subset) fun s hs => by
        have hs' := interior_subset hs
        have he : Real.exp (-(Λ * s)) ≤ 1 :=
          Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hΛ0 hs'.1))
        nlinarith [mul_le_mul_of_nonneg_right (sub_le_iff_le_add'.2 (hle s hs'))
          (Real.exp_pos (-(Λ * s))).le, mul_le_mul_of_nonneg_left he hε]
  have hp0 : p 0 = 0 := by
    simp only [hp, h.initial]
    exact sum_ric_capCoord_radial hy
  have h6 := hanti (left_mem_Icc.2 (ht.1.trans ht.2)) ht ht.1
  simp only [q, hp0, zero_mul, mul_zero, sub_zero, sub_nonpos] at h6
  calc p t = p t * Real.exp (-(Λ * t)) * Real.exp (Λ * t) := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ ≤ ε * t * Real.exp (Λ * t) := mul_le_mul_of_nonneg_right h6 (Real.exp_pos _).le
    _ ≤ ε * |τ| * Real.exp (Λ * |τ|) := by
        have h7 := ht.2.trans (le_abs_self τ)
        gcongr
    _ = _ := by simp only [ε]; ring

/-- **The radial direction is not shortened** far out, uniformly in the standard solution. -/
theorem exists_abs_inner_le (K τ : ℝ) :
    ∃ D : ℝ, 1 < D ∧ ∀ (G : ℝ → Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ) (T : ℝ),
      IsStandardSolution G T → τ < T → (∀ t ∈ Icc 0 τ, ∀ y, derivSq (G t) 0 y ≤ K) →
      ∀ t ∈ Icc 0 τ, ∀ y : Space 3, D ≤ ‖y‖ → ∀ v : Space 3,
        |⟪y, v⟫| ≤ ‖y‖ ^ 2 * √(G t y v v) := by
  obtain ⟨A, hA0, hA⟩ := exists_sum_ric_radial_le K τ
  set c := 3 * √K
  set E := Real.exp (2 * c * |τ|)
  set B := 2 * |τ| * √(A * c * E) with hB
  obtain ⟨D, hD1, hD⟩ := exists_mul_exp_neg_radius_le (n := 3) B (c := 4⁻¹) (δ := 2⁻¹)
    (by norm_num) (by norm_num)
  refine ⟨max D 2, lt_max_of_lt_right one_lt_two, fun G T h hτT hK t ht y hy v => ?_⟩
  have hy1 : 1 < ‖y‖ := one_lt_two.trans_le ((le_max_right _ _).trans hy)
  have hsub : Icc 0 τ ⊆ Ico 0 T := Icc_subset_Ico_right hτT
  have hf := h.isFlowOn_Icc hτT
  have hg : ∀ s, IsMetricOn (G s) univ := h.isFlowOn.isMetricOn
  have hnn : ∀ s (w : Space 3), 0 ≤ G s y w w := fun s w => by
    rcases eq_or_ne w 0 with rfl | hw
    · simp
    · exact ((hg s).pos y (mem_univ y) w hw).le
  have hc0 : 0 ≤ c := by positivity
  have hRic : ∀ s ∈ Icc 0 τ, compSq (G s) (ricComp (G s)) y ≤ 9 * K := fun s hs => by
    refine (compSq_covIter_ricComp_le (hg s) (mem_univ y) 0).trans ?_
    push_cast
    linarith [hK s hs y]
  have hsqrt : √(9 * K) = c := by
    rw [Real.sqrt_mul (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hback : G 0 y v v ≤ E * G t y v v := by
    refine (hf.apply_le_exp_mul subset_rfl (mem_univ y) hRic ht
      (left_mem_Icc.2 (ht.1.trans ht.2)) v).trans (mul_le_mul_of_nonneg_right ?_ (hnn t v))
    rw [hsqrt, zero_sub, abs_neg]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
      (by rw [abs_of_nonneg ht.1]; exact ht.2.trans (le_abs_self τ)) (by positivity))
  -- the rate of the product with the radial vector
  let L : (Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ v).comp (ContinuousLinearMap.apply ℝ (Space 3 →L[ℝ] ℝ) y)
  have hd : ∀ s ∈ Icc 0 τ, HasDerivWithinAt (fun s => G s y y v)
      (-2 * tensorMap 3 (ricJetVal (G s) 0 y) y v) (Icc 0 τ) s := fun s hs => by
    refine ((L.hasFDerivAt.comp_hasDerivWithinAt s
      (hf.hasDerivWithinAt_tensor hs (mem_univ y)))).congr_deriv ?_
    simp [L]
  have hrate : ∀ s ∈ Icc 0 τ, |-2 * tensorMap 3 (ricJetVal (G s) 0 y) y v| ≤
      2 * √(A * c * E) * Real.exp (-(4⁻¹ * radius y)) * √(G t y v v) := fun s hs => by
    set W := tensorMap 3 (ricJetVal (G s) 0 y) with hW
    have hWe : ∀ a b : Space 3, W a b = ∑ i, ∑ j, a i * b j * ric (G s) i j y :=
      fun a b => tensorMap_apply _ a b
    have hsym : W v y = W y v := by
      rw [hWe, hWe, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [ric_symm (hg s) (mem_univ y) j i]
      ring
    have hpos : ∀ w, 0 ≤ W w w := fun w =>
      (hWe w w).symm ▸ (hg s).sum_ric_nonneg_of_apply (mem_univ y) (h.nonneg s (hsub hs) y) w
    have hcs : W y v ^ 2 ≤ W y y * W v v := sq_le_mul_of_forall_nonneg fun r => by
      have := hpos (y + r • v)
      simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul, hsym] at this
      linarith
    have h1 : W y y ≤ A * Real.exp (-(2⁻¹ * radius y)) :=
      (hWe y y).symm ▸ hA G T h hτT hK s hs y hy1
    have h2 : W v v ≤ c * (E * G t y v v) := by
      refine (le_abs_self _).trans ((abs_tensorMap_ric_le (hg s) (mem_univ y) (hRic s hs) v).trans ?_)
      rw [hsqrt]
      exact mul_le_mul_of_nonneg_left ((hf.apply_le_apply (mem_univ y)
        (fun r hr => h.nonneg r (hsub hr) y) (left_mem_Icc.2 (hs.1.trans hs.2)) hs hs.1 v).trans
        hback) hc0
    rw [abs_mul, abs_of_neg (by norm_num : (-2 : ℝ) < 0), neg_neg, mul_assoc 2, mul_assoc 2]
    refine mul_le_mul_of_nonneg_left ((Real.abs_le_sqrt (hcs.trans
      (mul_le_mul h1 h2 (hpos v) (by positivity)))).trans (le_of_eq ?_)) two_pos.le
    rw [show A * Real.exp (-(2⁻¹ * radius y)) * (c * (E * G t y v v)) =
      A * c * E * Real.exp (-(4⁻¹ * radius y)) ^ 2 * G t y v v by
        rw [sq, ← Real.exp_add]; ring_nf,
      Real.sqrt_mul' _ (hnn t v), Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le]
  have hdiff : |G t y y v - G 0 y y v| ≤ 2⁻¹ * √(G t y v v) := by
    have h3 := norm_image_sub_le_of_norm_deriv_le_segment' hd
      (fun s hs => hrate s (Ico_subset_Icc_self hs)) t ht
    refine h3.trans ?_
    calc _ ≤ 2 * √(A * c * E) * Real.exp (-(4⁻¹ * radius y)) * √(G t y v v) * |τ| :=
          mul_le_mul_of_nonneg_left (by rw [sub_zero]; exact ht.2.trans (le_abs_self τ))
            (by positivity)
      _ = B * Real.exp (-(4⁻¹ * radius y)) * √(G t y v v) := by rw [hB]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hD y ((le_max_left _ _).trans hy)) (Real.sqrt_nonneg _)
  have hcs : |G t y y v| ≤ 3 / 2 * √(G t y v v) := by
    have h4 : G t y y v ^ 2 ≤ G t y y y * G t y v v := sq_le_mul_of_forall_nonneg fun r => by
      have := hnn t (y + r • v)
      simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
        (hg t).symm y v y] at this
      linarith
    refine (Real.abs_le_sqrt h4).trans ?_
    rw [Real.sqrt_mul (hnn t y)]
    refine mul_le_mul_of_nonneg_right ((Real.sqrt_le_sqrt (h.apply_radial_le ht hτT hy1.le)).trans
      (Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩)) (Real.sqrt_nonneg _)
  have h0 : G 0 y y v = 2 / ‖y‖ ^ 2 * ⟪y, v⟫ := by
    rw [h.initial, capCoord_of_one_le hy1.le]
  have hy2 : 0 < ‖y‖ ^ 2 := pow_pos (one_pos.trans hy1) 2
  have h5 : |G 0 y y v| ≤ 2 * √(G t y v v) := by
    have := abs_sub_abs_le_abs_sub (G 0 y y v) (G t y y v)
    rw [abs_sub_comm] at this
    linarith
  rw [h0, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / ‖y‖ ^ 2), div_mul_eq_mul_div,
    div_le_iff₀ hy2] at h5
  linarith

end IsStandardSolution

end Riemannian
