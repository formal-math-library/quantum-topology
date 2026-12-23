/-
Proof of the Ponzano–Regge formula with the exterior angles of the tetrahedron itself.
-/
import Canon.Lemmas.SharedLemmas.Switch.PonzanoRegge.Saddle
import Canon.Lemmas.SixJ.RacahSum

/-!
# The Ponzano–Regge formula

Racah's sum is the imaginary part of a contour integral above the real axis; moved through the
saddle point it gives the asymptotics, and at the saddle point of a Euclidean tetrahedron the
values are its volume and exterior angles.

## Main results

* `QuantumGroup.wignerSixJ_ponzanoRegge_switched`: the Ponzano–Regge formula.
-/

noncomputable section

open Filter Real Tetrahedron SixJ
open scoped Topology Asymptotics

namespace SharedLemmas.PonzanoRegge

open QuantumGroup

/-- The multiples of an admissible triple are admissible. -/
theorem isAdmissibleSpinTriple_natMul {x y z : ℚ} (h : IsAdmissibleSpinTriple x y z) (k : ℕ) :
    IsAdmissibleSpinTriple (k * x) (k * y) (k * z) := by
  obtain ⟨⟨n₀, n₁, n₂, h₀, h₁, h₂⟩, a, b, c, n, hn⟩ := h
  have hk : (0 : ℚ) ≤ k := k.cast_nonneg
  refine ⟨⟨k * n₀, k * n₁, k * n₂, ?_, ?_, ?_⟩, ?_, ?_, ?_, k * n, ?_⟩
  · push_cast; rw [← h₀]; ring
  · push_cast; rw [← h₁]; ring
  · push_cast; rw [← h₂]; ring
  · linarith [mul_le_mul_of_nonneg_left a hk]
  · linarith [mul_le_mul_of_nonneg_left b hk]
  · linarith [mul_le_mul_of_nonneg_left c hk]
  · push_cast; rw [← hn]; ring

/-- Reordering the sums does not change the functions of the saddle point. -/
theorem sums_comp_perm (T : Fin 4 → ℝ) (Q : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 4))
    (τ : Equiv.Perm (Fin 3)) (z : ℂ) :
    phase (T ∘ σ) (Q ∘ τ) z = phase T Q z ∧ slope₁ (T ∘ σ) (Q ∘ τ) z = slope₁ T Q z ∧
      slope₂ (T ∘ σ) (Q ∘ τ) z = slope₂ T Q z ∧ amp (T ∘ σ) (Q ∘ τ) z = amp T Q z ∧
      saddlePoly (T ∘ σ) (Q ∘ τ) z = saddlePoly T Q z := by
  simp only [phase, slope₁, slope₂, amp, saddlePoly, Function.comp_apply]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Equiv.sum_comp σ fun a => (z - T a) * Complex.log (z - T a),
      Equiv.sum_comp τ fun b => ((Q b : ℂ) - z) * Complex.log ((Q b : ℂ) - z),
      Equiv.sum_comp σ fun a => Complex.log (z - T a),
      Equiv.sum_comp τ fun b => Complex.log ((Q b : ℂ) - z),
      Equiv.sum_comp σ fun a => (z - T a)⁻¹, Equiv.sum_comp τ fun b => ((Q b : ℂ) - z)⁻¹,
      Equiv.prod_comp σ fun a => z - T a, Equiv.prod_comp τ fun b => (Q b : ℂ) - z]

end SharedLemmas.PonzanoRegge

namespace QuantumGroup

open SharedLemmas.PonzanoRegge

/-- **Ponzano–Regge formula** (Roberts).  For an admissible 6-tuple `a` of positive half-integers
and a Euclidean tetrahedron `p` of positive volume `V` with these edge lengths, every multiple
`k a`, `k ≥ 1`, is admissible, the tetrahedron `k p` has edge lengths `k a`, volume `k³ V` and the
same exterior angles `θ`, and the Wigner symbol of `k a` is
`(12 π k³ V)^{-1/2} cos (∑ (k aᵢ + 1/2) θᵢ + π/4) + o(k^{-3/2})`. -/
theorem wignerSixJ_ponzanoRegge_switched {a : Fin 6 → ℚ} (ha : IsAdmissibleSpinTuple a)
    (hpos : ∀ i, 0 < a i) {p : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hlen : ∀ e, dist (p (edgeEnds e).1) (p (edgeEnds e).2) = (a e : ℝ))
    (hvol : 0 < euclideanVolume p) :
    (∀ k : ℕ, 0 < k → IsAdmissibleSpinTuple (fun i => k * a i) ∧
      (∀ e, dist ((k : ℝ) • p (edgeEnds e).1) ((k : ℝ) • p (edgeEnds e).2) = k * (a e : ℝ)) ∧
      euclideanVolume (fun i => (k : ℝ) • p i) = (k : ℝ) ^ 3 * euclideanVolume p ∧
      ∀ e, euclideanExteriorAngle (fun i => (k : ℝ) • p i) e = euclideanExteriorAngle p e) ∧
    (fun k : ℕ => wignerSixJ (fun i => k * a i) -
        cos (∑ i, ((k : ℝ) * (a i : ℝ) + 1 / 2) * euclideanExteriorAngle p i + π / 4) /
          √(12 * π * (k : ℝ) ^ 3 * euclideanVolume p))
      =o[atTop] fun k : ℕ => (k : ℝ) ^ (-3 / 2 : ℝ) := by
  set l : Fin 6 → ℝ := fun e => (a e : ℝ) with hl
  have h : HasLengths p l := ⟨fun e => by simpa [hl] using hpos e, hlen, hvol⟩
  refine ⟨fun k hk => ⟨⟨isAdmissibleSpinTriple_natMul ha.1 k,
      isAdmissibleSpinTriple_natMul ha.2.1 k,
    isAdmissibleSpinTriple_natMul ha.2.2.1 k, isAdmissibleSpinTriple_natMul ha.2.2.2 k⟩,
    fun e => by rw [dist_smul₀, hlen e, norm_of_nonneg k.cast_nonneg],
    euclideanVolume_smul k.cast_nonneg p,
    euclideanExteriorAngle_smul (Nat.cast_ne_zero.2 hk.ne') p⟩, ?_⟩
  obtain ⟨T, Q, hTq, hQq, hle⟩ := exists_natCast_sums ha
  have hT : ∀ i, faceSum l i = T i := fun i => by
    have := congrArg (fun x : ℚ => (x : ℝ)) (hTq i)
    simpa [hl, Function.comp_def, faceSum_map (f := fun x : ℚ => (x : ℝ)) Rat.cast_add] using this
  have hQ : ∀ b, pairSum l b = Q b := fun b => by
    have := congrArg (fun x : ℚ => (x : ℝ)) (hQq b)
    simpa [hl, Function.comp_def, pairSum_map (f := fun x : ℚ => (x : ℝ)) Rat.cast_add] using this
  have hTpos : ∀ i, 0 < T i := fun i => by
    have := h.faceSum_pos i
    rw [hT] at this
    exact_mod_cast this
  have hlt : ∀ i b, T i < Q b := fun i b => by
    have := h.face_lt_pair i b
    rw [hT, hQ] at this
    exact_mod_cast this
  set σ := Tuple.sort T
  set τ := Tuple.sort Q
  have hσ : Monotone (T ∘ σ) := Tuple.monotone_sort T
  have hτ : Monotone (Q ∘ τ) := Tuple.monotone_sort Q
  have hTs : castR (T ∘ σ) = faceSum l ∘ σ := funext fun i => (hT (σ i)).symm
  have hQs : castR (Q ∘ τ) = pairSum l ∘ τ := funext fun b => (hQ (τ b)).symm
  have hd : RacahData (castR (T ∘ σ)) (castR (Q ∘ τ)) := by
    refine ⟨fun i j hij => Nat.cast_le.2 (hσ hij), fun i j hij => Nat.cast_le.2 (hτ hij),
      fun i => Nat.cast_pos.2 (hTpos _), fun i b => Nat.cast_lt.2 (hlt _ _), ?_, fun x => ?_⟩
    · simp only [castR, Function.comp_apply, ← hT, ← hQ, Equiv.sum_comp σ (faceSum l),
        Equiv.sum_comp τ (pairSum l)]
      exact sum_faceSum l
    · simp only [castR, Function.comp_apply, ← hT, ← hQ, Equiv.prod_comp σ fun i => x - faceSum l i,
        Equiv.prod_comp τ fun b => pairSum l b - x]
      have h' := h.quad_pos x
      have hs := sum_faceSum l
      simp [quad, quadA, quadB, Fin.prod_univ_four, Fin.prod_univ_three, Fin.sum_univ_four,
        Fin.sum_univ_three] at hs h' ⊢
      have e := congrArg (fun r => x ^ 3 * r) hs
      linarith
  obtain ⟨hph, hs1, hs2, hamp, hpoly⟩ := sums_comp_perm (faceSum l) (pairSum l) σ τ (saddle p l)
  obtain ⟨h1, h2, hasym⟩ := racahSum_isLittleO hd (z₀ := saddle p l) h.saddle_im_pos
    (by rw [hTs, hQs, hpoly]; exact h.saddlePoly_saddle)
  simp only [hTs, hQs, hph, hs1, hs2, hamp] at h1 h2 hasym
  simp only [h.re_phase_saddle h1] at hasym
  set c := exp (2 * log π + 2 * log 2 + 1 / 4 * ∑ i, ∑ b, log (pairSum l b - faceSum l i) -
    3 / 4 * ∑ i, log (faceSum l i)) with hc
  set ct := fun k : ℕ => triangleProduct T Q k * exp (-(k * triangleRate l)) with hct
  have hlim : Tendsto ct atTop (𝓝 c) := tendsto_triangleProduct hT hQ hTpos hlt
  set A := exp (3 / 4 * ∑ i, log (faceSum l i) -
    1 / 4 * ∑ i, ∑ b, log (pairSum l b - faceSum l i) + log π -
      log (12 * π * euclideanVolume p) / 2) / (4 * π ^ 3) with hA
  have hcA : c * A = (√(12 * π * euclideanVolume p))⁻¹ := by
    rw [hc, hA, mul_div_assoc', ← exp_add, sqrt_eq_rpow, rpow_def_of_pos (by positivity),
      ← exp_neg, div_eq_iff (by positivity),
      show (4 : ℝ) * π ^ 3 = exp (2 * log 2 + 3 * log π) by
        rw [exp_add, ← Real.log_rpow two_pos, ← Real.log_rpow pi_pos, exp_log (by positivity),
          exp_log (by positivity)]
        norm_num, ← exp_add]
    congr 1
    ring
  set Cθ := fun k : ℕ =>
    cos (∑ e, ((k : ℝ) * l e + 1 / 2) * euclideanExteriorAngle p e + π / 4) with hCθ
  set Rk := fun k : ℕ => SixJ.racahSum (T ∘ σ) (Q ∘ τ) k -
    (k : ℝ) ^ (-3 / 2 : ℝ) * A * exp (-(k * triangleRate l)) * Cθ k with hRk
  have hR : Rk =o[atTop] fun k : ℕ => (k : ℝ) ^ (-3 / 2 : ℝ) * exp (-(k * triangleRate l)) := by
    refine hasym.congr (fun k => ?_) fun k => by rw [mul_neg]
    have hterm := h.re_saddle_term h1 h2 k
    rw [Complex.ofReal_natCast] at hterm
    rw [hterm, hRk, hA, hCθ, sub_eq_add_neg (_ + log π - _), exp_add]
    ring
  have hfirst : (fun k : ℕ => triangleProduct T Q k * Rk k) =o[atTop]
      fun k : ℕ => (k : ℝ) ^ (-3 / 2 : ℝ) := by
    have h' := (hlim.isBigO_one ℝ).mul_isLittleO
      ((Asymptotics.isBigO_refl (fun k : ℕ => exp (k * triangleRate l)) atTop).mul_isLittleO hR)
    refine h'.congr (fun k => ?_) fun k => ?_
    · simp only [hct]
      rw [← mul_assoc, mul_assoc (triangleProduct T Q k), ← exp_add, neg_add_cancel, exp_zero,
        mul_one]
    · rw [one_mul, mul_left_comm, ← exp_add, add_neg_cancel, exp_zero, mul_one]
  have hsecond : (fun k : ℕ => (k : ℝ) ^ (-3 / 2 : ℝ) * ((ct k - c) * (A * Cθ k))) =o[atTop]
      fun k : ℕ => (k : ℝ) ^ (-3 / 2 : ℝ) := by
    have h0 : Tendsto (fun k => (ct k - c) * (A * Cθ k)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (Eventually.of_forall fun k => ?_)
        (a := fun k => ‖ct k - c‖ * |A|) ?_
      · rw [norm_mul, norm_mul, Real.norm_eq_abs A]
        gcongr
        exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
      · simpa using (hlim.sub_const c).norm.mul_const |A|
    simpa using (Asymptotics.isBigO_refl (fun k : ℕ => (k : ℝ) ^ (-3 / 2 : ℝ)) atTop).mul_isLittleO
      ((Asymptotics.isLittleO_one_iff ℝ).2 h0)
  refine (hfirst.add hsecond).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hroot : √(12 * π * (k : ℝ) ^ 3 * euclideanVolume p) =
      √(12 * π * euclideanVolume p) / (k : ℝ) ^ (-3 / 2 : ℝ) := by
    rw [show 12 * π * (k : ℝ) ^ 3 * euclideanVolume p =
      12 * π * euclideanVolume p * (k : ℝ) ^ (3 : ℝ) by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring,
      sqrt_mul (by positivity), sqrt_eq_rpow ((k : ℝ) ^ (3 : ℝ)), ← Real.rpow_mul hk'.le,
      div_eq_mul_inv _ ((k : ℝ) ^ (-3 / 2 : ℝ)), ← Real.rpow_neg hk'.le]
    norm_num
  rw [wignerSixJ_multiple hTq hQq hle k hσ hτ, hroot, div_div_eq_mul_div]
  simp only [hRk, hct, hCθ]
  rw [div_eq_mul_inv _ √(12 * π * euclideanVolume p), ← hcA]
  ring

end QuantumGroup
