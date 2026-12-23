/-
Turns of space that carry one vector onto another, for the isotopy of upright squares in a tilted
cube.
-/
import Canon.Lemmas.RibbonGraph.Surface.RadialTurn

/-!
# Turns onto a vector

The laws of the rotations by quaternions, and upright turns for any vector with positive height
in place of the vertical one.

## Main statements

* `RibbonGraphB.exists_turn_onto`: a quaternion turning the vertical vector onto a direction.
* `RibbonGraphB.exists_turn_keeping`: turns that keep a vector on the positive side and can be
  undone.
-/

open Set
open scoped ContDiff Quaternion

noncomputable section

namespace RibbonGraphB

/-- The rotation by a multiple of a quaternion is the rotation by the quaternion. -/
theorem quatTurn_smul_left {a : ℝ} (ha : a ≠ 0) (q : ℍ[ℝ]) (v : ℝ × ℝ × ℝ) :
    quatTurn (a • q) v = quatTurn q v := by
  have hN : Quaternion.normSq (a • q) = a ^ 2 * Quaternion.normSq q := by
    simp [Quaternion.normSq_def']
    ring
  have hs : quatSandwich (a • q) v = a ^ 2 • quatSandwich q v := by
    ext <;> simp [quatSandwich, quatVec] <;> ring
  rw [quatTurn, quatTurn, hN, hs, smul_smul, mul_inv]
  congr 1
  field_simp

/-- The rotation by a product is the composite of the rotations. -/
theorem quatTurn_mul (p q : ℍ[ℝ]) (v : ℝ × ℝ × ℝ) :
    quatTurn (p * q) v = quatTurn p (quatTurn q v) := by
  have hs : ∀ (c : ℝ) w, quatSandwich p (c • w) = c • quatSandwich p w := fun c w => by
    ext <;> simp [quatSandwich, quatVec] <;> ring
  rw [quatTurn, quatTurn, quatTurn, map_mul, quatSandwich_mul, hs, smul_smul, mul_inv]

/-- The rotation by the conjugate is adjoint to the rotation. -/
theorem pairing_quatTurn (q : ℍ[ℝ]) (n v : ℝ × ℝ × ℝ) :
    pairing n (quatTurn q v) = pairing (quatTurn (star q) n) v := by
  have h := pairing_quatSandwich q n v
  simp only [pairing, quatTurn, Quaternion.normSq_star, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] at h ⊢
  linear_combination (Quaternion.normSq q)⁻¹ * h

/-- The sum of the squares of the coordinates of a nonzero vector is positive. -/
theorem pairing_self_pos {v : ℝ × ℝ × ℝ} (hv : v ≠ 0) : 0 < pairing v v := by
  simp only [pairing]
  rcases eq_or_ne v.1 0 with a | a
  · rcases eq_or_ne v.2.1 0 with b | b
    · rcases eq_or_ne v.2.2 0 with c | c
      · exact absurd (Prod.ext a (Prod.ext b c)) hv
      · nlinarith [mul_self_pos.2 c]
    · nlinarith [mul_self_pos.2 b, mul_self_nonneg v.2.2]
  · nlinarith [mul_self_pos.2 a, mul_self_nonneg v.2.1, mul_self_nonneg v.2.2]

/-- A nonzero vector is a positive multiple of the image of the vertical vector under a rotation
whose quaternion is joined to one by a segment that misses zero. -/
theorem exists_turn_onto {n : ℝ × ℝ × ℝ} (hn : n ≠ 0) :
    ∃ (g : ℍ[ℝ]) (c : ℝ), 0 < c ∧ (∀ r ∈ Icc (0 : ℝ) 1, (1 - r) • (1 : ℍ[ℝ]) + r • g ≠ 0) ∧
      quatTurn (star g) n = c • (0, 0, 1) := by
  set L := Real.sqrt (pairing n n) with hL
  have hp := pairing_self_pos hn
  have hLpos : 0 < L := Real.sqrt_pos.2 hp
  have hL2 : L ^ 2 = pairing n n := Real.sq_sqrt hp.le
  simp only [pairing] at hL2 hp
  by_cases h : n.1 = 0 ∧ n.2.1 = 0 ∧ n.2.2 < 0
  · obtain ⟨h1, h2, h3⟩ := h
    refine ⟨vecQuat (1, 0, 0), -n.2.2, by linarith, fun r _ hr => ?_, ?_⟩
    · have e1 := congrArg QuaternionAlgebra.re hr
      have e2 := congrArg QuaternionAlgebra.imI hr
      simp at e1 e2
      linarith
    · ext <;> simp [quatTurn, quatSandwich, quatVec, Quaternion.normSq_def', h1, h2]
  · -- the half way vector
    refine ⟨(L + n.2.2) • (1 : ℍ[ℝ]) + vecQuat (-n.2.1, n.1, 0), L, hLpos, fun r hr01 hr => ?_, ?_⟩
    · have e1 := congrArg QuaternionAlgebra.re hr
      have e2 := congrArg QuaternionAlgebra.imI hr
      have e3 := congrArg QuaternionAlgebra.imJ hr
      simp at e1 e2 e3
      rcases e2 with e2 | e2
      · simp [e2] at e1
      rcases e3 with e3 | e3
      · simp [e3] at e1
      rw [e2, e3] at hL2
      rcases lt_trichotomy n.2.2 0 with h3 | h3 | h3
      · exact h ⟨e3, e2, h3⟩
      · rw [h3] at hL2
        nlinarith
      · have hLn : L = n.2.2 := by nlinarith
        rw [hLn] at e1
        rcases hr01.1.lt_or_eq with hr0 | hr0
        · nlinarith [hr01.2, mul_pos hr0 h3]
        · rw [← hr0] at e1
          linarith
    · have hN : 0 < (L + n.2.2) ^ 2 + n.2.1 ^ 2 + n.1 ^ 2 := by
        by_contra hle
        have e1 : L + n.2.2 = 0 := by nlinarith [sq_nonneg n.2.1, sq_nonneg n.1]
        have e2 : n.2.1 = 0 := by nlinarith [sq_nonneg (L + n.2.2), sq_nonneg n.1]
        have e3 : n.1 = 0 := by nlinarith [sq_nonneg n.2.1, sq_nonneg (L + n.2.2)]
        exact h ⟨e3, e2, by linarith⟩
      have hN' := hN.ne'
      ext <;> simp [quatTurn, quatSandwich, quatVec, Quaternion.normSq_def'] <;> field_simp
      · right; linear_combination n.1 * hL2
      · right; linear_combination n.2.1 * hL2
      · linear_combination -(L + n.2.2) * hL2

/-- **Turns that keep a vector on the positive side and can be undone.** This is
`RibbonGraphB.exists_upright_turn` with any vector of positive height in place of the vertical
one. -/
theorem exists_turn_keeping {n : ℝ → ℝ × ℝ × ℝ} {v : ℝ × ℝ × ℝ} (hv : v ≠ 0)
    (hn : ContinuousOn n (Icc 0 1)) (hne : ∀ σ ∈ Icc (0 : ℝ) 1, n σ ≠ 0)
    (h0 : 0 < pairing (n 0) v) (h1 : 0 < pairing (n 1) v) :
    ∃ H : ℝ × ℝ → ℍ[ℝ], ContDiff ℝ ∞ H ∧ (∀ p, H p ≠ 0) ∧ (∀ u τ, τ ≤ 0 → H (u, τ) = 1) ∧
      (∀ u τ, 1 ≤ τ → H (u, τ) = 1) ∧ (∀ u τ, 1 ≤ u → H (u, τ) = 1) ∧
      (∀ u τ, u ≤ 0 → H (u, τ) = H (0, τ)) ∧
      ∀ τ, 0 < pairing (n (turnTime τ)) (quatTurn (H (0, τ)) v) := by
  obtain ⟨g, c, hc, hseg, hg⟩ := exists_turn_onto hv
  have hg0 : g ≠ 0 := by simpa using hseg 1 ⟨zero_le_one, le_rfl⟩
  have hgs : star g ≠ 0 := fun e => hg0 (by simpa using congrArg star e)
  have hvg : v = c • quatTurn g (0, 0, 1) := by
    have e := quatTurn_star_quatTurn hgs v
    rw [star_star, hg, quatTurn_smul] at e
    exact e.symm
  have hlin : ∀ q w, quatTurn q (c • w) = c • quatTurn q w := fun q w => quatTurn_smul q c w
  have hpair : ∀ w u : ℝ × ℝ × ℝ, pairing w (c • u) = c * pairing w u := fun w u => by
    simp [pairing]
    ring
  have hflip : ∀ σ, pairing (n σ) v = c * (quatTurn (star g) (n σ)).2.2 := fun σ => by
    rw [hvg, hpair, pairing_quatTurn]
    simp [pairing]
  have hcont : ContinuousOn (fun σ => quatTurn (star g) (n σ)) (Icc 0 1) := fun σ hσ =>
    ContinuousAt.comp_continuousWithinAt (g := fun z : ℍ[ℝ] × ℝ × ℝ × ℝ => quatTurn z.1 z.2)
      (f := fun σ => (star g, n σ)) (contDiffAt_quatTurn (p := (_, _)) hgs).continuousAt
      (continuousWithinAt_const.prodMk (hn σ hσ))
  obtain ⟨H, hH, hHne, a0, a1, a2, ac, aup⟩ := exists_upright_turn hcont
    (fun σ hσ e => hne σ hσ (by
      rw [← quatTurn_star_quatTurn hgs (n σ), e]
      simp [quatTurn, quatSandwich, quatVec]))
    (by rw [hflip 0] at h0; exact pos_of_mul_pos_right h0 hc.le)
    (by rw [hflip 1] at h1; exact pos_of_mul_pos_right h1 hc.le)
  have hN : Quaternion.normSq g ≠ 0 := Quaternion.normSq_ne_zero.2 hg0
  have hone : (Quaternion.normSq g)⁻¹ • (g * 1 * star g) = 1 := by
    rw [mul_one, Quaternion.self_mul_star, ← Quaternion.coe_smul, smul_eq_mul, inv_mul_cancel₀ hN,
      Quaternion.coe_one]
  refine ⟨fun p => (Quaternion.normSq g)⁻¹ • (g * H p * star g),
    ((contDiff_const.mul hH).mul contDiff_const).const_smul _,
    fun p => smul_ne_zero (inv_ne_zero hN) (mul_ne_zero (mul_ne_zero hg0 (hHne p)) hgs),
    fun u τ h => by simp only [a0 u τ h, hone], fun u τ h => by simp only [a1 u τ h, hone],
    fun u τ h => by simp only [a2 u τ h, hone], fun u τ h => by simp only [ac u τ h], fun τ => ?_⟩
  have e : quatTurn ((Quaternion.normSq g)⁻¹ • (g * H (0, τ) * star g)) v =
      c • quatTurn g (quatTurn (H (0, τ)) (0, 0, 1)) := by
    rw [quatTurn_smul_left (inv_ne_zero hN), quatTurn_mul, quatTurn_mul, hg, hlin, hlin]
  simp only [e, hpair]
  rw [pairing_quatTurn]
  exact mul_pos hc (aup τ)

end RibbonGraphB

end
