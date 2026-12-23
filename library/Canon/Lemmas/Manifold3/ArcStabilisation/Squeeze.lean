import Canon.Lemmas.Analysis.SmoothReparam
import Canon.Lemmas.Manifold.LocalDiffeomorphChart
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Space squeezed into a neighbourhood of a half disc

Euclidean space embeds in every neighbourhood of the half disc `y = 0`, `0 ≤ z`, `x² + z² ≤ 1` with
the half circle fixed and the sign of the height kept.

The map is a composite of three. Radially, space goes onto a ball a little larger than the unit
ball, with the unit sphere fixed. Then the coordinate `y` is multiplied by a small number. Last, the
part of the ball below `z = 0` is pushed up to a small depth.
-/

open Set Metric Function
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.ArcStabilisation

/-- An increasing diffeomorphism of the line fixes `0 ≤ y` and pushes `-2 ≤ y` over `-η`. -/
theorem exists_lineDiffeomorph {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) : ∃ g : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ,
    StrictMono g ∧ (∀ y, 0 ≤ y → g y = y) ∧ ∀ y, -2 ≤ y → -η < g y := by
  obtain ⟨g, hg, -, hl, hr, -⟩ := SmoothReparam.exists_diffeomorph_eq_affine
    (a := -η / 2) (b := 0) (α₀ := η / 8) (β₀ := -η / 2 + η / 8 * (η / 2)) (α₁ := 1) (β₁ := 0)
    (by linarith) (by positivity) one_pos (by nlinarith)
  refine ⟨g, hg, fun y hy => by rw [hr y hy]; ring, fun y hy => lt_of_lt_of_le ?_ (hg.monotone hy)⟩
  rw [hl _ (by linarith)]
  nlinarith

/-- The diffeomorphism `(x, y, z) ↦ (a x, b y, g (a z))` of space. -/
def flatten (g : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3) where
  toFun p := !₂[a * p 0, b * p 1, g (a * p 2)]
  invFun p := !₂[a⁻¹ * p 0, b⁻¹ * p 1, a⁻¹ * g.symm (p 2)]
  left_inv p := by
    ext i
    fin_cases i <;> simp [ha, hb]
  right_inv p := by
    ext i
    fin_cases i <;> simp [ha, hb]
  contMDiff_toFun := by
    have hi : ∀ (c : ℝ) i, ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => c * p i :=
      fun c i => by fun_prop
    refine (contDiff_euclidean.2 fun i => ?_).contMDiff
    fin_cases i
    exacts [hi _ _, hi _ _, g.contMDiff.contDiff.comp (hi _ _)]
  contMDiff_invFun := by
    have hi : ∀ (c : ℝ) i, ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => c * p i :=
      fun c i => by fun_prop
    have h2 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p 2 := by fun_prop
    refine (contDiff_euclidean.2 fun i => ?_).contMDiff
    fin_cases i
    exacts [hi _ _, hi _ _, contDiff_const.mul (g.symm.contMDiff.contDiff.comp h2)]

/-- **Space is squeezed into a neighbourhood of the half disc.** -/
theorem exists_squeeze {W : Set (EuclideanSpace ℝ (Fin 3))} (hW : IsOpen W)
    (hdisc : ∀ q : EuclideanSpace ℝ (Fin 3), q 1 = 0 → 0 ≤ q 2 → q 0 ^ 2 + q 2 ^ 2 ≤ 1 → q ∈ W) :
    ∃ s : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ s ∧ Injective s ∧ range s ⊆ W ∧
      (∀ q, (s q) 2 ≤ 0 ↔ q 2 ≤ 0) ∧ (∀ q, 0 ≤ (s q) 2 ↔ 0 ≤ q 2) ∧
      ∀ q, q 1 = 0 → 0 ≤ q 2 → q 0 ^ 2 + q 2 ^ 2 = 1 → s q = q := by
  have hnorm : ∀ q : EuclideanSpace ℝ (Fin 3), ‖q‖ ^ 2 = q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 := fun q => by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  have hK : IsCompact
      {q : EuclideanSpace ℝ (Fin 3) | q 1 = 0 ∧ 0 ≤ q 2 ∧ q 0 ^ 2 + q 2 ^ 2 ≤ 1} := by
    refine (isCompact_closedBall 0 1).of_isClosed_subset ?_ fun q ⟨h1, _, h3⟩ => ?_
    · exact (isClosed_eq (PiLp.continuous_apply 2 _ 1) continuous_const).inter
        ((isClosed_le continuous_const (PiLp.continuous_apply 2 _ 2)).inter
          (isClosed_le (((PiLp.continuous_apply 2 _ 0).pow 2).add
            ((PiLp.continuous_apply 2 _ 2).pow 2)) continuous_const))
    · rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg q), hnorm, h1]
      linarith
  obtain ⟨ρ, hρ, hρW⟩ := hK.exists_thickening_subset_open hW fun q ⟨h1, h2, h3⟩ => hdisc q h1 h2 h3
  obtain ⟨k, hk, hk1, hkρ⟩ : ∃ k : ℝ, 0 < k ∧ k ≤ 1 ∧ 2 * k < ρ :=
    ⟨min 1 (ρ / 4), by positivity, min_le_left _ _, by linarith [min_le_right 1 (ρ / 4)]⟩
  obtain ⟨g, hg, hgpos, hgneg⟩ := exists_lineDiffeomorph hk hk1
  have hg0 : g 0 = 0 := hgpos 0 le_rfl
  have hc : (√k)⁻¹ ≠ 0 := by positivity
  have ha : 0 < √(1 + k) := by positivity
  have ha2 : √(1 + k) ^ 2 = 1 + k := Real.sq_sqrt (by positivity)
  let S := ContinuousLinearEquiv.toDiffeomorph
    (ContinuousLinearEquiv.smulLeft (Units.mk0 _ hc) : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] _)
  let e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) :=
    OpenPartialHomeomorph.univUnitBall
  let L := flatten g ha.ne' hk.ne'
  have he : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ e := fun p =>
    Manifold.isLocalDiffeomorphAt_of_symm_contMDiffOn e
      OpenPartialHomeomorph.contDiff_univUnitBall.contMDiff.contMDiffOn
      OpenPartialHomeomorph.contDiffOn_univUnitBall_symm.contMDiffOn (mem_univ p)
  have hball : ∀ q, ‖e (S q)‖ < 1 := fun q => mem_ball_zero_iff.1 (e.map_source (mem_univ (S q)))
  have hval : ∀ q, ∃ c : ℝ, 0 < c ∧ (‖q‖ = 1 → √(1 + k) * c = 1) ∧ e (S q) = c • q :=
    fun q => by
    refine ⟨(√(1 + ‖(√k)⁻¹ • q‖ ^ 2))⁻¹ * (√k)⁻¹, by positivity, fun hq => ?_, ?_⟩
    · have h : 1 + ‖(√k)⁻¹ • q‖ ^ 2 = (1 + k) / k := by
        rw [norm_smul, hq, mul_one, Real.norm_of_nonneg (by positivity), inv_pow,
          Real.sq_sqrt hk.le]
        field_simp
        ring
      rw [h, Real.sqrt_div (by positivity)]
      field_simp
    · rw [mul_smul]
      exact OpenPartialHomeomorph.univUnitBall_apply _
  have hB : ∀ q, (L ∘ e ∘ S) q =
      !₂[√(1 + k) * e (S q) 0, k * e (S q) 1, g (√(1 + k) * e (S q) 2)] := fun q => rfl
  have hsign : ∀ q, ∃ c : ℝ, 0 < c ∧ (L ∘ e ∘ S) q 2 = g (c * q 2) := fun q => by
    obtain ⟨c, hc0, -, hcq⟩ := hval q
    refine ⟨√(1 + k) * c, mul_pos ha hc0, ?_⟩
    change g (√(1 + k) * e (S q) 2) = _
    rw [hcq, PiLp.smul_apply, smul_eq_mul, mul_assoc]
  refine ⟨L ∘ e ∘ S, fun q => ?_, ?_, ?_, fun q => ?_, fun q => ?_, fun q h1 h2 h3 => ?_⟩
  · exact ((S.isLocalDiffeomorph q).comp (𝓡 3) _ (he _)).comp (𝓡 3) _ (L.isLocalDiffeomorph _)
  · exact L.injective.comp ((injOn_univ.1 e.injOn).comp S.injective)
  · rintro _ ⟨q, rfl⟩
    rw [hB]
    have hn : e (S q) 0 ^ 2 + e (S q) 1 ^ 2 + e (S q) 2 ^ 2 < 1 := by
      rw [← hnorm]
      exact (sq_lt_one_iff₀ (norm_nonneg _)).2 (hball q)
    generalize e (S q) 0 = x at hn ⊢
    generalize e (S q) 1 = t at hn ⊢
    generalize e (S q) 2 = y at hn ⊢
    set a := √(1 + k)
    have hx : |a * x| ≤ 1 + k := abs_le_of_sq_le_sq (by nlinarith) (by positivity)
    have hy : |a * y| ≤ 1 + k := abs_le_of_sq_le_sq (by nlinarith) (by positivity)
    have hy' := neg_le_of_abs_le hy
    have ht : |t| ≤ 1 := abs_le_of_sq_le_sq (by nlinarith) one_pos.le
    let s : ℝ := (1 + k)⁻¹
    have hs : s * (1 + k) = 1 := inv_mul_cancel₀ (by positivity)
    have hs0 : 0 < s := by positivity
    have hs1 : s < 1 := by nlinarith
    refine hρW (mem_thickening_iff.2 ⟨!₂[s * (a * x), 0, s * max (a * y) 0], ⟨rfl, ?_, ?_⟩, ?_⟩)
    · exact mul_nonneg hs0.le (le_max_right _ _)
    · have hm : max (a * y) 0 ^ 2 ≤ (a * y) ^ 2 := by
        rcases max_cases (a * y) 0 with h | h
        · rw [h.1]
        · rw [h.1]
          nlinarith
      have h1 : (a * x) ^ 2 + max (a * y) 0 ^ 2 ≤ 1 + k := by nlinarith
      have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg s)
      change (s * (a * x)) ^ 2 + (s * max (a * y) 0) ^ 2 ≤ 1
      nlinarith
    · have h1 : |a * x - s * (a * x)| ≤ k := by
        rw [show a * x - s * (a * x) = (1 - s) * (a * x) by ring, abs_mul,
          abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - s)]
        nlinarith
      have h2 : |g (a * y) - s * max (a * y) 0| ≤ k := by
        rcases le_total 0 (a * y) with h | h
        · rw [hgpos _ h, max_eq_left h, abs_le]
          constructor <;> nlinarith [le_of_abs_le hy]
        · have h3 := hg.monotone h
          rw [hg0] at h3
          rw [max_eq_right h, mul_zero, sub_zero, abs_le]
          exact ⟨(hgneg _ (by linarith)).le, by linarith⟩
      have h3 : |k * t - 0| ≤ k := by
        rw [sub_zero, abs_mul, abs_of_pos hk]
        nlinarith
      rw [EuclideanSpace.dist_eq, Real.sqrt_lt' hρ, Fin.sum_univ_three]
      have h1' := sq_le_sq' (neg_le_of_abs_le h1) (le_of_abs_le h1)
      have h2' := sq_le_sq' (neg_le_of_abs_le h2) (le_of_abs_le h2)
      have h3' := sq_le_sq' (neg_le_of_abs_le h3) (le_of_abs_le h3)
      simp only [Real.dist_eq, sq_abs]
      change (a * x - s * (a * x)) ^ 2 + (k * t - 0) ^ 2 + (g (a * y) - s * max (a * y) 0) ^ 2 < _
      nlinarith
  · obtain ⟨c, hc0, hc2⟩ := hsign q
    have h := hg.le_iff_le (a := c * q 2) (b := 0)
    rw [hg0, ← hc2] at h
    exact h.trans (by rw [← not_lt, ← not_lt, mul_pos_iff_of_pos_left hc0])
  · obtain ⟨c, hc0, hc2⟩ := hsign q
    have h := hg.le_iff_le (a := 0) (b := c * q 2)
    rw [hg0, ← hc2] at h
    exact h.trans (mul_nonneg_iff_of_pos_left hc0)
  · obtain ⟨c, hc0, hc1, hcq⟩ := hval q
    have hq : ‖q‖ = 1 := by
      rw [← pow_eq_one_iff_of_nonneg (norm_nonneg q) two_ne_zero, hnorm, h1]
      linarith
    rw [hB, hcq]
    ext i
    fin_cases i <;> simp [← mul_assoc, hc1 hq, h1, hgpos _ h2]

end Manifold3.ArcStabilisation
