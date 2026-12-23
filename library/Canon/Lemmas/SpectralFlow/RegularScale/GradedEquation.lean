/-
Semilinear equations of a graded operator with the multiples of a kernel vector removed.
-/
import Canon.Lemmas.SpectralFlow.RegularScale.Semilinear

/-!
# Semilinear equations of a graded operator

If `G` is a symmetric idempotent that anticommutes with the grading law `G T = T (1 - G)` and `e`
is a kernel vector on the side of `1 - G`, then `G` and `1 - G - lineProjection e` are the
idempotents of a semilinear equation: the unknowns are the image of `G` and the equations the
orthogonal complement of `e` in the image of `1 - G`.

## Main definitions and results

* `SpectralFlow.SolvableOperator.lineProjection e`: the projection to the multiples of `e`.
* `SpectralFlow.SolvableOperator.isScaleBounded_lineProjection`: it is bounded in every order.
* `SpectralFlow.SolvableOperator.gradedEquation`: the equation.
-/

open Module UniformSpace
open scoped RealInnerProductSpace

noncomputable section

namespace SpectralFlow.SolvableOperator

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}
  (hT : SolvableOperator T)

/-- The orthogonal projection to the multiples of `e`, zero if `e = 0`. -/
def lineProjection (e : S) : S →ₗ[ℝ] S :=
  ((⟪e, e⟫)⁻¹ • (innerₛₗ ℝ e)).smulRight e

/-- The value of the projection. -/
theorem lineProjection_apply (e u : S) : lineProjection e u = ((⟪e, e⟫)⁻¹ * ⟪e, u⟫) • e := by
  simp [lineProjection]

/-- The projection is idempotent. -/
theorem lineProjection_lineProjection (e u : S) :
    lineProjection e (lineProjection e u) = lineProjection e u := by
  rcases eq_or_ne e 0 with rfl | he
  · simp [lineProjection_apply]
  · rw [lineProjection_apply, lineProjection_apply, real_inner_smul_right, mul_left_comm,
      inv_mul_cancel₀ (inner_self_ne_zero.2 he), mul_one]

include hT in
/-- The projection on a kernel vector is killed by the operator on both sides. -/
theorem lineProjection_apply_operator {e : S} (he : T e = 0) (u : S) :
    T (lineProjection e u) = 0 ∧ lineProjection e (T u) = 0 := by
  refine ⟨by rw [lineProjection_apply, map_smul, he, smul_zero], ?_⟩
  rw [lineProjection_apply, ← hT.isSymmetric e u, he, inner_zero_left, mul_zero, zero_smul]

/-- The projection to a line is bounded in every order. -/
theorem isScaleBounded_lineProjection (e : S) (m : ℕ) :
    hT.IsScaleBounded m m (lineProjection e) := by
  obtain ⟨C, -, hC⟩ := hT.exists_norm_pow_le (Nat.zero_le m)
  refine ⟨|(⟪e, e⟫)⁻¹| * ‖e‖ * ‖(hT.shiftEquiv ^ m) e‖ * C, fun u => ?_⟩
  rw [lineProjection_apply, map_smul, norm_smul, Real.norm_eq_abs, abs_mul]
  calc |(⟪e, e⟫)⁻¹| * |⟪e, u⟫| * ‖(hT.shiftEquiv ^ m) e‖
      ≤ |(⟪e, e⟫)⁻¹| * (‖e‖ * ‖u‖) * ‖(hT.shiftEquiv ^ m) e‖ := by
        gcongr
        exact abs_real_inner_le_norm e u
    _ ≤ |(⟪e, e⟫)⁻¹| * (‖e‖ * (C * ‖(hT.shiftEquiv ^ m) u‖)) * ‖(hT.shiftEquiv ^ m) e‖ := by
        gcongr
        simpa using hC u
    _ = _ := by ring

/-- The complement of a bounded map is bounded. -/
theorem isScaleBounded_one_sub_sub {m : ℕ} {P R : S →ₗ[ℝ] S} (hP : hT.IsScaleBounded m m P)
    (hR : hT.IsScaleBounded m m R) : hT.IsScaleBounded m m (1 - P - R) := by
  obtain ⟨C, hC⟩ := hP
  obtain ⟨D, hD⟩ := hR
  refine ⟨1 + C + D, fun u => ?_⟩
  simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub, add_mul, one_mul]
  exact (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
    (add_le_add le_rfl (hC u))) (hD u))

/-- The semilinear equation of a graded operator, the kernel vector `e` removed from the
equations. -/
def gradedEquation (G : End ℝ S) (hGG : ∀ u, G (G u) = G u) (hG : LinearMap.IsSymmetric G)
    (hGT : ∀ u, G (T u) = T (u - G u)) (hGb : ∀ m, hT.IsScaleBounded m m G) {e : S}
    (he : T e = 0) (hGe : G e = 0) (B : S →ₗ[ℝ] S →ₗ[ℝ] S)
    (hB : ∀ u v, G (B u v) = 0 ∧ ⟪e, B u v⟫ = 0)
    (hBb : ∀ m, 4 ≤ m → hT.IsScaleBounded₂ m m m B) (c : S) (hc : G c = 0 ∧ ⟪e, c⟫ = 0)
    (hs : ∀ (m : ℕ) (x : Completion S), (∀ n, x ∈ (hT.inclusion ^ n).range) →
      ∃ p, hT.embed m p = x) :
    SemilinearEquation hT :=
  have hGe' : ∀ u, lineProjection e (G u) = 0 := fun u => by
    rw [lineProjection_apply, ← hG e u, hGe, inner_zero_left, mul_zero, zero_smul]
  have heG : ∀ u, G (lineProjection e u) = 0 := fun u => by
    rw [lineProjection_apply, map_smul, hGe, smul_zero]
  have hfix : ∀ w, G w = 0 → ⟪e, w⟫ = 0 → w - G w - lineProjection e w = w := fun w h1 h2 => by
    rw [h1, lineProjection_apply, h2, mul_zero, zero_smul, sub_zero, sub_zero]
  { P := G
    Q := 1 - G - lineProjection e
    apply_P := hGG
    apply_Q := fun u => by
      simp [hGG, hGe', heG, lineProjection_lineProjection]
    apply_T_P := fun u => by
      simp only [LinearMap.sub_apply, Module.End.one_apply, hGT,
        (hT.lineProjection_apply_operator he u).2, sub_zero, map_sub, sub_sub_cancel]
    apply_T_Q := fun u => by
      simp only [LinearMap.sub_apply, Module.End.one_apply, hGT, map_sub,
        (hT.lineProjection_apply_operator he u).1, sub_zero]
    isScaleBounded_P := hGb
    isScaleBounded_Q := fun m =>
      hT.isScaleBounded_one_sub_sub (hGb m) (hT.isScaleBounded_lineProjection e m)
    B := B
    apply_Q_B := fun u v => hfix _ (hB u v).1 (hB u v).2
    isScaleBounded₂_B := hBb
    src := c
    apply_Q_src := hfix _ hc.1 hc.2
    exists_embed := hs }

end SpectralFlow.SolvableOperator
