/-
The index of a linear differential equation on the line with constant ends, in finite dimension.
-/
import Canon.Lemmas.Analysis.LinearEquationLine
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.EndOperator
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.EquationOperator
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The index in finite dimension

Let `M t` be operators of a space of finite dimension, constant for `t ≤ 0` and for `1 ≤ t`, the
constants diagonal without kernel.  A bounded solution of `v' = M v + f` is given by its value at
zero, with prescribed negative coefficients there and prescribed positive ones at one.  So the
index is the number of positive eigenvalues at `-∞` less that at `+∞`.

## Main results

* `FarTopology.InstantonClosed.Cylinder.exists_propagator`: the solution operator.
* `FarTopology.InstantonClosed.Cylinder.index_line`: the index.
-/

open Set Filter Topology Module Real MeasureTheory
open scoped RealInnerProductSpace BoundedContinuousFunction

noncomputable section

namespace FarTopology.InstantonClosed.Cylinder

/-- A solution of `c' = μ c` on a half line. -/
theorem eq_exp_mul_of_hasDerivAt {c : ℝ → ℝ} {μ : ℝ}
    (hc : ∀ s, 0 ≤ s → HasDerivAt c (μ * c s) s) {s : ℝ} (hs : 0 ≤ s) :
    c s = exp (μ * s) * c 0 := by
  set g : ℝ → ℝ := fun r => exp (-μ * r) * c r
  have hg : ∀ r ∈ Ici (0 : ℝ), HasDerivWithinAt g 0 (Ici 0) r := fun r hr => by
    have h1 : HasDerivAt (fun r => exp (-μ * r)) (exp (-μ * r) * -μ) r := by
      simpa using ((hasDerivAt_id r).const_mul (-μ)).exp
    exact ((h1.mul (hc r hr)).congr_deriv (by ring)).hasDerivWithinAt
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hg (C := 0)
    (fun r _ => by simp) (convex_Ici 0) (mem_Ici.2 (le_refl (0 : ℝ))) hs
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at h
  simp only [g, mul_zero, exp_zero, one_mul] at h
  rw [← h, ← mul_assoc, ← exp_add]
  simp

/-- A growing solution of `c' = μ c` bounded on a half line starts at zero. -/
theorem eq_zero_of_hasDerivAt_of_pos {c : ℝ → ℝ} {μ C : ℝ}
    (hc : ∀ s, 0 ≤ s → HasDerivAt c (μ * c s) s) (hμ : 0 < μ) (hb : ∀ s, 0 ≤ s → |c s| ≤ C) :
    c 0 = 0 := by
  by_contra h
  have hpos : 0 < |c 0| := abs_pos.2 h
  obtain ⟨n, hn⟩ := exists_nat_gt (C / (μ * |c 0|))
  have h1 := hb n n.cast_nonneg
  rw [eq_exp_mul_of_hasDerivAt hc n.cast_nonneg, abs_mul, abs_of_pos (exp_pos _)] at h1
  rw [div_lt_iff₀ (mul_pos hμ hpos)] at hn
  nlinarith [add_one_le_exp (μ * n)]

/-- A solution of `c' = μ c` which starts at zero if it grows is bounded by its start. -/
theorem abs_le_of_hasDerivAt {c : ℝ → ℝ} {μ : ℝ} (hc : ∀ s, 0 ≤ s → HasDerivAt c (μ * c s) s)
    (h0 : 0 < μ → c 0 = 0) {s : ℝ} (hs : 0 ≤ s) : |c s| ≤ |c 0| := by
  rw [eq_exp_mul_of_hasDerivAt hc hs, abs_mul, abs_of_pos (exp_pos _)]
  rcases lt_or_ge 0 μ with h | h
  · simp [h0 h]
  · exact mul_le_of_le_one_left (abs_nonneg _)
      (exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg h hs))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The solution operator of `v' = M v` from the time zero, with its inverse. -/
theorem exists_propagator {M : ℝ → E →L[ℝ] E} (hM : Continuous M) :
    ∃ Φ Ψ : ℝ → E →L[ℝ] E, Φ 0 = 1 ∧ Ψ 0 = 1 ∧ (∀ t, HasDerivAt Φ (M t * Φ t) t) ∧
      (∀ t, HasDerivAt Ψ (-(Ψ t * M t)) t) ∧ ∀ t, Ψ t * Φ t = 1 ∧ Φ t * Ψ t = 1 := by
  obtain ⟨Φ, hΦ0, hΦ⟩ := LinearEquationLine.exists_solution hM
  obtain ⟨W, hW0, hW⟩ := LinearEquationLine.exists_solution
    (ω := fun t => MulOpposite.op (-(M t)))
    (MulOpposite.continuous_op.comp hM.neg)
  set u := (MulOpposite.opContinuousLinearEquiv ℝ :
    (E →L[ℝ] E) ≃L[ℝ] (E →L[ℝ] E)ᵐᵒᵖ).symm
  set Ψ : ℝ → E →L[ℝ] E := fun t => u (W t)
  have hΨ : ∀ t, HasDerivAt Ψ (-(Ψ t * M t)) t := fun t => by
    refine ((u : (E →L[ℝ] E)ᵐᵒᵖ →L[ℝ] (E →L[ℝ] E)).hasFDerivAt.comp_hasDerivAt t
      (hW t)).congr_deriv ?_
    simp [Ψ, u]
  have hΨ0 : Ψ 0 = 1 := by simp [Ψ, u, hW0]
  have hleft : ∀ t, Ψ t * Φ t = 1 := fun t => by
    have hd : ∀ s, HasDerivAt (fun r => Ψ r * Φ r) 0 s := fun s =>
      ((hΨ s).mul (hΦ s)).congr_deriv (by simp [mul_assoc])
    have h := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
      (fun s => (hd s).deriv) t 0
    simpa [hΦ0, hΨ0] using h
  refine ⟨Φ, Ψ, hΦ0, hΨ0, hΦ, hΨ, fun t => ⟨hleft t, ?_⟩⟩
  have hl : Function.LeftInverse (Ψ t) (Φ t) := fun x => by
    simpa using DFunLike.congr_fun (hleft t) x
  have hs : Function.Surjective (Φ t) :=
    (Φ t).toLinearMap.surjective_of_injective hl.injective
  exact ContinuousLinearMap.ext fun x => hl.rightInverse_of_surjective hs x

variable {ι ι' : Type*} [Fintype ι] [Fintype ι']

omit [FiniteDimensional ℝ E] in
/-- The coefficient of a solution in a basis that diagonalises the operator. -/
theorem hasDerivAt_inner_of_hasDerivAt (b : OrthonormalBasis ι ℝ E) {T : E →L[ℝ] E} {d : ι → ℝ}
    (hT : ∀ k, T (b k) = d k • b k) {v : ℝ → E} {f : E} {s : ℝ}
    (hv : HasDerivAt v (f + T (v s)) s) (k : ι) :
    HasDerivAt (fun r => ⟪b k, v r⟫) (⟪b k, f⟫ + d k * ⟪b k, v s⟫) s := by
  classical
  refine ((hasDerivAt_const s (b k)).inner ℝ hv).congr_deriv ?_
  have h : ⟪b k, T (v s)⟫ = d k * ⟪b k, v s⟫ := by
    conv_lhs => rw [← b.sum_repr' (v s)]
    simp only [map_sum, map_smul, hT, inner_sum, real_inner_smul_right,
      orthonormal_iff_ite.1 b.orthonormal, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
    ring
  simp [inner_add_right, h]

/-- The weak equation in finite dimension is the equation. -/
theorem isWeak_line_iff {M : ℝ → E →L[ℝ] E} {f v : ℝ → E} :
    IsWeak (LinearMap.id : E →ₗ[ℝ] E) 0 (fun t => -M t) f v ↔
      ∀ t, HasDerivAt v (f t + M t (v t)) t := by
  refine ⟨fun h t => ?_, fun h φ t => ?_⟩
  · set b := stdOrthonormalBasis ℝ E
    have hsum : v = fun s => ∑ k, ⟪v s, b k⟫ • b k := funext fun s => by
      conv_lhs => rw [← b.sum_repr' (v s)]
      simp [real_inner_comm (b _)]
    refine ((HasDerivAt.fun_sum fun k _ => ((h (b k) t).smul_const (b k))).congr_of_eventuallyEq
      (Eventually.of_forall (congrFun hsum))).congr_deriv ?_
    simp only [LinearMap.id_apply, LinearMap.zero_apply, inner_zero_right, sub_zero, neg_apply,
      inner_neg_left, sub_neg_eq_add, ← inner_add_left]
    conv_rhs => rw [← b.sum_repr' (f t + M t (v t))]
    simp [real_inner_comm (b _)]
  · refine ((h t).inner ℝ (hasDerivAt_const t φ)).congr_deriv ?_
    simp [inner_add_left]

/-- The bounded solution on the line for a constant diagonal operator without kernel. -/
theorem exists_constantGreen (b : OrthonormalBasis ι ℝ E) {d : ι → ℝ} (h0 : ∀ k, d k ≠ 0) :
    ∃ G : (ℝ →ᵇ E) →L[ℝ] (ℝ →ᵇ E),
      (∀ f k t, HasDerivAt (fun r => ⟪b k, G f r⟫) (⟪b k, f t⟫ + d k * ⟪b k, G f t⟫) t) ∧
      ∀ (f v : ℝ →ᵇ E), (∀ k t, HasDerivAt (fun r => ⟪b k, v r⟫)
        (⟪b k, f t⟫ + d k * ⟪b k, v t⟫) t) → G f = v := by
  have hfin : ∀ N : ℝ, ∃ F : Finset ι, ∀ k ∉ F, N ≤ |-d k| :=
    fun N => ⟨Finset.univ, fun k hk => absurd (Finset.mem_univ k) hk⟩
  obtain ⟨μ, hμ, hlam⟩ := exists_gap (lam := fun k => -d k) (fun k => neg_ne_zero.2 (h0 k)) hfin
  set B := b.toHilbertBasis
  have hB : ∀ k, B k = b k := fun k => by simp [B]
  have hiff : ∀ f v : ℝ → E, IsSolution B (fun k => -d k) f v ↔
      ∀ k t, HasDerivAt (fun r => ⟪b k, v r⟫) (⟪b k, f t⟫ + d k * ⟪b k, v t⟫) t := fun f v => by
    simp only [IsSolution, hB, neg_mul, sub_neg_eq_add]
  refine ⟨diagGreen hμ hlam hfin, fun f => (hiff _ _).1 (isSolution_diagGreen hμ hlam hfin f),
    fun f v hv => IsSolution.ext hμ hlam (isSolution_diagGreen hμ hlam hfin f) ((hiff _ _).2 hv)⟩

omit [FiniteDimensional ℝ E] in
/-- The coefficients of two bounded solutions agree at the origin of a half line, forwards or
backwards, where they grow. -/
theorem inner_eq_of_bounded_half (b : OrthonormalBasis ι ℝ E) {T : E →L[ℝ] E} {d : ι → ℝ}
    (hT : ∀ k, T (b k) = d k • b k) {f v g : ℝ → E} {t₀ σ C : ℝ} {k : ι}
    (hv : ∀ s, 0 ≤ s → HasDerivAt v (f (t₀ + σ * s) + T (v (t₀ + σ * s))) (t₀ + σ * s))
    (hg : ∀ t, HasDerivAt (fun r => ⟪b k, g r⟫) (⟪b k, f t⟫ + d k * ⟪b k, g t⟫) t)
    (hσ : 0 < σ * d k) (hb : ∀ s, 0 ≤ s → ‖v (t₀ + σ * s)‖ + ‖g (t₀ + σ * s)‖ ≤ C) :
    ⟪b k, v t₀⟫ = ⟪b k, g t₀⟫ := by
  have h := eq_zero_of_hasDerivAt_of_pos (μ := σ * d k) (C := C)
    (c := fun s => ⟪b k, v (t₀ + σ * s)⟫ - ⟪b k, g (t₀ + σ * s)⟫) (fun s hs => ?_) hσ fun s hs => ?_
  · simpa [sub_eq_zero] using h
  · have hl : HasDerivAt (fun r => t₀ + σ * r) σ s := by
      simpa using ((hasDerivAt_id s).const_mul σ).const_add t₀
    refine (((hasDerivAt_inner_of_hasDerivAt b hT (hv s hs) k).sub (hg _)).comp s hl).congr_deriv ?_
    ring
  · refine (abs_sub _ _).trans ((add_le_add ?_ ?_).trans (hb s hs)) <;>
      simpa [b.orthonormal.1 k] using abs_real_inner_le_norm (b k) _

omit [FiniteDimensional ℝ E] in
/-- A solution with the coefficients of a bounded one at the origin of a half line where they
grow is bounded there. -/
theorem exists_norm_le_half (b : OrthonormalBasis ι ℝ E) {T : E →L[ℝ] E} {d : ι → ℝ}
    (hT : ∀ k, T (b k) = d k • b k) {f v g : ℝ → E} {t₀ σ C : ℝ}
    (hv : ∀ s, 0 ≤ s → HasDerivAt v (f (t₀ + σ * s) + T (v (t₀ + σ * s))) (t₀ + σ * s))
    (hg : ∀ k t, HasDerivAt (fun r => ⟪b k, g r⟫) (⟪b k, f t⟫ + d k * ⟪b k, g t⟫) t)
    (hgb : ∀ t, ‖g t‖ ≤ C) (h0 : ∀ k, 0 < σ * d k → ⟪b k, v t₀⟫ = ⟪b k, g t₀⟫) :
    ∃ R, ∀ s, 0 ≤ s → ‖v (t₀ + σ * s)‖ ≤ R := by
  refine ⟨∑ k, (|⟪b k, v t₀⟫ - ⟪b k, g t₀⟫| + C), fun s hs => ?_⟩
  conv_lhs => rw [← b.sum_repr' (v (t₀ + σ * s))]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_smul, b.orthonormal.1 k, mul_one, Real.norm_eq_abs]
  have h := abs_le_of_hasDerivAt (μ := σ * d k)
    (c := fun s => ⟪b k, v (t₀ + σ * s)⟫ - ⟪b k, g (t₀ + σ * s)⟫) (fun r hr => ?_)
    (fun hk => by simp [h0 k hk]) hs
  · simp only [mul_zero, add_zero] at h
    have h1 : |⟪b k, g (t₀ + σ * s)⟫| ≤ C := le_trans
      (by simpa [b.orthonormal.1 k] using abs_real_inner_le_norm (b k) (g (t₀ + σ * s))) (hgb _)
    linarith [abs_sub_abs_le_abs_sub ⟪b k, v (t₀ + σ * s)⟫ ⟪b k, g (t₀ + σ * s)⟫]
  · have hl : HasDerivAt (fun r => t₀ + σ * r) σ r := by
      simpa using ((hasDerivAt_id r).const_mul σ).const_add t₀
    refine (((hasDerivAt_inner_of_hasDerivAt b hT (hv r hr) k).sub (hg k _)).comp r hl).congr_deriv
      ?_
    ring

variable {M : ℝ → E →L[ℝ] E} {Mm Mp : E →L[ℝ] E}

/-- **The index on the line.** -/
theorem index_line (hM : Continuous M) (hl : ∀ t ≤ 0, M t = Mm) (hr : ∀ t, 1 ≤ t → M t = Mp)
    (bm : OrthonormalBasis ι ℝ E) {μ : ι → ℝ} (hμ : ∀ k, Mm (bm k) = μ k • bm k)
    (hμ0 : ∀ k, μ k ≠ 0) (bp : OrthonormalBasis ι' ℝ E) {ν : ι' → ℝ}
    (hν : ∀ k, Mp (bp k) = ν k • bp k) (hν0 : ∀ k, ν k ≠ 0) :
    index (LinearMap.id : E →ₗ[ℝ] E) 0 (fun t => -M t) =
      Nat.card {k // 0 < μ k} - Nat.card {k // 0 < ν k} := by
  classical
  obtain ⟨Φ, Ψ, hΦ0, hΨ0, hΦ, hΨ, hinv⟩ := exists_propagator hM
  have hΨΦ : ∀ t x, Ψ t (Φ t x) = x := fun t x => by
    simpa using DFunLike.congr_fun (hinv t).1 x
  have hΦΨ : ∀ t x, Φ t (Ψ t x) = x := fun t x => by
    simpa using DFunLike.congr_fun (hinv t).2 x
  obtain ⟨Gm, hGm, hGm'⟩ := exists_constantGreen bm hμ0
  obtain ⟨Gp, hGp, hGp'⟩ := exists_constantGreen bp hν0
  have hcΨ : Continuous Ψ := continuous_iff_continuousAt.2 fun t => (hΨ t).continuousAt
  have hci : ∀ f : ℝ →ᵇ E, Continuous fun s => Ψ s (f s) := fun f => hcΨ.clm_apply f.continuous
  let u : (ℝ →ᵇ E) →ₗ[ℝ] E :=
    { toFun := fun f => ∫ s in (0 : ℝ)..1, Ψ s (f s)
      map_add' := fun f g => by
        simpa using intervalIntegral.integral_add
          ((hci f).intervalIntegrable 0 1) ((hci g).intervalIntegrable 0 1)
      map_smul' := fun c f => by simp }
  have hsol : ∀ (f : ℝ →ᵇ E) (v : ℝ → E), (∀ t, HasDerivAt v (f t + M t (v t)) t) →
      ∀ t, v t = Φ t (v 0 + ∫ s in (0 : ℝ)..t, Ψ s (f s)) := fun f v hv t => by
    have hd : ∀ r, HasDerivAt (fun r => Ψ r (v r) - ∫ s in (0 : ℝ)..r, Ψ s (f s)) 0 r := fun r =>
      (((hΨ r).clm_apply (hv r)).sub ((hci f).integral_hasStrictDerivAt 0 r).hasDerivAt).congr_deriv
        (by simp [map_add])
    have h := is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt)
      (fun r => (hd r).deriv) t 0
    simp only [hΨ0, one_apply_eq_self, intervalIntegral.integral_same, sub_zero,
      sub_eq_iff_eq_add] at h
    rw [← h, hΦΨ]
  set J := {k // μ k < 0}
  set J' := {k // 0 < ν k}
  let Λ : E →ₗ[ℝ] (J → ℝ) × (J' → ℝ) :=
    (LinearMap.pi fun k : J => (innerSL ℝ (bm k.1)).toLinearMap).prod
      (LinearMap.pi fun k : J' => (innerSL ℝ (bp k.1)).toLinearMap ∘ₗ (Φ 1).toLinearMap)
  let Ξ : (ℝ →ᵇ E) →ₗ[ℝ] (J → ℝ) × (J' → ℝ) :=
    (LinearMap.pi fun k : J => (innerSL ℝ (bm k.1)).toLinearMap ∘ₗ
        (BoundedContinuousFunction.evalCLM ℝ (0 : ℝ)).toLinearMap ∘ₗ Gm.toLinearMap).prod
      (LinearMap.pi fun k : J' => (innerSL ℝ (bp k.1)).toLinearMap ∘ₗ
        ((BoundedContinuousFunction.evalCLM ℝ (1 : ℝ)).toLinearMap ∘ₗ Gp.toLinearMap -
          (Φ 1).toLinearMap ∘ₗ u))
  have hleft : ∀ {v : ℝ → E} {f : ℝ →ᵇ E}, (∀ t, HasDerivAt v (f t + M t (v t)) t) → ∀ s, 0 ≤ s →
      HasDerivAt v (f (0 + -1 * s) + Mm (v (0 + -1 * s))) (0 + -1 * s) := fun hv s hs => by
    rw [← hl (0 + -1 * s) (by linarith)]; exact hv _
  have hright : ∀ {v : ℝ → E} {f : ℝ →ᵇ E}, (∀ t, HasDerivAt v (f t + M t (v t)) t) → ∀ s, 0 ≤ s →
      HasDerivAt v (f (1 + 1 * s) + Mp (v (1 + 1 * s))) (1 + 1 * s) := fun hv s hs => by
    rw [← hr (1 + 1 * s) (by linarith)]; exact hv _
  -- the values at zero of the bounded solutions
  have hfwd : ∀ f v : ℝ →ᵇ E, (∀ t, HasDerivAt v (f t + M t (v t)) t) → Λ (v 0) = Ξ f := by
    intro f v hv
    refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
    · exact inner_eq_of_bounded_half bm hμ (σ := -1) (t₀ := 0) (g := Gm f) (C := ‖v‖ + ‖Gm f‖)
        (hleft hv) (hGm f k.1) (by linarith [k.2])
        fun s _ => add_le_add (v.norm_coe_le_norm _) ((Gm f).norm_coe_le_norm _)
    · have h := inner_eq_of_bounded_half bp hν (σ := 1) (t₀ := 1) (g := Gp f)
        (C := ‖v‖ + ‖Gp f‖) (hright hv) (hGp f k.1) (by linarith [k.2])
        fun s _ => add_le_add (v.norm_coe_le_norm _) ((Gp f).norm_coe_le_norm _)
      rw [hsol f v hv 1, map_add] at h
      show ⟪bp k.1, Φ 1 (v 0)⟫ = ⟪bp k.1, Gp f 1 - Φ 1 (u f)⟫
      rw [inner_sub_right, eq_sub_iff_add_eq, ← inner_add_right]
      exact h
  have hbwd : ∀ (f : ℝ →ᵇ E) (x : E), Λ x = Ξ f →
      ∃ v : ℝ →ᵇ E, (∀ t, HasDerivAt v (f t + M t (v t)) t) ∧ v 0 = x := by
    intro f x hx
    set v : ℝ → E := fun t => Φ t (x + ∫ s in (0 : ℝ)..t, Ψ s (f s)) with hvdef
    have hv0 : v 0 = x := by simp [v, hΦ0]
    have hv : ∀ t, HasDerivAt v (f t + M t (v t)) t := fun t =>
      ((hΦ t).clm_apply
        (((hci f).integral_hasStrictDerivAt 0 t).hasDerivAt.const_add x)).congr_deriv
        (by rw [hΦΨ]; simp only [mul_apply_eq_comp, v]; abel)
    have hvc : Continuous v := continuous_iff_continuousAt.2 fun t => (hv t).continuousAt
    obtain ⟨Rm, hRm⟩ := exists_norm_le_half bm hμ (σ := -1) (t₀ := 0) (g := Gm f) (hleft hv)
      (hGm f) (Gm f).norm_coe_le_norm fun k hk => by
      have h := congrFun (congrArg Prod.fst hx) ⟨k, by linarith⟩
      simpa [Λ, Ξ, hv0] using h
    obtain ⟨Rp, hRp⟩ := exists_norm_le_half bp hν (σ := 1) (t₀ := 1) (g := Gp f) (hright hv)
      (hGp f) (Gp f).norm_coe_le_norm fun k hk => by
      have h : ⟪bp k, Φ 1 x⟫ = ⟪bp k, Gp f 1 - Φ 1 (u f)⟫ :=
        congrFun (congrArg Prod.snd hx) ⟨k, by linarith⟩
      rw [inner_sub_right, eq_sub_iff_add_eq, ← inner_add_right, ← map_add] at h
      exact h
    obtain ⟨R0, hR0⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      hvc.continuousOn
    refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup v hvc (max Rm (max R0 Rp)) fun t => ?_,
      hv, hv0⟩
    rcases le_or_gt t 0 with h | h
    · exact le_max_of_le_left (by simpa using hRm (-t) (by linarith))
    rcases le_or_gt t 1 with h' | h'
    · exact le_max_of_le_right (le_max_of_le_left (hR0 t ⟨h.le, h'⟩))
    · exact le_max_of_le_right (le_max_of_le_right (by simpa using hRp (t - 1) (by linarith)))
  -- the solutions
  set S₀ := solutions (LinearMap.id : E →ₗ[ℝ] E) 0 fun t => -M t
  set R₀ := rightHandSides (LinearMap.id : E →ₗ[ℝ] E) 0 fun t => -M t
  have hmemS : ∀ v : S₀, ∀ t, HasDerivAt (v : ℝ →ᵇ E)
      ((0 : ℝ →ᵇ E) t + M t ((v : ℝ →ᵇ E) t)) t := fun v => isWeak_line_iff.1 v.2
  let r : S₀ →ₗ[ℝ] LinearMap.ker Λ :=
    LinearMap.codRestrict _
      ((BoundedContinuousFunction.evalCLM ℝ (0 : ℝ)).toLinearMap ∘ₗ S₀.subtype) fun v =>
      (hfwd 0 v (hmemS v)).trans (map_zero Ξ)
  have hinjr : Function.Injective r := (injective_iff_map_eq_zero r).2 fun v hv => by
    have h0 : (v : ℝ →ᵇ E) 0 = 0 := congrArg Subtype.val hv
    refine Subtype.ext (DFunLike.ext _ _ fun t => ?_)
    rw [hsol 0 _ (hmemS v) t, h0]
    simp
  have hsurjr : Function.Surjective r := fun ⟨x, hx⟩ => by
    obtain ⟨v, hv, hv0⟩ := hbwd 0 x (hx.trans (map_zero Ξ).symm)
    exact ⟨⟨v, isWeak_line_iff.2 hv⟩, Subtype.ext hv0⟩
  -- the right hand sides
  have hR : R₀ = LinearMap.ker ((LinearMap.range Λ).mkQ ∘ₗ Ξ) := by
    ext f
    rw [LinearMap.ker_comp, Submodule.ker_mkQ, Submodule.mem_comap]
    exact ⟨fun ⟨v, hv⟩ => ⟨v 0, hfwd f v (isWeak_line_iff.1 hv)⟩, fun ⟨x, hx⟩ =>
      (hbwd f x hx).imp fun v hv => isWeak_line_iff.2 hv.1⟩
  have hΞ : Function.Surjective Ξ := by
    intro yz
    -- a constant right hand side gives the coefficients at zero
    set y : E := ∑ k : J, yz.1 k • bm k.1
    have hy : Gm (BoundedContinuousFunction.const ℝ (-Mm y)) =
        BoundedContinuousFunction.const ℝ y := hGm' _ _ fun k t => by
      simpa using hasDerivAt_inner_of_hasDerivAt bm hμ (v := fun _ => y) (f := -Mm y) (s := t)
        (by simpa using hasDerivAt_const t y) k
    -- one inside the unit interval gives those at one
    set z := (yz.2 - (Ξ (BoundedContinuousFunction.const ℝ (-Mm y))).2)
    set w : E := Ψ 1 (-∑ k : J', z k • bp k.1)
    have hcΦ : Continuous Φ := continuous_iff_continuousAt.2 fun t => (hΦ t).continuousAt
    have hsc : Continuous (deriv smoothTransition) :=
      (smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
    have hs0 : ∀ t, t ∉ Icc (0 : ℝ) 1 → deriv smoothTransition t = 0 := fun t ht => by
      simp only [mem_Icc, not_and_or, not_le] at ht
      rcases ht with h | h
      · rw [(Filter.eventuallyEq_of_mem (Iio_mem_nhds h) fun s (hs : s < 0) =>
          smoothTransition.zero_of_nonpos hs.le).deriv_eq]
        simp
      · rw [(Filter.eventuallyEq_of_mem (Ioi_mem_nhds h) fun s (hs : 1 < s) =>
          smoothTransition.one_of_one_le hs.le).deriv_eq]
        simp
    have hzero : ∀ t, t ≤ 0 ∨ 1 ≤ t → deriv smoothTransition t = 0 := fun t ht => by
      have hcl : IsClosed {t | deriv smoothTransition t = 0} := isClosed_eq hsc continuous_const
      rcases ht with h | h
      · exact closure_minimal (fun s (hs : s < 0) => hs0 s (by simp [hs])) hcl
          (show t ∈ closure (Iio (0 : ℝ)) by rwa [closure_Iio])
      · exact closure_minimal (fun s (hs : 1 < s) => hs0 s (by simp [hs])) hcl
          (show t ∈ closure (Ioi (1 : ℝ)) by rwa [closure_Ioi])
    have hc' : Continuous fun t => deriv smoothTransition t • Φ t w :=
      hsc.smul (hcΦ.clm_apply continuous_const)
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      hc'.continuousOn
    set f := BoundedContinuousFunction.ofNormedAddCommGroup _ hc' (max C 0) fun t => by
      by_cases h : t ∈ Icc (0 : ℝ) 1
      · exact le_max_of_le_left (hC t h)
      · simp [hs0 t h]
    have hf : ∀ t, f t = deriv smoothTransition t • Φ t w := fun t => rfl
    have huf : u f = w := by
      show ∫ s in (0 : ℝ)..1, Ψ s (f s) = w
      simp only [hf, map_smul, hΨΦ, intervalIntegral.integral_smul_const]
      rw [intervalIntegral.integral_deriv_eq_sub
        (fun s _ => ((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero s))
        (hsc.intervalIntegrable _ _)]
      simp
    refine ⟨BoundedContinuousFunction.const ℝ (-Mm y) + f, Prod.ext (funext fun k => ?_)
      (funext fun k => ?_)⟩
    · have hGf : ⟪bm k.1, Gm f 0⟫ = 0 := by
        have h := inner_eq_of_bounded_half bm hμ (σ := -1) (t₀ := 0) (g := Gm f) (f := f)
          (v := fun _ => 0) (C := ‖Gm f‖) (fun s hs => by
            simpa [hf, hzero (-s) (.inl (by linarith))] using hasDerivAt_const (-s) (0 : E))
          (hGm f k.1) (by linarith [k.2]) fun s _ => by
            simpa using (Gm f).norm_coe_le_norm _
        simpa using h.symm
      show ⟪bm k.1, Gm (BoundedContinuousFunction.const ℝ (-Mm y) + f) 0⟫ = yz.1 k
      rw [map_add, BoundedContinuousFunction.add_apply, inner_add_right, hGf, hy, add_zero,
        BoundedContinuousFunction.const_apply]
      exact (bm.orthonormal.comp _ Subtype.val_injective).inner_right_fintype yz.1 k
    · have hGf : ⟪bp k.1, Gp f 1⟫ = 0 := by
        have h := inner_eq_of_bounded_half bp hν (σ := 1) (t₀ := 1) (g := Gp f) (f := f)
          (v := fun _ => 0) (C := ‖Gp f‖) (fun s hs => by
            simpa [hf, hzero (1 + s) (.inr (by linarith))] using hasDerivAt_const (1 + s) (0 : E))
          (hGp f k.1) (by linarith [k.2]) fun s _ => by
            simpa using (Gp f).norm_coe_le_norm _
        simpa using h.symm
      have hwk : (Ξ f).2 k = z k := by
        have : ⟪bp k.1, Gp f 1⟫ - ⟪bp k.1, Φ 1 (u f)⟫ = z k := by
          rw [hGf, huf, hΦΨ, inner_neg_right, zero_sub, neg_neg]
          exact (bp.orthonormal.comp _ Subtype.val_injective).inner_right_fintype z k
        simpa [Ξ, inner_sub_right] using this
      rw [map_add, Prod.snd_add, Pi.add_apply, hwk]
      simp [z]
  have hquot : finrank ℝ ((ℝ →ᵇ E) ⧸ R₀) =
      finrank ℝ (((J → ℝ) × (J' → ℝ)) ⧸ LinearMap.range Λ) := by
    rw [hR]
    exact (LinearMap.quotKerEquivOfSurjective ((LinearMap.range Λ).mkQ ∘ₗ Ξ)
      ((LinearMap.range Λ).mkQ_surjective.comp hΞ)).finrank_eq
  have hkerdim : finrank ℝ S₀ = finrank ℝ (LinearMap.ker Λ) :=
    (LinearEquiv.ofBijective r ⟨hinjr, hsurjr⟩).finrank_eq
  have h1 := Λ.finrank_range_add_finrank_ker
  have h2 := (LinearMap.range Λ).finrank_quotient_add_finrank
  have h3 : finrank ℝ ((J → ℝ) × (J' → ℝ)) = Fintype.card J + Fintype.card J' := by
    rw [finrank_prod, finrank_fintype_fun_eq_card, finrank_fintype_fun_eq_card]
  have h4 : Fintype.card J + Fintype.card {k // 0 < μ k} = finrank ℝ E := by
    have e : Fintype.card {k // 0 < μ k} = Fintype.card {k // ¬ μ k < 0} :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun k =>
        ⟨fun h => h.le.not_gt, fun h => (not_lt.1 h).lt_of_ne (hμ0 k).symm⟩)
    rw [finrank_eq_card_basis bm.toBasis, e, ← Fintype.card_sum]
    exact Fintype.card_congr (Equiv.sumCompl fun k => μ k < 0)
  show (finrank ℝ S₀ : ℤ) - finrank ℝ ((ℝ →ᵇ E) ⧸ R₀) = _
  rw [hkerdim, hquot, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  omega

end FarTopology.InstantonClosed.Cylinder
