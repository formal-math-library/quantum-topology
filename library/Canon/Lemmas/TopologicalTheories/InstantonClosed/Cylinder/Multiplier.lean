/-
Multiplication operators on bounded continuous paths and their approximation by finite rank.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Multipliers of bounded continuous paths

A bounded continuous path `m` of operators acts on bounded continuous paths pointwise.  If `m`
vanishes outside a compact interval and `G` is a bounded operator on paths which is close to one
with values in a space of finite dimension, Lipschitz in time, then the product is close to an
operator of finite rank: interpolate linearly between the values at the points of a grid.

## Main definitions

* `FarTopology.InstantonClosed.Cylinder.mulOp m`: the pointwise action.
* `FarTopology.InstantonClosed.Cylinder.hat h j`: the piecewise linear functions of a grid.

## Main results

* `FarTopology.InstantonClosed.Cylinder.exists_finiteRank_mulOp_comp`: the approximation.
-/

open Set Filter Topology Real
open scoped BoundedContinuousFunction

noncomputable section

namespace FarTopology.InstantonClosed.Cylinder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The pointwise action of a bounded continuous path of operators. -/
def mulOp (m : ℝ →ᵇ (E →L[ℝ] F)) : (ℝ →ᵇ E) →L[ℝ] (ℝ →ᵇ F) :=
  LinearMap.mkContinuous
    { toFun := fun f => BoundedContinuousFunction.ofNormedAddCommGroup (fun t => m t (f t))
        (m.continuous.clm_apply f.continuous) (‖m‖ * ‖f‖) fun t =>
        ((m t).le_opNorm _).trans (mul_le_mul (m.norm_coe_le_norm t) (f.norm_coe_le_norm t)
          (norm_nonneg _) (norm_nonneg m))
      map_add' := fun f g => by ext t; simp
      map_smul' := fun c f => by ext t; simp }
    ‖m‖ fun f => BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _
      (mul_nonneg (norm_nonneg m) (norm_nonneg f)) fun t =>
        ((m t).le_opNorm _).trans (mul_le_mul (m.norm_coe_le_norm t) (f.norm_coe_le_norm t)
          (norm_nonneg _) (norm_nonneg m))

/-- The value of the pointwise action. -/
@[simp]
theorem mulOp_apply (m : ℝ →ᵇ (E →L[ℝ] F)) (f : ℝ →ᵇ E) (t : ℝ) : mulOp m f t = m t (f t) := rfl

/-- The pointwise action is bounded by the path of operators. -/
theorem norm_mulOp_le (m : ℝ →ᵇ (E →L[ℝ] F)) : ‖mulOp m‖ ≤ ‖m‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg m) _

/-- The pointwise action of a uniformly small path is small. -/
theorem norm_mulOp_le_of_forall {m : ℝ →ᵇ (E →L[ℝ] F)} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ t, ‖m t‖ ≤ C) : ‖mulOp m‖ ≤ C :=
  (norm_mulOp_le m).trans ((BoundedContinuousFunction.norm_le hC).2 h)

/-- The piecewise linear function of the grid of step `h` at the point `j h`. -/
def hat (h : ℝ) (j : ℤ) (t : ℝ) : ℝ :=
  max 0 (1 - |t / h - j|)

/-- The hat is continuous. -/
theorem continuous_hat (h : ℝ) (j : ℤ) : Continuous (hat h j) := by
  unfold hat
  fun_prop

/-- The hat is between zero and one. -/
theorem hat_mem_Icc (h : ℝ) (j : ℤ) (t : ℝ) : hat h j t ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (by linarith [abs_nonneg (t / h - j)])⟩

/-- The hat lives within one step of its point. -/
theorem abs_sub_lt_of_hat_ne_zero {h : ℝ} (hh : 0 < h) {j : ℤ} {t : ℝ} (hne : hat h j t ≠ 0) :
    |t - j * h| < h := by
  have h1 : |t / h - j| < 1 := lt_of_not_ge fun hle => hne (max_eq_left (sub_nonpos.2 hle))
  rw [show t - j * h = (t / h - j) * h by field_simp, abs_mul, abs_of_pos hh]
  exact (mul_lt_mul_of_pos_right h1 hh).trans_eq (one_mul h)

/-- The hats are a partition of unity on the interval they cover. -/
theorem sum_hat_eq_one {h : ℝ} {n : ℕ} {t : ℝ} (ht : |t / h| ≤ n) :
    ∑ j ∈ Finset.Icc (-(n : ℤ)) n, hat h j t = 1 := by
  classical
  set x := t / h with hx
  set j₀ := ⌊x⌋ with hj₀
  have h1 : (j₀ : ℝ) ≤ x := Int.floor_le x
  have h2 : x < j₀ + 1 := Int.lt_floor_add_one x
  obtain ⟨hlo, hhi⟩ := abs_le.1 ht
  have hz : ∀ j : ℤ, j ≠ j₀ → j ≠ j₀ + 1 → hat h j t = 0 := fun j hj hj' => by
    refine max_eq_left (sub_nonpos.2 (le_abs.2 ?_))
    rcases lt_or_gt_of_ne hj with hlt | hgt
    · refine .inl ?_
      have : (j : ℝ) + 1 ≤ j₀ := by exact_mod_cast hlt
      rw [← hx]; linarith
    · refine .inr ?_
      have : (j₀ : ℝ) + 2 ≤ j := by exact_mod_cast (show j₀ + 2 ≤ j by omega)
      rw [← hx]; linarith
  have hv0 : hat h j₀ t = 1 - (x - j₀) := by
    show max 0 (1 - |x - j₀|) = _
    rw [abs_of_nonneg (sub_nonneg.2 h1), max_eq_right (by linarith)]
  have hv1 : hat h (j₀ + 1) t = x - j₀ := by
    show max 0 (1 - |x - ((j₀ + 1 : ℤ) : ℝ)|) = _
    rw [Int.cast_add, Int.cast_one, abs_of_neg (by linarith), max_eq_right (by linarith)]
    ring
  have hmem : j₀ ∈ Finset.Icc (-(n : ℤ)) n := by
    rw [Finset.mem_Icc]
    exact ⟨Int.le_floor.2 (by simpa using hlo), Int.floor_le_iff.2 (by simp; linarith)⟩
  by_cases hj1 : j₀ + 1 ∈ Finset.Icc (-(n : ℤ)) n
  · rw [Finset.sum_eq_add j₀ (j₀ + 1) (by omega) (fun j _ hj => hz j hj.1 hj.2)
      (fun h => absurd hmem h) (fun h => absurd hj1 h), hv0, hv1]
    ring
  · rw [Finset.sum_eq_single j₀ (fun j hj hne => hz j hne fun h => hj1 (h ▸ hj))
      (fun h => absurd hmem h), hv0]
    have hn : j₀ = n := by
      rw [Finset.mem_Icc] at hmem hj1
      omega
    have : x = j₀ := by
      rw [hn, Int.cast_natCast] at h1 ⊢
      linarith
    rw [this]
    ring

/-- **Approximation by finite rank.**  If `m` lives on a compact interval and `G` is close to
operators with values in spaces of finite dimension, Lipschitz in time, then `m G` is close to
operators of finite rank. -/
theorem exists_finiteRank_mulOp_comp {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {m : ℝ →ᵇ (E →L[ℝ] F)} {a : ℝ} (hm : ∀ t, a ≤ |t| → m t = 0) {G : D →L[ℝ] (ℝ →ᵇ E)}
    (hG : ∀ δ > 0, ∃ (W : Submodule ℝ E) (L : ℝ) (G₀ : D →L[ℝ] (ℝ →ᵇ E)),
      FiniteDimensional ℝ W ∧ (∀ f t, G₀ f t ∈ W) ∧ ‖G - G₀‖ ≤ δ ∧
        ∀ f s t, ‖G₀ f t - G₀ f s‖ ≤ L * ‖f‖ * |t - s|) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ K : D →L[ℝ] (ℝ →ᵇ F),
      FiniteDimensional ℝ (LinearMap.range K.toLinearMap) ∧ ‖mulOp m ∘L G - K‖ ≤ ζ := by
  obtain ⟨W, L, G₀, hW, hmem, hclose, hlip⟩ := hG (ζ / (2 * (‖m‖ + 1))) (by positivity)
  set h := ζ / (2 * (‖m‖ + 1) * (|L| + 1)) with hh
  have hh0 : 0 < h := by positivity
  obtain ⟨n, hn⟩ := exists_nat_ge (|a| / h)
  set I := Finset.Icc (-(n : ℤ)) n
  let φ : ℤ → ℝ →ᵇ (E →L[ℝ] F) := fun j =>
    BoundedContinuousFunction.ofNormedAddCommGroup (fun t => hat h j t • m t)
      ((continuous_hat h j).smul m.continuous) ‖m‖ fun t => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hat_mem_Icc h j t).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hat_mem_Icc h j t).2).trans
        (m.norm_coe_le_norm t)
  let c : E →ₗ[ℝ] (ℝ →ᵇ E) :=
    { toFun := BoundedContinuousFunction.const ℝ
      map_add' := fun x y => by ext t; simp
      map_smul' := fun r x => by ext t; simp }
  let cL : E →L[ℝ] (ℝ →ᵇ E) := c.mkContinuous 1 fun x =>
    (BoundedContinuousFunction.norm_const_le x).trans (one_mul _).ge
  let K : D →L[ℝ] (ℝ →ᵇ F) := ∑ j ∈ I,
    mulOp (φ j) ∘L cL ∘L BoundedContinuousFunction.evalCLM ℝ ((j : ℝ) * h) ∘L G₀
  have hK : ∀ f t, K f t = ∑ j ∈ I, hat h j t • m t (G₀ f ((j : ℝ) * h)) := fun f t => by
    simp [K, φ, cL, c, sum_apply]
  refine ⟨K, ?_, ?_⟩
  · have hle : LinearMap.range K.toLinearMap ≤
        ⨆ j : I, W.map ((mulOp (φ (j : ℤ))).toLinearMap ∘ₗ cL.toLinearMap) := by
      rintro _ ⟨f, rfl⟩
      rw [show K.toLinearMap f = ∑ j ∈ I.attach, mulOp (φ (j : ℤ)) (cL (G₀ f ((j : ℤ) * h))) by
        rw [Finset.sum_attach I fun j : ℤ => mulOp (φ j) (cL (G₀ f ((j : ℝ) * h)))]
        simp [K]]
      exact Submodule.sum_mem _ fun j _ => Submodule.mem_iSup_of_mem j
        (Submodule.mem_map.2 ⟨_, hmem f _, rfl⟩)
    exact Submodule.finiteDimensional_of_le hle
  · have hG₀ : ‖mulOp m ∘L G₀ - K‖ ≤ ζ / 2 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f => ?_
      refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun t => ?_
      simp only [sub_apply, ContinuousLinearMap.comp_apply, BoundedContinuousFunction.coe_sub,
        Pi.sub_apply, mulOp_apply, hK]
      rcases le_or_gt a |t| with ht | ht
      · simp only [hm t ht, zero_apply, smul_zero, Finset.sum_const_zero,
          sub_zero, norm_zero]
        positivity
      · have hone : ∑ j ∈ I, hat h j t = 1 := sum_hat_eq_one (by
          rw [abs_div, abs_of_pos hh0]
          exact (div_le_div_of_nonneg_right (ht.le.trans (le_abs_self a)) hh0.le).trans hn)
        calc ‖m t (G₀ f t) - ∑ j ∈ I, hat h j t • m t (G₀ f ((j : ℝ) * h))‖
            = ‖∑ j ∈ I, hat h j t • m t (G₀ f t - G₀ f ((j : ℝ) * h))‖ := by
              simp only [map_sub, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hone,
                one_smul]
          _ ≤ ∑ j ∈ I, hat h j t * (‖m‖ * (|L| * ‖f‖ * h)) := by
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hat_mem_Icc h j t).1]
              rcases eq_or_ne (hat h j t) 0 with h0 | h0
              · simp [h0]
              refine mul_le_mul_of_nonneg_left (((m t).le_opNorm _).trans ?_) (hat_mem_Icc h j t).1
              refine mul_le_mul (m.norm_coe_le_norm t) ((hlip f _ t).trans ?_) (norm_nonneg _)
                (norm_nonneg m)
              refine mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self L) (norm_nonneg _))
                (abs_sub_lt_of_hat_ne_zero hh0 h0).le (abs_nonneg _) (by positivity)
          _ = ζ * (‖m‖ / (‖m‖ + 1)) * (|L| / (|L| + 1)) / 2 * ‖f‖ := by
              rw [← Finset.sum_mul, hone, hh]
              field_simp
          _ ≤ ζ / 2 * ‖f‖ := by
              refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ two_pos.le)
                (norm_nonneg f)
              refine (mul_le_of_le_one_right (by positivity) ?_).trans
                (mul_le_of_le_one_right hζ.le ?_) <;>
              exact (div_le_one (by positivity)).2 (le_add_of_nonneg_right zero_le_one)
    calc ‖mulOp m ∘L G - K‖ ≤ ‖mulOp m ∘L (G - G₀)‖ + ‖mulOp m ∘L G₀ - K‖ := by
          rw [ContinuousLinearMap.comp_sub]
          exact norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ‖m‖ * (ζ / (2 * (‖m‖ + 1))) + ζ / 2 := by
          refine add_le_add ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_) hG₀
          exact mul_le_mul (norm_mulOp_le m) hclose (norm_nonneg _) (norm_nonneg m)
      _ ≤ ζ := by
          have : ‖m‖ * (ζ / (2 * (‖m‖ + 1))) ≤ ζ / 2 := by
            rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
            nlinarith [norm_nonneg m]
          linarith

end FarTopology.InstantonClosed.Cylinder
