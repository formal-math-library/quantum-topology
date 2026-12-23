/-
Decaying right hand sides reach every class of right hand sides of the equation on the cylinder.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.BoundedSmooth
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.EquationOperator
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.SectionsDecay
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Right hand sides modulo the range

With end operators at both limits the right hand sides of bounded solutions are closed of finite
codimension, and every bounded right hand side differs from one of them by a path that tends to
zero at both ends.  Such a path is a uniform limit of finite sums of bump functions of the time
times vectors of a dense set.  So a space of right hand sides with all these products meets every
class.

## Main results

* `FarTopology.InstantonClosed.Cylinder.isClosed_rightHandSides`: the range is closed.
* `FarTopology.InstantonClosed.Cylinder.exists_bump_approx`: the approximation.
* `FarTopology.InstantonClosed.Cylinder.sup_rightHandSides_eq_top`: every class is reached.
* `FarTopology.InstantonClosed.Cylinder.index_eq_index`: comparing a map with the equation.
-/

open Set Filter Topology Module Real
open scoped RealInnerProductSpace BoundedContinuousFunction ContDiff

noncomputable section

namespace FarTopology.InstantonClosed.Cylinder

/-- A smooth function of compact support is bounded smooth. -/
theorem isBddSmooth_of_hasCompactSupport {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {χ : ℝ → X} (hχ : ContDiff ℝ ∞ χ) (hs : HasCompactSupport χ) (j : ℕ) : IsBddSmooth j χ := by
  induction j generalizing χ with
  | zero => exact ⟨hχ.continuous, hs.exists_bound_of_continuous hχ.continuous⟩
  | succ j ih =>
    exact ⟨hs.exists_bound_of_continuous hχ.continuous, deriv χ,
      fun t => (hχ.differentiable (by simp) t).hasDerivAt,
      ih (contDiff_infty_iff_deriv.1 hχ).2 hs.deriv⟩

/-- The bump at the integer `k` of a smooth partition of the line. -/
def unitBump (k : ℤ) (s : ℝ) : ℝ :=
  smoothTransition (s - k + 1) - smoothTransition (s - k)

/-- The bumps are not negative. -/
theorem unitBump_nonneg (k : ℤ) (s : ℝ) : 0 ≤ unitBump k s :=
  sub_nonneg.2 (smoothTransition.monotone (by linarith))

/-- A bump lives near its integer. -/
theorem unitBump_eq_zero {k : ℤ} {s : ℝ} (h : 1 ≤ |s - k|) : unitBump k s = 0 := by
  rcases le_abs.1 h with h | h
  · rw [unitBump, smoothTransition.one_of_one_le (by linarith), smoothTransition.one_of_one_le h,
      sub_self]
  · rw [unitBump, smoothTransition.zero_of_nonpos (by linarith),
      smoothTransition.zero_of_nonpos (by linarith), sub_self]

/-- The sums of consecutive bumps. -/
theorem sum_range_unitBump (a : ℤ) (n : ℕ) (s : ℝ) :
    ∑ j ∈ Finset.range n, unitBump (a + j) s =
      smoothTransition (s - a + 1) - smoothTransition (s - a + 1 - n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, unitBump]
    push_cast
    rw [show s - (a + n) + 1 = s - a + 1 - n by ring,
      show s - ((a : ℝ) + n) = s - a + 1 - (n + 1) by ring]
    ring

section Approx

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- **A path that tends to zero is nearly a sum of bumps** with values in a dense set. -/
theorem exists_bump_approx {D : Set H} (hD : Dense D) {f : ℝ → H} (hf : Continuous f)
    (htop : Tendsto f atTop (𝓝 0)) (hbot : Tendsto f atBot (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (χ : Fin n → ℝ → ℝ) (v : Fin n → H), (∀ j, ContDiff ℝ ∞ (χ j)) ∧
      (∀ j, HasCompactSupport (χ j)) ∧ (∀ j, v j ∈ D) ∧
      ∀ t, ‖f t - ∑ j, χ j t • v j‖ ≤ ε := by
  obtain ⟨a₁, ha₁⟩ := eventually_atTop.1
    (((tendsto_zero_iff_norm_tendsto_zero.1 htop).eventually_le_const (by positivity :
      (0 : ℝ) < ε / 4)))
  obtain ⟨a₂, ha₂⟩ := eventually_atBot.1
    (((tendsto_zero_iff_norm_tendsto_zero.1 hbot).eventually_le_const (by positivity :
      (0 : ℝ) < ε / 4)))
  set R := |a₁| + |a₂| with hR
  have hsmall : ∀ t, R ≤ |t| → ‖f t‖ ≤ ε / 4 := fun t ht => by
    rcases le_total 0 t with h | h
    · rw [abs_of_nonneg h] at ht
      exact ha₁ t (by linarith [le_abs_self a₁, abs_nonneg a₂])
    · rw [abs_of_nonpos h] at ht
      exact ha₂ t (by linarith [neg_abs_le a₂, abs_nonneg a₁])
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc (a := -(R + 2)) (b := R + 2)).uniformContinuousOn_of_continuous
      hf.continuousOn) (ε / 4) (by positivity)
  set h := min δ 1 with hh
  have hh0 : 0 < h := lt_min hδ one_pos
  obtain ⟨N, hN⟩ := exists_nat_ge ((R + 2) / h)
  have hnear : ∀ t s, |t - s| < h → ‖f t - f s‖ ≤ ε / 2 := fun t s hts => by
    have h1 : |t - s| < δ := hts.trans_le (min_le_left _ _)
    have h2 : |t - s| < 1 := hts.trans_le (min_le_right _ _)
    have hts' := abs_sub_abs_le_abs_sub t s
    have hst' := abs_sub_abs_le_abs_sub s t
    rw [abs_sub_comm s t] at hst'
    rcases le_or_gt |t| (R + 1) with ht | ht
    · have := hδ' t (abs_le.1 (by linarith : |t| ≤ R + 2)) s (abs_le.1 (by linarith : |s| ≤ R + 2))
        h1
      rw [dist_eq_norm] at this
      linarith
    · refine (norm_sub_le _ _).trans ?_
      linarith [hsmall t (by linarith), hsmall s (by linarith)]
  choose v hvD hv using fun j : Fin (2 * N + 1) =>
    hD.exists_dist_lt (f (h * ((-N + j : ℤ) : ℝ))) (by positivity : 0 < ε / 4)
  refine ⟨2 * N + 1, fun j t => unitBump (-N + j) (t / h), v, fun j => ?_, fun j => ?_, hvD,
    fun t => ?_⟩
  · exact (smoothTransition.contDiff.comp (by fun_prop)).sub
      (smoothTransition.contDiff.comp (by fun_prop))
  · refine HasCompactSupport.intro (isCompact_Icc
      (a := h * (((-N + j : ℤ) : ℝ) - 1)) (b := h * (((-N + j : ℤ) : ℝ) + 1))) fun t ht =>
      unitBump_eq_zero ?_
    by_contra hc
    obtain ⟨h1, h2⟩ := abs_lt.1 (not_le.1 hc)
    exact ht ⟨by rw [lt_sub_iff_add_lt, lt_div_iff₀ hh0] at h1; nlinarith,
      by rw [sub_lt_iff_lt_add, div_lt_iff₀ hh0] at h2; nlinarith⟩
  · set c : Fin (2 * N + 1) → ℝ := fun j => unitBump (-N + j) (t / h) with hc
    have hsum : ∑ j, c j = smoothTransition (t / h + N + 1) - smoothTransition (t / h - N) := by
      rw [hc, Fin.sum_univ_eq_sum_range fun j : ℕ => unitBump (-(N : ℤ) + j) (t / h),
        sum_range_unitBump]
      push_cast
      ring_nf
    have hsum0 : 0 ≤ 1 - ∑ j, c j := by
      rw [hsum]
      linarith [smoothTransition.le_one (t / h + N + 1), smoothTransition.nonneg (t / h - N)]
    have hrest : (1 - ∑ j, c j) * ‖f t‖ ≤ ε / 4 := by
      rcases le_or_gt |t / h| N with ht | ht
      · obtain ⟨h1, h2⟩ := abs_le.1 ht
        rw [hsum, smoothTransition.one_of_one_le (by linarith),
          smoothTransition.zero_of_nonpos (by linarith)]
        simp only [sub_zero, sub_self, zero_mul]
        positivity
      · have hle : R + 2 < |t| := by
          rw [abs_div, abs_of_pos hh0, lt_div_iff₀ hh0] at ht
          have := (div_le_iff₀ hh0).1 hN
          linarith
        refine le_trans (mul_le_of_le_one_left (norm_nonneg _) ?_) (hsmall t (by linarith))
        linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) =>
          unitBump_nonneg (-(N : ℤ) + (j : Fin (2 * N + 1))) (t / h)]
    have hterm : ∀ j, ‖c j • (f t - v j)‖ ≤ c j * (3 * ε / 4) := fun j => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (unitBump_nonneg _ _)]
      rcases eq_or_ne (c j) 0 with h0 | h0
      · simp [c] at h0
        simp [h0, c]
      refine mul_le_mul_of_nonneg_left ?_ (unitBump_nonneg _ _)
      have h1 : |t / h - ((-N + j : ℤ) : ℝ)| < 1 :=
        not_le.1 fun hle => h0 (unitBump_eq_zero hle)
      have h2 : |t - h * ((-N + j : ℤ) : ℝ)| < h := by
        rw [show t - h * ((-N + j : ℤ) : ℝ) = h * (t / h - ((-N + j : ℤ) : ℝ)) by field_simp,
          abs_mul, abs_of_pos hh0]
        exact mul_lt_of_lt_one_right hh0 h1
      have h3 := hv j
      rw [dist_eq_norm] at h3
      exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
        ((add_le_add (hnear _ _ h2) h3.le).trans (by linarith))
    calc ‖f t - ∑ j, c j • v j‖
        = ‖(1 - ∑ j, c j) • f t + ∑ j, c j • (f t - v j)‖ := by
          congr 1
          simp only [sub_smul, one_smul, Finset.sum_smul, smul_sub, Finset.sum_sub_distrib]
          abel
      _ ≤ (1 - ∑ j, c j) * ‖f t‖ + ∑ j, c j * (3 * ε / 4) := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans
            (Finset.sum_le_sum fun j _ => hterm j)))
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hsum0]
      _ ≤ ε := by
          rw [← Finset.sum_mul]
          have : (∑ j, c j) * (3 * ε / 4) ≤ 1 * (3 * ε / 4) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          linarith

end Approx

variable {S H : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] {i A : S →ₗ[ℝ] H} {B : ℝ →ᵇ (H →L[ℝ] H)}
  {Bp Bm : H →L[ℝ] H} {Gp Gm : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)}
  (hp : IsEndOperator i A Bp Gp) (hm : IsEndOperator i A Bm Gm)
  (hBp : Tendsto B atTop (𝓝 Bp)) (hBm : Tendsto B atBot (𝓝 Bm))

/-- A constant term moved into the unbounded operator. -/
theorem isWeak_shift_iff (C : H →L[ℝ] H) {B' : ℝ → H →L[ℝ] H} {f v : ℝ → H} :
    IsWeak i (A + (C.adjoint : H →ₗ[ℝ] H) ∘ₗ i) (fun t => B' t - C) f v ↔ IsWeak i A B' f v := by
  refine forall_congr' fun φ => forall_congr' fun t => ?_
  rw [show ⟪f t, i φ⟫ - ⟪v t, (A + (C.adjoint : H →ₗ[ℝ] H) ∘ₗ i) φ⟫ -
      ⟪(B' t - C) (v t), i φ⟫ = ⟪f t, i φ⟫ - ⟪v t, A φ⟫ - ⟪B' t (v t), i φ⟫ by
    simp [inner_add_right, inner_sub_left, ContinuousLinearMap.adjoint_inner_right]
    ring]

/-- An end operator after moving a constant term. -/
theorem IsEndOperator.shift {B₀ : H →L[ℝ] H} {G : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)}
    (hG : IsEndOperator i A B₀ G) (C : H →L[ℝ] H) :
    IsEndOperator i (A + (C.adjoint : H →ₗ[ℝ] H) ∘ₗ i) (B₀ - C) G :=
  ⟨fun f => (isWeak_shift_iff C).2 (hG.isWeak f),
    fun v hv => hG.eq_zero v ((isWeak_shift_iff C).1 hv), hG.exists_low⟩

include hp hm hBp hBm in
/-- **The range is closed**, with finite kernel and cokernel. -/
theorem isClosed_rightHandSides :
    FiniteDimensional ℝ (solutions i A B) ∧
      FiniteDimensional ℝ ((ℝ →ᵇ H) ⧸ rightHandSides i A B) ∧
      IsClosed (rightHandSides i A B : Set (ℝ →ᵇ H)) := by
  set A' := A + (Bp.adjoint : H →ₗ[ℝ] H) ∘ₗ i
  set B' : ℝ →ᵇ (H →L[ℝ] H) := B - BoundedContinuousFunction.const ℝ Bp
  have hiff : ∀ {f v : ℝ → H}, IsWeak i A' B' f v ↔ IsWeak i A B f v := isWeak_shift_iff Bp
  have hR : rightHandSides i A' B' = rightHandSides i A B :=
    Submodule.ext fun f => exists_congr fun v => hiff
  have hS : solutions i A' B' = solutions i A B := Submodule.ext fun v => hiff
  have hG : IsEndOperator i A' 0 Gp := by simpa using hp.shift Bp
  have hp' : IsEndOperator i A' 0 Gp := hG
  have hm' := hm.shift Bp
  have hlp : Tendsto B' atTop (𝓝 0) := by
    simpa [B', Pi.sub_def] using hBp.sub_const Bp
  have hlm : Tendsto B' atBot (𝓝 (Bm - Bp)) := hBm.sub_const Bp
  obtain ⟨h1, h2⟩ := finiteDimensional_solutions hG B' hp' hm' hlp hlm
  have hc := (isFredholm_equationMap hG B' hp' hm' hlp hlm).isClosed_range
  rw [range_equationMap hG, hR] at hc
  rw [hS] at h1
  rw [hR] at h2
  exact ⟨h1, h2, hc⟩

omit [CompleteSpace H] in
include hp hm hBp hBm in
/-- **Decaying right hand sides suffice**: every class is met by a path that tends to zero. -/
theorem exists_rightHandSide_sub_tendsto_zero (f : ℝ →ᵇ H) :
    ∃ g ∈ rightHandSides i A B, Tendsto (⇑(f - g)) atTop (𝓝 0) ∧
      Tendsto (⇑(f - g)) atBot (𝓝 0) := by
  obtain ⟨Cd, -, hstep⟩ := exists_step
  obtain ⟨χ, d, hχ, hd, hχ01, hχ0, hχ1, hdC, hd0⟩ := hstep 0
  have hχc : Continuous χ := continuous_iff_continuousAt.2 fun t => (hχ t).continuousAt
  have hχa : ∀ t, |χ t| ≤ 1 := fun t => abs_le.2 ⟨by linarith [(hχ01 t).1], (hχ01 t).2⟩
  have hχb : ∀ t, |1 - χ t| ≤ 1 := fun t =>
    abs_le.2 ⟨by linarith [(hχ01 t).2], by linarith [(hχ01 t).1]⟩
  set x := Gp f with hx
  set y := Gm f with hy
  have h1 := ((hp.isWeak f).change (⇑B)).timeSmul hχ
  have h2 := ((hm.isWeak f).change (⇑B)).timeSmul (d := fun t => -d t) fun t => by
    simpa using (hχ t).const_sub 1
  have h3 := h1.add h2
  set one : ℝ →ᵇ (H →L[ℝ] H) :=
    BoundedContinuousFunction.const ℝ (ContinuousLinearMap.id ℝ H)
  set g : ℝ →ᵇ H :=
    mulOp (scalePath χ hχc hχa one) (f + mulOp (B - BoundedContinuousFunction.const ℝ Bp) x) +
      mulOp (scalePath d hd hdC one) x +
      (mulOp (scalePath (fun t => 1 - χ t) (continuous_const.sub hχc) hχb one)
          (f + mulOp (B - BoundedContinuousFunction.const ℝ Bm) y) +
        mulOp (scalePath (fun t => -d t) hd.neg (C := Cd) (fun t => by simpa using hdC t) one) y)
    with hgdef
  set v : ℝ →ᵇ H := mulOp (scalePath χ hχc hχa one) x +
    mulOp (scalePath (fun t => 1 - χ t) (continuous_const.sub hχc) hχb one) y
  have hgt : ∀ t, g t = χ t • (f t + (B t - Bp) (x t)) + d t • x t +
      ((1 - χ t) • (f t + (B t - Bm) (y t)) + (-d t) • y t) := fun t => by
    simp [g, one]
  refine ⟨g, ⟨v, ?_⟩, ?_, ?_⟩
  · convert h3 using 1
    · funext t
      rw [hgt]
      rfl
    · funext t
      simp [v, one, x, y]
  · have hev : (fun t => -((B t - Bp) (x t))) =ᶠ[atTop] ⇑(f - g) := by
      filter_upwards [eventually_gt_atTop 1] with t ht
      rw [BoundedContinuousFunction.coe_sub, Pi.sub_apply, hgt, hχ1 t (by linarith),
        hd0 t (.inr (by linarith))]
      simp
    refine (Tendsto.congr' hev ?_)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun t => norm_nonneg _) (fun t => ?_)
      (by simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hBp).mul_const ‖x‖)
    rw [norm_neg]
    exact ((B t - Bp).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (x.norm_coe_le_norm t) (norm_nonneg _))
  · have hev : (fun t => -((B t - Bm) (y t))) =ᶠ[atBot] ⇑(f - g) := by
      filter_upwards [eventually_lt_atBot 0] with t ht
      rw [BoundedContinuousFunction.coe_sub, Pi.sub_apply, hgt, hχ0 t ht.le, hd0 t (.inl ht)]
      simp
    refine (Tendsto.congr' hev ?_)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun t => norm_nonneg _) (fun t => ?_)
      (by simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hBm).mul_const ‖y‖)
    rw [norm_neg]
    exact ((B t - Bm).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (y.norm_coe_le_norm t) (norm_nonneg _))

include hp hm hBp hBm in
/-- **Every class of right hand sides is reached** by a space which has every product of a bump
function of the time with a vector of a dense set. -/
theorem sup_rightHandSides_eq_top {D : Set H} (hD : Dense D) (T : Submodule ℝ (ℝ →ᵇ H))
    (hT : ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → ∀ v ∈ D,
      ∃ w ∈ T, ∀ t, w t = χ t • v) :
    T ⊔ rightHandSides i A B = ⊤ := by
  obtain ⟨-, hfin, hcl⟩ := isClosed_rightHandSides hp hm hBp hBm
  have hcl' : IsClosed ((rightHandSides i A B ⊔ T : Submodule ℝ (ℝ →ᵇ H)) : Set (ℝ →ᵇ H)) :=
    Submodule.isClosed_mono_of_finiteDimensional_quotient hcl le_sup_left
  refine eq_top_iff.2 fun f _ => ?_
  obtain ⟨g, hg, htop, hbot⟩ := exists_rightHandSide_sub_tendsto_zero hp hm hBp hBm f
  rw [sup_comm, ← sub_add_cancel f g]
  refine add_mem ?_ (Submodule.mem_sup_left hg)
  refine hcl'.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨n, χ, v, hχ, hsupp, hv, happ⟩ :=
    exists_bump_approx hD (f - g).continuous htop hbot (half_pos hε)
  choose w hw hwt using fun j => hT (χ j) (hχ j) (hsupp j) (v j) (hv j)
  refine ⟨∑ j, w j, Submodule.mem_sup_right (Submodule.sum_mem _ fun j _ => hw j), ?_⟩
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  refine (BoundedContinuousFunction.dist_le (half_pos hε).le).2 fun t => ?_
  rw [dist_eq_norm, BoundedContinuousFunction.coe_sum, Finset.sum_apply]
  simpa only [hwt] using happ t

include hp hm hBp hBm in
/-- **Comparing a map with the equation.**  If an injective linear map `Ψ` into bounded paths
turns `f` into the equation, every bounded solution for a value of `Ψ` is one, and `Ψ` has every
product of a bump with a vector of a dense set, then `f` has the index of the equation. -/
theorem index_eq_index {U : Type*} [AddCommGroup U] [Module ℝ U] (f : U →ₗ[ℝ] U)
    {Ψ : U →ₗ[ℝ] ℝ →ᵇ H} (hΨ : Function.Injective Ψ)
    (hweak : ∀ u, IsWeak i A B (Ψ (f u)) (Ψ u))
    (hsolve : ∀ g (x : ℝ →ᵇ H), IsWeak i A B (Ψ g) x → ∃ u, Ψ u = x ∧ f u = g) {D : Set H}
    (hD : Dense D) (hbump : ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → ∀ v ∈ D,
      ∃ u, ∀ t, Ψ u t = χ t • v) :
    FiniteDimensional ℝ f.ker ∧ FiniteDimensional ℝ (U ⧸ LinearMap.range f) ∧
      f.index = index i A B := by
  obtain ⟨hW, hR, -⟩ := isClosed_rightHandSides hp hm hBp hBm
  set W := solutions i A B
  set R := rightHandSides i A B
  have hker : ∀ u, Ψ u ∈ W ↔ f u = 0 := fun u => by
    refine ⟨fun hu => ?_, fun hu => ?_⟩
    · obtain ⟨w, hw, hfw⟩ := hsolve 0 (Ψ u) (by rw [map_zero]; exact hu)
      rwa [hΨ hw] at hfw
    · have := hweak u
      rw [hu, map_zero] at this
      exact this
  have hsup := sup_rightHandSides_eq_top hp hm hBp hBm hD (LinearMap.range Ψ)
    fun χ hχ hs v hv => (hbump χ hχ hs v hv).elim fun u hu => ⟨_, ⟨u, rfl⟩, hu⟩
  let eK : f.ker ≃ₗ[ℝ] W := LinearEquiv.ofBijective
    ((Ψ ∘ₗ f.ker.subtype).codRestrict W fun u => (hker u).2 u.2)
    ⟨fun u v h => Subtype.ext (hΨ (congrArg Subtype.val h)), fun x => by
      obtain ⟨u, hu, hfu⟩ := hsolve 0 x (by rw [map_zero]; exact x.2)
      exact ⟨⟨u, hfu⟩, Subtype.ext hu⟩⟩
  have hq : (R.mkQ ∘ₗ Ψ).ker = LinearMap.range f := Submodule.ext fun u => by
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact ⟨fun ⟨x, hx⟩ => (hsolve u x hx).imp fun _ h => h.2, fun ⟨w, hw⟩ => ⟨Ψ w, hw ▸ hweak w⟩⟩
  have hs : Function.Surjective (R.mkQ ∘ₗ Ψ) := fun q => by
    obtain ⟨x, rfl⟩ := R.mkQ_surjective q
    obtain ⟨_, ⟨u, rfl⟩, r, hr, rfl⟩ := Submodule.mem_sup.1 (hsup ▸ Submodule.mem_top (x := x))
    exact ⟨u, by simp [(Submodule.Quotient.mk_eq_zero _).2 hr, R]⟩
  let eC : (U ⧸ LinearMap.range f) ≃ₗ[ℝ] (ℝ →ᵇ H) ⧸ R :=
    (Submodule.quotEquivOfEq _ _ hq.symm).trans ((R.mkQ ∘ₗ Ψ).quotKerEquivOfSurjective hs)
  have := eK.symm.finiteDimensional
  have := eC.symm.finiteDimensional
  refine ⟨inferInstance, inferInstance, ?_⟩
  rw [LinearMap.index_eq_finrank_sub, eK.finrank_eq, eC.finrank_eq, index]

omit [CompleteSpace H] in
/-- Exponential bounds give the limit at `+∞`. -/
theorem tendsto_atTop_of_norm_sub_le {X : Type*} [SeminormedAddCommGroup X] {B : ℝ → X} {Bp : X}
    {C κ : ℝ} (hκ : 0 < κ)
    (h : ∀ t, 0 ≤ t → ‖B t - Bp‖ ≤ C * exp (-κ * t)) : Tendsto B atTop (𝓝 Bp) :=
  tendsto_iff_norm_sub_tendsto_zero.2 <| squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    ((eventually_ge_atTop 0).mono h)
    (by simpa using (tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hκ))).const_mul C)

omit [CompleteSpace H] in
/-- Exponential bounds give the limit at `-∞`. -/
theorem tendsto_atBot_of_norm_sub_le {X : Type*} [SeminormedAddCommGroup X] {B : ℝ → X} {Bm : X}
    {C κ : ℝ} (hκ : 0 < κ)
    (h : ∀ t, t ≤ 0 → ‖B t - Bm‖ ≤ C * exp (κ * t)) : Tendsto B atBot (𝓝 Bm) :=
  tendsto_iff_norm_sub_tendsto_zero.2 <| squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    ((eventually_le_atBot 0).mono h)
    (by simpa using (tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hκ)).const_mul C)

omit [CompleteSpace H] in
/-- **Bounded solutions decay.**  With gaps around zero at exponential limits a bounded solution
with a decaying right hand side decays, at a rate not above that of the right hand side. -/
theorem exists_decay_of_bounded {μp μm κ C δ : ℝ} (hκ : 0 < κ)
    (hKp : ∀ t, 0 ≤ t → ‖B t - Bp‖ ≤ C * exp (-κ * t))
    (hKm : ∀ t, t ≤ 0 → ‖B t - Bm‖ ≤ C * exp (κ * t))
    (hgp : IsEndGap i A Bp μp) (hgm : IsEndGap i A Bm μm) {x : ℝ →ᵇ H} {f : ℝ → H}
    (hx : IsWeak i A B f x) (hδ : 0 < δ) (hf : f ∈ weightedBounded (weightExponent (-δ) δ)) :
    ∃ r, 0 < r ∧ r ≤ δ ∧ (⇑x) ∈ weightedBounded (weightExponent (-r) r) := by
  have hx0 : (⇑x) ∈ weightedBounded (weightExponent 0 0) :=
    ⟨x.continuous, ‖x‖, fun t => by simpa [weightExponent] using x.norm_coe_le_norm t⟩
  obtain ⟨r, hr, hxr⟩ := exists_sections_decay hκ B.continuous hx hKp hKm
    (gp := 0) (gm := 0) (by simpa using hgp) (by simpa using hgm)
    ⟨hgp.pos.le, neg_lt_zero.2 hgp.pos⟩ ⟨neg_nonpos.2 hgm.pos.le, hgm.pos⟩
    (by simpa using hgm.pos) (by simpa using hgp.pos) hx0 hδ hf
  obtain ⟨hc, ⟨Cm, hm'⟩, ⟨Cp, hp'⟩⟩ := mem_weightedBounded_weightExponent_iff.1 hxr
  refine ⟨min r δ, lt_min hr hδ, min_le_right _ _, mem_weightedBounded_weightExponent_iff.2
    ⟨hc, ⟨|Cm|, fun t ht => (hm' t ht).trans ?_⟩, ⟨|Cp|, fun t ht => (hp' t ht).trans ?_⟩⟩⟩ <;>
    refine mul_le_mul (le_abs_self _) (exp_le_exp.2 ?_) (exp_pos _).le (abs_nonneg _) <;>
    nlinarith [min_le_left r δ]

end FarTopology.InstantonClosed.Cylinder

end
