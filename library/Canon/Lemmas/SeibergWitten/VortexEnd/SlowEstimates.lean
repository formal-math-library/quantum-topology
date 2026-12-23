/-
The derivatives of the solutions for slow families of vortices.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.SlowFamily

/-!
# Estimates for slow families of vortices

If the zeros of a family of vortices move with the speed `δ`, then the solution of the curvature
equation for all variables is within a multiple of `δ²` of the potentials, with all derivatives.
The speed may vary slowly with the parameter.

## Main results

* `SeibergWitten.VortexEnd.exists_abs_sub_familyPotential_le`: the estimate for the function.
* `SeibergWitten.VortexEnd.exists_norm_iteratedFDeriv_sub_le`: the estimate for its derivatives.
-/

open Complex Filter InnerProductSpace Laplacian Module Polynomial SeibergWitten.PlaneVortex WithLp
open scoped ContDiff Topology

noncomputable section

namespace SeibergWitten.VortexEnd

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Bounds for the derivatives of a product with a vector. -/
private theorem norm_iteratedFDeriv_smul_le_of_le {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : E → ℝ} {g : E → F} {x : E} {A B : ℝ} {n : ℕ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (hA : ∀ i ≤ n, ‖iteratedFDeriv ℝ i f x‖ ≤ A)
    (hB : ∀ i ≤ n, ‖iteratedFDeriv ℝ i g x‖ ≤ B) :
    ‖iteratedFDeriv ℝ n (fun x => f x • g x) x‖ ≤ 2 ^ n * (A * B) := by
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 n.zero_le)
  refine (norm_iteratedFDeriv_smul_le hf hg x (mod_cast le_top)).trans ?_
  have h1 : (2 : ℝ) ^ n = ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) := by
    exact_mod_cast (Nat.sum_range_choose n).symm
  rw [h1, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [mul_assoc]
  have h2 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  exact mul_le_mul_of_nonneg_left (mul_le_mul (hA i h2) (hB _ (n.sub_le i)) (norm_nonneg _) hA0)
    (Nat.cast_nonneg _)

/-- Bounds for the derivatives of a product and a further function. -/
private theorem norm_iteratedFDeriv_smul_sub_le {f g h : E → ℝ} {x : E} {A B C : ℝ} {n : ℕ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    (hA : ∀ i ≤ n, ‖iteratedFDeriv ℝ i f x‖ ≤ A) (hB : ∀ i ≤ n, ‖iteratedFDeriv ℝ i g x‖ ≤ B)
    (hC : ‖iteratedFDeriv ℝ n h x‖ ≤ C) :
    ‖iteratedFDeriv ℝ n (fun x => f x • g x - h x) x‖ ≤ 2 ^ n * (A * B) + C := by
  have hs : ContDiff ℝ ∞ fun x => f x • g x := hf.smul hg
  rw [fun_iteratedFDeriv_sub_apply (contDiff_infty.1 hs n).contDiffAt
    (contDiff_infty.1 hh n).contDiffAt]
  exact (norm_sub_le _ _).trans (add_le_add (norm_iteratedFDeriv_smul_le_of_le hf hg hA hB) hC)

/-- The derivatives of the exponential of a small function. -/
private theorem exists_norm_iteratedFDeriv_exp_sub_one_le (n : ℕ) (K : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {w : E → ℝ} {x : E} {t : ℝ}, ContDiff ℝ ∞ w → 0 ≤ t → t ≤ 1 →
      (∀ i ≤ n, ‖iteratedFDeriv ℝ i w x‖ ≤ K * t) →
        ∀ i ≤ n, ‖iteratedFDeriv ℝ i (fun x => Real.exp (w x) - 1) x‖ ≤ C * t := by
  induction n with
  | zero =>
    refine ⟨|K| * Real.exp |K|, by positivity, fun {w x t} hw ht ht1 h i hi => ?_⟩
    obtain rfl := Nat.le_zero.1 hi
    have h1 := h 0 le_rfl
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h1 ⊢
    have h2 : |w x| ≤ |K| * t := h1.trans (mul_le_mul_of_nonneg_right (le_abs_self K) ht)
    have h3 : |w x| ≤ |K| := h2.trans (mul_le_of_le_one_right (abs_nonneg K) ht1)
    have h4 : |Real.exp (w x) - 1| ≤ |w x| * Real.exp |w x| := by
      have h5 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-|w x|)) (Real.exp_pos |w x|).le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h5
      have h6 := Real.exp_le_exp.2 (le_abs_self (w x))
      have h7 := le_mul_of_one_le_right (abs_nonneg (w x)) (Real.one_le_exp (abs_nonneg (w x)))
      exact abs_le.2 ⟨by linarith [Real.add_one_le_exp (w x), neg_abs_le (w x)], by linarith⟩
    refine h4.trans ((mul_le_mul h2 (Real.exp_le_exp.2 h3) (Real.exp_pos _).le
      (by positivity)).trans_eq (by ring))
  | succ n ih =>
    obtain ⟨C, hC, ih⟩ := ih
    refine ⟨C + (2 ^ n * (C * |K|) + |K|), by positivity, fun {w x t} hw ht ht1 h i hi => ?_⟩
    have h0 := ih hw ht ht1 fun i hi => h i (hi.trans n.le_succ)
    obtain hi | rfl := hi.lt_or_eq
    · refine (h0 i (Nat.lt_succ_iff.1 hi)).trans (mul_le_mul_of_nonneg_right ?_ ht)
      exact le_add_of_nonneg_right (by positivity)
    have hy : ContDiff ℝ ∞ fun x => Real.exp (w x) - 1 := hw.exp.sub contDiff_const
    have hw' : ContDiff ℝ ∞ (fderiv ℝ w) := hw.fderiv_right (by simp)
    have hs : ContDiff ℝ ∞ fun x => (Real.exp (w x) - 1) • fderiv ℝ w x := hy.smul hw'
    have h1 : fderiv ℝ (fun x => Real.exp (w x) - 1) =
        (fun x => (Real.exp (w x) - 1) • fderiv ℝ w x) + fderiv ℝ w := funext fun x => by
      rw [((hw.differentiable (by simp) x).hasFDerivAt.exp.sub_const 1).fderiv, Pi.add_apply,
        sub_smul, one_smul, sub_add_cancel]
    have h2 (i : ℕ) (hi : i ≤ n) : ‖iteratedFDeriv ℝ i (fderiv ℝ w) x‖ ≤ |K| * t := by
      rw [norm_iteratedFDeriv_fderiv]
      exact (h _ (Nat.succ_le_succ hi)).trans (mul_le_mul_of_nonneg_right (le_abs_self K) ht)
    rw [← norm_iteratedFDeriv_fderiv, h1, iteratedFDeriv_add_apply
      (contDiff_infty.1 hs n).contDiffAt (contDiff_infty.1 hw' n).contDiffAt]
    refine (norm_add_le _ _).trans ((add_le_add (norm_iteratedFDeriv_smul_le_of_le hy hw' h0 h2)
      (h2 n le_rfl)).trans ?_)
    have h3 : C * t * (|K| * t) ≤ C * |K| * t :=
      (mul_le_of_le_one_left (by positivity) ht1).trans_eq' (by ring)
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 2 ^ n)
    linarith [mul_nonneg hC ht]

end

variable {κ : ℝ}

/-- **Solutions are close to the potentials** where the zeros move slowly. -/
theorem exists_abs_sub_familyPotential_le (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (hκ : 0 < κ) (m : ℕ) : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ M : ℝ, ∃ ν K : ℝ, 0 < ν ∧
      ∀ {a : Fin m → V → ℂ} {δ : V → ℝ} {g : WithLp 2 (V × ℂ) → ℝ}, IsSlow δ 2 a →
        (∀ b, 0 ≤ δ b ∧ δ b ≤ δ₀) → (∀ b c, δ b ≤ Real.exp (ν * ‖b - c‖) * δ c) →
          ContDiff ℝ 2 g → (∀ p, |g p - familyPotential κ a (ofLp p)| ≤ M) →
            (∀ p, Δ g p = κ * (‖∏ i, (p.snd - a i p.fst)‖ ^ 2 * Real.exp (2 * g p) - 1)) →
              ∀ p, |g p - familyPotential κ a (ofLp p)| ≤ K * δ p.fst ^ 2 := by
  obtain ⟨δ₀, hδ₀, h⟩ := exists_abs_sub_le_of_isSlow V hκ m
  obtain ⟨A, hA, hAΔ⟩ := exists_abs_laplacian_base_le V hκ m
  refine ⟨δ₀, hδ₀, fun M => ?_⟩
  obtain ⟨c, C, hc, hC, hle⟩ := h M
  obtain ⟨R, hR, hCR⟩ : ∃ R, 0 < R ∧ C * Real.exp (-(c / 2 * R)) ≤ 1 / 2 := by
    have h1 : Tendsto (fun R => C * Real.exp (-(c / 2 * R))) atTop (𝓝 (C * 0)) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop
        (half_pos hc))).const_mul C
    rw [mul_zero] at h1
    exact ((eventually_gt_atTop 0).and (h1.eventually_le_const one_half_pos)).exists
  refine ⟨c / 4, 2 * (C * (A * Real.exp (c / 2 * R))), by positivity,
    fun {a δ g} ha hδ hδR hg hgM hgΔ => ?_⟩
  set K := 2 * (C * (A * Real.exp (c / 2 * R))) with hK
  have hG := contDiff_familyPotential hκ ha.contDiff
  have hM : 0 ≤ M := (abs_nonneg _).trans (hgM 0)
  -- a bound by a multiple of the speed improves itself
  have key (θ : ℝ) (hθ : 0 ≤ θ) (N : ℝ) (hN : 0 ≤ N)
      (h : ∀ p, |g p - familyPotential κ a (ofLp p)| ≤ N * (δ p.fst ^ 2 + θ))
      (p : WithLp 2 (V × ℂ)) :
      |g p - familyPotential κ a (ofLp p)| ≤ (K + N) / 2 * (δ p.fst ^ 2 + θ) := by
    have h1 (q : WithLp 2 (V × ℂ)) (hq : q ∈ Metric.closedBall p R) :
        δ q.fst ^ 2 + θ ≤ Real.exp (c / 2 * R) * (δ p.fst ^ 2 + θ) := by
      have h2 : ‖q.fst - p.fst‖ ≤ R :=
        (WithLp.norm_fst_le _ (q - p)).trans (mem_closedBall_iff_norm.1 hq)
      have h3 : Real.exp (c / 2 * R) = Real.exp (c / 4 * R) ^ 2 := by
        rw [← Real.exp_nat_mul]
        ring_nf
      have h4 : δ q.fst ≤ Real.exp (c / 4 * R) * δ p.fst :=
        (hδR _ _).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by gcongr)) (hδ _).1)
      have h5 := pow_le_pow_left₀ (hδ _).1 h4 2
      have h6 : 1 ≤ Real.exp (c / 2 * R) := Real.one_le_exp (by positivity)
      rw [mul_pow, ← h3] at h5
      linarith [le_mul_of_one_le_left hθ h6]
    refine (hle (η := A * (Real.exp (c / 2 * R) * (δ p.fst ^ 2 + θ)))
      (N := N * (Real.exp (c / 2 * R) * (δ p.fst ^ 2 + θ)))
      (g₂ := fun p => familyPotential κ a (ofLp p)) (ha.mono le_rfl hδ) hR fun q hq =>
        ⟨hg.contDiffAt, ((contDiff_infty.1 hG 2).comp
          (prodContinuousLinearEquiv 2 ℝ V ℂ).contDiff).contDiffAt, hgM q, by simpa using hM,
            (h q).trans (mul_le_mul_of_nonneg_left (h1 q hq) hN), ?_⟩).trans ?_
    · rw [hgΔ, laplacian_familyPotential hκ ha.contDiff]
      refine le_trans (le_of_eq ?_) ((hAΔ ha q.fst q.snd (hδ _).1).trans (mul_le_mul_of_nonneg_left
        ((le_add_of_nonneg_right hθ).trans (h1 q hq)) hA))
      rw [← abs_neg]
      congr 1
      ring
    · have h2 : Real.exp (c / 2 * R) * Real.exp (-(c * R)) = Real.exp (-(c / 2 * R)) := by
        rw [← Real.exp_add]
        ring_nf
      have h3 : 0 ≤ δ p.fst ^ 2 + θ := by positivity
      have h4 := mul_le_mul_of_nonneg_right hCR (mul_nonneg hN h3)
      rw [← h2] at h4
      rw [hK]
      linarith
  -- hence it holds with the constant `K`
  have h1 (θ : ℝ) (hθ : 0 < θ) (p : WithLp 2 (V × ℂ)) :
      |g p - familyPotential κ a (ofLp p)| ≤ K * (δ p.fst ^ 2 + θ) := by
    have h2 (k : ℕ) (p : WithLp 2 (V × ℂ)) :
        |g p - familyPotential κ a (ofLp p)| ≤ (K + M / θ * (1 / 2) ^ k) * (δ p.fst ^ 2 + θ) := by
      induction k generalizing p with
      | zero =>
        refine (hgM p).trans ?_
        have h3 : M ≤ M / θ * (δ p.fst ^ 2 + θ) := by
          rw [mul_add, div_mul_cancel₀ _ hθ.ne']
          exact le_add_of_nonneg_left (by positivity)
        refine h3.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
        rw [pow_zero, mul_one]
        exact le_add_of_nonneg_left (by positivity)
      | succ k ih =>
        refine (key θ hθ.le _ (by positivity) ih p).trans_eq ?_
        rw [pow_succ]
        ring
    have h3 : Tendsto (fun k : ℕ => (K + M / θ * (1 / 2) ^ k) * (δ p.fst ^ 2 + θ)) atTop
        (𝓝 ((K + M / θ * 0) * (δ p.fst ^ 2 + θ))) :=
      (((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul
        (M / θ)).const_add K).mul_const _
    rw [mul_zero, add_zero] at h3
    exact ge_of_tendsto' h3 fun k => h2 k p
  intro p
  have h2 : Tendsto (fun θ => K * (δ p.fst ^ 2 + θ)) (𝓝[>] 0) (𝓝 (K * (δ p.fst ^ 2 + 0))) :=
    ((tendsto_id.const_add _).const_mul K).mono_left nhdsWithin_le_nhds
  rw [add_zero] at h2
  exact ge_of_tendsto h2 (eventually_mem_nhdsWithin.mono fun θ hθ => h1 θ hθ p)

/-- The derivatives of the Laplacian of the potentials along the base. -/
private theorem exists_norm_iteratedFDeriv_base_le (V : Type) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (hκ : 0 < κ) (m n : ℕ) : ∃ C : ℝ,
      ∀ {a : Fin m → V → ℂ} {δ : V → ℝ} {p : V × ℂ}, 0 < δ p.1 → δ p.1 ≤ 1 → IsSlow δ (n + 2) a →
        ‖iteratedFDeriv ℝ n (fun p : V × ℂ => Δ (fun c => familyPotential κ a (c, p.2)) p.1) p‖ ≤
          C * δ p.1 ^ 2 := by
  obtain ⟨A, hA⟩ := exists_norm_iteratedFDeriv_familyPotential_le.{0} hκ m (n := n + 2) (by omega)
  refine ⟨finrank ℝ V * A, fun {a speed p} hδ hδ1 ha => ?_⟩
  have ha1 (i : Fin m) (j : ℕ) (hj : 1 ≤ j) (hjn : j ≤ n + 2) := ha.norm_le i j p.1 hj hjn
  generalize speed p.1 = δ at hδ hδ1 ha1 ⊢
  -- the family in slow variables
  let a' (i : Fin m) (y : V) : ℂ := a i (δ⁻¹ • y)
  have ha' (i : Fin m) : ContDiff ℝ ∞ (a' i) := (ha.contDiff i).comp (contDiff_const_smul _)
  have hG := contDiff_familyPotential hκ ha'
  obtain ⟨hH, -⟩ := LaplacianDecay.norm_iteratedFDeriv_laplacian_fst_le hG n 0
  let L : V × ℂ →L[ℝ] V × ℂ := (δ • ContinuousLinearMap.fst ℝ V ℂ).prod (.snd ℝ V ℂ)
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => by
    rw [one_mul]
    refine max_le ?_ (norm_snd_le p)
    refine (norm_smul_le δ p.1).trans ((mul_le_of_le_one_left (norm_nonneg _) ?_).trans
      (norm_fst_le p))
    rwa [Real.norm_of_nonneg hδ.le]
  have h1 : (fun p : V × ℂ => Δ (fun c => familyPotential κ a (c, p.2)) p.1) = fun p =>
      δ ^ 2 • ((fun p : V × ℂ => Δ (fun c => familyPotential κ a' (c, p.2)) p.1) ∘ L) p :=
    funext fun p => by
      have h2 := LaplacianDecay.laplacian_comp_smul (f := fun y => familyPotential κ a' (y, p.2))
        (contDiff_infty.1 (hG.comp (contDiff_id.prodMk contDiff_const)) 2) δ p.1
      refine Eq.trans ?_ h2
      simp only [familyPotential, a', smul_smul, inv_mul_cancel₀ hδ.ne', one_smul]
  rw [h1, iteratedFDeriv_const_smul_apply' (contDiff_infty.1 (hH.comp L.contDiff) n).contDiffAt,
    norm_smul, Real.norm_of_nonneg (by positivity), mul_comm,
    L.iteratedFDeriv_comp_right hH p (mod_cast le_top)]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const]
  refine (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hL)).trans
    ((LaplacianDecay.norm_iteratedFDeriv_laplacian_fst_le hG n _).2.trans ?_)
  refine mul_le_mul_of_nonneg_left (hA ha' (fun i j hj hjn => ?_) _) (Nat.cast_nonneg _)
  rw [iteratedFDeriv_comp_const_smul δ⁻¹ (contDiff_infty.1 (ha.contDiff i) j), norm_smul, norm_pow,
    norm_inv, Real.norm_of_nonneg hδ.le, inv_pow, inv_mul_le_iff₀ (pow_pos hδ j), mul_one]
  refine le_of_eq_of_le ?_ (ha1 i j hj hjn)
  simp [smul_smul, hδ.ne']

/-- The derivatives of the norm of the vortices. -/
private theorem exists_norm_iteratedFDeriv_norm_sq_le (V : Type) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (hκ : 0 < κ) (m n : ℕ) : ∃ C : ℝ,
      ∀ {a : Fin m → V → ℂ} {δ : V → ℝ} {p : V × ℂ}, 0 ≤ δ p.1 → δ p.1 ≤ 1 → IsSlow δ (n + 2) a →
        ‖iteratedFDeriv ℝ n (fun p : V × ℂ => κ * (‖∏ i, (p.2 - a i p.1)‖ ^ 2 *
          Real.exp (2 * familyPotential κ a p))) p‖ ≤ C := by
  obtain ⟨A, hA⟩ := exists_norm_iteratedFDeriv_familyPotential_le.{0} hκ m (n := n + 2) (by omega)
  refine ⟨κ + finrank ℝ ℂ * A, fun {a δ p} hδ hδ1 ha => ?_⟩
  have hG := contDiff_familyPotential hκ ha.contDiff
  obtain ⟨h1, h2⟩ := LaplacianDecay.norm_iteratedFDeriv_laplacian_snd_le hG n p
  have h3 : (fun p : V × ℂ => κ * (‖∏ i, (p.2 - a i p.1)‖ ^ 2 *
      Real.exp (2 * familyPotential κ a p))) = fun p => κ +
        Δ (fun z => familyPotential κ a (p.1, z)) p.2 := funext fun p => by
    have h4 := laplacian_potential hκ (monic_prod_X_sub_C (fun i => a i p.1) Finset.univ) p.2
    simp only [eval_prod, eval_sub, eval_X, eval_C] at h4
    refine Eq.trans ?_ (congrArg (κ + ·) h4).symm
    rw [familyPotential]
    ring
  rw [h3, fun_iteratedFDeriv_add_apply contDiffAt_const (contDiff_infty.1 h1 n).contDiffAt]
  refine (norm_add_le _ _).trans (add_le_add ?_ (h2.trans (mul_le_mul_of_nonneg_left
    (hA ha.contDiff (fun i j hj hjn => (ha.norm_le i j _ hj hjn).trans (pow_le_one₀ hδ hδ1)) p.2)
      (Nat.cast_nonneg _))))
  rcases eq_or_ne n 0 with rfl | hn
  · rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg hκ.le]
  · rw [iteratedFDeriv_const_of_ne hn, Pi.zero_apply, norm_zero]
    exact hκ.le

/-- A common constant for all orders up to `n`. -/
private theorem exists_forall_le {P : ℕ → ℝ → Prop} (h : ∀ j, ∃ C, ∀ C', C ≤ C' → P j C') (n : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ j ≤ n, P j C := by
  choose C hC using h
  refine ⟨∑ j ∈ Finset.range (n + 1), |C j|, Finset.sum_nonneg fun j _ => abs_nonneg _,
    fun j hj => hC j _ ((le_abs_self _).trans ?_)⟩
  exact Finset.single_le_sum (f := fun j => |C j|) (fun j _ => abs_nonneg _)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hj))

/-- **The solution is close to the potentials with all derivatives.** -/
theorem exists_norm_iteratedFDeriv_sub_le (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (hκ : 0 < κ) (m n : ℕ) (K : ℝ) : ∃ C : ℝ, ∀ {a : Fin m → V → ℂ}
      {δ : V → ℝ} {g : WithLp 2 (V × ℂ) → ℝ}, (∀ b, 0 < δ b ∧ δ b ≤ 1) →
        (∀ b c, δ b ≤ Real.exp (‖b - c‖ / 2) * δ c) → IsSlow δ (n + 2) a → ContDiff ℝ ∞ g →
          (∀ p, |g p - familyPotential κ a (ofLp p)| ≤ K * δ p.fst ^ 2) →
            (∀ p, Δ g p = κ * (‖∏ i, (p.snd - a i p.fst)‖ ^ 2 * Real.exp (2 * g p) - 1)) →
              ∀ j ≤ n, ∀ p, ‖iteratedFDeriv ℝ j (fun p => g p - familyPotential κ a (ofLp p)) p‖ ≤
                C * δ p.fst ^ 2 := by
  induction n with
  | zero =>
    refine ⟨K, fun {a δ g} _ _ _ _ h _ j hj p => ?_⟩
    obtain rfl := Nat.le_zero.1 hj
    rw [norm_iteratedFDeriv_zero]
    exact h p
  | succ n ih =>
    obtain ⟨C, ih⟩ := ih
    obtain ⟨A₁, hA₁0, hA₁⟩ := exists_forall_le (P := fun j C => ∀ {a : Fin m → V → ℂ} {δ : V → ℝ}
      {p : V × ℂ}, 0 < δ p.1 → δ p.1 ≤ 1 → IsSlow δ (j + 2) a → ‖iteratedFDeriv ℝ j
        (fun p : V × ℂ => Δ (fun c => familyPotential κ a (c, p.2)) p.1) p‖ ≤ C * δ p.1 ^ 2)
      (fun j => by
        obtain ⟨C, hC⟩ := exists_norm_iteratedFDeriv_base_le V hκ m j
        exact ⟨C, fun C' h a δ p h1 h2 h3 => (hC h1 h2 h3).trans (by gcongr)⟩) n
    obtain ⟨A₂, hA₂0, hA₂⟩ := exists_forall_le (P := fun j C => ∀ {a : Fin m → V → ℂ} {δ : V → ℝ}
      {p : V × ℂ}, 0 ≤ δ p.1 → δ p.1 ≤ 1 → IsSlow δ (j + 2) a → ‖iteratedFDeriv ℝ j
        (fun p : V × ℂ => κ * (‖∏ i, (p.2 - a i p.1)‖ ^ 2 *
          Real.exp (2 * familyPotential κ a p))) p‖ ≤ C)
      (fun j => by
        obtain ⟨C, hC⟩ := exists_norm_iteratedFDeriv_norm_sq_le V hκ m j
        exact ⟨C, fun C' h a δ p h1 h2 h3 => (hC h1 h2 h3).trans h⟩) n
    obtain ⟨B, hB0, hB⟩ :=
      exists_norm_iteratedFDeriv_exp_sub_one_le (E := WithLp 2 (V × ℂ)) n (2 * C)
    obtain ⟨L, hL⟩ := LaplacianDecay.exists_norm_iteratedFDeriv_le.{0} (WithLp 2 (V × ℂ)) (n + 1)
    refine ⟨|C| + |L| * (|K| + 2 ^ n * (A₂ * B) + A₁),
      fun {a δ g} hδ hδR ha hg hgK hgΔ j hj p => ?_⟩
    have ha' (j : ℕ) (hj : j ≤ n) : IsSlow δ (j + 2) a :=
      ha.mono (by omega) fun b => ⟨(hδ b).1.le, le_rfl⟩
    have h0 := ih hδ hδR (ha' n le_rfl) hg hgK hgΔ
    have hδ0 (b : V) : 0 ≤ δ b ^ 2 := sq_nonneg _
    obtain hj | rfl := hj.lt_or_eq
    · refine (h0 j (Nat.lt_succ_iff.1 hj) p).trans (mul_le_mul_of_nonneg_right ?_ (hδ0 _))
      exact (le_abs_self C).trans (le_add_of_nonneg_right (by positivity))
    have hG := contDiff_familyPotential hκ ha.contDiff
    have hw : ContDiff ℝ ∞ fun p => g p - familyPotential κ a (ofLp p) :=
      hg.sub (hG.comp contDiff_ofLp)
    have hP : ContDiff ℝ ∞ fun p : V × ℂ =>
        κ * (‖∏ i, (p.2 - a i p.1)‖ ^ 2 * Real.exp (2 * familyPotential κ a p)) :=
      contDiff_const.mul (((contDiff_prod fun i _ => contDiff_snd.sub
        ((ha.contDiff i).comp contDiff_fst)).norm_sq ℝ).mul (contDiff_const.mul hG).exp)
    obtain ⟨hQ, -⟩ := LaplacianDecay.norm_iteratedFDeriv_laplacian_fst_le hG 0 0
    have hΔ : Δ (fun p => g p - familyPotential κ a (ofLp p)) = fun p =>
        (κ * (‖∏ i, (p.snd - a i p.fst)‖ ^ 2 * Real.exp (2 * familyPotential κ a (ofLp p)))) •
          (Real.exp (2 * (g p - familyPotential κ a (ofLp p))) - 1) -
            Δ (fun c => familyPotential κ a (c, p.snd)) p.fst := funext fun p => by
      have h1 : Real.exp (2 * g p) = Real.exp (2 * familyPotential κ a (ofLp p)) *
          Real.exp (2 * (g p - familyPotential κ a (ofLp p))) := by
        rw [← Real.exp_add]
        ring_nf
      refine ((contDiff_infty.1 hg 2).contDiffAt.laplacian_sub
        (contDiff_infty.1 (hG.comp contDiff_ofLp) 2).contDiffAt).trans ?_
      rw [hgΔ, Function.comp_def, laplacian_familyPotential hκ ha.contDiff, h1, smul_eq_mul]
      ring
    have h1 := hL hw (M := fun p => (|K| + 2 ^ n * (A₂ * B) + A₁) * δ p.fst ^ 2)
      (fun p q => ?_) (fun p => (hgK p).trans ?_) (fun j hj p => ?_) p
    · refine h1.trans ?_
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (hδ0 _)
      refine (mul_le_mul_of_nonneg_right (le_abs_self L) (by positivity)).trans
        (le_add_of_nonneg_left (abs_nonneg C))
    · rw [mul_left_comm (Real.exp _)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h2 : Real.exp ‖p - q‖ = Real.exp (‖p - q‖ / 2) ^ 2 := by
        rw [← Real.exp_nat_mul]
        ring_nf
      rw [h2, ← mul_pow]
      refine pow_le_pow_left₀ (hδ _).1.le ((hδR _ q.fst).trans ?_) 2
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (hδ _).1.le
      exact div_le_div_of_nonneg_right (WithLp.norm_fst_le _ (p - q)) zero_le_two
    · refine mul_le_mul_of_nonneg_right ?_ (hδ0 _)
      linarith [le_abs_self K, (by positivity : (0 : ℝ) ≤ 2 ^ n * (A₂ * B))]
    · have hj' := Nat.lt_succ_iff.1 hj
      obtain ⟨hδp, hδ1⟩ := hδ p.fst
      have hy : ContDiff ℝ ∞ fun p => Real.exp (2 * (g p - familyPotential κ a (ofLp p))) - 1 :=
        (contDiff_const.mul hw).exp.sub contDiff_const
      rw [hΔ]
      refine (norm_iteratedFDeriv_smul_sub_le (A := A₂) (B := B * δ p.fst ^ 2)
        (C := A₁ * δ p.fst ^ 2) (hP.comp contDiff_ofLp) hy (hQ.comp contDiff_ofLp)
          (fun i hi => ?_) (fun i hi => ?_) ?_).trans ?_
      · exact (norm_iteratedFDeriv_comp_ofLp_le hP i p).trans
          (hA₂ i (hi.trans hj') hδp.le hδ1 (ha' i (hi.trans hj')))
      · refine hB (contDiff_const.mul hw) (hδ0 _) (pow_le_one₀ hδp.le hδ1) (fun i hi => ?_) i
          (hi.trans hj')
        change ‖iteratedFDeriv ℝ i (fun p => (2 : ℝ) • (g p - familyPotential κ a (ofLp p))) p‖ ≤ _
        rw [iteratedFDeriv_const_smul_apply' (contDiff_infty.1 hw i).contDiffAt, norm_smul,
          Real.norm_two, mul_assoc]
        exact mul_le_mul_of_nonneg_left (h0 i hi p) zero_le_two
      · exact (norm_iteratedFDeriv_comp_ofLp_le hQ j p).trans (hA₁ j hj' hδp hδ1 (ha' j hj'))
      · have h2 := mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ one_le_two hj' : (2 : ℝ) ^ j ≤ 2 ^ n)
          (by positivity : 0 ≤ A₂ * B * δ p.fst ^ 2)
        linarith [mul_nonneg (abs_nonneg K) (hδ0 p.fst)]

end SeibergWitten.VortexEnd
