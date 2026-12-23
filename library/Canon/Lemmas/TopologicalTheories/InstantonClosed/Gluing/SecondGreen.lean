/-
The bounded inverse of a second order equation on the line with values in a Hilbert space.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.DiagonalGreen
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.Multiplier
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.RightInverse
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Second order equations on the line

Let `D` be diagonal in a Hilbert basis without kernel and consider `v'' - D² v = f + K(t) (D v)`
through the pair `y = D v`, `p = v'`.  If `D² + K D` is non-negative in a weaker norm and positive
outside a set of times for which a barrier exists, a maximum principle bounds the weak norm of a
bounded solution.  If in addition the finitely many low modes of `K` see only the weak norm, the
high modes absorb the rest, and the method of continuity gives a solution operator.  Its bound
depends on the bounds alone, so it is uniform along glued data.

* `FarTopology.InstantonClosed.nonpos_of_deriv2_pos`: the maximum principle on the line.
* `FarTopology.InstantonClosed.IsSecond`: the equation as a pair of first order equations.
* `FarTopology.InstantonClosed.exists_norm_le_of_isSecond`: the bound of bounded solutions.
* `FarTopology.InstantonClosed.exists_secondGreen`: the solution operator.
-/

open Set Filter Topology
open scoped RealInnerProductSpace BoundedContinuousFunction
open FarTopology.InstantonClosed.Cylinder

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

/-- **The maximum principle on the line.**  A function bounded above whose second derivative is
at least `δ > 0` wherever it is positive is nowhere positive. -/
theorem nonpos_of_deriv2_pos {w w' w'' : ℝ → ℝ} {δ B : ℝ} (hδ : 0 < δ)
    (h1 : ∀ t, HasDerivAt w (w' t) t) (h2 : ∀ t, HasDerivAt w' (w'' t) t) (hB : ∀ t, w t ≤ B)
    (h : ∀ t, 0 < w t → δ ≤ w'' t) (t : ℝ) : w t ≤ 0 := by
  by_contra! ht
  obtain ⟨ε, hε, hεδ, hεt⟩ : ∃ ε, 0 < ε ∧ ε < δ ∧ 0 < w t - ε * √(1 + t ^ 2) := by
    refine ⟨min (δ / 2) (w t / (2 * √(1 + t ^ 2))), lt_min (half_pos hδ) (by positivity),
      (min_le_left _ _).trans_lt (half_lt_self hδ), ?_⟩
    have h' := mul_le_mul_of_nonneg_right
      (min_le_right (δ / 2) (w t / (2 * √(1 + t ^ 2)))) (Real.sqrt_nonneg (1 + t ^ 2))
    have hs : 0 < √(1 + t ^ 2) := by positivity
    rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hs.ne'] at h'
    linarith
  set r : ℝ → ℝ := fun s => √(1 + s ^ 2)
  have hpos : ∀ s : ℝ, 0 < 1 + s ^ 2 := fun s => by positivity
  have hr : ∀ s, HasDerivAt r (s / r s) s := fun s => by
    refine (((hasDerivAt_pow 2 s).const_add 1).sqrt (hpos s).ne').congr_deriv ?_
    simp only [r]
    push_cast
    ring
  have hr' : ∀ s, HasDerivAt (fun s => s / r s) ((r s ^ 3)⁻¹) s := fun s => by
    have hs : r s ≠ 0 := (Real.sqrt_pos.2 (hpos s)).ne'
    refine ((hasDerivAt_id s).div (hr s) hs).congr_deriv ?_
    have hsq : r s ^ 2 = 1 + s ^ 2 := Real.sq_sqrt (hpos s).le
    simp only [id_eq]
    field_simp
    linear_combination hsq
  set g : ℝ → ℝ := fun s => w s - ε * r s
  have hg : ∀ s, HasDerivAt g (w' s - ε * (s / r s)) s := fun s =>
    (h1 s).sub ((hr s).const_mul ε)
  have hg' : ∀ s, HasDerivAt (fun s => w' s - ε * (s / r s)) (w'' s - ε * (r s ^ 3)⁻¹) s :=
    fun s => (h2 s).sub ((hr' s).const_mul ε)
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun s => (hg s).continuousAt
  have hev : ∀ᶠ s in cocompact ℝ, g s ≤ g t := by
    filter_upwards [(tendsto_norm_cocompact_atTop (E := ℝ)).eventually_ge_atTop ((B - g t) / ε)]
      with s hs
    rw [Real.norm_eq_abs, div_le_iff₀ hε] at hs
    have hrs : |s| ≤ r s := Real.abs_le_sqrt (by linarith)
    have := hB s
    show w s - ε * r s ≤ g t
    nlinarith
  obtain ⟨s, hs⟩ := hgc.exists_forall_ge' t hev
  have hgs : 0 < g s := hεt.trans_le (hs t)
  have hws : 0 < w s := by
    have hrs : 0 ≤ ε * r s := mul_nonneg hε.le (Real.sqrt_nonneg _)
    simp only [g] at hgs
    linarith
  have hr3 : (r s ^ 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀
    (Real.one_le_sqrt.2 (by nlinarith [sq_nonneg s])))
  have hpos'' : 0 < w'' s - ε * (r s ^ 3)⁻¹ := by nlinarith [h s hws]
  have hcrit : deriv g s = 0 := (IsLocalMax.deriv_eq_zero (Eventually.of_forall hs))
  have hd : deriv g = fun s => w' s - ε * (s / r s) := funext fun s => (hg s).deriv
  -- a critical point with positive second derivative is a strict local minimum
  have hmin := isLocalMin_of_deriv_deriv_pos (x₀ := s)
    (by rw [hd, (hg' s).deriv]; exact hpos'') hcrit hgc.continuousAt
  have hconst : g =ᶠ[𝓝 s] fun _ => g s := hmin.mono fun x hx => le_antisymm (hs x) hx
  have h0 : deriv (deriv g) s = 0 := by
    rw [hconst.deriv.deriv_eq]
    simp
  rw [hd, (hg' s).deriv] at h0
  linarith

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (b : HilbertBasis ι ℝ H)
  (lam : ι → ℝ)

/-- The equation `v'' - D² v = f` in the pair `y = D v`, `p = v'`: the two sums solve the equations
of first order. -/
def IsSecond (f y p : ℝ → H) : Prop :=
  IsSolution b lam f (p - y) ∧ IsSolution b (-lam) f (p + y)

variable {b lam}

/-- The two coefficient equations of the pair. -/
theorem IsSecond.hasDerivAt {f y p : ℝ → H} (h : IsSecond b lam f y p) (k : ι) (t : ℝ) :
    HasDerivAt (fun s => ⟪b k, y s⟫) (lam k * ⟪b k, p t⟫) t ∧
      HasDerivAt (fun s => ⟪b k, p s⟫) (⟪b k, f t⟫ + lam k * ⟪b k, y t⟫) t := by
  have h1 := h.1 k t
  have h2 := h.2 k t
  simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, inner_sub_right, inner_add_right] at h1 h2
  constructor
  · refine (((h2.sub h1).div_const 2).congr_deriv ?_).congr_of_eventuallyEq
      (.of_eq (funext fun s => ?_))
    · ring
    · simp only [Pi.sub_apply]; ring
  · refine (((h2.add h1).div_const 2).congr_deriv ?_).congr_of_eventuallyEq
      (.of_eq (funext fun s => ?_))
    · ring
    · simp only [Pi.add_apply]; ring

/-- The projections of a continuous path tend to it uniformly on compact sets of times. -/
theorem tendstoUniformlyOn_cut {x : ℝ → H} (hx : Continuous x) {S : Set ℝ} (hS : IsCompact S) :
    TendstoUniformlyOn (fun F t => cut b F (x t)) x atTop S := by
  classical
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
  obtain ⟨N, -, hN, hcov⟩ := (hS.image hx).finite_cover_balls (show 0 < ε / 3 by linarith)
  have hev : ∀ᶠ F in atTop, ∀ u ∈ N, dist u (cut b F u) < ε / 3 := by
    refine (eventually_all_finite hN).2 fun u _ => ?_
    have h : Tendsto (fun F => cut b F u) atTop (𝓝 u) := by
      have h0 := b.hasSum_repr u
      simp only [HilbertBasis.repr_apply_apply] at h0
      exact h0.congr fun F => (cut_apply F u).symm
    exact (Metric.tendsto_nhds.1 h (ε / 3) (by linarith)).mono fun F hF => by rwa [dist_comm]
  filter_upwards [hev] with F hF t ht
  obtain ⟨u, hu, htu⟩ := mem_iUnion₂.1 (hcov (mem_image_of_mem x ht))
  rw [Metric.mem_ball] at htu
  have hlip : dist (cut b F u) (cut b F (x t)) ≤ dist (x t) u := by
    rw [dist_comm (x t), dist_eq_norm, dist_eq_norm, ← map_sub]
    refine norm_le_of_sum_sq_le (b := b) (norm_nonneg _) fun G => ?_
    refine le_trans (Finset.sum_le_sum fun k _ => ?_) (sum_inner_sq_le (b := b) G (u - x t))
    rw [inner_cut]
    split_ifs
    · rfl
    · simpa using sq_nonneg ⟪b k, u - x t⟫
  calc dist (x t) (cut b F (x t)) ≤ dist (x t) u + dist u (cut b F u) + dist (cut b F u) _ :=
        dist_triangle4 _ _ _ _
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith [hF u hu]
    _ = ε := by ring

/-- The inner products with the projections of continuous paths tend to the inner products
uniformly on compact sets of times. -/
theorem tendstoUniformlyOn_inner_cut {x z : ℝ → H} (hx : Continuous x) (hz : Continuous z)
    {S : Set ℝ} (hS : IsCompact S) :
    TendstoUniformlyOn (fun F t => ⟪cut b F (x t), z t⟫) (fun t => ⟪x t, z t⟫) atTop S := by
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn hz.continuousOn
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 (tendstoUniformlyOn_cut (b := b) hx hS)
    (ε / (|C| + 1)) (by positivity)] with F hF t ht
  rw [dist_eq_norm, Real.norm_eq_abs, ← inner_sub_left]
  refine (abs_real_inner_le_norm _ _).trans_lt ?_
  have h1 := hF t ht
  rw [dist_eq_norm, lt_div_iff₀ (by positivity)] at h1
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ((hC t ht).trans
    ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one))) (norm_nonneg _)) h1

section Weak

variable {Q J : H →L[ℝ] H} {q : ι → ℝ}

/-- **The second derivative of the weak norm of a solution.** -/
theorem IsSecond.hasDerivAt_weak {f y p : ℝ → H} (h : IsSecond b lam f y p)
    (hlam : ∀ k, lam k ≠ 0) (hQ : ∀ k x, ⟪b k, Q x⟫ = q k * ⟪b k, x⟫)
    (hJ : ∀ k x, ⟪b k, J x⟫ = (lam k)⁻¹ * ⟪b k, x⟫) (hf : Continuous f) (hy : Continuous y)
    (hp : Continuous p) (t : ℝ) :
    HasDerivAt (fun s => ‖Q (J (y s))‖ ^ 2) (2 * ⟪Q (J (y t)), Q (p t)⟫) t ∧
      HasDerivAt (fun s => 2 * ⟪Q (J (y s)), Q (p s)⟫)
        (2 * (‖Q (p t)‖ ^ 2 + ‖Q (y t)‖ ^ 2 + ⟪Q (J (y t)), Q (f t)⟫)) t := by
  classical
  have hcut : ∀ (F : Finset ι) (u v : H), ⟪cut b F u, v⟫ = ∑ k ∈ F, ⟪b k, u⟫ * ⟪b k, v⟫ :=
    fun F u v => by simp [cut_apply, sum_inner, real_inner_smul_left]
  have hz := Q.continuous.comp (J.continuous.comp hy)
  have hQp := Q.continuous.comp hp
  have hS := isCompact_Icc (a := t - 1) (b := t + 1)
  have hat : t ∈ Ioo (t - 1) (t + 1) := ⟨by linarith, by linarith⟩
  constructor
  · have hd : ∀ (F : Finset ι) (s : ℝ), HasDerivAt
        (fun s => ⟪cut b F (Q (J (y s))), Q (J (y s))⟫)
        (2 * ⟪cut b F (Q (J (y s))), Q (p s)⟫) s := fun F s => by
      simp only [hcut, Finset.mul_sum]
      refine HasDerivAt.fun_sum fun k _ => ?_
      simp only [hQ, hJ]
      refine ((((h.hasDerivAt k s).1.const_mul (lam k)⁻¹).const_mul (q k)).mul
        (((h.hasDerivAt k s).1.const_mul (lam k)⁻¹).const_mul (q k))).congr_deriv ?_
      field_simp [hlam k]
      ring
    have hlim : TendstoUniformlyOn (fun F s => 2 * ⟪cut b F (Q (J (y s))), Q (p s)⟫)
        (fun s => 2 * ⟪Q (J (y s)), Q (p s)⟫) atTop (Ioo (t - 1) (t + 1)) :=
      (uniformContinuous_const_smul (2 : ℝ)).comp_tendstoUniformlyOn
        ((tendstoUniformlyOn_inner_cut (b := b) hz hQp hS).mono Ioo_subset_Icc_self)
    exact (hasDerivAt_of_tendstoUniformlyOn (g := fun s => ⟪Q (J (y s)), Q (J (y s))⟫) isOpen_Ioo
      hlim (.of_forall fun F s _ => hd F s)
      (fun s hs => (tendstoUniformlyOn_inner_cut (b := b) hz hz hS).tendsto_at (Ioo_subset_Icc_self hs))
      hat).congr_of_eventuallyEq (.of_eq (funext fun s => (real_inner_self_eq_norm_sq _).symm))
  · have hd : ∀ (F : Finset ι) (s : ℝ), HasDerivAt
        (fun s => 2 * ⟪cut b F (Q (J (y s))), Q (p s)⟫)
        (2 * (⟪cut b F (Q (p s)), Q (p s)⟫ + ⟪cut b F (Q (y s)), Q (y s)⟫ +
          ⟪cut b F (Q (J (y s))), Q (f s)⟫)) s := fun F s => by
      refine HasDerivAt.const_mul 2 ?_
      simp only [hcut, ← Finset.sum_add_distrib]
      refine HasDerivAt.fun_sum fun k _ => ?_
      simp only [hQ, hJ]
      refine ((((h.hasDerivAt k s).1.const_mul (lam k)⁻¹).const_mul (q k)).mul
        ((h.hasDerivAt k s).2.const_mul (q k))).congr_deriv ?_
      field_simp [hlam k]
      ring
    have hlim := (uniformContinuous_const_smul (2 : ℝ)).comp_tendstoUniformlyOn
      ((((tendstoUniformlyOn_inner_cut (b := b) hQp hQp hS).add
        (tendstoUniformlyOn_inner_cut (b := b) (Q.continuous.comp hy) (Q.continuous.comp hy) hS)).add
          (tendstoUniformlyOn_inner_cut (b := b) hz (Q.continuous.comp hf) hS)).mono Ioo_subset_Icc_self)
    refine (hasDerivAt_of_tendstoUniformlyOn (g := fun s => 2 * ⟪Q (J (y s)), Q (p s)⟫) isOpen_Ioo
      hlim (.of_forall fun F s _ => hd F s)
      (fun s hs => ((tendstoUniformlyOn_inner_cut (b := b) hz hQp hS).tendsto_at
        (Ioo_subset_Icc_self hs)).const_mul 2) hat).congr_deriv ?_
    simp

/-- **The maximum principle for a bounded solution**: the weak norm is bounded by that of the
right hand side. -/
theorem IsSecond.norm_weak_le {K : ℝ → H →L[ℝ] H} {κ φ φ' φ'' : ℝ → ℝ} {Φ : ℝ}
    {f : ℝ →ᵇ H} {y p : ℝ →ᵇ H} (h : IsSecond b lam (fun t => f t + K t (y t)) y p)
    (hlam : ∀ k, lam k ≠ 0) (hQ : ∀ k x, ⟪b k, Q x⟫ = q k * ⟪b k, x⟫)
    (hJ : ∀ k x, ⟪b k, J x⟫ = (lam k)⁻¹ * ⟪b k, x⟫) (hK : Continuous K)
    (hκ : ∀ t, 0 ≤ κ t)
    (hpos : ∀ t x, κ t * ‖Q (J x)‖ ^ 2 ≤ ‖Q x‖ ^ 2 + ⟪Q (J x), Q (K t x)⟫)
    (hφ : ∀ t, HasDerivAt φ (φ' t) t) (hφ' : ∀ t, HasDerivAt φ' (φ'' t) t)
    (hφI : ∀ t, φ t ∈ Icc 0 Φ) (hbar : ∀ t, φ'' t ≤ 2 * κ t * φ t - 1) (t : ℝ) :
    ‖Q (J (y t))‖ ≤ 4 * Φ * (‖Q‖ * ‖f‖) := by
  set F := ‖Q‖ * ‖f‖
  set z := fun s => ‖Q (J (y s))‖ ^ 2
  have hF : 0 ≤ F := mul_nonneg (norm_nonneg _) (norm_nonneg f)
  have hΦ : 0 ≤ Φ := (hφI 0).1.trans (hφI 0).2
  have hrhs : Continuous fun s => f s + K s (y s) := f.continuous.add (hK.clm_apply y.continuous)
  have hd := h.hasDerivAt_weak hlam hQ hJ hrhs y.continuous p.continuous
  have hnb : ∀ s, ‖Q (J (y s))‖ ≤ ‖Q‖ * (‖J‖ * ‖y‖) := fun s =>
    (Q.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((J.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (y.norm_coe_le_norm s) (norm_nonneg _))) (norm_nonneg _))
  set S := ⨆ s, ‖Q (J (y s))‖
  have hbdd : BddAbove (range fun s => ‖Q (J (y s))‖) := ⟨_, forall_mem_range.2 hnb⟩
  have hS : ∀ s, ‖Q (J (y s))‖ ≤ S := fun s => le_ciSup hbdd s
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS 0)
  have hkey : ∀ δ > 0, ∀ s, z s ≤ 2 * (2 * F * S + δ) * Φ := fun δ hδ s => by
    set c := 2 * F * S + δ
    have hc : 0 < c := by positivity
    have hmax := nonpos_of_deriv2_pos (w := fun r => z r - 2 * c * φ r) (B := S ^ 2) hc
      (fun r => (hd r).1.sub ((hφ r).const_mul (2 * c)))
      (fun r => (hd r).2.sub ((hφ' r).const_mul (2 * c)))
      (fun r => (sub_le_self _ (by have := (hφI r).1; positivity)).trans
        (pow_le_pow_left₀ (norm_nonneg _) (hS r) 2))
      (fun r hr => ?_) s
    · have := mul_le_mul_of_nonneg_left (hφI s).2 (by positivity : (0 : ℝ) ≤ 2 * c)
      linarith
    · have hin : -(F * S) ≤ ⟪Q (J (y r)), Q (f r)⟫ := by
        refine (abs_le.1 ((abs_real_inner_le_norm _ _).trans ?_)).1
        rw [mul_comm F]
        exact mul_le_mul (hS r) ((Q.le_opNorm _).trans (mul_le_mul_of_nonneg_left
          (f.norm_coe_le_norm r) (norm_nonneg _))) (norm_nonneg _) hS0
      have h1 := hpos r (y r)
      have h2 := mul_le_mul_of_nonneg_left (hbar r) (by positivity : (0 : ℝ) ≤ 2 * c)
      have h3 : 0 ≤ 2 * κ r * (z r - 2 * c * φ r) :=
        mul_nonneg (mul_nonneg two_pos.le (hκ r)) hr.le
      have h4 : ⟪Q (J (y r)), Q (f r + K r (y r))⟫ =
          ⟪Q (J (y r)), Q (f r)⟫ + ⟪Q (J (y r)), Q (K r (y r))⟫ := by
        rw [map_add, inner_add_right]
      simp only [z, c] at h1 h2 h3 ⊢
      rw [h4]
      nlinarith [sq_nonneg ‖Q (p r)‖]
  have hsq : ∀ s, z s ≤ 4 * Φ * F * S := fun s => le_of_forall_pos_le_add fun ε hε => by
    refine (hkey (ε / (2 * Φ + 1)) (by positivity) s).trans ?_
    have : ε / (2 * Φ + 1) * (2 * Φ) ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  refine (hS t).trans ?_
  by_contra! hlt
  have hS' : 0 < S := lt_of_le_of_lt (by positivity) hlt
  have : S ≤ √(4 * Φ * F * S) := ciSup_le fun s =>
    (Real.le_sqrt (norm_nonneg _) (by positivity)).2 (hsq s)
  rw [Real.le_sqrt hS0 (by positivity)] at this
  nlinarith

end Weak

variable {μ : ℝ} {Q J : H →L[ℝ] H} {q : ι → ℝ}

/-- The pointwise action of a path of operators of norm at most `C`. -/
theorem norm_mulOp_apply_le {m : ℝ →ᵇ (H →L[ℝ] H)} {C : ℝ} (h : ‖m‖ ≤ C) (v : ℝ →ᵇ H) :
    ‖mulOp m v‖ ≤ C * ‖v‖ :=
  ((mulOp m).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right ((norm_mulOp_le m).trans h) (norm_nonneg v))

/-- Both sums of a bounded solution, and their projections, are bounded by the right hand side. -/
theorem IsSolution.norm_le_cut (hμ : 0 < μ) (hlam : ∀ k, μ ≤ |lam k|)
    (hfin : ∀ N, ∃ F : Finset ι, ∀ k ∉ F, N ≤ |lam k|) {g : ℝ →ᵇ H} {v : ℝ →ᵇ H}
    (hv : IsSolution b lam g v) (F : Finset ι) {N C : ℝ} (hN : 0 < N)
    (hF : ∀ k ∉ F, N ≤ |lam k|) (hC : ∀ t, ‖cut b F (g t)‖ ≤ C) (t : ℝ) :
    ‖v t‖ ≤ 2 * (‖g‖ + C) / N + 2 * C / μ := by
  classical
  have hhigh := hv.norm_sub_cut_le F hN hF g.continuous (fun s => g.norm_coe_le_norm s)
    (C := ‖g‖ + C) (fun s => (norm_sub_le _ _).trans (add_le_add (g.norm_coe_le_norm s) (hC s)))
    (fun s => v.norm_coe_le_norm s) t
  set g' : ℝ →ᵇ H := (cut b F).compLeftContinuousBounded ℝ g
  have hg' : ∀ s, g' s = cut b F (g s) := fun s => rfl
  obtain ⟨v', hv', hvb⟩ := exists_isSolution (b := b) hμ hlam hfin g'
  have heq : (cut b F).compLeftContinuousBounded ℝ v = v' := by
    refine IsSolution.ext hμ hlam (fun k s => ?_) hv'
    show HasDerivAt (fun r => ⟪b k, cut b F (v r)⟫)
      (⟪b k, cut b F (g s)⟫ - lam k * ⟪b k, cut b F (v s)⟫) s
    simp only [inner_cut]
    split_ifs
    · exact hv k s
    · simpa using hasDerivAt_const s (0 : ℝ)
  have hlow : ‖cut b F (v t)‖ ≤ 2 * C / μ := by
    rw [show cut b F (v t) = v' t from DFunLike.congr_fun heq t]
    refine (v'.norm_coe_le_norm t).trans (hvb.trans ?_)
    gcongr
    exact (BoundedContinuousFunction.norm_le ((norm_nonneg _).trans (hC 0))).2 fun s => hC s
  linarith [norm_le_norm_sub_add (v t) (cut b F (v t))]

/-- **The bound of bounded solutions**, uniform in the data. -/
theorem exists_norm_le_of_isSecond (hμ : 0 < μ) (hlam : ∀ k, μ ≤ |lam k|)
    (hfin : ∀ N, ∃ F : Finset ι, ∀ k ∉ F, N ≤ |lam k|)
    (hQ : ∀ k x, ⟪b k, Q x⟫ = q k * ⟪b k, x⟫) (hJ : ∀ k x, ⟪b k, J x⟫ = (lam k)⁻¹ * ⟪b k, x⟫)
    (C Φ : ℝ) (CF : Finset ι → ℝ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (K : ℝ →ᵇ (H →L[ℝ] H)) (κ φ φ' φ'' : ℝ → ℝ), ‖K‖ ≤ C → (∀ t, 0 ≤ κ t) →
      (∀ t x, κ t * ‖Q (J x)‖ ^ 2 ≤ ‖Q x‖ ^ 2 + ⟪Q (J x), Q (K t x)⟫) →
      (∀ F t x, ‖cut b F (K t x)‖ ≤ CF F * ‖Q (J x)‖) →
      (∀ t, HasDerivAt φ (φ' t) t) → (∀ t, HasDerivAt φ' (φ'' t) t) →
      (∀ t, φ t ∈ Icc 0 Φ) → (∀ t, φ'' t ≤ 2 * κ t * φ t - 1) →
      ∀ f y p : ℝ →ᵇ H, IsSecond b lam (⇑(f + mulOp K y)) y p → ‖y‖ + ‖p‖ ≤ c * ‖f‖ := by
  classical
  set N := 8 * |C| + 1
  obtain ⟨F, hF⟩ := hfin N
  have hN : 0 < N := by positivity
  set L := |CF F| * (4 * |Φ| * ‖Q‖) + 1
  set c := 2 * ((2 * (1 + L) / N + 2 * L / μ) * 2)
  refine ⟨c, by positivity, fun K κ φ φ' φ'' hK hκ hpos hcut hφ hφ' hφI hbar f y p h => ?_⟩
  have hlam0 : ∀ k, lam k ≠ 0 := fun k => abs_pos.1 (hμ.trans_le (hlam k))
  have hw := h.norm_weak_le (K := fun t => K t) hlam0 hQ hJ K.continuous hκ hpos hφ hφ' hφI hbar
  have hΦ : Φ ≤ |Φ| := le_abs_self Φ
  set g := f + mulOp K y
  have hg : ‖g‖ ≤ ‖f‖ + |C| * ‖y‖ := (norm_add_le _ _).trans
    (add_le_add le_rfl (norm_mulOp_apply_le (hK.trans (le_abs_self C)) y))
  have hgc : ∀ t, ‖cut b F (g t)‖ ≤ L * ‖f‖ := fun t => by
    show ‖cut b F (f t + K t (y t))‖ ≤ _
    rw [map_add]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖cut b F (f t)‖ ≤ ‖f‖ := by
      refine le_trans ?_ (f.norm_coe_le_norm t)
      refine norm_le_of_sum_sq_le (b := b) (norm_nonneg _) fun G =>
        le_trans (Finset.sum_le_sum fun k _ => ?_) (sum_inner_sq_le (b := b) G (f t))
      rw [inner_cut]
      split_ifs
      · rfl
      · simpa using sq_nonneg ⟪b k, f t⟫
    have h2 : ‖cut b F (K t (y t))‖ ≤ |CF F| * (4 * |Φ| * ‖Q‖) * ‖f‖ := by
      refine (hcut F t (y t)).trans ?_
      rw [mul_assoc |CF F|]
      refine mul_le_mul (le_abs_self _) ((hw t).trans ?_) (norm_nonneg _) (abs_nonneg _)
      rw [mul_assoc (4 * |Φ|)]
      gcongr
    simp only [L]
    linarith
  have hneg : ∀ k, μ ≤ |(-lam) k| := fun k => by simpa using hlam k
  have hfin' : ∀ N, ∃ F : Finset ι, ∀ k ∉ F, N ≤ |(-lam) k| := by simpa using hfin
  set E := 2 * (‖f‖ + |C| * ‖y‖ + L * ‖f‖) / N + 2 * (L * ‖f‖) / μ
  have hE : ∀ {v : ℝ} , v ≤ 2 * (‖g‖ + L * ‖f‖) / N + 2 * (L * ‖f‖) / μ → v ≤ E := fun hv =>
    hv.trans (by simp only [E]; gcongr)
  have hm : ‖p - y‖ ≤ E := (BoundedContinuousFunction.norm_le (by positivity)).2 fun t =>
    hE (IsSolution.norm_le_cut hμ hlam hfin (v := p - y) h.1 F hN hF hgc t)
  have hp : ‖p + y‖ ≤ E := (BoundedContinuousFunction.norm_le (by positivity)).2 fun t =>
    hE (IsSolution.norm_le_cut hμ hneg hfin' (v := p + y) h.2 F hN
      (fun k hk => by simpa using hF k hk) hgc t)
  have hy : ‖y‖ ≤ E := by
    have h2 : (2 : ℝ) • y = (p + y) - (p - y) := by module
    have := congrArg norm h2
    rw [norm_smul, Real.norm_two] at this
    linarith [norm_sub_le (p + y) (p - y)]
  have hpE : ‖p‖ ≤ E := by
    have h2 : (2 : ℝ) • p = (p + y) + (p - y) := by module
    have := congrArg norm h2
    rw [norm_smul, Real.norm_two] at this
    linarith [norm_add_le (p + y) (p - y)]
  have habs : 4 * (|C| / N) ≤ 1 / 2 := by
    rw [mul_div, div_le_iff₀ hN]
    simp only [N]
    linarith [abs_nonneg C]
  have hEb : E ≤ (2 * (1 + L) / N + 2 * L / μ) * ‖f‖ + 2 * (|C| / N) * ‖y‖ := le_of_eq (by
    simp only [E]; ring)
  have hsum : ‖y‖ + ‖p‖ ≤ 2 * ((2 * (1 + L) / N + 2 * L / μ) * ‖f‖) +
      4 * (|C| / N) * (‖y‖ + ‖p‖) := by
    have : 0 ≤ |C| / N * ‖p‖ := by positivity
    linarith
  have := mul_le_mul_of_nonneg_right habs (by positivity : 0 ≤ ‖y‖ + ‖p‖)
  simp only [c]
  linarith

/-- The positivity of the weak form holds along the segment from the diagonal equation. -/
theorem weak_pos_smul (hμ : 0 < μ) (hlam : ∀ k, μ ≤ |lam k|)
    (hQ : ∀ k x, ⟪b k, Q x⟫ = q k * ⟪b k, x⟫) (hJ : ∀ k x, ⟪b k, J x⟫ = (lam k)⁻¹ * ⟪b k, x⟫)
    {x z : H} {a s : ℝ} (ha : a ≤ μ ^ 2)
    (h : a * ‖Q (J x)‖ ^ 2 ≤ ‖Q x‖ ^ 2 + ⟪Q (J x), Q z⟫) (hs : s ∈ Icc (0 : ℝ) 1) :
    a * ‖Q (J x)‖ ^ 2 ≤ ‖Q x‖ ^ 2 + ⟪Q (J x), Q (s • z)⟫ := by
  have hQJ : ‖Q (J x)‖ ≤ ‖Q x‖ / μ := by
    refine norm_le_of_sum_sq_le (b := b) (by positivity) fun G => ?_
    rw [div_pow]
    refine le_trans ?_ (div_le_div_of_nonneg_right (sum_inner_sq_le (b := b) G (Q x)) (sq_nonneg μ))
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [hQ, hQ, hJ, le_div_iff₀ (pow_pos hμ 2)]
    have h1 : ((lam k)⁻¹ * μ) ^ 2 ≤ 1 := by
      rw [sq_le_one_iff_abs_le_one, abs_mul, abs_inv, abs_of_pos hμ,
        inv_mul_le_one₀ (hμ.trans_le (hlam k))]
      exact hlam k
    calc (q k * ((lam k)⁻¹ * ⟪b k, x⟫)) ^ 2 * μ ^ 2
        = (q k * ⟪b k, x⟫) ^ 2 * ((lam k)⁻¹ * μ) ^ 2 := by ring
      _ ≤ (q k * ⟪b k, x⟫) ^ 2 * 1 := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = _ := mul_one _
  have h2 : a * ‖Q (J x)‖ ^ 2 ≤ ‖Q x‖ ^ 2 := by
    refine (mul_le_mul_of_nonneg_right ha (sq_nonneg _)).trans ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity)
      ((mul_le_mul_of_nonneg_left hQJ hμ.le).trans_eq (mul_div_cancel₀ _ hμ.ne')) 2
  rw [map_smul, real_inner_smul_right]
  nlinarith [mul_le_mul_of_nonneg_left h hs.1, mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hs.2)]

/-- The method of continuity: a bound along a segment from the identity gives an inverse. -/
theorem exists_inverse_of_segment {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (A : X →L[ℝ] X) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, ‖x‖ ≤ a * ‖x - s • A x‖) :
    ∃ R : X →L[ℝ] X, (∀ w, R w - A (R w) = w) ∧ ∀ w, ‖R w‖ ≤ a * ‖w‖ := by
  obtain ⟨n, hn⟩ := exists_nat_gt (‖A‖ * a)
  have key : ∀ m ≤ n + 1, ∃ R : X →L[ℝ] X,
      ∀ w, R w - ((m : ℝ) / (n + 1)) • A (R w) = w := by
    intro m
    induction m with
    | zero => exact fun _ => ⟨ContinuousLinearMap.id ℝ X, fun w => by simp⟩
    | succ m ih =>
      intro hm
      obtain ⟨R, hR⟩ := ih (Nat.le_of_succ_le hm)
      have hs : (m : ℝ) / (n + 1) ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one (by positivity)).2 (by exact_mod_cast Nat.le_of_succ_le hm)⟩
      have hRb : ∀ w, ‖R w‖ ≤ a * ‖w‖ := fun w => by simpa [hR w] using h _ hs (R w)
      have hδ : ‖A‖ * a / (n + 1) < 1 := by
        rw [div_lt_one (by positivity)]
        linarith
      obtain ⟨R', hR', -⟩ := exists_rightInverse_of_approx
        (ContinuousLinearMap.id ℝ X - (((m + 1 : ℕ) : ℝ) / (n + 1)) • A) R ha
        (by positivity : 0 ≤ ‖A‖ * a / (n + 1)) hδ hRb (fun w => by
          have e : (ContinuousLinearMap.id ℝ X - (((m + 1 : ℕ) : ℝ) / (n + 1)) • A) (R w) - w =
              -((1 / ((n : ℝ) + 1)) • A (R w)) := by
            conv_lhs => enter [2]; rw [← hR w]
            simp only [sub_apply, smul_apply, add_apply, ContinuousLinearMap.id_apply, Nat.cast_succ,
              add_div, add_smul]
            abel
          rw [e, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
            div_mul_eq_mul_div, one_mul, div_mul_eq_mul_div, mul_assoc]
          exact div_le_div_of_nonneg_right ((A.le_opNorm _).trans
            (mul_le_mul_of_nonneg_left (hRb w) (norm_nonneg _))) (by positivity))
      exact ⟨R', fun w => by simpa using hR' w⟩
  obtain ⟨R, hR⟩ := key (n + 1) le_rfl
  simp only [Nat.cast_succ, div_self (by positivity : (n : ℝ) + 1 ≠ 0), one_smul] at hR
  exact ⟨R, hR, fun w => by simpa [hR w] using h 1 (right_mem_Icc.2 zero_le_one) (R w)⟩

/-- **The solution operator of the second order equation**, with a bound uniform in the data. -/
theorem exists_secondGreen [CompleteSpace H] (hμ : 0 < μ) (hlam : ∀ k, μ ≤ |lam k|)
    (hfin : ∀ N, ∃ F : Finset ι, ∀ k ∉ F, N ≤ |lam k|)
    (hQ : ∀ k x, ⟪b k, Q x⟫ = q k * ⟪b k, x⟫) (hJ : ∀ k x, ⟪b k, J x⟫ = (lam k)⁻¹ * ⟪b k, x⟫)
    (C Φ : ℝ) (CF : Finset ι → ℝ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (K : ℝ →ᵇ (H →L[ℝ] H)) (κ φ φ' φ'' : ℝ → ℝ), ‖K‖ ≤ C →
      (∀ t, κ t ∈ Icc 0 (μ ^ 2)) →
      (∀ t x, κ t * ‖Q (J x)‖ ^ 2 ≤ ‖Q x‖ ^ 2 + ⟪Q (J x), Q (K t x)⟫) →
      (∀ F t x, ‖cut b F (K t x)‖ ≤ CF F * ‖Q (J x)‖) →
      (∀ t, HasDerivAt φ (φ' t) t) → (∀ t, HasDerivAt φ' (φ'' t) t) →
      (∀ t, φ t ∈ Icc 0 Φ) → (∀ t, φ'' t ≤ 2 * κ t * φ t - 1) →
      ∃ Y V : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H), ∀ f,
        IsSecond b lam (⇑(f + mulOp K (Y f))) (Y f) (V f) ∧ ‖Y f‖ + ‖V f‖ ≤ c * ‖f‖ ∧
          ∀ y p : ℝ →ᵇ H, IsSecond b lam (⇑(f + mulOp K y)) y p → y = Y f ∧ p = V f := by
  classical
  obtain ⟨c, hc, hb⟩ := exists_norm_le_of_isSecond (b := b) hμ hlam hfin hQ hJ C Φ
    fun F => |CF F|
  refine ⟨c, hc, fun K κ φ φ' φ'' hK hκ hpos hcut hφ hφ' hφI hbar => ?_⟩
  have hneg : ∀ k, μ ≤ |(-lam) k| := fun k => by simpa using hlam k
  have hfin' : ∀ N, ∃ F : Finset ι, ∀ k ∉ F, N ≤ |(-lam) k| := by simpa using hfin
  set Gp := diagGreen (b := b) hμ hlam hfin
  set Gm := diagGreen (b := b) hμ hneg hfin'
  set Y₀ : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H) := (1 / 2 : ℝ) • (Gm - Gp)
  set V₀ : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H) := (1 / 2 : ℝ) • (Gm + Gp)
  have h0 : ∀ g : ℝ →ᵇ H, IsSecond b lam ⇑g (Y₀ g) (V₀ g) := fun g => by
    have e1 : (⇑(V₀ g) - ⇑(Y₀ g) : ℝ → H) = Gp g := by
      funext t; simp [V₀, Y₀]; module
    have e2 : (⇑(V₀ g) + ⇑(Y₀ g) : ℝ → H) = Gm g := by
      funext t; simp [V₀, Y₀]; module
    exact ⟨by rw [e1]; exact isSolution_diagGreen hμ hlam hfin g,
      by rw [e2]; exact isSolution_diagGreen hμ hneg hfin' g⟩
  have huniq : ∀ (g y p : ℝ →ᵇ H), IsSecond b lam ⇑g y p → y = Y₀ g ∧ p = V₀ g := fun g y p h => by
    have e1 : p - y = Gp g :=
      IsSolution.ext hμ hlam (v := p - y) h.1 (isSolution_diagGreen hμ hlam hfin g)
    have e2 : p + y = Gm g :=
      IsSolution.ext hμ hneg (v := p + y) h.2 (isSolution_diagGreen hμ hneg hfin' g)
    simp only [V₀, Y₀, smul_apply, sub_apply, add_apply, ← e1, ← e2]
    constructor <;> module
  have hseg : ∀ s ∈ Icc (0 : ℝ) 1, ∀ g : ℝ →ᵇ H,
      ‖g‖ ≤ (1 + |C| * c) * ‖g - s • (mulOp K).comp Y₀ g‖ := fun s hs g => by
    set f := g - s • (mulOp K).comp Y₀ g with hf
    have hsK : ‖s • K‖ ≤ C := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (norm_nonneg K) hs.2).trans hK
    have heq : f + mulOp (s • K) (Y₀ g) = g := by
      ext1 t
      simp [hf]
    have hg := hb (s • K) κ φ φ' φ'' hsK (fun t => (hκ t).1) (fun t x => ?_) (fun F t x => ?_)
      hφ hφ' hφI hbar f (Y₀ g) (V₀ g) (by rw [heq]; exact h0 g)
    · have hgf : ‖g‖ ≤ ‖f‖ + C * ‖Y₀ g‖ := by
        have h1 := norm_add_le f (mulOp (s • K) (Y₀ g))
        rw [heq] at h1
        have h2 := norm_mulOp_apply_le hsK (Y₀ g)
        linarith
      have h3 := mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg (Y₀ g))
      have h4 := mul_le_mul_of_nonneg_left hg (abs_nonneg C)
      have h5 := mul_nonneg (abs_nonneg C) (norm_nonneg (V₀ g))
      linarith
    · simp only [BoundedContinuousFunction.coe_smul, smul_apply]
      exact weak_pos_smul (b := b) (q := q) hμ hlam hQ hJ (hκ t).2 (hpos t x) hs
    · simp only [BoundedContinuousFunction.coe_smul, smul_apply]
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans
        ((hcut F t x).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)))
  obtain ⟨R, hR, -⟩ := exists_inverse_of_segment ((mulOp K).comp Y₀) (by positivity) hseg
  have hbK := hb K κ φ φ' φ'' hK (fun t => (hκ t).1) hpos
    (fun F t x => (hcut F t x).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)))
    hφ hφ' hφI hbar
  have hsol : ∀ f, IsSecond b lam (⇑(f + mulOp K (Y₀ (R f)))) (Y₀ (R f)) (V₀ (R f)) := fun f => by
    have e : f + mulOp K (Y₀ (R f)) = R f := (sub_eq_iff_eq_add.1 (hR f)).symm
    rw [e]
    exact h0 _
  refine ⟨Y₀.comp R, V₀.comp R, fun f => ⟨hsol f, hbK f _ _ (hsol f), fun y p hyp => ?_⟩⟩
  obtain ⟨hy, hp⟩ := huniq _ _ _ hyp
  set g := f + mulOp K y with hg
  have hg' : g - mulOp K (Y₀ g) = f := by rw [← hy, hg, add_sub_cancel_right]
  have hRg : g = R f := by
    refine sub_eq_zero.1 (norm_le_zero_iff.1 ((hseg 1 (right_mem_Icc.2 zero_le_one) _).trans
      (le_of_eq ?_)))
    have e1 := hR f
    simp only [ContinuousLinearMap.comp_apply] at e1
    simp only [one_smul, ContinuousLinearMap.comp_apply, map_sub]
    rw [show g - R f - (mulOp K (Y₀ g) - mulOp K (Y₀ (R f))) =
      (g - mulOp K (Y₀ g)) - (R f - mulOp K (Y₀ (R f))) by abel, hg', e1, sub_self, norm_zero,
      mul_zero]
  exact ⟨hy.trans (congrArg Y₀ hRg), hp.trans (congrArg V₀ hRg)⟩

end FarTopology.InstantonClosed

end
