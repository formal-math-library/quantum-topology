/-
The bounded solution of `v' + A v = f` on the line for a diagonal operator `A` without kernel.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.ScalarGreen
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# The Green operator of a diagonal operator on the line

Let `b` be a Hilbert basis of `H` and let `lam k` be real numbers which leave every bounded set
after finitely many `k` and stay away from zero.  The equation `v' + A v = f` for the diagonal
operator `A` with these eigenvalues, read in the coefficients of the basis, has one bounded
solution for every bounded continuous `f`.  Its modes outside a set where `|lam k| ≥ N` are bounded
by `2 ‖f‖ / N` and the finitely many others are Lipschitz in time.

## Main definitions

* `FarTopology.InstantonClosed.Cylinder.IsSolution b lam f v`: the equation in coefficients.
* `FarTopology.InstantonClosed.Cylinder.cut b F`: the projection on finitely many modes.
* `FarTopology.InstantonClosed.Cylinder.diagGreen`: the bounded solution.

## Main results

* `FarTopology.InstantonClosed.Cylinder.IsSolution.eq_zero`: uniqueness.
* `FarTopology.InstantonClosed.Cylinder.IsSolution.norm_sub_cut_le`: the high modes are small.
* `FarTopology.InstantonClosed.Cylinder.IsSolution.norm_cut_sub_le`: the low modes are Lipschitz.
-/

open Filter Topology Set Real
open scoped RealInnerProductSpace BoundedContinuousFunction

noncomputable section

namespace FarTopology.InstantonClosed.Cylinder

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (b : HilbertBasis ι ℝ H) (lam : ι → ℝ)

/-- The equation `v' + A v = f` in the coefficients of the basis. -/
def IsSolution (f v : ℝ → H) : Prop :=
  ∀ k t, HasDerivAt (fun s => ⟪b k, v s⟫) (⟪b k, f t⟫ - lam k * ⟪b k, v t⟫) t

/-- The projection on the modes in `F`. -/
def cut (F : Finset ι) : H →L[ℝ] H :=
  ∑ k ∈ F, (innerSL ℝ (b k)).smulRight (b k)

variable {b lam}

/-- The projection on a vector. -/
theorem cut_apply (F : Finset ι) (x : H) : cut b F x = ∑ k ∈ F, ⟪b k, x⟫ • b k := by
  simp [cut]

/-- The coefficients of the projection. -/
theorem inner_cut [DecidableEq ι] (F : Finset ι) (k : ι) (x : H) :
    ⟪b k, cut b F x⟫ = if k ∈ F then ⟪b k, x⟫ else 0 := by
  have h := orthonormal_iff_ite.1 b.orthonormal
  simp [cut_apply, inner_sum, inner_smul_right, h]

/-- A vector is as long as its finite families of coefficients. -/
theorem norm_le_of_sum_sq_le {x : H} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ F : Finset ι, ∑ k ∈ F, ⟪b k, x⟫ ^ 2 ≤ C ^ 2) : ‖x‖ ≤ C := by
  have hs := b.hasSum_inner_mul_inner x x
  refine le_of_pow_le_pow_left₀ two_ne_zero hC ?_
  rw [← real_inner_self_eq_norm_sq]
  refine le_of_tendsto' hs fun F => le_trans (le_of_eq ?_) (h F)
  refine Finset.sum_congr rfl fun k _ => ?_
  show ⟪x, b k⟫ * ⟪b k, x⟫ = _
  rw [real_inner_comm x (b k), sq]

/-- The coefficients in a finite family are bounded by the vector. -/
theorem sum_inner_sq_le (F : Finset ι) (x : H) : ∑ k ∈ F, ⟪b k, x⟫ ^ 2 ≤ ‖x‖ ^ 2 := by
  simpa [Real.norm_eq_abs, sq_abs] using b.orthonormal.sum_inner_products_le x (s := F)

/-- One coefficient is bounded by the vector. -/
theorem abs_inner_le (k : ι) (x : H) : |⟪b k, x⟫| ≤ ‖x‖ := by
  simpa [b.orthonormal.1 k] using abs_real_inner_le_norm (b k) x

namespace IsSolution

variable {f f' v v' : ℝ → H}

/-- Solutions add. -/
theorem add (h : IsSolution b lam f v) (h' : IsSolution b lam f' v') :
    IsSolution b lam (f + f') (v + v') := fun k t => by
  simpa [inner_add_right, Pi.add_def] using ((h k t).add (h' k t)).congr_deriv (by ring :
    _ = (⟪b k, f t⟫ + ⟪b k, f' t⟫) - lam k * (⟪b k, v t⟫ + ⟪b k, v' t⟫))

/-- Solutions scale. -/
theorem smul (h : IsSolution b lam f v) (c : ℝ) : IsSolution b lam (c • f) (c • v) := fun k t => by
  simpa [inner_smul_right, mul_sub, mul_left_comm] using (h k t).const_mul c

/-- Solutions subtract. -/
theorem sub (h : IsSolution b lam f v) (h' : IsSolution b lam f' v') :
    IsSolution b lam (f - f') (v - v') := by
  simpa [sub_eq_add_neg] using h.add (h'.smul (-1))

/-- **Uniqueness.** A solution of the homogeneous equation bounded by exponentials whose rates
enclose no eigenvalue vanishes. -/
theorem eq_zero {η ε C : ℝ} (hv : IsSolution b lam 0 v)
    (hlam : ∀ k, lam k < min η ε ∨ max η ε < lam k)
    (hb : ∀ t, ‖v t‖ ≤ C * (exp (-η * t) + exp (-ε * t))) : v = 0 := by
  funext t
  refine norm_le_zero_iff.1 (norm_le_of_sum_sq_le (b := b) le_rfl fun F => le_of_eq ?_)
  rw [zero_pow two_ne_zero]
  refine Finset.sum_eq_zero fun k _ => ?_
  have h := eq_zero_of_hasDerivAt (u := fun s => ⟪b k, v s⟫) (a := lam k)
    (fun s => by simpa using hv k s) (hlam k) (fun s => (abs_inner_le k (v s)).trans (hb s))
  rw [show ⟪b k, v t⟫ = 0 from congrFun h t, zero_pow two_ne_zero]

/-- A bounded solution of the homogeneous equation vanishes when no eigenvalue is zero. -/
theorem eq_zero_of_bounded {C : ℝ} (hv : IsSolution b lam 0 v) (hlam : ∀ k, lam k ≠ 0)
    (hb : ∀ t, ‖v t‖ ≤ C) : v = 0 := by
  refine eq_zero (η := 0) (ε := 0) (C := C / 2) hv (fun k => ?_) fun t => ?_
  · simpa using (hlam k).lt_or_gt
  · simp only [neg_zero, zero_mul, exp_zero]
    linarith [hb t]

/-- The coefficients of a bounded solution are the scalar Green operators of the right hand
side's. -/
theorem inner_eq_green {C C' : ℝ} (hv : IsSolution b lam f v) (k : ι) (hk : lam k ≠ 0)
    (hf : Continuous f) (hfb : ∀ t, ‖f t‖ ≤ C) (hvb : ∀ t, ‖v t‖ ≤ C') (t : ℝ) :
    ⟪b k, v t⟫ = green (lam k) (fun s => ⟪b k, f s⟫) t := by
  set g := fun s => ⟪b k, f s⟫ with hg
  have hgb : ∀ s, |g s| ≤ C := fun s => (abs_inner_le k _).trans (hfb s)
  have hgc : Continuous g := continuous_const.inner hf
  have hu : ∀ s, HasDerivAt (fun x => ⟪b k, v x⟫ - green (lam k) g x)
      (-lam k * (⟪b k, v s⟫ - green (lam k) g s)) s := fun s =>
    ((hv k s).sub (hasDerivAt_green hk hgc hgb s)).congr_deriv (by rw [hg]; ring)
  have h := eq_zero_of_hasDerivAt (η := 0) (ε := 0) (C := (C' + C / |lam k|) / 2) hu
    (by simpa using hk.lt_or_gt) fun s => by
      have h1 := abs_sub (⟪b k, v s⟫) (green (lam k) g s)
      have h2 := abs_inner_le (b := b) k (v s)
      have h3 := hvb s
      have h4 := abs_green_le hk hgb s
      simp only [neg_zero, zero_mul, exp_zero]
      linarith
  exact sub_eq_zero.1 (congrFun h t)

/-- **The high modes are small.**  Outside `F`, where `N ≤ |lam k|`, a bounded solution is at most
`2 C / N`, with `C` a bound of the high modes of the right hand side. -/
theorem norm_sub_cut_le {C C₀ C' N : ℝ} (hv : IsSolution b lam f v) (F : Finset ι) (hN : 0 < N)
    (hF : ∀ k ∉ F, N ≤ |lam k|) (hf : Continuous f) (hfb : ∀ t, ‖f t‖ ≤ C₀)
    (hfh : ∀ t, ‖f t - cut b F (f t)‖ ≤ C) (hvb : ∀ t, ‖v t‖ ≤ C') (t : ℝ) :
    ‖v t - cut b F (v t)‖ ≤ 2 * C / N := by
  classical
  have hC : 0 ≤ C := (norm_nonneg _).trans (hfh 0)
  refine norm_le_of_sum_sq_le (b := b) (by positivity) fun G => ?_
  have hz : ∀ k ∈ G.filter (fun k => ¬ k ∉ F), ⟪b k, v t - cut b F (v t)⟫ ^ 2 = 0 :=
    fun k hk => by simp [inner_sub_right, inner_cut, not_not.1 (Finset.mem_filter.1 hk).2]
  rw [← Finset.sum_filter_add_sum_filter_not G (fun k => k ∉ F), Finset.sum_eq_zero hz, add_zero]
  set G' := G.filter fun k => k ∉ F with hG'
  have hmem : ∀ k ∈ G', k ∉ F := fun k hk => (Finset.mem_filter.1 hk).2
  rw [Finset.sum_congr rfl fun k hk => by
    rw [inner_sub_right, inner_cut, if_neg (hmem k hk), sub_zero, hv.inner_eq_green k
      (abs_pos.1 (hN.trans_le (hF k (hmem k hk)))) hf hfb hvb t]]
  refine sum_green_sq_le G' hN (fun k hk => hF k (hmem k hk))
    (fun k _ => continuous_const.inner hf) hC (fun s => ?_) t
  refine le_trans ?_ (pow_le_pow_left₀ (norm_nonneg _) (hfh s) 2)
  refine le_trans (le_of_eq ?_) (sum_inner_sq_le (b := b) G' (f s - cut b F (f s)))
  exact Finset.sum_congr rfl fun k hk => by
    rw [inner_sub_right, inner_cut, if_neg (hmem k hk), sub_zero]

/-- **The low modes are Lipschitz in time.** -/
theorem norm_cut_sub_le {C C' : ℝ} (hv : IsSolution b lam f v) (F : Finset ι)
    (hfb : ∀ t, ‖f t‖ ≤ C) (hvb : ∀ t, ‖v t‖ ≤ C') (s t : ℝ) :
    ‖cut b F (v t) - cut b F (v s)‖ ≤ (∑ k ∈ F, (C + |lam k| * C')) * |t - s| := by
  rw [cut_apply, cut_apply, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [← sub_smul, norm_smul, b.orthonormal.1 k, mul_one, ← Real.norm_eq_abs (t - s)]
  refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (hv k x).hasDerivWithinAt) (fun x _ => ?_) convex_univ (mem_univ s) (mem_univ t)
  refine (norm_sub_le _ _).trans (add_le_add ((abs_inner_le k _).trans (hfb x)) ?_)
  rw [norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((abs_inner_le k _).trans (hvb x)) (abs_nonneg _)

end IsSolution

section Existence

variable {μ : ℝ}

/-- The bounded solution exists. -/
theorem exists_isSolution (hμ : 0 < μ) (hlam : ∀ k, μ ≤ |lam k|)
    (hfin : ∀ N, ∃ F : Finset ι, ∀ k ∉ F, N ≤ |lam k|) (f : ℝ →ᵇ H) :
    ∃ v : ℝ →ᵇ H, IsSolution b lam f v ∧ ‖v‖ ≤ 2 * ‖f‖ / μ := by
  classical
  set g := fun k s => ⟪b k, f s⟫ with hg
  have hgc : ∀ k, Continuous (g k) := fun k => continuous_const.inner f.continuous
  have hgb : ∀ k s, |g k s| ≤ ‖f‖ := fun k s => (abs_inner_le k _).trans (f.norm_coe_le_norm s)
  have hk0 : ∀ k, lam k ≠ 0 := fun k => abs_pos.1 (hμ.trans_le (hlam k))
  set c := fun k t => green (lam k) (g k) t with hc
  have hsum : ∀ (N : ℝ), 0 < N → ∀ G : Finset ι, (∀ k ∈ G, N ≤ |lam k|) → ∀ t,
      ∑ k ∈ G, c k t ^ 2 ≤ (2 * ‖f‖ / N) ^ 2 := fun N hN G hG t =>
    sum_green_sq_le G hN hG (fun k _ => hgc k) (norm_nonneg f) (fun s =>
      (sum_inner_sq_le G (f s)).trans
        (pow_le_pow_left₀ (norm_nonneg _) (f.norm_coe_le_norm s) 2)) t
  have hmem : ∀ t, Memℓp (fun k => c k t) 2 := fun t =>
    memℓp_gen' (C := (2 * ‖f‖ / μ) ^ 2) fun G => by
      simpa [Real.norm_eq_abs, sq_abs] using hsum μ hμ G (fun k _ => hlam k) t
  set v := fun t => b.repr.symm ⟨fun k => c k t, hmem t⟩ with hv
  have hcoef : ∀ k t, ⟪b k, v t⟫ = c k t := fun k t => by
    rw [← HilbertBasis.repr_apply_apply, hv, LinearIsometryEquiv.apply_symm_apply]
  have hbound : ∀ t, ‖v t‖ ≤ 2 * ‖f‖ / μ := fun t =>
    norm_le_of_sum_sq_le (b := b) (by positivity) fun G => by
      simpa only [hcoef] using hsum μ hμ G (fun k _ => hlam k) t
  have hcont : Continuous v := by
    refine continuous_of_uniform_approx_of_continuous fun u hu => ?_
    obtain ⟨δ, hδ, hδu⟩ := Metric.mem_uniformity_dist.1 hu
    obtain ⟨F, hF⟩ := hfin (2 * ‖f‖ / δ + 1)
    refine ⟨fun t => ∑ k ∈ F, c k t • b k, ?_, fun t => hδu ?_⟩
    · exact continuous_finsetSum _ fun k _ =>
        (continuous_green (hk0 k) (hgc k) (hgb k)).smul continuous_const
    · rw [dist_eq_norm]
      have hN : 0 < 2 * ‖f‖ / δ + 1 := by positivity
      refine (norm_le_of_sum_sq_le (b := b) (C := 2 * ‖f‖ / (2 * ‖f‖ / δ + 1)) (by positivity)
        fun G => ?_).trans_lt ?_
      · have hval : ∀ k, ⟪b k, v t - ∑ j ∈ F, c j t • b j⟫ = if k ∈ F then 0 else c k t :=
          fun k => by
          have h := orthonormal_iff_ite.1 b.orthonormal
          split_ifs with hk <;>
            simp [inner_sub_right, hcoef, inner_sum, inner_smul_right, h, hk]
        simp only [hval, ite_pow, zero_pow two_ne_zero, Finset.sum_ite, Finset.sum_const_zero,
          zero_add]
        exact hsum _ hN _ (fun k hk => hF k (Finset.mem_filter.1 hk).2) t
      · rw [div_lt_iff₀ hN, mul_add, mul_div_cancel₀ _ hδ.ne', mul_one]
        linarith
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup v hcont _ hbound, fun k t => ?_,
    BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (by positivity) _⟩
  show HasDerivAt (fun s => ⟪b k, v s⟫) (g k t - lam k * ⟪b k, v t⟫) t
  simp only [hcoef]
  exact hasDerivAt_green (hk0 k) (hgc k) (hgb k) t

variable (hμ : 0 < μ) (hlam : ∀ k, μ ≤ |lam k|)
  (hfin : ∀ N, ∃ F : Finset ι, ∀ k ∉ F, N ≤ |lam k|)

include hμ hlam in
/-- Bounded solutions with one right hand side agree. -/
theorem IsSolution.ext {f : ℝ → H} {v v' : ℝ →ᵇ H} (h : IsSolution b lam f v)
    (h' : IsSolution b lam f v') : v = v' := by
  have hs := h.sub h'
  rw [sub_self] at hs
  refine DFunLike.ext _ _ fun t => sub_eq_zero.1 (congrFun (hs.eq_zero_of_bounded
    (C := ‖v‖ + ‖v'‖) (fun k => abs_pos.1 (hμ.trans_le (hlam k))) fun s => ?_) t)
  exact (norm_sub_le _ _).trans (add_le_add (v.norm_coe_le_norm s) (v'.norm_coe_le_norm s))

/-- The Green operator: the bounded solution of the equation. -/
def diagGreen : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H) :=
  LinearMap.mkContinuous
    { toFun := fun f => (exists_isSolution hμ hlam hfin f (b := b)).choose
      map_add' := fun f f' => IsSolution.ext hμ hlam
        (exists_isSolution hμ hlam hfin (f + f') (b := b)).choose_spec.1
        ((exists_isSolution hμ hlam hfin f).choose_spec.1.add
          (exists_isSolution hμ hlam hfin f').choose_spec.1)
      map_smul' := fun c f => IsSolution.ext hμ hlam
        (exists_isSolution hμ hlam hfin (c • f) (b := b)).choose_spec.1
        ((exists_isSolution hμ hlam hfin f).choose_spec.1.smul c) }
    (2 / μ) fun f => by
      refine (exists_isSolution hμ hlam hfin f (b := b)).choose_spec.2.trans_eq ?_
      ring

/-- The Green operator solves the equation. -/
theorem isSolution_diagGreen (f : ℝ →ᵇ H) :
    IsSolution b lam f (diagGreen (b := b) hμ hlam hfin f) :=
  (exists_isSolution hμ hlam hfin f).choose_spec.1

end Existence

end FarTopology.InstantonClosed.Cylinder
