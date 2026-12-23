/-
The bounded solutions of a small varying term against test vectors.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.Fredholm
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.VaryingGreen

/-!
# A varying operator against test vectors

Let `A₀` be symmetric with eigenvectors `e k` and let the operators `A t` differ from it on these
by `Q t k`, a small term.  If each coefficient of `A t φ` is a functional of `i φ` then bounded
solutions in coefficients are the solutions against all test vectors, so the operator of solutions
of the varying equation is a Green operator of the weak equation.

## Main results

* `FarTopology.InstantonClosed.Cylinder.IsVaryingSolution.isWeakPath`: the two equations agree.
* `FarTopology.InstantonClosed.Cylinder.exists_isWeakPath_green`: the Green operator.
-/

open Filter Topology Set Real
open scoped RealInnerProductSpace BoundedContinuousFunction

noncomputable section

namespace FarTopology.InstantonClosed.Cylinder

variable {ι S H : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {b : HilbertBasis ι ℝ H} {lam : ι → ℝ} {Q : ℝ → ι → H} {ε : ℝ}
  {i A₀ : S →ₗ[ℝ] H} {A : ℝ → S →ₗ[ℝ] H} {e : ι → S}
  (hie : ∀ k, i (e k) = b k) (hA₀e : ∀ k, A₀ (e k) = lam k • b k)
  (hsymm : ∀ φ ψ, ⟪A₀ φ, i ψ⟫ = ⟪i φ, A₀ ψ⟫)
  (hAe : ∀ t k, A t (e k) = lam k • b k + Q t k)
  (hadj : ∀ t k, ∃ y : H, ∀ φ, ⟪A t φ, b k⟫ = ⟪i φ, y⟫)

include hie hAe in
/-- The equation against test vectors gives the equation in coefficients. -/
theorem IsWeakPath.isVaryingSolution {f v : ℝ → H}
    (h : IsWeakPath i A (fun _ => 0) f v) : IsVaryingSolution b lam Q f v := fun k t => by
  have := h (e k) t
  simp only [hie, hAe, zero_apply, inner_zero_right, sub_zero, inner_add_right,
    inner_smul_right, real_inner_comm (b k)] at this
  exact this.congr_deriv (by rw [real_inner_comm (Q t k) (v t)]; ring)

include hie hA₀e hsymm hAe hadj in
/-- **The two equations agree** on bounded solutions. -/
theorem IsVaryingSolution.isWeakPath [CompleteSpace H] (hQ : IsSmallTerm b lam Q ε)
    {f v : ℝ →ᵇ H} (h : IsVaryingSolution b lam Q f v) :
    IsWeakPath i A (fun _ => 0) f v := by
  classical
  intro φ t
  have hcoef : ∀ k, ⟪b k, A₀ φ⟫ = lam k * ⟪b k, i φ⟫ := fun k => by
    rw [← hie k, ← hsymm, hA₀e, real_inner_smul_left, hie k]
  have hlim : ∀ x, Tendsto (fun F : Finset ι => cut b F x) atTop (𝓝 x) := fun x => by
    simpa [HasSum, SummationFilter.unconditional, cut_apply, HilbertBasis.repr_apply_apply]
      using b.hasSum_repr x
  set u := fun (F : Finset ι) s => ∑ k ∈ F, ⟪b k, i φ⟫ • A s (e k) with hu
  set r := fun F : Finset ι => (1 + |ε|) * ‖A₀ φ - cut b F (A₀ φ)‖
  have hr : Tendsto r atTop (𝓝 0) := by
    simpa [r] using ((hlim (A₀ φ)).const_sub (A₀ φ)).norm.const_mul (1 + |ε|)
  -- the tails are small, uniformly in time
  have htail : ∀ F F', F ⊆ F' → ∀ s, ‖u F' s - u F s‖ ≤ r F := by
    intro F F' hFF s
    set G := F' \ F
    set c := fun k => ⟪b k, i φ⟫
    have hG : ∑ k ∈ G, (lam k * c k) ^ 2 ≤ ‖A₀ φ - cut b F (A₀ φ)‖ ^ 2 := by
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun k hk => ?_))
        (sum_inner_sq_le (b := b) G _)
      rw [inner_sub_right, inner_cut, if_neg (Finset.mem_sdiff.1 hk).2, sub_zero, hcoef]
    have heq : u F' s - u F s = (∑ k ∈ G, (lam k * c k) • b k) + ∑ k ∈ G, c k • Q s k := by
      simp only [hu]
      rw [← Finset.sum_sdiff hFF, add_sub_cancel_right]
      simp only [G, c, hAe, smul_add, smul_smul, Finset.sum_add_distrib, mul_comm (lam _)]
    have h1 : ‖∑ k ∈ G, (lam k * c k) • b k‖ ≤ ‖A₀ φ - cut b F (A₀ φ)‖ := by
      refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
      rw [← real_inner_self_eq_norm_sq, b.orthonormal.inner_sum]
      simpa [sq] using hG
    have h2 : ‖∑ k ∈ G, c k • Q s k‖ ≤ |ε| * ‖A₀ φ - cut b F (A₀ φ)‖ := by
      refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
      rw [mul_pow, sq_abs]
      exact (hQ.norm_sum_le s G c).trans (mul_le_mul_of_nonneg_left hG (sq_nonneg ε))
    rw [heq]
    exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
  -- their limit
  have hA : ∀ s, Tendsto (fun F => u F s) atTop (𝓝 (A s φ)) := by
    intro s
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete (u := fun F => u F s)
      (Metric.cauchySeq_iff'.2 fun δ hδ => by
        obtain ⟨F, hF⟩ := (hr.eventually (Iio_mem_nhds hδ)).exists
        exact ⟨F, fun F' hF' => (dist_eq_norm _ _).trans_lt ((htail F F' hF' s).trans_lt hF)⟩)
    convert hx
    refine (eq_of_inner_eq (b := b) fun j => ?_)
    obtain ⟨y, hy⟩ := hadj s j
    rw [real_inner_comm, hy]
    refine tendsto_nhds_unique ?_ ((tendsto_const_nhds (x := b j)).inner hx)
    refine Tendsto.congr (fun F => ?_) ((hlim (i φ)).inner (tendsto_const_nhds (x := y)))
    simp only [hu, cut_apply, sum_inner, inner_sum, inner_smul_right, real_inner_smul_left]
    exact Finset.sum_congr rfl fun k _ => by rw [real_inner_comm _ (b j), hy, hie]
  have hclose : ∀ F s, ‖A s φ - u F s‖ ≤ r F := fun F s =>
    le_of_tendsto ((hA s).sub_const _).norm ((eventually_ge_atTop F).mono fun F' hF' =>
      htail F F' hF' s)
  have hd : ∀ F s, HasDerivAt (fun q => ⟪v q, cut b F (i φ)⟫)
      (⟪f s, cut b F (i φ)⟫ - ⟪v s, u F s⟫) s := fun F s => by
    simp only [hu, cut_apply, inner_sum, inner_smul_right, ← Finset.sum_sub_distrib]
    refine HasDerivAt.fun_sum fun k _ => ?_
    simp only [real_inner_comm (b k)]
    exact ((h k s).const_mul _).congr_deriv (by
      rw [hAe, inner_add_right, inner_smul_right, real_inner_comm (b k) (v s),
        real_inner_comm (Q s k) (v s)]
      ring)
  have huni : TendstoUniformly (fun F s => ⟪f s, cut b F (i φ)⟫ - ⟪v s, u F s⟫)
      (fun s => ⟪f s, i φ⟫ - ⟪v s, A s φ⟫) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro η hη
    have hz : Tendsto (fun F => ‖f‖ * ‖i φ - cut b F (i φ)‖ + ‖v‖ * r F) atTop (𝓝 0) := by
      simpa using (((hlim (i φ)).const_sub (i φ)).norm.const_mul ‖f‖).add (hr.const_mul ‖v‖)
    filter_upwards [hz.eventually (Iio_mem_nhds hη)] with F hF s
    refine lt_of_le_of_lt ?_ hF
    rw [Real.dist_eq, sub_sub_sub_comm, ← inner_sub_right, ← inner_sub_right]
    exact (abs_sub _ _).trans (add_le_add
      ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (f.norm_coe_le_norm s) (norm_nonneg _)))
      ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul (v.norm_coe_le_norm s) (hclose F s) (norm_nonneg _) (norm_nonneg v))))
  have := hasDerivAt_of_tendstoUniformly huni (Eventually.of_forall hd)
    (fun s => (tendsto_const_nhds (x := v s)).inner (hlim (i φ))) t
  simpa using this

include hie hA₀e hsymm hAe hadj in
/-- **The Green operator** of a small varying term. -/
theorem exists_isWeakPath_green [CompleteSpace H] {μ : ℝ} (hQ : IsSmallTerm b lam Q ε)
    (hε : 16 * ε ^ 2 ≤ 1) (hμ : 0 < μ) (hlam : ∀ k, μ ≤ |lam k|)
    (hfin : ∀ N, ∃ F : Finset ι, ∀ k ∉ F, N ≤ |lam k|) :
    ∃ G : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H),
      (∀ f : ℝ →ᵇ H, IsWeakPath i A (fun _ => 0) f (G f)) ∧
      (∀ v : ℝ →ᵇ H, IsWeakPath i A (fun _ => 0) 0 v → v = 0) ∧
      ∀ δ > 0, ∃ (W : Submodule ℝ H) (L : ℝ) (G₀ : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)),
        FiniteDimensional ℝ W ∧ (∀ f t, G₀ f t ∈ W) ∧ ‖G - G₀‖ ≤ δ ∧
          ∀ f s t, ‖G₀ f t - G₀ f s‖ ≤ L * ‖f‖ * |t - s| := by
  obtain ⟨G, hG, huniq, hlow⟩ := exists_varyingGreen hQ hε hμ hlam hfin
  exact ⟨G, fun f => (hG f).isWeakPath hie hA₀e hsymm hAe hadj hQ,
    fun v hv => huniq v (hv.isVaryingSolution hie hAe), hlow⟩

end FarTopology.InstantonClosed.Cylinder
