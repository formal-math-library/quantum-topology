/-
Green operators of the ends: of a diagonal operator, rotated by a complex structure, and with a
symmetric term moved between the operator and the term of order zero.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.DiagonalGreen
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.Fredholm
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Green operators of the ends

The bounded solutions of a diagonal operator without kernel form an end operator.  A skew operator
`I` with `I² = -1` which commutes with the equation rotates it: solutions for a term `B₀` become
solutions for `B₀ + c I` after multiplication by `cos (c t) - sin (c t) I`.

## Main results

* `FarTopology.InstantonClosed.Cylinder.exists_isEndOperator_diagonal`: the diagonal end.
* `FarTopology.InstantonClosed.Cylinder.IsEndOperator.exists_rotate`: the rotated end.
* `FarTopology.InstantonClosed.Cylinder.IsEndOperator.absorb`: a symmetric term moved.
-/

open Set Filter Topology Real
open scoped RealInnerProductSpace BoundedContinuousFunction

noncomputable section

namespace FarTopology.InstantonClosed.Cylinder

variable {ι S H : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H]

/-- Eigenvalues that avoid zero and leave bounded sets stay away from zero. -/
theorem exists_gap {lam : ι → ℝ} (h0 : ∀ k, lam k ≠ 0)
    (hfin : ∀ N, ∃ F : Finset ι, ∀ k ∉ F, N ≤ |lam k|) : ∃ μ > 0, ∀ k, μ ≤ |lam k| := by
  obtain ⟨F, hF⟩ := hfin 1
  rcases F.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun k => hF k (Finset.notMem_empty k)⟩
  obtain ⟨k₀, -, hmin⟩ := F.exists_min_image (fun k => |lam k|) hne
  refine ⟨min 1 |lam k₀|, lt_min one_pos (abs_pos.2 (h0 k₀)), fun k => ?_⟩
  by_cases hk : k ∈ F
  · exact (min_le_right _ _).trans (hmin k hk)
  · exact (min_le_left _ _).trans (hF k hk)

section Diagonal

variable {b : HilbertBasis ι ℝ H} {lam : ι → ℝ} {i A : S →ₗ[ℝ] H} {e : ι → S}
  (hie : ∀ k, i (e k) = b k) (hAe : ∀ k, A (e k) = lam k • b k)
  (hsymm : ∀ φ ψ, ⟪A φ, i ψ⟫ = ⟪i φ, A ψ⟫)

include hie hAe in
/-- The equation against test vectors gives the equation in coefficients. -/
theorem IsWeak.isSolution {f v : ℝ → H} (h : IsWeak i A (fun _ => 0) f v) :
    IsSolution b lam f v := fun k t => by
  have := h (e k) t
  simpa [hie, hAe, inner_smul_right, real_inner_comm (b k)] using this

include hie hAe hsymm in
/-- A bounded solution in coefficients solves against every test vector. -/
theorem IsSolution.isWeak [CompleteSpace H] {f v : ℝ →ᵇ H} (h : IsSolution b lam f v) :
    IsWeak i A (fun _ => 0) f v := by
  intro φ t
  have hcoef : ∀ k, ⟪b k, A φ⟫ = lam k * ⟪b k, i φ⟫ := fun k => by
    rw [← hie k, ← hsymm, hAe, real_inner_smul_left, hie k]
  have hlim : ∀ x, Tendsto (fun F : Finset ι => cut b F x) atTop (𝓝 x) := fun x => by
    simpa [HasSum, SummationFilter.unconditional, cut_apply, HilbertBasis.repr_apply_apply]
      using b.hasSum_repr x
  have hd : ∀ (F : Finset ι) s, HasDerivAt (fun r => ⟪v r, cut b F (i φ)⟫)
      (⟪f s, cut b F (i φ)⟫ - ⟪v s, cut b F (A φ)⟫) s := fun F s => by
    simp only [cut_apply, inner_sum, inner_smul_right, ← Finset.sum_sub_distrib]
    refine HasDerivAt.fun_sum fun k _ => ?_
    simp only [real_inner_comm (b k)]
    exact ((h k s).const_mul _).congr_deriv (by rw [hcoef]; ring)
  have huni : TendstoUniformly (fun F s => ⟪f s, cut b F (i φ)⟫ - ⟪v s, cut b F (A φ)⟫)
      (fun s => ⟪f s, i φ⟫ - ⟪v s, A φ⟫) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro η hη
    have hz : Tendsto (fun F => ‖f‖ * ‖cut b F (i φ) - i φ‖ + ‖v‖ * ‖cut b F (A φ) - A φ‖)
        atTop (𝓝 0) := by
      simpa using (((hlim (i φ)).sub_const (i φ)).norm.const_mul ‖f‖).add
        (((hlim (A φ)).sub_const (A φ)).norm.const_mul ‖v‖)
    filter_upwards [hz.eventually (Iio_mem_nhds hη)] with F hF s
    refine lt_of_le_of_lt ?_ hF
    rw [dist_comm, Real.dist_eq, sub_sub_sub_comm, ← inner_sub_right, ← inner_sub_right]
    exact (abs_sub _ _).trans (add_le_add
      ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (f.norm_coe_le_norm s) (norm_nonneg _)))
      ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (v.norm_coe_le_norm s) (norm_nonneg _))))
  have := hasDerivAt_of_tendstoUniformly huni (Eventually.of_forall hd)
    (fun s => (tendsto_const_nhds (x := v s)).inner (hlim (i φ))) t
  simpa using this

include hie hAe hsymm in
/-- **The diagonal end.** -/
theorem exists_isEndOperator_diagonal [CompleteSpace H] (h0 : ∀ k, lam k ≠ 0)
    (hfin : ∀ N, ∃ F : Finset ι, ∀ k ∉ F, N ≤ |lam k|) :
    ∃ G, IsEndOperator i A 0 G := by
  obtain ⟨μ, hμ, hlam⟩ := exists_gap h0 hfin
  set G := diagGreen (b := b) hμ hlam hfin
  have hG : ∀ f : ℝ →ᵇ H, IsSolution b lam f (G f) := isSolution_diagGreen hμ hlam hfin
  refine ⟨G, fun f => (hG f).isWeak hie hAe hsymm, fun v hv => ?_, fun δ hδ => ?_⟩
  · exact DFunLike.coe_injective ((hv.isSolution hie hAe).eq_zero_of_bounded h0 v.norm_coe_le_norm)
  obtain ⟨F, hF⟩ := hfin (2 / δ)
  set P : ℝ →ᵇ (H →L[ℝ] H) := BoundedContinuousFunction.const ℝ (cut b F)
  refine ⟨Submodule.span ℝ (b '' F), ∑ k ∈ F, (1 + |lam k| * ‖G‖), mulOp P ∘L G,
    FiniteDimensional.span_of_finite ℝ (F.finite_toSet.image _), fun f t => ?_, ?_,
    fun f s t => ?_⟩
  · simp only [ContinuousLinearMap.comp_apply, mulOp_apply, P,
      BoundedContinuousFunction.const_apply, cut_apply]
    exact Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨k, hk, rfl⟩)
  · refine ContinuousLinearMap.opNorm_le_bound _ hδ.le fun f => ?_
    refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun t => ?_
    have hcut : ∀ s, ‖f s - cut b F (f s)‖ ≤ ‖f‖ := fun s => by
      classical
      refine norm_le_of_sum_sq_le (b := b) (norm_nonneg _) fun K => ?_
      refine ((Finset.sum_le_sum fun k _ => ?_).trans (sum_inner_sq_le (b := b) K (f s))).trans
        (pow_le_pow_left₀ (norm_nonneg _) (f.norm_coe_le_norm s) 2)
      rw [inner_sub_right, inner_cut]
      split_ifs <;> simp [sq_nonneg]
    have h := (hG f).norm_sub_cut_le F (div_pos two_pos hδ) hF f.continuous f.norm_coe_le_norm hcut
      (G f).norm_coe_le_norm t
    simp only [sub_apply, ContinuousLinearMap.comp_apply, BoundedContinuousFunction.coe_sub,
      Pi.sub_apply, mulOp_apply, P, BoundedContinuousFunction.const_apply]
    exact h.trans_eq (by field_simp)
  · have h := (hG f).norm_cut_sub_le F f.norm_coe_le_norm
      (fun r => ((G f).norm_coe_le_norm r).trans (G.le_opNorm f)) s t
    simp only [ContinuousLinearMap.comp_apply, mulOp_apply, P,
      BoundedContinuousFunction.const_apply]
    refine h.trans_eq ?_
    rw [Finset.sum_mul F (fun k => 1 + |lam k| * ‖G‖) ‖f‖]
    refine congrArg (· * |t - s|) (Finset.sum_congr rfl fun k _ => ?_)
    ring

end Diagonal

/-- The path `cos (c t) - sin (c t) I` of rotations. -/
def rotation (I : H →L[ℝ] H) (c : ℝ) : ℝ →ᵇ (H →L[ℝ] H) :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t => cos (c * t) • ContinuousLinearMap.id ℝ H - sin (c * t) • I) (by fun_prop)
    (1 + ‖I‖) fun t => by
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_smul, Real.norm_eq_abs]
    · exact (mul_le_of_le_one_left (norm_nonneg _) (abs_cos_le_one _)).trans
        ContinuousLinearMap.norm_id_le
    · exact mul_le_of_le_one_left (norm_nonneg _) (abs_sin_le_one _)

/-- The value of a rotation on a vector. -/
theorem rotation_apply (I : H →L[ℝ] H) (c t : ℝ) (x : H) :
    rotation I c t x = cos (c * t) • x - sin (c * t) • I x := rfl

/-- The norm of a rotation. -/
theorem norm_rotation_le (I : H →L[ℝ] H) (c : ℝ) : ‖rotation I c‖ ≤ 1 + ‖I‖ :=
  BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (by positivity) fun t => by
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_smul, Real.norm_eq_abs]
    · exact (mul_le_of_le_one_left (norm_nonneg _) (abs_cos_le_one _)).trans
        ContinuousLinearMap.norm_id_le
    · exact mul_le_of_le_one_left (norm_nonneg _) (abs_sin_le_one _)

variable {I : H →L[ℝ] H} (hI : ∀ x, I (I x) = -x) {i A : S →ₗ[ℝ] H}

include hI in
/-- Opposite rotations cancel. -/
theorem rotation_neg_apply (c t : ℝ) (x : H) :
    rotation I c t (rotation I (-c) t x) = x := by
  simp only [rotation_apply, map_sub, map_smul, hI, neg_mul, cos_neg, sin_neg]
  match_scalars
  · linear_combination cos_sq_add_sin_sq (c * t)
  · ring

variable {B₀ : H →L[ℝ] H} {J : S →ₗ[ℝ] S}

include hI in
/-- The rotation turns solutions for `B₀` into solutions for `B₀ + c I`. -/
theorem IsWeak.rotate (hskew : ∀ x y, ⟪I x, y⟫ = -⟪x, I y⟫)
    (hiJ : ∀ φ, i (J φ) = I (i φ)) (hAJ : ∀ φ, A (J φ) = I (A φ))
    (hB : ∀ x, B₀ (I x) = I (B₀ x)) (c : ℝ) {f w : ℝ → H}
    (h : IsWeak i A (fun _ => B₀) f w) :
    IsWeak i A (fun _ => B₀ + c • I) (fun t => rotation I c t (f t))
      (fun t => rotation I c t (w t)) := fun φ t => by
  have hc : HasDerivAt (fun s => cos (c * s)) (-sin (c * t) * c) t := by
    simpa using ((hasDerivAt_id t).const_mul c).cos
  have hs : HasDerivAt (fun s => sin (c * s)) (cos (c * t) * c) t := by
    simpa using ((hasDerivAt_id t).const_mul c).sin
  have hd := (hc.mul (h φ t)).add (hs.mul (h (J φ) t))
  simp only [hiJ, hAJ] at hd
  have hfun : (fun s => ⟪rotation I c s (w s), i φ⟫) =
      fun s => cos (c * s) * ⟪w s, i φ⟫ + sin (c * s) * ⟪w s, I (i φ)⟫ := funext fun s => by
    rw [rotation_apply, inner_sub_left, real_inner_smul_left, real_inner_smul_left, hskew]
    ring
  rw [hfun]
  refine hd.congr_deriv ?_
  simp only [rotation_apply, add_apply, smul_apply, inner_sub_left, inner_add_left, map_sub,
    map_smul, real_inner_smul_left, hB, hI, hskew, inner_neg_left, smul_neg]
  ring

include hI in
/-- **The rotated end.** -/
theorem IsEndOperator.exists_rotate {G : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)}
    (hG : IsEndOperator i A B₀ G) (hskew : ∀ x y, ⟪I x, y⟫ = -⟪x, I y⟫)
    (hiJ : ∀ φ, i (J φ) = I (i φ)) (hAJ : ∀ φ, A (J φ) = I (A φ))
    (hB : ∀ x, B₀ (I x) = I (B₀ x)) (c : ℝ) :
    ∃ G', IsEndOperator i A (B₀ + c • I) G' := by
  set Rp := rotation I c
  set Rn := rotation I (-c)
  refine ⟨mulOp Rp ∘L G ∘L mulOp Rn, fun f => ?_, fun v hv => ?_, fun δ hδ => ?_⟩
  · have h := (hG.isWeak (mulOp Rn f)).rotate hI hskew hiJ hAJ hB c
    simp only [mulOp_apply, Rn, rotation_neg_apply hI] at h
    exact h
  · have hB' : ∀ x, (B₀ + c • I) (I x) = I ((B₀ + c • I) x) := fun x => by
      simp [hB, hI]
    have h := hv.rotate hI hskew hiJ hAJ hB' (-c)
    rw [add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero] at h
    simp only [Pi.zero_apply, map_zero] at h
    have h0 := hG.eq_zero (mulOp Rn v) h
    refine DFunLike.ext _ _ fun t => ?_
    have := congrArg (fun u : ℝ →ᵇ H => Rp t (u t)) h0
    simpa [Rp, Rn, rotation_neg_apply hI] using this
  obtain ⟨W, L, G₀, hW, hmem, hclose, hlip⟩ := hG.exists_low (δ / (1 + ‖I‖) ^ 2) (by positivity)
  set r := 1 + ‖I‖ with hr
  refine ⟨W ⊔ W.map I.toLinearMap, (2 * |c| * r * ‖G₀‖ + |L| * r) * r,
    mulOp Rp ∘L G₀ ∘L mulOp Rn, inferInstance, fun f t => ?_, ?_, fun f s t => ?_⟩
  · simp only [ContinuousLinearMap.comp_apply, mulOp_apply, Rp, rotation_apply]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.mem_sup_left (hmem _ _)))
      (Submodule.smul_mem _ _ (Submodule.mem_sup_right ⟨_, hmem _ _, rfl⟩))
  · rw [← ContinuousLinearMap.comp_sub, ← ContinuousLinearMap.sub_comp]
    have h1 : ‖mulOp Rp‖ ≤ r := (norm_mulOp_le _).trans (norm_rotation_le I c)
    have h2 : ‖mulOp Rn‖ ≤ r := (norm_mulOp_le _).trans (norm_rotation_le I (-c))
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_mul h1
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hclose h2
        (norm_nonneg (mulOp Rn)) (by positivity))) (norm_nonneg _) (by positivity)).trans_eq ?_)
    have hr0 : r ≠ 0 := by positivity
    field_simp
  · set g := mulOp Rn f with hg
    have hgn : ‖g‖ ≤ r * ‖f‖ := ((mulOp Rn).le_opNorm f).trans
      (mul_le_mul_of_nonneg_right ((norm_mulOp_le _).trans (norm_rotation_le I (-c)))
        (norm_nonneg f))
    show ‖Rp t (G₀ g t) - Rp s (G₀ g s)‖ ≤ _
    have hcos : |cos (c * t) - cos (c * s)| ≤ |c| * |t - s| := by
      rw [← abs_mul, mul_sub]
      simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul (c * t) (c * s)
    have hsin : |sin (c * t) - sin (c * s)| ≤ |c| * |t - s| := by
      rw [← abs_mul, mul_sub]
      simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul (c * t) (c * s)
    have hx : ‖Rp t (G₀ g t) - Rp s (G₀ g t)‖ ≤ 2 * |c| * r * ‖G₀ g t‖ * |t - s| := by
      rw [show Rp t (G₀ g t) - Rp s (G₀ g t) = (cos (c * t) - cos (c * s)) • G₀ g t -
        (sin (c * t) - sin (c * s)) • I (G₀ g t) by simp only [Rp, rotation_apply]; module]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      have h1 := mul_le_mul_of_nonneg_right hcos (norm_nonneg (G₀ g t))
      have h2 := mul_le_mul hsin (I.le_opNorm (G₀ g t)) (norm_nonneg _) (by positivity)
      nlinarith [norm_nonneg I, norm_nonneg (G₀ g t), abs_nonneg c, abs_nonneg (t - s),
        mul_nonneg (mul_nonneg (abs_nonneg c) (abs_nonneg (t - s))) (norm_nonneg (G₀ g t))]
    have hy : ‖Rp s (G₀ g t) - Rp s (G₀ g s)‖ ≤ r * (|L| * ‖g‖ * |t - s|) := by
      rw [← map_sub]
      refine ((Rp s).le_opNorm _).trans (mul_le_mul ((Rp.norm_coe_le_norm s).trans
        (norm_rotation_le I c)) ((hlip g s t).trans ?_) (norm_nonneg _) (by positivity))
      gcongr
      exact le_abs_self L
    refine (norm_sub_le_norm_sub_add_norm_sub _ (Rp s (G₀ g t)) _).trans
      ((add_le_add hx hy).trans ?_)
    have hG₀g : ‖G₀ g t‖ ≤ ‖G₀‖ * ‖g‖ := ((G₀ g).norm_coe_le_norm t).trans (G₀.le_opNorm g)
    calc 2 * |c| * r * ‖G₀ g t‖ * |t - s| + r * (|L| * ‖g‖ * |t - s|)
        ≤ 2 * |c| * r * (‖G₀‖ * ‖g‖) * |t - s| + r * (|L| * ‖g‖ * |t - s|) := by gcongr
      _ = (2 * |c| * r * ‖G₀‖ + |L| * r) * ‖g‖ * |t - s| := by ring
      _ ≤ (2 * |c| * r * ‖G₀‖ + |L| * r) * (r * ‖f‖) * |t - s| := by gcongr
      _ = _ := by ring

omit hI in
/-- A symmetric term of order zero moves between the operator and the constant term. -/
theorem isWeak_absorb {B₁ : H →L[ℝ] H} (hB₁ : ∀ x y, ⟪B₁ x, y⟫ = ⟪x, B₁ y⟫)
    {B : ℝ → H →L[ℝ] H} {f v : ℝ → H} :
    IsWeak i A B f v ↔ IsWeak i (A + B₁.toLinearMap ∘ₗ i) (fun t => B t - B₁) f v := by
  refine forall₂_congr fun φ t => ?_
  simp only [LinearMap.add_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe, sub_apply,
    inner_add_right, inner_sub_left, hB₁]
  constructor <;> refine fun h => h.congr_deriv ?_ <;> ring

omit hI in
/-- An end operator after a symmetric term of order zero is moved. -/
theorem IsEndOperator.absorb {B₁ : H →L[ℝ] H} (hB₁ : ∀ x y, ⟪B₁ x, y⟫ = ⟪x, B₁ y⟫)
    {G : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)}
    (hG : IsEndOperator i (A + B₁.toLinearMap ∘ₗ i) (B₀ - B₁) G) : IsEndOperator i A B₀ G :=
  ⟨fun f => (isWeak_absorb hB₁).2 (hG.isWeak f),
    fun v hv => hG.eq_zero v ((isWeak_absorb hB₁).1 hv), hG.exists_low⟩

end FarTopology.InstantonClosed.Cylinder
