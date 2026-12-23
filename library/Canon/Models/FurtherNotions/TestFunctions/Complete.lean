/-
Test functions on the line form a convenient vector space.
-/
import Canon.Models.FurtherNotions.TestFunctions.Bounded
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# Mackey completeness of test functions

A sequence of test functions whose differences are small multiples of the members of a bounded set
converges uniformly with all derivatives to a test function, hence under each distribution.
-/

open TopologicalSpace Set PrefactorizationAlgebra.CompactFunctions Filter
open scoped ContDiff Topology

noncomputable section

namespace FurtherNotions.TestFunctions

/-- The coordinate of the line. -/
def coordinate : Line →L[ℝ] ℝ := EuclideanSpace.proj 0

theorem eq_coordinate_smul (v : Line) : v = coordinate v • direction := by
  ext i
  simp [coordinate, direction, Subsingleton.elim i 0]

/-- The derivative of a smooth function is its slope times the coordinate. -/
theorem hasFDerivAt_slope (f : smooth) (y : Line) :
    HasFDerivAt (f : Line → ℝ) ((slope f : Line → ℝ) y • coordinate) y := by
  have h : fderiv ℝ (f : Line → ℝ) y = (slope f : Line → ℝ) y • coordinate := by
    refine ContinuousLinearMap.ext fun v => ?_
    conv_lhs => rw [eq_coordinate_smul v, map_smul]
    rw [smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
    rfl
  rw [← h]
  exact (differentiable_coe f y).hasFDerivAt

/-- Functions on an open subset of the line each of which is the derivative of the one before are
smooth. -/
theorem contDiffOn_of_hasFDerivAt {D : Set Line} (hD : IsOpen D) {g : ℕ → Line → ℝ}
    (h : ∀ m, ∀ y ∈ D, HasFDerivAt (g m) (g (m + 1) y • coordinate) y) (m : ℕ) :
    ContDiffOn ℝ ∞ (g m) D := by
  refine contDiffOn_infty.2 fun n => ?_
  induction n generalizing m with
  | zero =>
    exact contDiffOn_zero.2 fun y hy => (h m y hy).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderiv_of_isOpen hD]
    refine ⟨fun y hy => (h m y hy).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact ((ih (m + 1)).smul contDiffOn_const).congr fun y hy => (h m y hy).fderiv

/-- **Test functions are Mackey complete.** -/
theorem exists_tendsto {U : Opens Line} {X : ℕ → smooth} {t : ℕ → ℕ → ℝ} {B : Set smooth}
    (hX : ∀ j, IsSupportedIn U (X j)) (hB : IsBounded U B)
    (ht : Tendsto (fun p : ℕ × ℕ => t p.1 p.2) atTop (𝓝 0))
    (h : ∀ j k, ∃ b ∈ B, X j - X k = t j k • b) :
    ∃ f : smooth, IsSupportedIn U f ∧
      ∀ L ∈ distributions U, Tendsto (fun j => L (X j)) atTop (𝓝 (L f)) := by
  obtain ⟨⟨K, hK, hKU, hs⟩, hd⟩ := hB
  choose C hC using hd
  have hdiff : ∀ m j k y, |((slope ^ m) (X j) : Line → ℝ) y - ((slope ^ m) (X k) : Line → ℝ) y| ≤
      |t j k| * C m := fun m j k y => by
    obtain ⟨b, hb, e⟩ := h j k
    have e' := congrArg (fun f : smooth => ((slope ^ m) f : Line → ℝ) y) e
    simp only [map_sub, map_smul] at e'
    change ((slope ^ m) (X j) : Line → ℝ) y - ((slope ^ m) (X k) : Line → ℝ) y =
      t j k * ((slope ^ m) b : Line → ℝ) y at e'
    rw [e', abs_mul]
    exact mul_le_mul_of_nonneg_left (hC m b hb y) (abs_nonneg _)
  have hC0 : ∀ m, 0 ≤ C m := fun m => by
    obtain ⟨b, hb, -⟩ := h 0 0
    exact (abs_nonneg _).trans (hC m b hb 0)
  have hδ : ∀ δ > 0, ∃ N, ∀ j, N ≤ j → ∀ k, N ≤ k → |t j k| ≤ δ := fun δ hδ => by
    obtain ⟨⟨a, b⟩, hab⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 ht δ hδ)
    refine ⟨max a b, fun j hj k hk => ?_⟩
    have := hab (j, k) ⟨(le_max_left a b).trans hj, (le_max_right a b).trans hk⟩
    rw [Real.dist_eq, sub_zero] at this
    exact this.le
  -- the limits of the derivatives
  have hlim : ∀ m y, ∃ l, Tendsto (fun j => ((slope ^ m) (X j) : Line → ℝ) y) atTop (𝓝 l) :=
    fun m y => by
      refine cauchySeq_tendsto_of_complete (cauchySeq_iff_tendsto_dist_atTop_0.2 ?_)
      refine squeeze_zero (fun _ => dist_nonneg) (fun p => hdiff m p.1 p.2 y) ?_
      simpa using ht.abs.mul_const (C m)
  choose g hg using hlim
  have hclose : ∀ δ > 0, ∃ N, ∀ j, N ≤ j → ∀ m y,
      |((slope ^ m) (X j) : Line → ℝ) y - g m y| ≤ δ * C m := fun δ h0 => by
    obtain ⟨N, hN⟩ := hδ δ h0
    refine ⟨N, fun j hj m y => le_of_tendsto ((hg m y).const_sub _).abs ?_⟩
    exact eventually_atTop.2 ⟨N, fun k hk => (hdiff m j k y).trans
      (mul_le_mul_of_nonneg_right (hN j hj k hk) (hC0 m))⟩
  have hunif : ∀ m, TendstoUniformly (fun j => ((slope ^ m) (X j) : Line → ℝ)) (g m) atTop :=
    fun m => Metric.tendstoUniformly_iff.2 fun ε hε => by
      obtain ⟨N, hN⟩ := hclose (ε / (C m + 1)) (by have := hC0 m; positivity)
      refine eventually_atTop.2 ⟨N, fun j hj y => ?_⟩
      rw [dist_comm, Real.dist_eq]
      refine (hN j hj m y).trans_lt ?_
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by have := hC0 m; positivity)]
      nlinarith [hC0 m]
  have hderiv : ∀ m y, HasFDerivAt (g m) (g (m + 1) y • coordinate) y := fun m => by
    refine hasFDerivAt_of_tendstoUniformly (l := atTop)
      (f := fun j => ((slope ^ m) (X j) : Line → ℝ))
      (f' := fun j y => ((slope ^ (m + 1)) (X j) : Line → ℝ) y • coordinate) ?_ (fun j y => ?_)
      (hg m)
    · exact UniformContinuous.comp_tendstoUniformly
        ((ContinuousLinearMap.id ℝ ℝ).smulRight coordinate).uniformContinuous (hunif (m + 1))
    · rw [pow_succ', Module.End.mul_apply]
      exact hasFDerivAt_slope _ y
  have hsmooth : ∀ m, ContDiff ℝ ∞ (g m) := fun m =>
    contDiffOn_univ.1 (contDiffOn_of_hasFDerivAt isOpen_univ (fun m y _ => hderiv m y) m)
  let f : smooth := ⟨g 0, hsmooth 0⟩
  have hf : ∀ m, ((slope ^ m) f : Line → ℝ) = g m := fun m => by
    induction m with
    | zero => rfl
    | succ m ih =>
      ext y
      rw [pow_succ', Module.End.mul_apply]
      change fderiv ℝ ((slope ^ m) f : Line → ℝ) y direction = _
      rw [ih, (hderiv m y).fderiv]
      simp [coordinate, direction]
  -- supports
  let K' := K ∪ tsupport (X 0 : Line → ℝ)
  have hK' : IsCompact K' := hK.union (hX 0).1
  have hXK : ∀ j, tsupport (X j : Line → ℝ) ⊆ K' := fun j => by
    obtain ⟨b, hb, e⟩ := h j 0
    refine closure_minimal (fun y hy => by_contra fun hyK => hy ?_) hK'.isClosed
    have e' := congrArg (fun f : smooth => (f : Line → ℝ) y) e
    change (X j : Line → ℝ) y - (X 0 : Line → ℝ) y = t j 0 * (b : Line → ℝ) y at e'
    rw [image_eq_zero_of_notMem_tsupport fun hy => hyK (Or.inr hy),
      image_eq_zero_of_notMem_tsupport fun hy => hyK (Or.inl (hs b hb hy)), mul_zero,
      sub_zero] at e'
    exact e'
  have hfK : tsupport (f : Line → ℝ) ⊆ K' := by
    refine closure_minimal (fun y hy => by_contra fun hyK => hy ?_) hK'.isClosed
    refine tendsto_nhds_unique (hg 0 y) (tendsto_const_nhds.congr fun j => ?_)
    exact (image_eq_zero_of_notMem_tsupport fun hy => hyK (hXK j hy)).symm
  have hKU' : K' ⊆ U := union_subset hKU (hX 0).2
  refine ⟨f, ⟨hK'.of_isClosed_subset (isClosed_tsupport _) hfK, hfK.trans hKU'⟩, fun L hL => ?_⟩
  -- the remainders are small multiples of members of a bounded set
  obtain ⟨A, hA⟩ := hL {b | tsupport (b : Line → ℝ) ⊆ K' ∧
      ∀ m y, |((slope ^ m) b : Line → ℝ) y| ≤ C m}
    ⟨⟨K', hK', hKU', fun b hb => hb.1⟩, fun m => ⟨C m, fun b hb => hb.2 m⟩⟩
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  have hδ0 : 0 < ε / (|A| + 1) := by positivity
  obtain ⟨N, hN⟩ := hclose _ hδ0
  refine ⟨N, fun j hj => ?_⟩
  set δ := ε / (|A| + 1) with hδdef
  have hb := hA (δ⁻¹ • (X j - f)) ⟨?_, fun m y => ?_⟩
  · rw [map_smul, map_sub, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hδ0,
      inv_mul_le_iff₀ hδ0] at hb
    rw [Real.dist_eq]
    refine hb.trans_lt ?_
    rw [hδdef, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [le_abs_self A, abs_nonneg A]
  · refine (tsupport_smul_subset_right (fun _ => δ⁻¹) _).trans ?_
    exact (tsupport_sub _ _).trans (union_subset (hXK j) hfK)
  · rw [map_smul, map_sub]
    change |δ⁻¹ * (((slope ^ m) (X j) : Line → ℝ) y - ((slope ^ m) f : Line → ℝ) y)| ≤ C m
    rw [hf m, abs_mul, abs_inv, abs_of_pos hδ0, inv_mul_le_iff₀ hδ0]
    exact hN j hj m y

end FurtherNotions.TestFunctions
