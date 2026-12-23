/-
The derivative of a limit flow of a dominated path of interactions.
-/
import Canon.Lemmas.LatticeDynamics.LimitPieces
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The derivative of a limit flow

Along volumes growing to the whole lattice the finite-volume flows of a dominated path of
interactions converge to a limit flow, which is differentiable in the final time on local elements:
its derivative is the flow of the commutator with the formal sum of the terms. Small terms on balls
have pair sums bounded by a stretched exponential weight.

* `StandardForms.SpectralFlow.exists_sum_extend_ball_le`: pair sums of terms on balls.
* `StandardForms.SpectralFlow.tendsto_conj_of_dense`: convergence of conjugations on a dense set.
* `StandardForms.SpectralFlow.hasDerivWithinAt_limit_flow`: the derivative of the limit flow.
-/

open MeasureTheory Filter Finset Real LatticeDynamics
open scoped Topology

namespace StandardForms.SpectralFlow

variable {V : Type*} [DecidableEq V]

/-- Bounds on balls decaying like a stretched exponential of the radius have pair sums dominated by
a stretched exponential weight of the distance, with constants independent of the balls summed. -/
theorem exists_sum_extend_ball_le (G : SiteGeometry V) {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hinj : Function.Injective fun q : V × ℕ => G.ball q.1 q.2) :
    ∃ c' K, 0 < c' ∧ 0 < K ∧ ∀ (x y : V) (S : Finset (Finset V)), (∀ X ∈ S, x ∈ X ∧ y ∈ X) →
      ∑ X ∈ S, Function.extend (fun q : V × ℕ => G.ball q.1 q.2)
        (fun q => C * exp (-(c * logDampedExponent q.2))) 0 X ≤ K * flowWeight G c' x y := by
  obtain ⟨c', K, hc', hK, hpair⟩ := exists_sum_ball_pair_le G hc hC
  refine ⟨c', K, hc', hK, fun x y S hS => ?_⟩
  set ball : V × ℕ → Finset V := fun q => G.ball q.1 q.2
  set B : V × ℕ → ℝ := fun q => C * exp (-(c * logDampedExponent q.2))
  rw [← sum_preimage ball S hinj.injOn _ fun X _ hX =>
    Function.extend_apply' B (0 : Finset V → ℝ) X fun ⟨q, hq⟩ => hX ⟨q, hq⟩]
  simp only [hinj.extend_apply]
  set T := S.preimage ball hinj.injOn
  set Λ : Finset V := insert x (insert y (T.image Prod.fst))
  set N : ℕ := T.sup Prod.snd
  refine le_trans ?_ (hpair Λ N x y)
  rw [← sum_image (f := B) (g := fun i : Λ × Fin (N + 1) => ((i.1 : V), (i.2 : ℕ)))
    fun i _ j _ hij => Prod.ext (Subtype.ext (Prod.ext_iff.1 hij).1)
      (Fin.ext (Prod.ext_iff.1 hij).2)]
  refine sum_le_sum_of_subset_of_nonneg (fun q hq => ?_) fun q _ _ => by positivity
  obtain ⟨hx, hy⟩ := hS _ (Finset.mem_preimage.1 hq)
  refine Finset.mem_image.2 ⟨(⟨q.1, by simp [Λ, mem_image_of_mem Prod.fst hq]⟩,
    ⟨q.2, Nat.lt_succ_of_le (le_sup (f := Prod.snd) hq)⟩), ?_, rfl⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter]
  exact ⟨⟨by simp [Λ], hx⟩, ⟨by simp [Λ], hy⟩⟩

variable {A : Type*} [CStarAlgebra A]

omit [DecidableEq V] in
/-- Conjugations by unitaries that converge to an isometric additive map on a dense set converge to
it on every element. -/
theorem tendsto_conj_of_dense {u : ℕ → A} (hu : ∀ n, u n ∈ unitary A) {f : A → A}
    (hf : ∀ a b, ‖f a - f b‖ ≤ ‖a - b‖) {S : Set A} (hS : Dense S)
    (h : ∀ c ∈ S, Tendsto (fun n => star (u n) * c * u n) atTop (𝓝 (f c))) (e : A) :
    Tendsto (fun n => star (u n) * e * u n) atTop (𝓝 (f e)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨c, hc, hec⟩ := Metric.mem_closure_iff.1 (hS e) (ε / 4) (by positivity)
  rw [dist_eq_norm] at hec
  filter_upwards [Metric.tendsto_nhds.1 (h c hc) (ε / 4) (by positivity)] with n hn
  rw [dist_eq_norm] at hn ⊢
  calc ‖star (u n) * e * u n - f e‖
      = ‖star (u n) * (e - c) * u n + (star (u n) * c * u n - f c) + (f c - f e)‖ := by
        simp only [mul_sub, sub_mul]; congr 1; abel
    _ ≤ ‖e - c‖ + ‖star (u n) * c * u n - f c‖ + ‖c - e‖ :=
        (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add_left (norm_star_mul_mul_le (hu n) _) _)) (hf c e))
    _ < ε := by rw [norm_sub_rev c e]; linarith

/-- A sequence of volumes growing to the whole space has growing families of subsets. -/
theorem tendsto_powerset {Λ : ℕ → Finset V} (hΛ : Tendsto Λ atTop atTop) :
    Tendsto (fun n => (Λ n).powerset) atTop atTop :=
  tendsto_atTop.2 fun S => (hΛ.eventually (eventually_ge_atTop (S.biUnion id))).mono
    fun _ hn _ hX => mem_powerset.2 ((subset_biUnion_of_mem id hX).trans hn)

variable {P : Finset V → StarSubalgebra ℂ A} {F : V → V → ℝ} {b : Finset V → ℝ}
  {Φ : Finset V → ℝ → A}

/-- The commutators of the terms with a local element have summable bounds. -/
theorem exists_commutator_bound (hP : IsLocalNet P) (hF : IsSummableWeight F)
    (hΦ : IsDominatedPath P F b Φ) {X₀ : Finset V} {a : A} (ha : a ∈ P X₀) :
    ∃ u : Finset V → ℝ, Summable u ∧ ∀ X t, ‖Φ X t * a - a * Φ X t‖ ≤ u X := by
  have hb := hΦ.bound_nonneg
  refine ⟨fun X => 2 * ‖a‖ * (b X *
    ((if (X ∩ X₀).Nonempty then (1 : ℝ) else 0) + ∑ x ∈ X₀, ∑ y ∈ X, F x y)),
    (hΦ.summable_meeting hF X₀).mul_left _, fun X t => ?_⟩
  have hs : 0 ≤ ∑ x ∈ X₀, ∑ y ∈ X, F x y :=
    sum_nonneg fun x _ => sum_nonneg fun y _ => hF.nonneg x y
  dsimp only
  split_ifs with h
  · refine (norm_commutator_le _ _).trans ?_
    calc 2 * ‖Φ X t‖ * ‖a‖ ≤ 2 * b X * ‖a‖ := by gcongr; exact hΦ.norm_le X t
      _ = 2 * ‖a‖ * (b X * 1) := by ring
      _ ≤ _ := by gcongr; exacts [hb X, le_add_of_nonneg_right hs]
  · have hd : Disjoint X X₀ :=
      Finset.disjoint_iff_inter_eq_empty.2 (Finset.not_nonempty_iff_eq_empty.1 h)
    rw [(hP.commute hd _ (hΦ.mem X t) a ha).eq, sub_self, norm_zero, zero_add]
    exact mul_nonneg (by positivity) (mul_nonneg (hb X) hs)

/-- **The derivative of a limit flow.** On a local element it is the flow of minus `i` times the
sum of the commutators with the terms, which converges along the volumes. -/
theorem hasDerivWithinAt_limit_flow (hP : IsLocalNet P) (hF : IsSummableWeight F)
    (hΦ : IsDominatedPath P F b Φ) {Λ : ℕ → Finset V} (hΛ : Tendsto Λ atTop atTop)
    {U : Finset V → ℝ → ℝ → A} (hU : ∀ S, IsVolumePropagator Φ S (U S)) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) {f : ℝ → A → A}
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ e e', ‖f t e - f t e'‖ ≤ ‖e - e'‖)
    (hfc : ∀ e, ContinuousOn (fun t => f t e) (Set.Icc 0 1))
    (hlim : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ e,
      Tendsto (fun n => star (U (Λ n) s t) * e * U (Λ n) s t) atTop (𝓝 (f t e)))
    {X₀ : Finset V} {a : A} (ha : a ∈ P X₀) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ δ, Tendsto (fun n => ∑ X ∈ (Λ n).powerset, (Φ X t * a - a * Φ X t)) atTop (𝓝 δ) ∧
      HasDerivWithinAt (fun r => f r a) (f t (-(Complex.I • δ))) (Set.Icc 0 1) t := by
  classical
  obtain ⟨u, hu, hle⟩ := exists_commutator_bound hP hF hΦ ha
  set δ : ℝ → A := fun r => ∑' X, (Φ X r * a - a * Φ X r)
  have hu0 : ∀ X, 0 ≤ u X := fun X => (norm_nonneg _).trans (hle X 0)
  have hδc : Continuous δ := continuous_tsum (fun X => ((hΦ.continuous X).mul continuous_const).sub
    (continuous_const.mul (hΦ.continuous X))) hu fun X r => hle X r
  have hδ : ∀ r, Tendsto (fun n => ∑ X ∈ (Λ n).powerset, (Φ X r * a - a * Φ X r)) atTop
      (𝓝 (δ r)) := fun r =>
    (Summable.of_norm_bounded hu fun X => hle X r).hasSum.comp (tendsto_powerset hΛ)
  refine ⟨δ t, hδ t, ?_⟩
  set δn : ℕ → ℝ → A := fun n r => ∑ X ∈ (Λ n).powerset, (Φ X r * a - a * Φ X r)
  set g : ℕ → ℝ → A := fun n r =>
    star (U (Λ n) s r) * -(Complex.I • δn n r) * U (Λ n) s r
  set g₀ : ℝ → A := fun r => f r (-(Complex.I • δ r))
  have hsa : ∀ n r, IsSelfAdjoint (-∑ X ∈ (Λ n).powerset, Φ X r) := fun n r =>
    hΦ.isSelfAdjoint_generator _ r
  have hd : ∀ n r,
      HasDerivAt (fun r => star (U (Λ n) s r) * a * U (Λ n) s r) (g n r) r := fun n r => by
    refine (hasDerivAt_conj (hsa n) ((hU (Λ n)).hasDerivAt s r) (hasDerivAt_const r a)).congr_deriv
      ?_
    simp only [g, δn, sum_sub_distrib, ← sum_mul, ← mul_sum, neg_mul, mul_neg, sub_neg_eq_add,
      smul_add, smul_sub, smul_neg, add_zero, neg_sub]
    congr 2
    abel
  have hUc : ∀ n, Continuous fun r => U (Λ n) s r := fun n => (hU (Λ n)).continuous s
  have hgc : ∀ n, Continuous (g n) := fun n =>
    ((hUc n).star.mul ((continuous_finsetSum _ fun X _ =>
      ((hΦ.continuous X).mul continuous_const).sub
        (continuous_const.mul (hΦ.continuous X))).const_smul Complex.I).neg).mul (hUc n)
  have hgle : ∀ n r, ‖g n r‖ ≤ ∑' X, u X := fun n r => by
    refine (norm_star_mul_mul_le ((hU (Λ n)).mem_unitary s r) _).trans ?_
    rw [norm_neg, norm_smul, Complex.norm_I, one_mul]
    exact (norm_sum_le_of_le _ fun X _ => hle X r).trans (hu.sum_le_tsum _ fun X _ => hu0 X)
  have hglim : ∀ r ∈ Set.Icc (0 : ℝ) 1, Tendsto (fun n => g n r) atTop (𝓝 (g₀ r)) := fun r hr => by
    have h1 : Tendsto (fun n => g n r - star (U (Λ n) s r) * -(Complex.I • δ r) * U (Λ n) s r)
        atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n => ?_) (tendsto_iff_norm_sub_tendsto_zero.1 (hδ r))
      simp only [g, ← sub_mul, ← mul_sub]
      refine (norm_star_mul_mul_le ((hU (Λ n)).mem_unitary s r) _).trans ?_
      rw [← neg_sub', norm_neg, ← smul_sub, norm_smul, Complex.norm_I, one_mul]
    simpa using h1.add (hlim r hr (-(Complex.I • δ r)))
  have hg₀c : ContinuousOn g₀ (Set.Icc 0 1) := fun r hr => by
    have hδr : Continuous fun q => -(Complex.I • δ q) := (hδc.const_smul Complex.I).neg
    have h1 : Tendsto (fun q => f q (-(Complex.I • δ q)) - f q (-(Complex.I • δ r)))
        (𝓝[Set.Icc 0 1] r) (𝓝 0) :=
      squeeze_zero_norm' (eventually_mem_nhdsWithin.mono fun q hq => hf q hq _ _)
        (tendsto_iff_norm_sub_tendsto_zero.1 hδr.continuousWithinAt)
    show Tendsto g₀ (𝓝[Set.Icc 0 1] r) (𝓝 (g₀ r))
    simpa [g₀] using h1.add (hfc (-(Complex.I • δ r)) r hr)
  set gext : ℝ → A := fun r => g₀ (Quantum.Lattice.clamp r)
  have hgext : Continuous gext :=
    hg₀c.comp_continuous Quantum.Lattice.continuous_clamp Quantum.Lattice.clamp_mem
  have hint : ∀ q ∈ Set.Icc (0 : ℝ) 1, f q a = a + ∫ r in s..q, gext r := fun q hq => by
    have hmem : ∀ r ∈ Set.uIoc s q, r ∈ Set.Icc (0 : ℝ) 1 := fun r hr =>
      Set.uIcc_subset_Icc hs hq (Set.uIoc_subset_uIcc hr)
    have h1 : Tendsto (fun n => ∫ r in s..q, g n r) atTop (𝓝 (∫ r in s..q, gext r)) :=
      intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => ∑' X, u X)
        (Eventually.of_forall fun n => (hgc n).aestronglyMeasurable)
        (Eventually.of_forall fun n => ae_of_all _ fun r _ => hgle n r)
        intervalIntegrable_const (ae_of_all _ fun r hr => by
          simpa [gext, Quantum.Lattice.clamp_of_mem (hmem r hr)] using hglim r (hmem r hr))
    refine tendsto_nhds_unique (hlim q hq a) ((tendsto_const_nhds.add h1).congr fun n => ?_)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd n r)
      ((hgc n).intervalIntegrable _ _)]
    simp [(hU (Λ n)).self]
  have hder : HasDerivAt (fun q => a + ∫ r in s..q, gext r) (gext t) t :=
    ((hgext.integral_hasStrictDerivAt s t).hasDerivAt).const_add a
  have hval : gext t = g₀ t := by simp [gext, Quantum.Lattice.clamp_of_mem ht]
  exact (hder.hasDerivWithinAt.congr (fun q hq => hint q hq) (hint t ht)).congr_deriv hval

end StandardForms.SpectralFlow
