/-
The limit space of a sequence of metric spaces with local parametrisations.
-/
import Canon.Lemmas.Gauge.Patching.Extraction
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The limit space in Cheeger-Gromov compactness

Metric spaces `X i` carry parametrisations `p i a` of open pieces by open sets `B a` of a
finite-dimensional space.  If these are locally uniformly Lipschitz, their images locally contain
balls of a uniform size, distinct parameters stay apart, and finitely many compact pieces cover
each ball around a base point, then along a subsequence the distances converge to those of a
proper metric space which is parametrised by the same open sets.

## Main results

* `LimitSpace.exists_subseq_tendsto_dist`: all distances between parameters converge along a
  subsequence.
* `LimitSpace.exists_limitSpace`: the limit space with its parametrisations.
-/

open Filter Set Metric
open scoped Topology

namespace LimitSpace

variable {E : Type} [NormedAddCommGroup E] {κ : Type}
  {B : κ → Set E} {X : ℕ → Type*} [∀ i, MetricSpace (X i)] {p : ∀ i, κ → E → X i}

/-- The parametrisations are locally Lipschitz, eventually with a uniform constant. -/
def IsLocallyLipschitz (B : κ → Set E) (p : ∀ i, κ → E → X i) : Prop :=
  ∀ a, ∀ z ∈ B a, ∃ r > 0, ∃ C : ℝ, ∀ᶠ i in atTop, ∀ y ∈ ball z r, ∀ y' ∈ ball z r,
    dist (p i a y) (p i a y') ≤ C * ‖y - y'‖

/-- The images of nearby parameters become close. -/
theorem IsLocallyLipschitz.exists_nhds_dist_lt (hlip : IsLocallyLipschitz B p) {a : κ} {z : E}
    (hz : z ∈ B a) {ε : ℝ} (hε : 0 < ε) :
    ∃ W ∈ 𝓝 z, ∀ᶠ i in atTop, ∀ y ∈ W, dist (p i a y) (p i a z) < ε := by
  obtain ⟨r, hr, C, hC⟩ := hlip a z hz
  refine ⟨ball z (min r (ε / (|C| + 1))), ball_mem_nhds z (by positivity), hC.mono fun i hi y hy => ?_⟩
  have hy' : ‖y - z‖ < min r (ε / (|C| + 1)) := by rwa [mem_ball, dist_eq_norm] at hy
  refine (hi y (ball_subset_ball (min_le_left _ _) hy) z (mem_ball_self hr)).trans_lt ?_
  calc C * ‖y - z‖ ≤ (|C| + 1) * ‖y - z‖ :=
        mul_le_mul_of_nonneg_right ((le_abs_self C).trans (by linarith)) (norm_nonneg _)
    _ < (|C| + 1) * (ε / (|C| + 1)) :=
        mul_lt_mul_of_pos_left (hy'.trans_le (min_le_right _ _)) (by positivity)
    _ = ε := mul_div_cancel₀ _ (by positivity)

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Along a subsequence the distances between the images of any two parameters converge, if they
stay bounded and the parametrisations are locally uniformly Lipschitz. -/
theorem exists_subseq_tendsto_dist [Countable κ] (hlip : IsLocallyLipschitz B p)
    (hbd : ∀ s t : Σ a, B a, ∃ R : ℝ, ∀ᶠ i in atTop,
      dist (p i s.1 s.2) (p i t.1 t.2) ≤ R) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ s t : Σ a, B a, ∃ L : ℝ,
      Tendsto (fun i => dist (p (φ i) s.1 s.2) (p (φ i) t.1 t.2)) atTop (𝓝 L) := by
  classical
  rcases isEmpty_or_nonempty (Σ a, B a) with h | h
  · exact ⟨id, strictMono_id, fun s => isEmptyElim s⟩
  have : ProperSpace E := FiniteDimensional.proper_real E
  choose S hS hSd using fun a => TopologicalSpace.exists_countable_dense (B a)
  set T : Set (Σ a, B a) := ⋃ a, Sigma.mk a '' S a with hT
  have hTd : T.Nonempty := by
    obtain ⟨a, z⟩ := h
    have := Nonempty.intro z
    obtain ⟨y, hy⟩ := (hSd a).nonempty
    exact ⟨⟨a, y⟩, mem_iUnion.2 ⟨a, mem_image_of_mem _ hy⟩⟩
  obtain ⟨u, hu⟩ := (countable_iUnion fun a => (hS a).image _).exists_eq_range hTd
  let d : ℕ × ℕ → ℕ → ℝ := fun m i =>
    dist (p i (u m.1).1 (u m.1).2) (p i (u m.2).1 (u m.2).2)
  obtain ⟨φ, hφ, hlim⟩ := SmoothConvergence.exists_diagonal_subseq
    (P := fun m φ => ∃ L : ℝ, Tendsto (fun i => d m.unpair (φ i)) atTop (𝓝 L)) (fun m φ hφ => by
      obtain ⟨R, hR⟩ := hbd (u m.unpair.1) (u m.unpair.2)
      obtain ⟨L, -, ψ, hψ, hL⟩ := tendsto_subseq_of_frequently_bounded (isBounded_Icc 0 R)
        (x := fun i => d m.unpair (φ i))
        ((hφ.tendsto_atTop.eventually hR).frequently.mono fun i hi => ⟨dist_nonneg, hi⟩)
      exact ⟨ψ, hψ, L, hL⟩)
    (fun m φ φ' σ ⟨L, hL⟩ hσ he => ⟨L, (hL.comp hσ).congr' (he.mono fun i hi => by simp [hi])⟩)
  refine ⟨φ, hφ, fun s t => cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε => ?_)⟩
  have happrox : ∀ q : Σ a, B a, ∃ m, ∀ᶠ i in atTop,
      dist (p i q.1 q.2) (p i (u m).1 (u m).2) < ε / 5 := fun q => by
    obtain ⟨W, hW, hWi⟩ := hlip.exists_nhds_dist_lt q.2.2 (show (0 : ℝ) < ε / 5 by linarith)
    obtain ⟨y, hyW, hyS⟩ := mem_closure_iff_nhds.1 (hSd q.1 q.2) _
      (preimage_coe_mem_nhds_subtype.2 (mem_nhdsWithin_of_mem_nhds hW))
    have hy : (⟨q.1, y⟩ : Σ a, B a) ∈ range u := hu ▸ mem_iUnion.2 ⟨q.1, mem_image_of_mem _ hyS⟩
    obtain ⟨m, hm⟩ := hy
    refine ⟨m, hWi.mono fun i hi => ?_⟩
    rw [hm, dist_comm]
    exact hi y hyW
  obtain ⟨m, hm⟩ := happrox s
  obtain ⟨k, hk⟩ := happrox t
  obtain ⟨L, hL⟩ := hlim (Nat.pair m k)
  rw [Nat.unpair_pair] at hL
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((hφ.tendsto_atTop.eventually (hm.and hk)).and
      (Metric.tendsto_nhds.1 hL (ε / 10) (show (0 : ℝ) < ε / 10 by linarith)))
  refine ⟨N, fun i hi j hj => ?_⟩
  obtain ⟨⟨a1, a2⟩, a3⟩ := hN i hi
  obtain ⟨⟨b1, b2⟩, b3⟩ := hN j hj
  simp only [d, Real.dist_eq] at a3 b3 ⊢
  have key : ∀ n, |dist (p n s.1 s.2) (p n t.1 t.2) - dist (p n (u m).1 (u m).2) (p n (u k).1 (u k).2)|
      ≤ dist (p n s.1 s.2) (p n (u m).1 (u m).2) + dist (p n t.1 t.2) (p n (u k).1 (u k).2) :=
    fun n => by rw [← Real.dist_eq]; exact dist_dist_dist_le _ _ _ _
  have := abs_le.1 (key (φ i))
  have := abs_le.1 (key (φ j))
  have := abs_lt.1 a3
  have := abs_lt.1 b3
  exact abs_lt.2 ⟨by linarith, by linarith⟩

/-- A limit distance: the distances converge to it. -/
def IsLimitDist (B : κ → Set E) (p : ∀ i, κ → E → X i)
    (D : (Σ a, B a) → (Σ a, B a) → ℝ) : Prop :=
  ∀ s t, Tendsto (fun i => dist (p i s.1 s.2) (p i t.1 t.2)) atTop (𝓝 (D s t))

/-- The pairs of a parametrisation and a point of its domain, without a topology: they carry the
limit pseudometric. -/
structure Param (B : κ → Set E) where
  /-- The underlying pair. -/
  toSigma : Σ a, B a

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- If points come arbitrarily close, in the limit, to the images of a compact piece, one of its
parameters is at limit distance zero. -/
theorem exists_limitDist_eq_zero (hlip : IsLocallyLipschitz B p)
    {D : (Σ a, B a) → (Σ a, B a) → ℝ} (hD : IsLimitDist B p D) {a : κ} {K : Set E}
    (hK : IsCompact K) (hKB : K ⊆ B a) (q : Σ a, B a)
    (hq : ∃ᶠ i in atTop, ∃ y ∈ K, p i a y = p i q.1 q.2) :
    ∃ (y : E) (hy : y ∈ K), D ⟨a, y, hKB hy⟩ q = 0 := by
  classical
  obtain ⟨σ, hσ, hσy⟩ := extraction_of_frequently_atTop hq
  choose y hy hye using hσy
  obtain ⟨y₀, hy₀, ψ, hψ, hlim⟩ := hK.tendsto_subseq hy
  refine ⟨y₀, hy₀, tendsto_nhds_unique ((hD _ q).comp (hσ.comp hψ).tendsto_atTop) ?_⟩
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨W, hW, hWi⟩ := hlip.exists_nhds_dist_lt (hKB hy₀) hε
  filter_upwards [(hσ.comp hψ).tendsto_atTop.eventually hWi, hlim.eventually hW] with n hn hn'
  simp only [Function.comp_apply] at hn hn' ⊢
  rw [dist_zero_right, Real.norm_eq_abs, abs_dist, ← hye, dist_comm]
  exact hn _ hn'

/-- **The limit space.** A subsequence of distances converges to the distances of a proper metric
space, parametrised by open partial homeomorphisms on the same open sets. -/
theorem exists_limitSpace [Countable κ] (hB : ∀ a, IsOpen (B a)) (o : Σ a, B a)
    (hlip : IsLocallyLipschitz B p)
    (hbd : ∀ s : Σ a, B a, ∃ R : ℝ, ∀ᶠ i in atTop, dist (p i s.1 s.2) (p i o.1 o.2) ≤ R)
    (hball : ∀ a, ∀ z ∈ B a, ∀ r > 0, closedBall z r ⊆ B a →
      ∃ δ > 0, ∀ᶠ i in atTop, ball (p i a z) δ ⊆ p i a '' closedBall z r)
    (hsep : ∀ a, ∀ y ∈ B a, ∀ y' ∈ B a, y ≠ y' →
      ∃ c > 0, ∀ᶠ i in atTop, c ≤ dist (p i a y) (p i a y'))
    (hcov : ∀ R : ℝ, ∃ (F : Finset κ) (K : κ → Set E), (∀ a ∈ F, IsCompact (K a) ∧ K a ⊆ B a) ∧
      ∀ᶠ i in atTop, ball (p i o.1 o.2) R ⊆ ⋃ a ∈ F, p i a '' K a) :
    ∃ (φ : ℕ → ℕ) (H : Type) (_ : MetricSpace H) (P : κ → OpenPartialHomeomorph E H),
      StrictMono φ ∧ ProperSpace H ∧ (∀ a, (P a).source = B a) ∧ (⋃ a, (P a).target) = univ ∧
      ∀ a b, ∀ y ∈ B a, ∀ y' ∈ B b, Tendsto (fun i => dist (p (φ i) a y) (p (φ i) b y')) atTop
        (𝓝 (dist (P a y) (P b y'))) := by
  classical
  obtain ⟨φ, hφ, hφlim⟩ := exists_subseq_tendsto_dist hlip fun s t => by
    obtain ⟨R, hR⟩ := hbd s
    obtain ⟨R', hR'⟩ := hbd t
    exact ⟨R + R', (hR.and hR').mono fun i hi =>
      (dist_triangle_right _ _ _).trans (add_le_add hi.1 hi.2)⟩
  choose D hD using hφlim
  set p' : ∀ i, κ → E → X (φ i) := fun i => p (φ i) with hp'
  have hD' : IsLimitDist B p' D := hD
  have hev : ∀ {P : ℕ → Prop}, (∀ᶠ i in atTop, P i) → ∀ᶠ i in atTop, P (φ i) :=
    fun h => hφ.tendsto_atTop.eventually h
  have hlip' : IsLocallyLipschitz B p' := fun a z hz => by
    obtain ⟨r, hr, C, hC⟩ := hlip a z hz
    exact ⟨r, hr, C, hev hC⟩
  let _ : PseudoMetricSpace (Param B) :=
    { dist := fun s t => D s.toSigma t.toSigma
      dist_self := fun s => tendsto_nhds_unique (hD s.toSigma s.toSigma) (by simp)
      dist_comm := fun ⟨s⟩ ⟨t⟩ => tendsto_nhds_unique (hD s t)
        ((hD t s).congr fun i => dist_comm _ _)
      dist_triangle := fun ⟨s⟩ ⟨t⟩ ⟨q⟩ => le_of_tendsto_of_tendsto' (hD s q) ((hD s t).add (hD t q))
        fun i => dist_triangle _ _ _ }
  let H := SeparationQuotient (Param B)
  let P : κ → E → H := fun a y =>
    if h : y ∈ B a then SeparationQuotient.mk (X := Param B) ⟨⟨a, y, h⟩⟩ else SeparationQuotient.mk (X := Param B) ⟨o⟩
  have hP : ∀ a y (h : y ∈ B a), P a y = SeparationQuotient.mk (X := Param B) ⟨⟨a, y, h⟩⟩ := fun a y h => dif_pos h
  have hsurj : ∀ s : H, ∃ a, ∃ y ∈ B a, P a y = s := fun s => by
    obtain ⟨⟨⟨a, y, hy⟩⟩, rfl⟩ := SeparationQuotient.surjective_mk s
    exact ⟨a, y, hy, hP a y hy⟩
  have hdist : ∀ s t : Σ a, B a, dist (SeparationQuotient.mk (⟨s⟩ : Param B))
      (SeparationQuotient.mk (⟨t⟩ : Param B) : H) = D s t :=
    fun s t => SeparationQuotient.dist_mk (α := Param B) ⟨s⟩ ⟨t⟩
  have hinj : ∀ a, InjOn (P a) (B a) := fun a y hy y' hy' he => by
    by_contra hne
    obtain ⟨c, hc, hci⟩ := hsep a y hy y' hy' hne
    rw [hP a y hy, hP a y' hy', ← dist_eq_zero, hdist] at he
    have := ge_of_tendsto (hD ⟨a, y, hy⟩ ⟨a, y', hy'⟩) (hev hci)
    linarith
  have hcont : ∀ a, ContinuousOn (P a) (B a) := fun a z hz => by
    refine ContinuousAt.continuousWithinAt (Metric.tendsto_nhds.2 fun ε hε => ?_)
    obtain ⟨W, hW, hWi⟩ := hlip'.exists_nhds_dist_lt hz (half_pos hε)
    filter_upwards [hW, (hB a).mem_nhds hz] with y hy hyB
    rw [hP a y hyB, hP a z hz, hdist]
    exact (le_of_tendsto (hD ⟨a, y, hyB⟩ ⟨a, z, hz⟩) (hWi.mono fun i hi => (hi y hy).le)).trans_lt
      (half_lt_self hε)
  have hopen : ∀ a, ∀ U ⊆ B a, IsOpen U → IsOpen (P a '' U) := fun a U hUB hU => by
    refine Metric.isOpen_iff.2 ?_
    rintro - ⟨z, hz, rfl⟩
    have : ProperSpace E := FiniteDimensional.proper_real E
    obtain ⟨r, hr, hrU⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hz)
    obtain ⟨δ, hδ, hδi⟩ := hball a z (hUB hz) r hr (hrU.trans hUB)
    refine ⟨δ, hδ, fun s hs => ?_⟩
    obtain ⟨⟨q⟩, rfl⟩ := SeparationQuotient.surjective_mk s
    rw [mem_ball, hP a z (hUB hz), hdist] at hs
    have hclose : ∀ᶠ i in atTop, ∃ y ∈ closedBall z r, p' i a y = p' i q.1 q.2 := by
      filter_upwards [(hD q ⟨a, z, hUB hz⟩).eventually (gt_mem_nhds hs), hev hδi] with i hi hi'
      obtain ⟨y, hy, hye⟩ := hi' (mem_ball.2 hi)
      exact ⟨y, hy, hye⟩
    obtain ⟨y, hy, hy0⟩ := exists_limitDist_eq_zero hlip' hD' (isCompact_closedBall z r)
      (hrU.trans hUB) q hclose.frequently
    refine ⟨y, hrU hy, ?_⟩
    rw [hP a y (hUB (hrU hy)), ← dist_eq_zero, hdist]
    exact hy0
  let e : κ → OpenPartialHomeomorph E H := fun a =>
    OpenPartialHomeomorph.ofContinuousOpenRestrict ((hinj a).toPartialEquiv (P a) (B a))
      (hcont a) (fun U hU => by
        obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hU
        show IsOpen ((B a).domRestrict (P a) '' (Subtype.val ⁻¹' V))
        rw [show (B a).domRestrict (P a) '' (Subtype.val ⁻¹' V) = P a '' (B a ∩ V) by
          ext s
          constructor
          · rintro ⟨⟨y, hy⟩, hyV, rfl⟩
            exact ⟨y, ⟨hy, hyV⟩, rfl⟩
          · rintro ⟨y, ⟨hy, hyV⟩, rfl⟩
            exact ⟨⟨y, hy⟩, hyV, rfl⟩]
        exact hopen a _ inter_subset_left ((hB a).inter hV)) (hB a)
  refine ⟨φ, H, inferInstance, e, hφ, ?_, fun a => rfl, ?_, fun a b y hy y' hy' => ?_⟩
  · refine ProperSpace.of_isCompact_closedBall_of_le 0 fun s R _ => ?_
    obtain ⟨⟨q⟩, rfl⟩ := SeparationQuotient.surjective_mk s
    set R' := D q o + R + 1
    obtain ⟨F, K, hK, hKi⟩ := hcov R'
    refine IsCompact.of_isClosed_subset (F.isCompact_biUnion fun a ha =>
      (hK a ha).1.image_of_continuousOn ((hcont a).mono (hK a ha).2)) isClosed_closedBall fun t ht => ?_
    obtain ⟨⟨w⟩, rfl⟩ := SeparationQuotient.surjective_mk t
    rw [mem_closedBall, hdist] at ht
    have hlt : D w o < R' := by
      have htri : D w o ≤ D w q + D q o := dist_triangle (⟨w⟩ : Param B) ⟨q⟩ ⟨o⟩
      simp only [R']
      linarith
    have hmem : ∃ᶠ i in atTop, ∃ a ∈ F, ∃ y ∈ K a, p' i a y = p' i w.1 w.2 := by
      refine Eventually.frequently ?_
      filter_upwards [(hD w o).eventually (gt_mem_nhds hlt), hev hKi] with i hi hi'
      obtain ⟨a, ha, y, hy, hye⟩ := mem_iUnion₂.1 (hi' (mem_ball.2 hi))
      exact ⟨a, ha, y, hy, hye⟩
    obtain ⟨a, ha, hfa⟩ : ∃ a ∈ F, ∃ᶠ i in atTop, ∃ y ∈ K a, p' i a y = p' i w.1 w.2 := by
      by_contra! hne
      exact hmem (((eventually_all_finset F).2 hne).mono fun i hi ⟨a, ha, y, hy, hye⟩ =>
        hi a ha y hy hye)
    obtain ⟨y, hy, hy0⟩ := exists_limitDist_eq_zero hlip' hD' (hK a ha).1 (hK a ha).2 w hfa
    refine mem_iUnion₂.2 ⟨a, ha, y, hy, ?_⟩
    rw [hP a y ((hK a ha).2 hy), ← dist_eq_zero, hdist]
    exact hy0
  · refine eq_univ_of_forall fun s => ?_
    obtain ⟨a, y, hy, rfl⟩ := hsurj s
    exact mem_iUnion.2 ⟨a, y, hy, rfl⟩
  · show Tendsto _ _ (𝓝 (dist (P a y) (P b y')))
    rw [hP a y hy, hP b y' hy', hdist]
    exact hD ⟨a, y, hy⟩ ⟨b, y', hy'⟩

end LimitSpace
