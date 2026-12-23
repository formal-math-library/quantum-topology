/-
Continuous functions between two compact sets.
-/
import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.UrysohnsLemma

/-!
# Continuous functions between two compact sets

Let `K` and `M` be compact subsets of `Y × ℝ` such that off a closed subset `C` of `Y` the points
of `K` are below those of `M` on each line, while over `C` no point of `K` is above the zero level
and none of `M` is below it.  Then the graph of a continuous function, zero on `C`, passes
strictly between `K` and `M` off `C`.

## Main results

* `StatementNotions.StateSurfaceGuts.exists_majorant`
* `StatementNotions.StateSurfaceGuts.exists_separating`
-/

open Set Filter Topology Metric

namespace StatementNotions.StateSurfaceGuts

variable {Y : Type*} [MetricSpace Y] {C : Set Y}

/-- A closed set is the zero set of a continuous function which is positive elsewhere. -/
theorem exists_pos_off (hC : IsClosed C) :
    ∃ p : Y → ℝ, Continuous p ∧ (∀ y ∈ C, p y = 0) ∧ ∀ y ∉ C, 0 < p y := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ => 1, continuous_const, by simp, fun _ _ => one_pos⟩
  · exact ⟨fun y => infDist y C, continuous_infDist_pt C, fun y hy => infDist_zero_of_mem hy,
      fun y hy => (hC.notMem_iff_infDist_pos hne).1 hy⟩

/-- **A majorant with given zeros.** A compact set with no point above the zero level over a closed
set `C` is below the graph of a continuous function which is zero exactly on `C`. -/
theorem exists_majorant (hC : IsClosed C) {K : Set (Y × ℝ)} (hK : IsCompact K)
    (h0 : ∀ y ∈ C, ∀ t, (y, t) ∈ K → t ≤ 0) :
    ∃ ω : Y → ℝ, Continuous ω ∧ (∀ y ∈ C, ω y = 0) ∧
      ∀ y ∉ C, 0 < ω y ∧ ∀ t, (y, t) ∈ K → t < ω y := by
  obtain ⟨B, hB1, hB⟩ : ∃ B : ℝ, 1 ≤ B ∧ ∀ p ∈ K, p.2 ≤ B := by
    obtain ⟨B, hB⟩ := (hK.image continuous_snd).bddAbove
    exact ⟨max 1 B, le_max_left _ _, fun p hp => (hB (mem_image_of_mem _ hp)).trans
      (le_max_right _ _)⟩
  have hB0 : 0 < B := one_pos.trans_le hB1
  let A : ℕ → Set Y := fun n => Prod.fst '' (K ∩ {p | B * (1 / 2) ^ n ≤ p.2})
  have hA : ∀ n, IsClosed (A n) := fun n =>
    ((hK.inter_right (isClosed_le continuous_const continuous_snd)).image continuous_fst).isClosed
  have hdis : ∀ n, Disjoint C (A n) := fun n => disjoint_left.2 fun y hy ⟨p, hp, he⟩ => by
    have h1 := h0 y hy p.2 (by rw [← he]; exact hp.1)
    have h2 : B * (1 / 2) ^ n ≤ p.2 := hp.2
    have : 0 < B * (1 / 2) ^ n := by positivity
    linarith
  choose f hf0 hf1 hfI using fun n => exists_continuous_zero_one_of_isClosed hC (hA n) (hdis n)
  obtain ⟨p, hp, hp0, hp1⟩ := exists_pos_off hC
  have hsum : Summable fun n : ℕ => 2 * B * (1 / 2 : ℝ) ^ n :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hle : ∀ n y, ‖2 * B * (1 / 2 : ℝ) ^ n * f n y‖ ≤ 2 * B * (1 / 2 : ℝ) ^ n := fun n y => by
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hfI n y).1)]
    exact mul_le_of_le_one_right (by positivity) (hfI n y).2
  have hsy : ∀ y, Summable fun n : ℕ => 2 * B * (1 / 2 : ℝ) ^ n * f n y := fun y =>
    hsum.of_norm_bounded (hle · y)
  have hnn : ∀ y n, 0 ≤ 2 * B * (1 / 2 : ℝ) ^ n * f n y := fun y n =>
    mul_nonneg (by positivity) (hfI n y).1
  refine ⟨fun y => p y + ∑' n : ℕ, 2 * B * (1 / 2) ^ n * f n y,
    hp.add (continuous_tsum (fun n => (f n).continuous.const_mul _) hsum hle), fun y hy => ?_,
    fun y hy => ⟨add_pos_of_pos_of_nonneg (hp1 y hy) (tsum_nonneg (hnn y)), fun t ht => ?_⟩⟩
  · have : ∀ n, f n y = 0 := fun n => hf0 n hy
    simp [hp0 y hy, this]
  · rcases le_or_gt t 0 with ht0 | ht0
    · exact ht0.trans_lt (add_pos_of_pos_of_nonneg (hp1 y hy) (tsum_nonneg (hnn y)))
    obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near_of_lt_one (x := t / B) (y := (1 / 2 : ℝ))
      (div_pos ht0 hB0) ((div_le_one hB0).2 (hB _ ht)) (by norm_num) (by norm_num)
    have hmem : y ∈ A (n + 1) := ⟨(y, t), ⟨ht, by
      rw [lt_div_iff₀ hB0] at hn1
      show B * (1 / 2) ^ (n + 1) ≤ t
      linarith⟩, rfl⟩
    have h1 : f (n + 1) y = 1 := hf1 (n + 1) hmem
    have h2 := (hsy y).le_tsum (n + 1) fun m _ => hnn y m
    rw [h1, mul_one, pow_succ] at h2
    rw [div_le_iff₀ hB0] at hn2
    linarith [hp1 y hy]

/-- **A function between two compact sets.** If `K` is below `M` off the closed set `C`, and over
`C` they are not above and not below the zero level, then a continuous function which is zero on
`C` passes between them. -/
theorem exists_separating (hC : IsClosed C) {K M : Set (Y × ℝ)} (hK : IsCompact K)
    (hM : IsCompact M) (hKC : ∀ y ∈ C, ∀ t, (y, t) ∈ K → t ≤ 0)
    (hMC : ∀ y ∈ C, ∀ t, (y, t) ∈ M → 0 ≤ t)
    (hKM : ∀ y ∉ C, ∀ s t, (y, s) ∈ K → (y, t) ∈ M → s < t) :
    ∃ f : Y → ℝ, Continuous f ∧ (∀ y ∈ C, f y = 0) ∧
      ∀ y ∉ C, (∀ t, (y, t) ∈ K → t < f y) ∧ ∀ t, (y, t) ∈ M → f y < t := by
  obtain ⟨ω, hω, hω0, hω1⟩ := exists_majorant hC
    (hK.union (hM.image (f := fun p : Y × ℝ => (p.1, -p.2)) (by fun_prop)))
    (by
      rintro y hy t (ht | ⟨⟨y', s⟩, hs, he⟩)
      · exact hKC y hy t ht
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 he
        exact neg_nonpos.2 (hMC _ hy s hs))
  have hKω : ∀ y ∉ C, ∀ t, (y, t) ∈ K → t < ω y := fun y hy t ht => (hω1 y hy).2 t (Or.inl ht)
  have hMω : ∀ y ∉ C, ∀ t, (y, t) ∈ M → -ω y < t := fun y hy t ht => by
    linarith [(hω1 y hy).2 (-t) (Or.inr ⟨(y, t), ht, rfl⟩)]
  -- the admissible values off `C`
  let T : (Cᶜ : Set Y) → Set ℝ := fun y => {g | (∀ t, ((y : Y), t) ∈ K → t < g) ∧
    (∀ t, ((y : Y), t) ∈ M → g < t) ∧ -ω y < g ∧ g < ω y}
  have hT : ∀ y, Convex ℝ (T y) := fun y => OrdConnected.convex ⟨fun g hg g' hg' x hx =>
    ⟨fun t ht => (hg.1 t ht).trans_le hx.1, fun t ht => hx.2.trans_lt (hg'.2.1 t ht),
      hg.2.2.1.trans_le hx.1, hx.2.trans_lt hg'.2.2.2⟩⟩
  have hfib : ∀ {N : Set (Y × ℝ)}, IsCompact N → ∀ y : Y, IsCompact {t | (y, t) ∈ N} :=
    fun {N} hN y => by
      have h := (hN.inter_right (isClosed_eq continuous_fst (continuous_const (y := y)))).image
        continuous_snd
      convert h using 1
      ext t
      exact ⟨fun ht => ⟨(y, t), ⟨ht, rfl⟩, rfl⟩, fun ⟨p, ⟨hp, hpy⟩, hpt⟩ => by
        rwa [show p = (y, t) from Prod.ext hpy hpt] at hp⟩
  -- a constant is admissible near a point
  have hloc : ∀ y : (Cᶜ : Set Y), ∃ c : ℝ, ∀ᶠ z in 𝓝 y, c ∈ T z := fun y => by
    have hy : (y : Y) ∉ C := y.2
    obtain ⟨a, ha, ha'⟩ := ((hfib hK y).union (isCompact_singleton (x := -ω y))).exists_isGreatest
      ⟨_, Or.inr rfl⟩
    obtain ⟨b, hb, hb'⟩ := ((hfib hM y).union (isCompact_singleton (x := ω y))).exists_isLeast
      ⟨_, Or.inr rfl⟩
    have hab : a < b := by
      rcases ha with ha | rfl <;> rcases hb with hb | rfl
      · exact hKM y hy a b ha hb
      · exact hKω y hy a ha
      · exact hMω y hy b hb
      · linarith [(hω1 y hy).1]
    have hval : Continuous fun z : (Cᶜ : Set Y) => (z : Y) := continuous_subtype_val
    refine ⟨(a + b) / 2, ?_⟩
    have h1 : ∀ᶠ z : (Cᶜ : Set Y) in 𝓝 y, ∀ t, ((z : Y), t) ∈ K → t < (a + b) / 2 := by
      have hcl : IsClosed (Prod.fst '' (K ∩ {p | (a + b) / 2 ≤ p.2})) :=
        ((hK.inter_right (isClosed_le continuous_const continuous_snd)).image
          continuous_fst).isClosed
      refine (hval.continuousAt.eventually (hcl.isOpen_compl.mem_nhds fun ⟨p, hp, he⟩ => ?_)).mono
        fun z hz t ht => ?_
      · by_contra hn
        exact hz ⟨(z, t), ⟨ht, not_lt.1 hn⟩, rfl⟩
      · have hm : ((y : Y), p.2) ∈ K := by convert hp.1 using 1; exact Prod.ext he.symm rfl
        have h1 : p.2 ≤ a := ha' (Or.inl hm)
        have h2 : (a + b) / 2 ≤ p.2 := hp.2
        linarith
    have h2 : ∀ᶠ z : (Cᶜ : Set Y) in 𝓝 y, ∀ t, ((z : Y), t) ∈ M → (a + b) / 2 < t := by
      have hcl : IsClosed (Prod.fst '' (M ∩ {p | p.2 ≤ (a + b) / 2})) :=
        ((hM.inter_right (isClosed_le continuous_snd continuous_const)).image
          continuous_fst).isClosed
      refine (hval.continuousAt.eventually (hcl.isOpen_compl.mem_nhds fun ⟨p, hp, he⟩ => ?_)).mono
        fun z hz t ht => ?_
      · by_contra hn
        exact hz ⟨(z, t), ⟨ht, not_lt.1 hn⟩, rfl⟩
      · have hm : ((y : Y), p.2) ∈ M := by convert hp.1 using 1; exact Prod.ext he.symm rfl
        have h1 : b ≤ p.2 := hb' (Or.inl hm)
        have h2 : p.2 ≤ (a + b) / 2 := hp.2
        linarith
    have h3 : ∀ᶠ z : (Cᶜ : Set Y) in 𝓝 y, -ω z < (a + b) / 2 ∧ (a + b) / 2 < ω z := by
      have h4 : -ω y ≤ a := ha' (Or.inr rfl)
      have h5 : b ≤ ω y := hb' (Or.inr rfl)
      exact ((hω.comp hval).neg.continuousAt.eventually_lt continuousAt_const (by
        show -ω y < _; linarith)).and (continuousAt_const.eventually_lt
          (hω.comp hval).continuousAt (by show _ < ω y; linarith))
    filter_upwards [h1, h2, h3] with z z1 z2 z3
    exact ⟨z1, z2, z3⟩
  obtain ⟨g, hg⟩ := exists_continuous_forall_mem_convex_of_local_const hT hloc
  classical
  let f : Y → ℝ := fun y => if hy : y ∈ C then 0 else g ⟨y, hy⟩
  have hf0 : ∀ y ∈ C, f y = 0 := fun y hy => dif_pos hy
  have hf1 : ∀ (y) (hy : y ∉ C), f y = g ⟨y, hy⟩ := fun y hy => dif_neg hy
  refine ⟨f, continuous_iff_continuousAt.2 fun y => ?_, hf0, fun y hy => ?_⟩
  · by_cases hy : y ∈ C
    · rw [ContinuousAt, hf0 y hy]
      have h0 : Tendsto ω (𝓝 y) (𝓝 0) := hω0 y hy ▸ hω.tendsto y
      refine squeeze_zero_norm (fun z => ?_) h0
      by_cases hz : z ∈ C
      · simp [hf0 z hz, hω0 z hz]
      · rw [hf1 z hz, Real.norm_eq_abs, abs_le]
        exact ⟨(hg ⟨z, hz⟩).2.2.1.le, (hg ⟨z, hz⟩).2.2.2.le⟩
    · refine (hC.isOpen_compl.isOpenEmbedding_subtypeVal.continuousAt_iff (g := f)
        (x := (⟨y, hy⟩ : (Cᶜ : Set Y)))).1 (g.continuous.continuousAt.congr
          (Eventually.of_forall fun z => (hf1 z z.2).symm))
  · rw [hf1 y hy]
    exact ⟨(hg ⟨y, hy⟩).1, (hg ⟨y, hy⟩).2.1⟩

end StatementNotions.StateSurfaceGuts
