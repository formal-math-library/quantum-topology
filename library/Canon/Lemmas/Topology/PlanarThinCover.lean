/-
Covers of locally planar compact spaces without four common points.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Topology.PartitionOfUnity
import Mathlib.Topology.TietzeExtension

/-!
# Covers without four common points

A compact Hausdorff space in which every point has a compact neighbourhood that goes injectively
into the plane has covering dimension at most two.  A partition of unity is moved, one planar
piece after another, so that no four of its members agree at a point: on a piece they are replaced
by smooth functions of two variables plus generic constants.  The places where a member is
greatest are then closed sets without four common points, and slightly larger open sets still
have none.

## Main result

* `exists_refinement_without_four_common_points`
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace PlanarThinCover

variable {B : Type*} [TopologicalSpace B] {n : ℕ}

/-- How far from equal the members of a quadruple are at a point. -/
def spread (ψ : Fin n → B → ℝ) (q : Fin 4 ↪ Fin n) (x : B) : ℝ :=
  ∑ i : Fin 3, |ψ (q i.succ) x - ψ (q 0) x|

theorem continuous_spread {ψ : Fin n → C(B, ℝ)} (q : Fin 4 ↪ Fin n) :
    Continuous (spread (fun a => ψ a) q) :=
  continuous_finsetSum _ fun _ _ => ((ψ _).continuous.sub (ψ _).continuous).abs

omit [TopologicalSpace B] in
/-- Four members within `δ` of each other have spread at most `3 δ`. -/
theorem spread_le {ψ : Fin n → B → ℝ} {q : Fin 4 ↪ Fin n} {x : B} {δ : ℝ}
    (h : ∀ i j, ψ (q i) x ≤ ψ (q j) x + δ) : spread ψ q x ≤ 3 * δ := by
  refine (Finset.sum_le_card_nsmul _ _ δ fun i _ => abs_sub_le_iff.2
    ⟨by linarith [h i.succ 0], by linarith [h 0 i.succ]⟩).trans (by simp)

omit [TopologicalSpace B] in
/-- Changing the members by at most `η` changes the spread by at most `6 η`. -/
theorem spread_le_add {ψ φ : Fin n → B → ℝ} {q : Fin 4 ↪ Fin n} {x : B} {η : ℝ}
    (h : ∀ a, |ψ a x - φ a x| ≤ η) : spread φ q x ≤ spread ψ q x + 6 * η := by
  have : ∀ i : Fin 3, |φ (q i.succ) x - φ (q 0) x| ≤ |ψ (q i.succ) x - ψ (q 0) x| + 2 * η :=
    fun i => by
      have h1 := abs_sub_le_iff.1 (h (q i.succ))
      have h2 := abs_sub_le_iff.1 (h (q 0))
      rw [abs_le]
      constructor <;>
        linarith [le_abs_self (ψ (q i.succ) x - ψ (q 0) x),
          neg_abs_le (ψ (q i.succ) x - ψ (q 0) x)]
  refine (Finset.sum_le_sum fun i _ => this i).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib]
  simp [spread]
  ring

/-- No four members agree anywhere on the set. -/
def IsGood (ψ : Fin n → C(B, ℝ)) (S : Set B) : Prop :=
  ∀ x ∈ S, ∀ q : Fin 4 ↪ Fin n, 0 < spread (fun a => ψ a) q x

theorem eventually_margin {ψ : Fin n → C(B, ℝ)} {L : Set B} (hL : IsCompact L)
    (h : IsGood ψ L) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ q, ∀ x ∈ L, 6 * δ < spread (fun a => ψ a) q x := by
  refine eventually_all.2 fun q => ?_
  obtain ⟨a, ha, hle⟩ :=
    hL.exists_forall_le' (continuous_spread (ψ := ψ) q).continuousOn fun x hx => h x hx q
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show 0 < a / 6 by linarith))]
    with δ hδ x hx
  linarith [hle x hx, mem_Iio.1 hδ]

/-- Constants which added to smooth functions of two variables prevent four of them from agreeing
on a compact set are dense. -/
theorem dense_constants {g : Fin n → ℂ → ℝ} (hg : ∀ a, ContDiff ℝ 1 (g a)) {C : Set ℂ}
    (hC : IsCompact C) :
    Dense {v : Fin n → ℝ | ∀ q : Fin 4 ↪ Fin n, ∀ z ∈ C,
      ∃ i : Fin 3, g (q i.succ) z + v (q i.succ) ≠ g (q 0) z + v (q 0)} := by
  let L : (Fin 4 ↪ Fin n) → (Fin n → ℝ) →L[ℝ] Fin 3 → ℝ := fun q => ContinuousLinearMap.pi fun i =>
    (ContinuousLinearMap.proj (q i.succ) : (Fin n → ℝ) →L[ℝ] ℝ) - ContinuousLinearMap.proj (q 0)
  let G : (Fin 4 ↪ Fin n) → ℂ → Fin 3 → ℝ := fun q z i => g (q 0) z - g (q i.succ) z
  have hGs : ∀ q, ContDiff ℝ 1 (G q) := fun q => contDiff_pi.2 fun i => (hg _).sub (hg _)
  refine (dense_iInter_of_isOpen (f := fun q => (L q ⁻¹' (G q '' C))ᶜ) (fun q =>
    ((hC.image (hGs q).continuous).isClosed.preimage (L q).continuous).isOpen_compl)
    fun q => ?_).mono ?_
  · have hL : Function.Surjective (L q) := fun w => ⟨Function.extend q (Fin.cons 0 w) 0,
      funext fun i => by simp [L, q.injective.extend_apply]⟩
    rw [← preimage_compl]
    refine Dense.preimage ?_ ((L q).isOpenMap hL)
    exact ((hGs q).dense_compl_range_of_finrank_lt_finrank (by simp)).mono
      (compl_subset_compl.2 (image_subset_range _ _))
  · intro v hv q z hz
    by_contra! h
    refine mem_iInter.1 hv q ⟨z, hz, funext fun i => ?_⟩
    simp only [G, L, ContinuousLinearMap.pi_apply, _root_.sub_apply,
      ContinuousLinearMap.proj_apply]
    linarith [h i]

/-- A continuous function on a compact plane set is close to a smooth one. -/
theorem exists_smooth_near {K : Type*} [TopologicalSpace K] [CompactSpace K] {c : C(K, ℂ)}
    (hc : Function.Injective c) (f : C(K, ℝ)) {η : ℝ} (hη : 0 < η) :
    ∃ g : ℂ → ℝ, ContDiff ℝ 1 g ∧ ∀ x, |g (c x) - f x| < η := by
  let A : Subalgebra ℝ C(K, ℝ) :=
    { carrier := {h | ∃ g : ℂ → ℝ, ContDiff ℝ 1 g ∧ ∀ x, g (c x) = h x}
      mul_mem' := by
        rintro a b ⟨g, hg, hga⟩ ⟨g', hg', hgb⟩
        exact ⟨g * g', hg.mul hg', fun x => by simp [hga, hgb]⟩
      add_mem' := by
        rintro a b ⟨g, hg, hga⟩ ⟨g', hg', hgb⟩
        exact ⟨g + g', hg.add hg', fun x => by simp [hga, hgb]⟩
      algebraMap_mem' := fun r => ⟨fun _ => r, contDiff_const, fun x => by simp⟩ }
  have hA : A.SeparatesPoints := fun x y hxy => by
    rcases em ((c x).re = (c y).re) with h | h
    · refine ⟨_, ⟨⟨fun x => (c x).im, by fun_prop⟩,
        ⟨Complex.im, Complex.imCLM.contDiff, fun _ => rfl⟩, rfl⟩, fun he => ?_⟩
      exact hxy (hc (Complex.ext h he))
    · exact ⟨_, ⟨⟨fun x => (c x).re, by fun_prop⟩,
        ⟨Complex.re, Complex.reCLM.contDiff, fun _ => rfl⟩, rfl⟩, h⟩
  obtain ⟨⟨h, g, hg, hgh⟩, hnear⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints A hA f f.continuous
      η hη
  exact ⟨g, hg, fun x => by simpa [hgh] using hnear x⟩

variable [T2Space B] [CompactSpace B]

/-- The members are moved a little so that none four agree on one more planar piece. -/
theorem exists_isGood_union {L K : Set B} (hL : IsCompact L) (hK : IsCompact K) {c : C(K, ℂ)}
    (hc : Function.Injective c) {ψ : Fin n → C(B, ℝ)} (hψ : IsGood ψ L) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ' : Fin n → C(B, ℝ), IsGood ψ' (L ∪ K) ∧ ∀ a x, |ψ' a x - ψ a x| ≤ ε := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  obtain ⟨η, hη0, hηm, hηε⟩ : ∃ η : ℝ, 0 < η ∧
      (∀ q, ∀ x ∈ L, 6 * η < spread (fun a => ψ a) q x) ∧ η ≤ ε :=
    (eventually_mem_nhdsWithin.and ((eventually_margin hL hψ).and
      (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hε)))).exists
  choose g hg hgψ using fun a =>
    exists_smooth_near hc ((ψ a).restrict K) (half_pos hη0)
  obtain ⟨v, hv, hvη⟩ := Metric.mem_closure_iff.1
    (dense_constants hg (isCompact_range c.continuous) (0 : Fin n → ℝ)) _ (half_pos hη0)
  let d : Fin n → BoundedContinuousFunction K ℝ := fun a =>
    BoundedContinuousFunction.mkOfCompact
      ⟨fun x => g a (c x) + v a - ψ a x,
        (((hg a).continuous.comp c.continuous).add continuous_const).sub
          ((ψ a).continuous.comp continuous_subtype_val)⟩
  choose e henorm he using fun a =>
    (d a).exists_extension_norm_eq_of_isClosedEmbedding hK.isClosed.isClosedEmbedding_subtypeVal
  have hsmall : ∀ a x, |e a x| ≤ η := fun a x => by
    rw [← Real.norm_eq_abs]
    refine ((e a).norm_coe_le_norm x).trans ((henorm a).le.trans
      (BoundedContinuousFunction.norm_le hη0.le |>.2 fun y => ?_))
    have h1 := abs_lt.1 (hgψ a y)
    have h2 : |v a| < η / 2 := by
      have := (dist_le_pi_dist 0 v a).trans_lt hvη
      simpa [Real.dist_eq] using this
    simp only [ContinuousMap.restrict_apply] at h1
    simp only [d, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk,
      Real.norm_eq_abs, abs_le]
    constructor <;> linarith [(abs_lt.1 h2).1, (abs_lt.1 h2).2]
  refine ⟨fun a => ψ a + (e a).toContinuousMap, fun x hx q => ?_, fun a x => by
    simpa using (hsmall a x).trans hηε⟩
  rcases hx with hx | hx
  · have := spread_le_add (ψ := fun a => ψ a + (e a).toContinuousMap)
      (φ := fun a => (ψ a : B → ℝ)) (q := q) (x := x) (η := η) fun a => by simpa using hsmall a x
    linarith [hηm q x hx]
  · obtain ⟨i, hi⟩ := hv q (c ⟨x, hx⟩) ⟨_, rfl⟩
    refine Finset.sum_pos' (fun _ _ => abs_nonneg _) ⟨i, Finset.mem_univ i, abs_pos.2 ?_⟩
    have hex : ∀ a, ψ a x + e a x = g a (c ⟨x, hx⟩) + v a := fun a => by
      have := congrFun (he a) ⟨x, hx⟩
      simp only [Function.comp_apply, d, BoundedContinuousFunction.mkOfCompact_apply,
        ContinuousMap.coe_mk] at this
      linarith
    simpa [sub_ne_zero, hex] using hi

/-- The members are moved a little so that none four agree anywhere. -/
theorem exists_isGood (hloc : ∀ b : B, ∃ K ∈ 𝓝 b, IsCompact K ∧ ∃ c : C(K, ℂ),
    Function.Injective c) (φ : Fin n → C(B, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : Fin n → C(B, ℝ), IsGood ψ univ ∧ ∀ a x, |ψ a x - φ a x| ≤ ε := by
  classical
  choose K hK hKc c hc using hloc
  obtain ⟨s, hs⟩ := CompactSpace.elim_nhds_subcover K hK
  suffices ∀ (t : Finset B) (ε : ℝ), 0 < ε → ∃ ψ : Fin n → C(B, ℝ), IsGood ψ (⋃ b ∈ t, K b) ∧
      ∀ a x, |ψ a x - φ a x| ≤ ε by
    obtain ⟨ψ, hψ, hclose⟩ := this s ε hε
    exact ⟨ψ, fun x _ => hψ x (hs.ge (mem_univ x)), hclose⟩
  intro t
  induction t using Finset.induction_on with
  | empty => exact fun ε hε => ⟨φ, by simp [IsGood], fun a x => by simpa using hε.le⟩
  | insert b t hb IH =>
    intro ε hε
    obtain ⟨ψ, hψ, hclose⟩ := IH (ε / 2) (half_pos hε)
    obtain ⟨ψ', hψ', hclose'⟩ := exists_isGood_union (t.isCompact_biUnion fun b _ => hKc b)
      (hKc b) (hc b) hψ (half_pos hε)
    refine ⟨ψ', ?_, fun a x => ?_⟩
    · rw [Finset.set_biUnion_insert, union_comm]
      exact hψ'
    · linarith [abs_sub_le (ψ' a x) (ψ a x) (φ a x), hclose' a x, hclose a x]

end PlanarThinCover

open PlanarThinCover in
/-- **A locally planar compact space has covers without four common points.**  Every open cover
of a compact Hausdorff space each point of which has a compact neighbourhood that goes injectively
into the plane has a finite open refinement in which no four members have a common point. -/
theorem exists_refinement_without_four_common_points {B : Type*} [TopologicalSpace B] [T2Space B]
    [CompactSpace B] (hloc : ∀ b : B, ∃ K ∈ 𝓝 b, IsCompact K ∧ ∃ c : C(K, ℂ), Function.Injective c)
    {κ : Type*} (W : κ → Set B) (hW : ∀ k, IsOpen (W k)) (hcov : ⋃ k, W k = univ) :
    ∃ (n : ℕ) (U : Fin n → Set B), (∀ a, IsOpen (U a)) ∧ (∀ x, ∃ a, x ∈ U a) ∧
      (∀ a, ∃ k, U a ⊆ W k) ∧
      ∀ a b c d, b < a → c < b → d < c → U a ∩ U b ∩ U c ∩ U d = ∅ := by
  classical
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover W hW hcov.ge
  set n := t.card
  let k : Fin n → κ := fun a => (t.equivFin.symm a : κ)
  rcases isEmpty_or_nonempty B with hB | hB
  · exact ⟨0, fun a => a.elim0, fun a => a.elim0, fun x => isEmptyElim x, fun a => a.elim0,
      fun a => a.elim0⟩
  obtain ⟨f, hf⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ (fun a => W (k a))
    (fun a => hW _) fun x hx => by
      obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 (ht hx)
      exact mem_iUnion.2 ⟨t.equivFin ⟨j, hj⟩, by simpa [k] using hxj⟩
  have hn : 0 < n := by
    obtain ⟨x⟩ := hB
    obtain ⟨j, hj, -⟩ := mem_iUnion₂.1 (ht (mem_univ x))
    exact Finset.card_pos.2 ⟨j, hj⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  obtain ⟨ψ, hψ, hclose⟩ := exists_isGood hloc (fun a => f a) (show 0 < 1 / (4 * (n : ℝ)) by
    positivity)
  obtain ⟨δ, hδ, hmargin⟩ :=
    (eventually_mem_nhdsWithin.and (eventually_margin isCompact_univ hψ)).exists
  refine ⟨n, fun a => W (k a) ∩ {x | ∀ b, ψ b x < ψ a x + δ}, fun a => (hW _).inter ?_,
    fun x => ?_, fun a => ⟨k a, inter_subset_left⟩, fun a b c d hba hcb hdc => ?_⟩
  · simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun b =>
      isOpen_lt (ψ b).continuous ((ψ a).continuous.add continuous_const)
  · obtain ⟨a, -, ha⟩ := Finset.univ.exists_max_image (fun a => ψ a x) Finset.univ_nonempty
    refine ⟨a, ?_, fun b => by linarith [ha b (Finset.mem_univ b), mem_Ioi.1 hδ]⟩
    obtain ⟨b, hb⟩ : ∃ b, 1 / (n : ℝ) ≤ f b x := by
      by_contra! h
      have := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun b _ => h b
      rw [← finsum_eq_sum_of_fintype, f.sum_eq_one (mem_univ x)] at this
      simp [hn'.ne'] at this
    have hpos : 0 < f a x := by
      have h1 := abs_le.1 (hclose a x)
      have h2 := abs_le.1 (hclose b x)
      have h3 : 1 / (4 * (n : ℝ)) = 1 / (n : ℝ) / 4 := by ring
      have h4 : 0 < 1 / (n : ℝ) := by positivity
      linarith [ha b (Finset.mem_univ b)]
    exact hf a (subset_tsupport _ hpos.ne')
  · refine eq_empty_of_forall_notMem fun x ⟨⟨⟨⟨_, ha⟩, ⟨_, hb⟩⟩, ⟨_, hc⟩⟩, ⟨_, hd⟩⟩ => ?_
    let q : Fin 4 ↪ Fin n := ⟨![a, b, c, d], StrictAnti.injective
      (Fin.strictAnti_iff_succ_lt.2 fun i => by fin_cases i <;> simpa)⟩
    have h : ∀ i j, ψ (q i) x ≤ ψ (q j) x + δ := fun i j => by
      fin_cases j
      exacts [(ha _).le, (hb _).le, (hc _).le, (hd _).le]
    have := spread_le (ψ := fun a => (ψ a : B → ℝ)) h
    linarith [hmargin q x (mem_univ x), mem_Ioi.1 hδ]

end
