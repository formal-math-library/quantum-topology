/-
Moving and joining closed transversals of foliations of codimension one.
-/
import Canon.Topology.Pseudogroup.Taut
import Canon.Lemmas.Topology.Pseudogroup.Leaves
import Canon.Lemmas.Topology.Pseudogroup.RootFoliation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Order.Monotone.Union
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.Order.IntermediateValue

/-!
# Moving and joining closed transversals

* `Topology.Pseudogroup.transverseAt_of_chart`: a curve that crosses the plaques of one chart
  monotonically crosses those of every chart monotonically.
* `Topology.Pseudogroup.IsClosedTransversal.exists_through`: a closed transversal can be moved,
  each point within its leaf, through any point of a leaf that it meets.
* `Topology.Pseudogroup.IsClosedTransversal.exists_join`: two closed transversals through one
  point join to one that meets every leaf met by either.
* `Topology.Pseudogroup.exists_transversal_all_leaves`: on a compact connected space, if every
  leaf meets a closed transversal then one closed transversal meets every leaf.
-/

namespace Topology.Pseudogroup

open Set Filter
open scoped _root_.Topology

variable {n : ℕ} {M : Type*} [TopologicalSpace M] {F : CodimensionFoliation n 1 M}

/-- Between two charts, the transverse coordinate changes near each common point by a
homeomorphism between open subsets of the line. -/
theorem eventually_snd_transition {φ ψ : OpenPartialHomeomorph M
      (EuclideanSpace ℝ (Fin (n - 1)) × EuclideanSpace ℝ (Fin 1))}
    (hφ : φ ∈ F.charts) (hψ : ψ ∈ F.charts) {x : M} (hxφ : x ∈ φ.source) (hxψ : x ∈ ψ.source) :
    ∃ g : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)),
      (φ x).2 ∈ g.source ∧ ∀ᶠ w in 𝓝 x, (ψ w).2 = g (φ w).2 := by
  obtain ⟨g, -, hg, he⟩ := F.symm_trans_mem hφ hψ (φ x)
    ⟨φ.map_source hxφ, show φ.symm (φ x) ∈ ψ.source by rw [φ.left_inv hxφ]; exact hxψ⟩
  refine ⟨g, hg, ?_⟩
  filter_upwards [(φ.continuousAt hxφ).eventually he, φ.open_source.mem_nhds hxφ] with w hw hw'
  rwa [OpenPartialHomeomorph.coe_trans, Function.comp_apply, φ.left_inv hw'] at hw

/-- A curve that crosses the plaques of one chart in a strictly monotone way near a parameter
does so in every chart. -/
theorem transverseAt_of_chart {γ : ℝ → M} {t : ℝ} (hγ : ContinuousAt γ t)
    {φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (n - 1)) × EuclideanSpace ℝ (Fin 1))}
    (hφ : φ ∈ F.charts) (ht : γ t ∈ φ.source)
    (hm : ∃ δ > 0, StrictMonoOn (fun s => (φ (γ s)).2 0) (Ioo (t - δ) (t + δ)) ∨
      StrictAntiOn (fun s => (φ (γ s)).2 0) (Ioo (t - δ) (t + δ))) :
    ∀ ψ ∈ F.charts, γ t ∈ ψ.source → ∃ δ > 0,
      StrictMonoOn (fun s => (ψ (γ s)).2 0) (Ioo (t - δ) (t + δ)) ∨
        StrictAntiOn (fun s => (ψ (γ s)).2 0) (Ioo (t - δ) (t + δ)) := by
  intro ψ hψ htψ
  obtain ⟨g, hg, he⟩ := eventually_snd_transition hφ hψ ht htψ
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
    (coordOne.continuous.continuousAt.preimage_mem_nhds (x := (φ (γ t)).2 0)
      (g.open_source.mem_nhds (by rwa [coordOne_apply_zero])))
  rw [Real.ball_eq_Ioo] at hball
  set c := (φ (γ t)).2 0
  have hcoord : Continuous fun y : EuclideanSpace ℝ (Fin 1) => y 0 := PiLp.continuous_apply 2 _ 0
  have hG : StrictMonoOn (fun y => g (coordOne y) 0) (Ioo (c - r) (c + r)) ∨
      StrictAntiOn (fun y => g (coordOne y) 0) (Ioo (c - r) (c + r)) :=
    ContinuousOn.strictMonoOn_of_injOn_Ioo (by linarith)
      (hcoord.comp_continuousOn (g.continuousOn.comp coordOne.continuous.continuousOn hball))
      fun a ha b hb hab => coordOne.injective (g.injOn (hball ha) (hball hb) (by
        rw [← coordOne_apply_zero (g (coordOne a)), ← coordOne_apply_zero (g (coordOne b))]
        exact congrArg coordOne hab))
  obtain ⟨δ₀, hδ₀, hm⟩ := hm
  have hev : ∀ᶠ s in 𝓝 t, (ψ (γ s)).2 0 = g (coordOne ((φ (γ s)).2 0)) 0 ∧
      (φ (γ s)).2 0 ∈ Ioo (c - r) (c + r) := by
    refine ((hγ.eventually he).mono fun s hs => ?_).and
      ((hcoord.continuousAt.comp (continuous_snd.continuousAt.comp
        ((φ.continuousAt ht).comp hγ))).eventually (Ioo_mem_nhds (by
          show c - r < c; linarith) (by show c < c + r; linarith)))
    rw [coordOne_apply_zero, hs]
  obtain ⟨δ₁, hδ₁, hb⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, ?_⟩
  have hI : ∀ s ∈ Ioo (t - min δ₀ δ₁) (t + min δ₀ δ₁), s ∈ Ioo (t - δ₀) (t + δ₀) ∧
      (ψ (γ s)).2 0 = g (coordOne ((φ (γ s)).2 0)) 0 ∧
        (φ (γ s)).2 0 ∈ Ioo (c - r) (c + r) := fun s hs => by
    refine ⟨⟨?_, ?_⟩, hb ?_⟩
    · linarith [hs.1, min_le_left δ₀ δ₁]
    · linarith [hs.2, min_le_left δ₀ δ₁]
    · rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hs.1, hs.2, min_le_right δ₀ δ₁]
  rcases hm with hm | hm <;> rcases hG with hG | hG
  · refine Or.inl fun a ha b hb hab => ?_
    simp only [(hI a ha).2.1, (hI b hb).2.1]
    exact hG (hI a ha).2.2 (hI b hb).2.2 (hm (hI a ha).1 (hI b hb).1 hab)
  · refine Or.inr fun a ha b hb hab => ?_
    simp only [(hI a ha).2.1, (hI b hb).2.1]
    exact hG (hI a ha).2.2 (hI b hb).2.2 (hm (hI a ha).1 (hI b hb).1 hab)
  · refine Or.inr fun a ha b hb hab => ?_
    simp only [(hI a ha).2.1, (hI b hb).2.1]
    exact hG (hI b hb).2.2 (hI a ha).2.2 (hm (hI a ha).1 (hI b hb).1 hab)
  · refine Or.inl fun a ha b hb hab => ?_
    simp only [(hI a ha).2.1, (hI b hb).2.1]
    exact hG (hI b hb).2.2 (hI a ha).2.2 (hm (hI a ha).1 (hI b hb).1 hab)

/-- Two points of a box in a chart with the same transverse coordinate lie on one leaf. -/
theorem mem_leaf_of_mem_box
    {φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (n - 1)) × EuclideanSpace ℝ (Fin 1))}
    (hφ : φ ∈ F.charts) {p : EuclideanSpace ℝ (Fin (n - 1)) × EuclideanSpace ℝ (Fin 1)} {r : ℝ}
    (hball : Metric.ball p r ⊆ φ.target) {v w : M} (hv : v ∈ φ.source) (hw : w ∈ φ.source)
    (hvb : φ v ∈ Metric.ball p r) (hwb : φ w ∈ Metric.ball p r) (he : (φ w).2 = (φ v).2) :
    w ∈ leaf F v := by
  refine Relation.EqvGen.rel _ _ ⟨φ, hφ, hv, ?_⟩
  have hseg : segment ℝ (φ v) (φ w) ⊆ Metric.ball p r :=
    (convex_ball p r).segment_subset hvb hwb
  have hpre : IsPreconnected (φ.symm '' segment ℝ (φ v) (φ w)) :=
    (convex_segment _ _).isPreconnected.image _
      (φ.continuousOn_symm.mono (hseg.trans hball))
  refine hpre.subset_connectedComponentIn ⟨φ v, left_mem_segment ℝ _ _, φ.left_inv hv⟩ ?_
    ⟨φ w, right_mem_segment ℝ _ _, φ.left_inv hw⟩
  rintro _ ⟨q, hq, rfl⟩
  refine ⟨φ.map_target (hball (hseg hq)), ?_⟩
  show (φ (φ.symm q)).2 = (φ v).2
  rw [φ.right_inv (hball (hseg hq))]
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hq
  rw [Prod.snd_add, Prod.smul_snd, Prod.smul_snd, he, ← add_smul, hab, one_smul]

/-- A continuous function of period one, at most one, equal to one at the given parameter and
positive only near its translates by integers. -/
theorem exists_periodic_bump (t₀ : ℝ) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2) :
    ∃ w : ℝ → ℝ, Continuous w ∧ Function.Periodic w 1 ∧ w t₀ = 1 ∧
      (∀ s, 0 ≤ w s ∧ w s ≤ 1) ∧
      ∀ s ∈ closure {s | w s ≠ 0}, ∃ k : ℤ, |s - t₀ - k| ≤ ε := by
  set c := Real.cos (2 * Real.pi * ε) with hc
  have hc1 : c < 1 := by
    rw [hc, ← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by nlinarith [Real.pi_pos]) (by positivity)
  refine ⟨fun s => max 0 ((Real.cos (2 * Real.pi * (s - t₀)) - c) / (1 - c)), by fun_prop,
    fun s => ?_, ?_, fun s => ⟨le_max_left _ _, max_le zero_le_one ?_⟩, fun s hs => ?_⟩
  · simp only
    rw [show 2 * Real.pi * (s + 1 - t₀) = 2 * Real.pi * (s - t₀) + 2 * Real.pi by ring,
      Real.cos_add_two_pi]
  · simp [div_self (sub_ne_zero.2 hc1.ne')]
  · rw [div_le_one (sub_pos.2 hc1)]
    linarith [Real.cos_le_one (2 * Real.pi * (s - t₀))]
  · have hclosed : IsClosed {s : ℝ | c ≤ Real.cos (2 * Real.pi * (s - t₀))} :=
      isClosed_le continuous_const (by fun_prop)
    have hsc : c ≤ Real.cos (2 * Real.pi * (s - t₀)) := by
      refine closure_minimal ?_ hclosed hs
      intro a ha
      by_contra hlt
      refine ha (max_eq_left (div_nonpos_of_nonpos_of_nonneg ?_ (sub_pos.2 hc1).le))
      simp only [mem_ofPred_eq, not_le] at hlt
      linarith
    refine ⟨round (s - t₀), ?_⟩
    by_contra hlt
    rw [not_le] at hlt
    have hb := abs_sub_round (s - t₀)
    have : Real.cos (2 * Real.pi * |s - t₀ - round (s - t₀)|) < c :=
      Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
        (by nlinarith [Real.pi_pos])
    rw [show 2 * Real.pi * |s - t₀ - round (s - t₀)| =
        |2 * Real.pi * (s - t₀) - round (s - t₀) * (2 * Real.pi)| by
          rw [← abs_of_pos Real.two_pi_pos, ← abs_mul, abs_of_pos Real.two_pi_pos]; ring_nf,
      Real.cos_abs, Real.cos_sub_int_mul_two_pi] at this
    linarith

/-- A closed transversal can be moved, each point within its leaf, to pass through a nearby point
of the plaque of one of its points. -/
theorem IsClosedTransversal.exists_slide {γ : ℝ → M} (hγ : IsClosedTransversal F γ)
    {φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (n - 1)) × EuclideanSpace ℝ (Fin 1))}
    (hφ : φ ∈ F.charts) {p : EuclideanSpace ℝ (Fin (n - 1)) × EuclideanSpace ℝ (Fin 1)} {r : ℝ}
    (hball : Metric.ball p r ⊆ φ.target) {t₀ : ℝ} {x : M} (ht : γ t₀ ∈ φ.source)
    (htb : φ (γ t₀) ∈ Metric.ball p r) (hx : x ∈ φ.source) (hxb : φ x ∈ Metric.ball p r)
    (he : (φ x).2 = (φ (γ t₀)).2) :
    ∃ γ', IsClosedTransversal F γ' ∧ γ' t₀ = x ∧ ∀ t, γ' t ∈ leaf F (γ t) := by
  set B := Metric.ball p r
  set W : Set ℝ := γ ⁻¹' (φ.source ∩ φ ⁻¹' B) with hWdef
  have hW : IsOpen W :=
    (φ.isOpen_inter_preimage Metric.isOpen_ball).preimage hγ.1
  obtain ⟨ε₀, hε₀, hεW⟩ := Metric.isOpen_iff.1 hW t₀ ⟨ht, htb⟩
  obtain ⟨w, hwc, hwp, hw0, hw01, hwsupp⟩ := exists_periodic_bump t₀
    (ε := min (ε₀ / 2) (1 / 4)) (lt_min (half_pos hε₀) (by norm_num))
    ((min_le_right _ _).trans_lt (by norm_num))
  have hsupp : closure {s | w s ≠ 0} ⊆ W := by
    intro s hs
    obtain ⟨k, hk⟩ := hwsupp s hs
    have hmem : s - k ∈ W := hεW (by
      rw [Metric.mem_ball, Real.dist_eq, sub_right_comm]
      exact hk.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hε₀)))
    have hper : γ (s - k) = γ s := by simpa using hγ.2.1.sub_int_mul_eq k (x := s)
    simpa [hWdef, hper] using hmem
  set q : ℝ → EuclideanSpace ℝ (Fin (n - 1)) × EuclideanSpace ℝ (Fin 1) :=
    fun s => ((1 - w s) • (φ (γ s)).1 + w s • (φ x).1, (φ (γ s)).2) with hq
  have hqB : ∀ s ∈ W, q s ∈ B := fun s hs => by
    have h1 : φ (γ s) ∈ Metric.ball p.1 r ×ˢ Metric.ball p.2 r := by
      rw [ball_prod_same]; exact hs.2
    have h2 : φ x ∈ Metric.ball p.1 r ×ˢ Metric.ball p.2 r := by
      rw [ball_prod_same]; exact hxb
    rw [show B = Metric.ball p.1 r ×ˢ Metric.ball p.2 r from (ball_prod_same p.1 p.2 r).symm]
    exact ⟨(convex_ball p.1 r) h1.1 h2.1 (sub_nonneg.2 (hw01 s).2) (hw01 s).1 (by ring), h1.2⟩
  classical
  set γ' : ℝ → M := fun s => if w s = 0 then γ s else φ.symm (q s) with hγ'
  have hW0 : ∀ s ∈ W, γ' s = φ.symm (q s) := fun s hs => by
    rw [hγ']
    simp only
    split_ifs with h
    · rw [hq]
      simp only [h, sub_zero, one_smul, zero_smul, add_zero]
      rw [Prod.mk.eta, φ.left_inv hs.1]
    · rfl
  have hout : ∀ s ∉ W, γ' =ᶠ[𝓝 s] γ := fun s hs => by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds fun h => hs (hsupp h)] with a ha
    have h0 : w a = 0 := by_contra fun h => ha (subset_closure h)
    rw [hγ']
    exact if_pos h0
  have hin : ∀ s ∈ W, γ' =ᶠ[𝓝 s] fun a => φ.symm (q a) := fun s hs =>
    Filter.eventually_of_mem (hW.mem_nhds hs) hW0
  have hcont : Continuous γ' := continuous_iff_continuousAt.2 fun s => by
    by_cases hs : s ∈ W
    · refine ContinuousAt.congr ?_ (hin s hs).symm
      have hφγ : ContinuousAt (fun a => φ (γ a)) s :=
        (φ.continuousAt hs.1).comp hγ.1.continuousAt
      have hqc : ContinuousAt q s :=
        (((continuousAt_const.sub hwc.continuousAt).smul
          (continuous_fst.continuousAt.comp hφγ)).add
            (hwc.continuousAt.smul continuousAt_const)).prodMk
          (continuous_snd.continuousAt.comp hφγ)
      exact (φ.continuousAt_symm (hball (hqB s hs))).comp hqc
    · exact hγ.1.continuousAt.congr (hout s hs).symm
  refine ⟨γ', ⟨hcont, fun s => ?_, fun s ψ hψ hsψ => ?_⟩, ?_, fun s => ?_⟩
  · simp only [hγ', hq, hwp s, hγ.2.1 s]
  · by_cases hs : s ∈ W
    · have hsφ : γ' s ∈ φ.source := hW0 s hs ▸ φ.map_target (hball (hqB s hs))
      refine transverseAt_of_chart hcont.continuousAt hφ hsφ ?_ ψ hψ hsψ
      obtain ⟨δ₀, hδ₀, hm⟩ := hγ.2.2 s φ hφ hs.1
      obtain ⟨δ₁, hδ₁, hW₁⟩ := Metric.isOpen_iff.1 hW s hs
      have hI : ∀ a ∈ Ioo (s - min δ₀ δ₁) (s + min δ₀ δ₁),
          a ∈ Ioo (s - δ₀) (s + δ₀) ∧ (φ (γ' a)).2 0 = (φ (γ a)).2 0 := fun a ha => by
        have haW : a ∈ W := hW₁ (by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          constructor <;> linarith [ha.1, ha.2, min_le_right δ₀ δ₁])
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · linarith [ha.1, min_le_left δ₀ δ₁]
        · linarith [ha.2, min_le_left δ₀ δ₁]
        · rw [hW0 a haW, φ.right_inv (hball (hqB a haW))]
      refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, hm.imp (fun hm a ha b hb hab => ?_)
        fun hm a ha b hb hab => ?_⟩
      · simp only [(hI a ha).2, (hI b hb).2]
        exact hm (hI a ha).1 (hI b hb).1 hab
      · simp only [(hI a ha).2, (hI b hb).2]
        exact hm (hI a ha).1 (hI b hb).1 hab
    · have he' := hout s hs
      obtain ⟨δ₀, hδ₀, hm⟩ := hγ.2.2 s ψ hψ (he'.self_of_nhds ▸ hsψ)
      obtain ⟨δ₁, hδ₁, he'⟩ := Metric.eventually_nhds_iff.1 he'
      have hI : ∀ a ∈ Ioo (s - min δ₀ δ₁) (s + min δ₀ δ₁),
          a ∈ Ioo (s - δ₀) (s + δ₀) ∧ γ' a = γ a := fun a ha => by
        refine ⟨⟨?_, ?_⟩, he' ?_⟩
        · linarith [ha.1, min_le_left δ₀ δ₁]
        · linarith [ha.2, min_le_left δ₀ δ₁]
        · rw [Real.dist_eq, abs_lt]
          constructor <;> linarith [ha.1, ha.2, min_le_right δ₀ δ₁]
      refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, hm.imp (fun hm a ha b hb hab => ?_)
        fun hm a ha b hb hab => ?_⟩
      · simp only [(hI a ha).2, (hI b hb).2]
        exact hm (hI a ha).1 (hI b hb).1 hab
      · simp only [(hI a ha).2, (hI b hb).2]
        exact hm (hI a ha).1 (hI b hb).1 hab
  · rw [hW0 t₀ ⟨ht, htb⟩, hq]
    simp only [hw0, sub_self, zero_smul, one_smul, zero_add, ← he]
    rw [Prod.mk.eta, φ.left_inv hx]
  · by_cases hs : s ∈ W
    · rw [hW0 s hs]
      refine mem_leaf_of_mem_box hφ hball hs.1 (φ.map_target (hball (hqB s hs))) hs.2 ?_ ?_
      · rw [φ.right_inv (hball (hqB s hs))]; exact hqB s hs
      · rw [φ.right_inv (hball (hqB s hs))]
    · rw [(hout s hs).self_of_nhds]
      exact mem_leaf_self F _

/-- A closed transversal can be moved, each point within its leaf, to pass through any point of a
leaf that it meets. -/
theorem IsClosedTransversal.exists_through {γ : ℝ → M} (hγ : IsClosedTransversal F γ) {t₀ : ℝ}
    {x : M} (hx : γ t₀ ∈ leaf F x) :
    ∃ γ', IsClosedTransversal F γ' ∧ (∃ t, γ' t = x) ∧ ∀ t, γ' t ∈ leaf F (γ t) := by
  let D : M → Prop := fun z =>
    ∃ γ', IsClosedTransversal F γ' ∧ (∃ t, γ' t = z) ∧ ∀ t, γ' t ∈ leaf F (γ t)
  have hstep : ∀ φ ∈ F.charts, ∀ z ∈ φ.source,
      ∀ᶠ w in 𝓝 z, (φ w).2 = (φ z).2 → D w = D z := by
    intro φ hφ z hz
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 φ.open_target (φ z) (φ.map_source hz)
    filter_upwards [φ.open_source.mem_nhds hz,
      (φ.continuousAt hz).eventually (Metric.ball_mem_nhds _ hr)] with w hw hwb heq
    have move : ∀ a b : M, a ∈ φ.source → b ∈ φ.source → φ a ∈ Metric.ball (φ z) r →
        φ b ∈ Metric.ball (φ z) r → (φ b).2 = (φ a).2 → D a → D b := by
      rintro _ b ha hb hab hbb he ⟨γ', hγ', ⟨t, rfl⟩, hl⟩
      obtain ⟨γ'', hγ'', htb, hl'⟩ := hγ'.exists_slide hφ hball ha hab hb hbb he
      exact ⟨γ'', hγ'', ⟨t, htb⟩, fun u => leaf_eq_of_mem (hl u) ▸ hl' u⟩
    exact propext ⟨move w z hw hz hwb (Metric.mem_ball_self hr) heq.symm,
      move z w hz hw (Metric.mem_ball_self hr) hwb heq⟩
  have h0 : D (γ t₀) := ⟨γ, hγ, ⟨t₀, rfl⟩, fun t => mem_leaf_self F _⟩
  rwa [eq_of_mem_leaf hstep hx] at h0

/-- Traversed with an affine change of parameter that keeps the period, a closed transversal is
a closed transversal. -/
theorem IsClosedTransversal.comp_affine {γ : ℝ → M} (hγ : IsClosedTransversal F γ) {a : ℝ}
    (ha : a = 1 ∨ a = -1) (b : ℝ) : IsClosedTransversal F fun s => γ (a * s + b) := by
  refine ⟨hγ.1.comp (by fun_prop), fun s => ?_, fun t φ hφ ht => ?_⟩
  · rcases ha with rfl | rfl
    · simp only [one_mul]
      rw [add_right_comm]
      exact hγ.2.1 _
    · show γ (-1 * (s + 1) + b) = γ (-1 * s + b)
      rw [show -1 * (s + 1) + b = -1 * s + b - 1 by ring]
      exact hγ.2.1.sub_eq _
  obtain ⟨δ, hδ, hm⟩ := hγ.2.2 (a * t + b) φ hφ ht
  refine ⟨δ, hδ, ?_⟩
  rcases ha with rfl | rfl
  · have hI : ∀ s ∈ Ioo (t - δ) (t + δ),
        1 * s + b ∈ Ioo (1 * t + b - δ) (1 * t + b + δ) := fun s hs => by
      constructor <;> linarith [hs.1, hs.2]
    exact hm.imp (fun hm u hu v hv huv => hm (hI u hu) (hI v hv) (by linarith))
      fun hm u hu v hv huv => hm (hI u hu) (hI v hv) (by linarith)
  · have hI : ∀ s ∈ Ioo (t - δ) (t + δ),
        -1 * s + b ∈ Ioo (-1 * t + b - δ) (-1 * t + b + δ) := fun s hs => by
      constructor <;> linarith [hs.1, hs.2]
    exact hm.symm.imp (fun hm u hu v hv huv => hm (hI v hv) (hI u hu) (by linarith))
      fun hm u hu v hv huv => hm (hI v hv) (hI u hu) (by linarith)

/-- Two closed transversals through one point that cross it in the same direction, in one
chart, join to a closed transversal that passes through all the points of both. -/
theorem IsClosedTransversal.exists_join_aux {γ₁ γ₂ : ℝ → M} (h₁ : IsClosedTransversal F γ₁)
    (h₂ : IsClosedTransversal F γ₂) (h0 : γ₁ 0 = γ₂ 0)
    {φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (n - 1)) × EuclideanSpace ℝ (Fin 1))}
    (hφ : φ ∈ F.charts) (hs : γ₁ 0 ∈ φ.source) {δ : ℝ} (hδ : 0 < δ)
    (hm : (StrictMonoOn (fun s => (φ (γ₁ s)).2 0) (Ioo (-δ) δ) ∧
        StrictMonoOn (fun s => (φ (γ₂ s)).2 0) (Ioo (-δ) δ)) ∨
      (StrictAntiOn (fun s => (φ (γ₁ s)).2 0) (Ioo (-δ) δ) ∧
        StrictAntiOn (fun s => (φ (γ₂ s)).2 0) (Ioo (-δ) δ))) :
    ∃ γ, IsClosedTransversal F γ ∧ range γ₁ ∪ range γ₂ ⊆ range γ := by
  classical
  set g : ℝ → M := fun u => if u ≤ 1 / 2 then γ₁ (2 * u) else γ₂ (2 * u - 1) with hg
  have e1 : γ₁ 1 = γ₁ 0 := by simpa using h₁.2.1 0
  have e2 : γ₂ 1 = γ₂ 0 := by simpa using h₂.2.1 0
  have hgc : Continuous g := Continuous.if_le (h₁.1.comp (by fun_prop)) (h₂.1.comp (by fun_prop))
    continuous_id continuous_const fun u hu => by
      norm_num [(hu : u = 1 / 2), e1, h0]
  have hg01 : g 0 = g 1 := by norm_num [hg, e2, h0]
  set γ : ℝ → M := g ∘ Int.fract with hγdef
  have hγc : Continuous γ := hgc.continuousOn.comp_fract'' hg01
  have hγp : Function.Periodic γ 1 := (Int.fract_periodic ℝ).comp g
  have hlow : ∀ (k : ℤ), ∀ u ∈ Icc (k : ℝ) (k + 1 / 2), γ u = γ₁ (2 * (u - k)) := fun k u hu => by
    have hf : Int.fract u = u - k := by
      rw [Int.fract_eq_iff]
      exact ⟨by linarith [hu.1], by linarith [hu.2], k, by ring⟩
    rw [hγdef, Function.comp_apply, hf, hg]
    exact if_pos (by linarith [hu.2])
  have hhigh : ∀ (k : ℤ), ∀ u ∈ Icc ((k : ℝ) + 1 / 2) (k + 1),
      γ u = γ₂ (2 * (u - k) - 1) := fun k u hu => by
    rcases eq_or_lt_of_le hu.1 with rfl | h
    · rw [hlow k _ ⟨by linarith, le_rfl⟩]
      norm_num [e1, h0]
    rcases eq_or_lt_of_le hu.2 with rfl | h'
    · rw [hlow (k + 1) _ ⟨by push_cast; linarith, by push_cast; linarith⟩]
      push_cast
      norm_num [e2, h0]
    have hf : Int.fract u = u - k := by
      rw [Int.fract_eq_iff]
      exact ⟨by linarith, by linarith, k, by ring⟩
    rw [hγdef, Function.comp_apply, hf, hg]
    exact if_neg (by linarith)
  refine ⟨γ, ⟨hγc, hγp, fun t ψ hψ htψ => ?_⟩, ?_⟩
  · obtain ⟨k, hk⟩ : ∃ k : ℤ, t ∈ Ico (k : ℝ) (k + 1) :=
      ⟨⌊t⌋, Int.floor_le t, Int.lt_floor_add_one t⟩
    have piece : ∀ (ρ : ℝ → M) (c a b : ℝ), IsClosedTransversal F ρ → t ∈ Ioo a b →
        (∀ u ∈ Icc a b, γ u = ρ (2 * u + c)) → ∃ δ > 0,
          StrictMonoOn (fun s => (ψ (γ s)).2 0) (Ioo (t - δ) (t + δ)) ∨
            StrictAntiOn (fun s => (ψ (γ s)).2 0) (Ioo (t - δ) (t + δ)) := by
      intro ρ c a b hρ htab heq
      obtain ⟨δ₀, hδ₀, hm⟩ := hρ.2.2 (2 * t + c) ψ hψ (heq t (Ioo_subset_Icc_self htab) ▸ htψ)
      set d := min (δ₀ / 2) (min (t - a) (b - t))
      have hd1 : d ≤ δ₀ / 2 := min_le_left _ _
      have hd2 : d ≤ t - a := (min_le_right _ _).trans (min_le_left _ _)
      have hd3 : d ≤ b - t := (min_le_right _ _).trans (min_le_right _ _)
      have hI : ∀ u ∈ Ioo (t - d) (t + d),
          2 * u + c ∈ Ioo (2 * t + c - δ₀) (2 * t + c + δ₀) ∧ γ u = ρ (2 * u + c) := fun u hu =>
        ⟨⟨by linarith [hu.1], by linarith [hu.2]⟩,
          heq u ⟨by linarith [hu.1], by linarith [hu.2]⟩⟩
      refine ⟨d, lt_min (half_pos hδ₀) (lt_min (by linarith [htab.1]) (by linarith [htab.2])),
        hm.imp (fun hm u hu v hv huv => ?_) fun hm u hu v hv huv => ?_⟩
      · simp only [(hI u hu).2, (hI v hv).2]
        exact hm (hI u hu).1 (hI v hv).1 (by linarith)
      · simp only [(hI u hu).2, (hI v hv).2]
        exact hm (hI u hu).1 (hI v hv).1 (by linarith)
    have junction : ∀ (ρ σ : ℝ → M) (a b : ℝ), γ t = γ₁ 0 → 0 < δ →
        (∀ u ∈ Icc (t - 1 / 2) t, γ u = ρ (2 * u + a)) →
        (∀ u ∈ Icc t (t + 1 / 2), γ u = σ (2 * u + b)) →
        ((StrictMonoOn (fun s => (φ (ρ s)).2 0) (Ioo (2 * t + a - δ) (2 * t + a + δ)) ∧
          StrictMonoOn (fun s => (φ (σ s)).2 0) (Ioo (2 * t + b - δ) (2 * t + b + δ))) ∨
        (StrictAntiOn (fun s => (φ (ρ s)).2 0) (Ioo (2 * t + a - δ) (2 * t + a + δ)) ∧
          StrictAntiOn (fun s => (φ (σ s)).2 0) (Ioo (2 * t + b - δ) (2 * t + b + δ)))) →
        ∃ δ > 0, StrictMonoOn (fun s => (ψ (γ s)).2 0) (Ioo (t - δ) (t + δ)) ∨
            StrictAntiOn (fun s => (ψ (γ s)).2 0) (Ioo (t - δ) (t + δ)) := by
      intro ρ σ a b hγt _ hρ hσ hm
      refine transverseAt_of_chart hγc.continuousAt hφ (by rw [hγt]; exact hs) ?_ ψ hψ htψ
      set d := min (δ / 2) (1 / 2)
      have hd : 0 < d := lt_min (half_pos hδ) (by norm_num)
      have hd1 : d ≤ δ / 2 := min_le_left _ _
      have hd2 : d ≤ 1 / 2 := min_le_right _ _
      have hl : ∀ u ∈ Ioc (t - d) t, 2 * u + a ∈ Ioo (2 * t + a - δ) (2 * t + a + δ) ∧
          γ u = ρ (2 * u + a) := fun u hu =>
        ⟨⟨by linarith [hu.1], by linarith [hu.2]⟩, hρ u ⟨by linarith [hu.1], hu.2⟩⟩
      have hr : ∀ u ∈ Ico t (t + d), 2 * u + b ∈ Ioo (2 * t + b - δ) (2 * t + b + δ) ∧
          γ u = σ (2 * u + b) := fun u hu =>
        ⟨⟨by linarith [hu.1], by linarith [hu.2]⟩, hσ u ⟨hu.1, by linarith [hu.2]⟩⟩
      refine ⟨d, hd, ?_⟩
      rw [← Ioc_union_Ico_eq_Ioo (show t - d < t by linarith) (show t < t + d by linarith)]
      have hgr : IsGreatest (Ioc (t - d) t) t :=
        ⟨right_mem_Ioc.2 (by linarith), fun _ h => h.2⟩
      have hle : IsLeast (Ico t (t + d)) t := ⟨left_mem_Ico.2 (by linarith), fun _ h => h.1⟩
      refine hm.imp (fun hm => StrictMonoOn.union ?_ ?_ hgr hle)
        fun hm => StrictAntiOn.union ?_ ?_ hgr hle
      all_goals intro u hu v hv huv
      · simp only [(hl u hu).2, (hl v hv).2]
        exact hm.1 (hl u hu).1 (hl v hv).1 (by linarith)
      · simp only [(hr u hu).2, (hr v hv).2]
        exact hm.2 (hr u hu).1 (hr v hv).1 (by linarith)
      · simp only [(hl u hu).2, (hl v hv).2]
        exact hm.1 (hl u hu).1 (hl v hv).1 (by linarith)
      · simp only [(hr u hu).2, (hr v hv).2]
        exact hm.2 (hr u hu).1 (hr v hv).1 (by linarith)
    rcases eq_or_lt_of_le hk.1 with htk | htk
    · subst htk
      refine junction γ₂ γ₁ (-2 * k + 1) (-2 * k) ?_ hδ ?_ ?_ ?_
      · rw [hlow k _ ⟨le_rfl, by linarith⟩]; simp
      · intro u hu
        rw [hhigh (k - 1) u ⟨by push_cast; linarith [hu.1], by push_cast; linarith [hu.2]⟩]
        congr 1; push_cast; ring
      · intro u hu
        rw [hlow k u ⟨hu.1, hu.2⟩]
        congr 1; ring
      · have h1 : ∀ (ρ : ℝ → M), IsClosedTransversal F ρ → ρ 1 = ρ 0 := fun ρ h => by
          simpa using h.2.1 0
        have hsh : ∀ (ρ : ℝ → M), IsClosedTransversal F ρ →
            (fun s => (φ (ρ s)).2 0) = fun s => (φ (ρ (s - 1))).2 0 := fun ρ h =>
          funext fun s => by rw [h.2.1.sub_eq]
        rw [show 2 * (k : ℝ) + (-2 * k + 1) = 1 by ring, show 2 * (k : ℝ) + -2 * k = 0 by ring,
          zero_sub, zero_add]
        refine hm.imp (fun hm => ⟨?_, hm.1⟩) fun hm => ⟨?_, hm.1⟩
        all_goals rw [hsh γ₂ h₂]; intro u hu v hv huv
        · exact hm.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
            ⟨by linarith [hv.1], by linarith [hv.2]⟩ (sub_lt_sub_right huv 1)
        · exact hm.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
            ⟨by linarith [hv.1], by linarith [hv.2]⟩ (sub_lt_sub_right huv 1)
    rcases lt_trichotomy t ((k : ℝ) + 1 / 2) with hlt | heq | hgt
    · exact piece γ₁ (-2 * k) k (k + 1 / 2) h₁ ⟨htk, hlt⟩ fun u hu => by
        rw [hlow k u hu]; congr 1; ring
    · subst heq
      refine junction γ₁ γ₂ (-2 * k) (-2 * k - 1) ?_ hδ ?_ ?_ ?_
      · rw [hlow k _ ⟨by linarith, le_rfl⟩]; norm_num [e1]
      · intro u hu
        rw [hlow k u ⟨by linarith [hu.1], hu.2⟩]
        congr 1; ring
      · intro u hu
        rw [hhigh k u ⟨hu.1, by linarith [hu.2]⟩]
        congr 1; ring
      · have hsh : (fun s => (φ (γ₁ s)).2 0) = fun s => (φ (γ₁ (s - 1))).2 0 :=
          funext fun s => by rw [h₁.2.1.sub_eq]
        rw [show 2 * ((k : ℝ) + 1 / 2) + -2 * k = 1 by ring,
          show 2 * ((k : ℝ) + 1 / 2) + (-2 * k - 1) = 0 by ring, zero_sub, zero_add]
        refine hm.imp (fun hm => ⟨?_, hm.2⟩) fun hm => ⟨?_, hm.2⟩
        all_goals rw [hsh]; intro u hu v hv huv
        · exact hm.1 ⟨by linarith [hu.1], by linarith [hu.2]⟩
            ⟨by linarith [hv.1], by linarith [hv.2]⟩ (sub_lt_sub_right huv 1)
        · exact hm.1 ⟨by linarith [hu.1], by linarith [hu.2]⟩
            ⟨by linarith [hv.1], by linarith [hv.2]⟩ (sub_lt_sub_right huv 1)
    · exact piece γ₂ (-2 * k - 1) (k + 1 / 2) (k + 1) h₂ ⟨hgt, hk.2⟩ fun u hu => by
        rw [hhigh k u hu]; congr 1; ring
  · rintro _ (⟨s, rfl⟩ | ⟨s, rfl⟩)
    · refine ⟨Int.fract s / 2, ?_⟩
      rw [hlow 0 _ ⟨by norm_num; linarith [Int.fract_nonneg s], by
        norm_num; linarith [(Int.fract_lt_one s).le]⟩]
      simp only [Int.cast_zero, sub_zero]
      rw [mul_div_cancel₀ _ two_ne_zero]
      rw [← Int.self_sub_floor]
      have := h₁.2.1.sub_int_mul_eq ⌊s⌋ (x := s)
      rwa [mul_one] at this
    · refine ⟨(Int.fract s + 1) / 2, ?_⟩
      rw [hhigh 0 _ ⟨by norm_num; linarith [Int.fract_nonneg s], by
        norm_num; linarith [(Int.fract_lt_one s).le]⟩]
      simp only [Int.cast_zero, sub_zero]
      rw [mul_div_cancel₀ _ two_ne_zero, add_sub_cancel_right]
      rw [← Int.self_sub_floor]
      have := h₂.2.1.sub_int_mul_eq ⌊s⌋ (x := s)
      rwa [mul_one] at this

/-- Two closed transversals through one point join to a closed transversal through all the
points of both, reversing one of them if need be. -/
theorem IsClosedTransversal.exists_join {γ₁ γ₂ : ℝ → M} (h₁ : IsClosedTransversal F γ₁)
    (h₂ : IsClosedTransversal F γ₂) (h : (range γ₁ ∩ range γ₂).Nonempty) :
    ∃ γ, IsClosedTransversal F γ ∧ range γ₁ ∪ range γ₂ ⊆ range γ := by
  obtain ⟨x, ⟨a, rfl⟩, b, hb⟩ := h
  set ρ₁ := fun s => γ₁ (1 * s + a) with hρ₁
  set ρ₂ := fun s => γ₂ (1 * s + b) with hρ₂
  have k₁ : IsClosedTransversal F ρ₁ := h₁.comp_affine (Or.inl rfl) a
  have k₂ : IsClosedTransversal F ρ₂ := h₂.comp_affine (Or.inl rfl) b
  have k₂' : IsClosedTransversal F fun s => ρ₂ (-1 * s + 0) := k₂.comp_affine (Or.inr rfl) 0
  have h0 : ρ₁ 0 = ρ₂ 0 := by simp [hρ₁, hρ₂, hb]
  obtain ⟨φ, hφ, hx⟩ := F.exists_mem_charts (ρ₁ 0)
  obtain ⟨d₁, hd₁, hm₁⟩ := k₁.2.2 0 φ hφ hx
  obtain ⟨d₂, hd₂, hm₂⟩ := k₂.2.2 0 φ hφ (h0 ▸ hx)
  simp only [zero_sub, zero_add] at hm₁ hm₂
  have hsub : ∀ d, min d₁ d₂ ≤ d → Ioo (-min d₁ d₂) (min d₁ d₂) ⊆ Ioo (-d) d := fun d hd =>
    Ioo_subset_Ioo (neg_le_neg hd) hd
  have hr : ∀ (ρ γ : ℝ → M) (c : ℝ), ρ = (fun s => γ (1 * s + c)) → range ρ = range γ :=
    fun ρ γ c he => by
      subst he
      exact Function.Surjective.range_comp (f := fun s : ℝ => 1 * s + c)
        (fun y => ⟨y - c, by ring⟩) γ
  have hr' : range (fun s => ρ₂ (-1 * s + 0)) = range ρ₂ :=
    Function.Surjective.range_comp (f := fun s : ℝ => -1 * s + 0) (fun y => ⟨-y, by ring⟩) ρ₂
  rw [← hr ρ₁ γ₁ a rfl, ← hr ρ₂ γ₂ b rfl]
  have hd : 0 < min d₁ d₂ := lt_min hd₁ hd₂
  have flip : ∀ u ∈ Ioo (-min d₁ d₂) (min d₁ d₂), -1 * u + 0 ∈ Ioo (-d₂) d₂ := fun u hu => by
    constructor <;> linarith [hu.1, hu.2, min_le_right d₁ d₂]
  rcases hm₁ with hm₁ | hm₁ <;> rcases hm₂ with hm₂ | hm₂
  · exact k₁.exists_join_aux k₂ h0 hφ hx hd (Or.inl ⟨hm₁.mono (hsub _ (min_le_left _ _)),
      hm₂.mono (hsub _ (min_le_right _ _))⟩)
  · rw [← hr']
    exact k₁.exists_join_aux k₂' (by simpa using h0) hφ hx hd
      (Or.inl ⟨hm₁.mono (hsub _ (min_le_left _ _)),
        fun u hu v hv huv => hm₂ (flip v hv) (flip u hu) (by linarith)⟩)
  · rw [← hr']
    exact k₁.exists_join_aux k₂' (by simpa using h0) hφ hx hd
      (Or.inr ⟨hm₁.mono (hsub _ (min_le_left _ _)),
        fun u hu v hv huv => hm₂ (flip v hv) (flip u hu) (by linarith)⟩)
  · exact k₁.exists_join_aux k₂ h0 hφ hx hd (Or.inr ⟨hm₁.mono (hsub _ (min_le_left _ _)),
      hm₂.mono (hsub _ (min_le_right _ _))⟩)

/-- The union of the leaves that meet a closed transversal is open. -/
theorem IsClosedTransversal.isOpen_setOf_meets {γ : ℝ → M} (hγ : IsClosedTransversal F γ) :
    IsOpen {x | ∃ t, γ t ∈ leaf F x} := by
  refine isOpen_iff_eventually.2 fun x ⟨t₀, hx⟩ => ?_
  obtain ⟨γ', hγ', ⟨t, rfl⟩, hl⟩ := hγ.exists_through hx
  obtain ⟨φ, hφ, ht⟩ := F.exists_mem_charts (γ' t)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 φ.open_target _ (φ.map_source ht)
  obtain ⟨δ, hδ, hm⟩ := hγ'.2.2 t φ hφ ht
  have hnear : ∀ᶠ s in 𝓝 t, γ' s ∈ φ.source ∧ φ (γ' s) ∈ Metric.ball (φ (γ' t)) r :=
    (hγ'.1.continuousAt.eventually (φ.open_source.mem_nhds ht)).and
      (((φ.continuousAt ht).comp hγ'.1.continuousAt).eventually (Metric.ball_mem_nhds _ hr))
  obtain ⟨δ', hδ', hnear⟩ := Metric.eventually_nhds_iff.1 hnear
  set d := min δ δ' / 2
  have hd : 0 < d := half_pos (lt_min hδ hδ')
  have hdδ : d < δ := (half_lt_self (lt_min hδ hδ')).trans_le (min_le_left _ _)
  have hdδ' : d < δ' := (half_lt_self (lt_min hδ hδ')).trans_le (min_le_right _ _)
  have hI : ∀ s ∈ Icc (t - d) (t + d), s ∈ Ioo (t - δ) (t + δ) ∧ γ' s ∈ φ.source ∧
      φ (γ' s) ∈ Metric.ball (φ (γ' t)) r := fun s hs => by
    refine ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, hnear ?_⟩
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hs.1, hs.2]
  set h : ℝ → ℝ := fun s => (φ (γ' s)).2 0
  have hcont : ContinuousOn h (Icc (t - d) (t + d)) :=
    (PiLp.continuous_apply 2 _ 0).comp_continuousOn (continuous_snd.comp_continuousOn
      (φ.continuousOn.comp hγ'.1.continuousOn fun s hs => (hI s hs).2.1))
  have hl' : t - d ∈ Icc (t - d) (t + d) := left_mem_Icc.2 (by linarith)
  have hr' : t + d ∈ Icc (t - d) (t + d) := right_mem_Icc.2 (by linarith)
  have hmid : t ∈ Ioo (t - δ) (t + δ) := ⟨by linarith, by linarith⟩
  have himg : ∀ᶠ y in 𝓝 (h t), y ∈ h '' Icc (t - d) (t + d) := by
    rcases hm with hm | hm
    · filter_upwards [Ioo_mem_nhds (hm (hI _ hl').1 hmid (by linarith))
        (hm hmid (hI _ hr').1 (by linarith))] with y hy
      exact intermediate_value_Icc (by linarith) hcont ⟨hy.1.le, hy.2.le⟩
    · filter_upwards [Ioo_mem_nhds (hm hmid (hI _ hr').1 (by linarith))
        (hm (hI _ hl').1 hmid (by linarith))] with y hy
      exact intermediate_value_Icc' (by linarith) hcont ⟨hy.1.le, hy.2.le⟩
  filter_upwards [φ.open_source.mem_nhds ht,
    (φ.continuousAt ht).eventually (Metric.ball_mem_nhds _ hr),
    ((PiLp.continuous_apply 2 _ 0).continuousAt.comp
      (continuous_snd.continuousAt.comp (φ.continuousAt ht))).eventually himg]
    with w hw hwb ⟨s, hs, hsw⟩
  have hleaf : γ' s ∈ leaf F w := mem_leaf_of_mem_box hφ hball hw (hI s hs).2.1 hwb (hI s hs).2.2
    (by rw [← coordOne_apply_zero (φ (γ' s)).2, ← coordOne_apply_zero (φ w).2]
        exact congrArg coordOne hsw)
  exact ⟨s, leaf_eq_of_mem hleaf ▸ Relation.EqvGen.symm _ _ (hl s)⟩

/-- On a compact connected space, if every leaf meets a closed transversal then one closed
transversal meets every leaf. -/
theorem exists_transversal_all_leaves [CompactSpace M] [ConnectedSpace M]
    (h : ∀ x, ∃ γ, IsClosedTransversal F γ ∧ ∃ t, γ t ∈ leaf F x) :
    ∃ γ, IsClosedTransversal F γ ∧ ∀ x, ∃ t, γ t ∈ leaf F x := by
  classical
  let S : (ℝ → M) → Set M := fun γ => {x | ∃ t, γ t ∈ leaf F x}
  choose c hc hcx using h
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover (fun x => S (c x))
    (fun x => (hc x).isOpen_setOf_meets) fun x _ => mem_iUnion.2 ⟨x, hcx x⟩
  have grow : ∀ L : Finset M, ∀ γ₀, IsClosedTransversal F γ₀ →
      (∀ x, x ∈ S γ₀ ∨ ∃ i ∈ L, x ∈ S (c i)) →
      ∃ γ, IsClosedTransversal F γ ∧ ∀ x, x ∈ S γ := by
    intro L
    induction L using Finset.strongInduction with
    | _ L ih =>
      intro γ₀ hγ₀ hcov
      by_cases hall : ∀ x, x ∈ S γ₀
      · exact ⟨γ₀, hγ₀, hall⟩
      push Not at hall
      obtain ⟨y, hy⟩ := hall
      obtain ⟨z, -, hz₀, hz⟩ := isPreconnected_univ (S γ₀) (⋃ i ∈ L, S (c i))
        hγ₀.isOpen_setOf_meets (isOpen_biUnion fun i _ => (hc i).isOpen_setOf_meets)
        (fun x _ => (hcov x).imp id fun ⟨i, hi, hx⟩ => mem_biUnion hi hx)
        ⟨γ₀ 0, mem_univ _, 0, mem_leaf_self F _⟩
        ⟨y, mem_univ _, ((hcov y).resolve_left hy).elim fun i hi => mem_biUnion hi.1 hi.2⟩
      obtain ⟨i, hi, t₂, ht₂⟩ : ∃ i ∈ L, z ∈ S (c i) := by simpa using hz
      obtain ⟨t₁, ht₁⟩ := hz₀
      obtain ⟨ρ₁, hρ₁, hz₁, hl₁⟩ := hγ₀.exists_through ht₁
      obtain ⟨ρ₂, hρ₂, hz₂, hl₂⟩ := (hc i).exists_through ht₂
      obtain ⟨ρ, hρ, hsub⟩ := hρ₁.exists_join hρ₂ ⟨z, hz₁, hz₂⟩
      refine ih (L.erase i) (Finset.erase_ssubset hi) ρ hρ fun x => ?_
      have keep : ∀ γ ρ' : ℝ → M, range ρ' ⊆ range ρ → (∀ t, ρ' t ∈ leaf F (γ t)) →
          x ∈ S γ → x ∈ S ρ := fun γ ρ' hs hl ⟨t, ht⟩ => by
        obtain ⟨s, hs⟩ := hs ⟨t, rfl⟩
        exact ⟨s, hs ▸ leaf_eq_of_mem ht ▸ hl t⟩
      rcases hcov x with hx | ⟨j, hj, hx⟩
      · exact Or.inl (keep _ ρ₁ (subset_union_left.trans hsub) hl₁ hx)
      · rcases eq_or_ne j i with rfl | hne
        · exact Or.inl (keep _ ρ₂ (subset_union_right.trans hsub) hl₂ hx)
        · exact Or.inr ⟨j, Finset.mem_erase.2 ⟨hne, hj⟩, hx⟩
  obtain ⟨x₀⟩ : Nonempty M := inferInstance
  exact grow T (c x₀) (hc x₀) fun x => Or.inr (by simpa using hT (mem_univ x))

end Topology.Pseudogroup
