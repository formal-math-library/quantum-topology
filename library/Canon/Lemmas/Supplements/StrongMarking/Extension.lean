/-
The quaternions over an automorphism of a marked connection, at all points over the marked region.
-/
import Canon.Lemmas.GaugeAnalysis.Marking.Meridian
import Canon.Lemmas.GaugeAnalysis.Marking.SpinSection
import Canon.Lemmas.GaugeAnalysis.StrongMarking.Reading
import Canon.Lemmas.FurtherProofs.Orbifold.Slight.Bifold
import Canon.Lemmas.FurtherProofs.Orbifold.Slight.Segment
import Canon.Lemmas.Topology.Grid.SideFunction

/-!
# Automorphisms across the curve of a marking

An automorphism of a marked connection lifts to determinant one off the singular set and the curve
of the marking.  In a chart these two do not separate a ball.  So the lift extends over both.

## Main results

* `Supplements.StrongMarking.isPreconnected_marked`: a ball in a chart stays connected without the
  singular points and the curve.
* `Supplements.StrongMarking.exists_quaternion`: the quaternions over an automorphism.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter Metric InstantonWeb Module
open GaugeAnalysis.StrongMarking
open GaugeAnalysis (exists_chartInverse)
open FurtherProofs.Orbifold.Official (dimH_setOf_not_isFree_add_two_le)

noncomputable section

namespace Supplements.StrongMarking

variable {n : ℕ}

/-- The free points of a convex open set form a connected set. -/
theorem isPreconnected_isFree (T : Finset (Fin n)) {B : Set (Coord n)} (hB : IsOpen B)
    (hBc : Convex ℝ B) : IsPreconnected {x ∈ B | IsFree T x} := by
  by_cases hn : 2 ≤ n
  · have h1 : dimH {x : Coord n | ¬ IsFree T x} + 2 ≤ finrank ℝ (Coord n) := by
      rw [finrank_euclideanSpace_fin]
      exact (add_le_add_left (dimH_mono (show _ ⊆ {x | ∃ T, ¬ IsFree T x} from
        fun x hx => ⟨T, hx⟩)) 2).trans (dimH_setOf_not_isFree_add_two_le hn)
    refine isPreconnected_of_forall_pair fun p hp q hq => ?_
    obtain ⟨ε, hε, hεB⟩ := Metric.isOpen_iff.1 hB _ (hBc.midpoint_mem hp.1 hq.1)
    obtain ⟨z, hz, hpz, hzq⟩ := FurtherProofs.Orbifold.exists_segment_subset_compl h1
      (not_not.2 hp.2) (not_not.2 hq.2) hε
    have h2 {a b : Coord n} (ha : a ∈ B) (hb : b ∈ B)
        (h : segment ℝ a b ⊆ {x | ¬ IsFree T x}ᶜ) : segment ℝ a b ⊆ {x ∈ B | IsFree T x} :=
      fun y hy => ⟨hBc.segment_subset ha hb hy, not_not.1 (h hy)⟩
    exact ⟨segment ℝ p z ∪ segment ℝ z q,
      union_subset (h2 hp.1 (hεB hz) hpz) (h2 (hεB hz) hq.1 hzq), .inl (left_mem_segment ℝ p z),
      .inr (right_mem_segment ℝ z q), (convex_segment p z).isPreconnected.union z
        (right_mem_segment ℝ p z) (left_mem_segment ℝ z q) (convex_segment z q).isPreconnected⟩
  · have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.2 (by omega)
    have h1 : {x ∈ B | IsFree T x} = B := inter_eq_left.2 fun x _ =>
      GaugeAnalysis.WebAtlas.isFree_iff.2 fun a _ b _ _ _ => Subsingleton.elim a b
    rw [h1]
    exact hBc.isPreconnected

/-- A ball stays connected without a subspace of codimension two. -/
theorem isPreconnected_ball_snd (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] {r : ℝ}
    (hr : 0 < r) : IsPreconnected {p ∈ ball (0 : F × ℂ) r | p.2 ≠ 0} := by
  have h1 : {p ∈ ball (0 : F × ℂ) r | p.2 ≠ 0} =
      GaugeAnalysis.Marking.slitDisc F r 1 ∪ GaugeAnalysis.Marking.slitDisc F r (-1) := by
    ext p
    simp only [mem_union, GaugeAnalysis.Marking.mem_slitDisc one_ne_zero,
      GaugeAnalysis.Marking.mem_slitDisc (neg_ne_zero.2 (one_ne_zero (α := ℝ))), ← and_or_left,
      mem_ofPred_eq, ne_eq, Complex.ext_iff, Complex.zero_re, Complex.zero_im, not_and_or]
    refine and_congr_right fun _ => ?_
    grind
  have h2 {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : IsPreconnected (GaugeAnalysis.Marking.slitDisc F r σ) := by
    obtain ⟨h3, h4⟩ := GaugeAnalysis.Marking.starConvex_slitDisc (F := F) hr hσ
    exact (h3.isPathConnected h4).isConnected.isPreconnected
  have h3 {σ : ℝ} (hσ : σ ≠ 0) :
      ((0 : F), ((r / 2 : ℝ) : ℂ) * Complex.I) ∈ GaugeAnalysis.Marking.slitDisc F r σ := by
    refine (GaugeAnalysis.Marking.mem_slitDisc hσ).2 ⟨?_, .inr (by simpa using hr.ne')⟩
    rw [mem_ball_zero_iff, Prod.norm_def, norm_zero, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (half_pos hr).le]
    exact max_lt hr (half_lt_self hr)
  rw [h1]
  exact (h2 (.inl rfl)).union _ (h3 one_ne_zero) (h3 (by norm_num)) (h2 (.inr rfl))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {S U w V : Set M} {A : BifoldAtlas n I M S} {i : A.Index}

/-- Near a point over a set of codimension two the other points form a connected set. -/
theorem exists_isPreconnected {y : Coord n} (hy : A.IsRegularPoint i y)
    (hm : A.chart i y ∈ w) (hw : IsCodimTwoAt n V w (A.chart i y)) {N : Set (Coord n)}
    (hN : N ∈ 𝓝 y) : ∃ W ∈ 𝓝 y, W ⊆ N ∧ IsPreconnected {x ∈ W | A.chart i x ∉ w} ∧
      {x ∈ W | A.chart i x ∉ w}.Nonempty := by
  obtain ⟨-, k, rfl, hk⟩ := hw
  obtain ⟨φ, h1, h2, h3⟩ := GaugeAnalysis.Marking.exists_chart_of_hasFlatChartAt hk hm
  obtain ⟨D, τ, hD, hyD, hDr, -, hτ, hτc⟩ := exists_chartInverse A hy
  obtain ⟨N', hN', hNo, hyN⟩ := _root_.mem_nhds_iff.1 (inter_mem hN (hD.mem_nhds hyD))
  have h4 : φ.symm 0 = A.chart i y := by rw [← h2, φ.left_inv h1]
  have h5 : (0 : EuclideanSpace ℝ (Fin k) × ℂ) ∈ φ.target := h2 ▸ φ.map_source h1
  obtain ⟨r, hr, hrt⟩ := Metric.mem_nhds_iff.1 (inter_mem (φ.open_target.mem_nhds h5)
    ((φ.symm.continuousAt h5).preimage_mem_nhds (h4.symm ▸
      (A.isOpen_image i N' hNo fun x hx => (hDr (hN' hx).2).1).mem_nhds ⟨y, hyN, rfl⟩)))
  let W : Set (Coord (k + 2)) := {x ∈ N' | A.chart i x ∈ φ.source ∧ φ (A.chart i x) ∈ ball 0 r}
  have h6 : {x ∈ W | A.chart i x ∉ w} = (fun p => τ (φ.symm p)) ''
      {p ∈ ball (0 : EuclideanSpace ℝ (Fin k) × ℂ) r | p.2 ≠ 0} := by
    ext x
    constructor
    · rintro ⟨⟨hx, hxφ, hxr⟩, hxw⟩
      exact ⟨φ (A.chart i x), ⟨hxr, fun h => hxw ((h3 _ hxφ).2 h)⟩,
        (congrArg τ (φ.left_inv hxφ)).trans (hτ x (hN' hx).2)⟩
    · rintro ⟨p, ⟨hp, hp2⟩, rfl⟩
      obtain ⟨x, hx, e⟩ := (hrt hp).2
      have h7 := φ.map_target (hrt hp).1
      have h8 := φ.right_inv (hrt hp).1
      simp only [← e, hτ x (hN' hx).2]
      rw [← e] at h7 h8
      exact ⟨⟨hx, h7, h8.symm ▸ hp⟩, fun h => hp2 (h8 ▸ (h3 _ h7).1 h)⟩
  refine ⟨W, ?_, fun x hx => (hN' hx.1).1, ?_, ?_⟩
  · have h7 : ContinuousAt (A.chart i) y :=
      (A.continuousOn_chart i).continuousAt ((A.isOpen_domain i).mem_nhds hy.1)
    filter_upwards [hNo.mem_nhds hyN, h7.preimage_mem_nhds (φ.open_source.mem_nhds h1),
      ((φ.continuousAt h1).comp h7).preimage_mem_nhds (isOpen_ball.mem_nhds (show φ _ ∈ ball 0 r by
        rw [h2]; exact mem_ball_self hr))] with x h8 h9 h10 using ⟨h8, h9, h10⟩
  · rw [h6]
    refine (isPreconnected_ball_snd _ hr).image _ (hτc.continuousOn.comp
      (φ.continuousOn_symm.mono fun p hp => (hrt hp.1).1) fun p hp => ?_)
    obtain ⟨x, hx, e⟩ := (hrt hp.1).2
    exact ⟨x, (hN' hx).2, e⟩
  · rw [h6]
    refine Nonempty.image _ ⟨(0, ((r / 2 : ℝ) : ℂ)), ?_, by simpa using hr.ne'⟩
    rw [mem_ball_zero_iff, Prod.norm_def, norm_zero, Complex.norm_real,
      Real.norm_of_nonneg (half_pos hr).le]
    exact max_lt hr (half_lt_self hr)

variable {P : BifoldBundle A} {R : Set M} {L : SpinLift P R}

/-- **The singular set and the curve of a marking** do not separate a ball in a chart. -/
theorem isPreconnected_marked (hL : L.IsMarking U w) {B : Set (Coord n)} (hB : IsOpen B)
    (hBc : Convex ℝ B) (hBU : ∀ x ∈ B, x ∈ A.domain i ∧ A.chart i x ∈ U) :
    IsPreconnected {x ∈ B | A.IsRegularPoint i x ∧ A.chart i x ∈ U \ (S ∪ w)} := by
  have h1 : {x ∈ B | A.IsRegularPoint i x ∧ A.chart i x ∈ U \ (S ∪ w)} =
      {x ∈ B | IsFree (A.axes i) x} \ {x | A.chart i x ∈ w} := by
    ext x
    exact ⟨fun h => ⟨⟨h.1, h.2.1.2⟩, fun hw => h.2.2.2 (.inr hw)⟩, fun h =>
      ⟨h.1.1, ⟨(hBU x h.1.1).1, h.1.2⟩, (hBU x h.1.1).2, fun hw => hw.elim
        (fun hS => (A.chart_mem_iff i x (hBU x h.1.1).1).1 hS h.1.2) h.2⟩⟩
  have h2 : IsOpen {x ∈ B | IsFree (A.axes i) x} := hB.inter (GaugeAnalysis.isOpen_setOf_isFree _)
  rw [h1]
  refine (isPreconnected_isFree _ hB hBc).sdiff_of_forall_exists_nhds fun z hz N hN => ?_
  have hzr : A.IsRegularPoint i z := ⟨(hBU z hz.1.1).1, hz.1.2⟩
  obtain ⟨W, hW, hWN, h3, h4⟩ := exists_isPreconnected hzr hz.2
    (hL.2 _ ⟨⟨hz.2, (hBU z hz.1.1).2⟩, fun hS => (A.chart_mem_iff i z hzr.1).1 hS hzr.2⟩).1
    (inter_mem hN (h2.mem_nhds hz.1))
  have h5 : W ∩ {x ∈ B | IsFree (A.axes i) x} = W := inter_eq_left.2 fun x hx => (hWN hx).2
  refine ⟨W, hW, fun x hx => (hWN hx).1, ?_, ?_⟩ <;> rw [h5]
  exacts [h3, h4]

/-- The other points over the marked region are dense. -/
theorem mem_closure_marked (hL : L.IsMarking U w) {O : Set M} (hO : IsOpen O) (hOU : O ⊆ U)
    {x : Coord n} (hx : x ∈ A.domain i) (hxO : A.chart i x ∈ O) :
    x ∈ closure {x | A.IsRegularPoint i x ∧ A.chart i x ∈ U \ (S ∪ w)} := by
  refine mem_closure_iff_nhds.2 fun N hN => ?_
  have h1 : {x ∈ A.domain i | A.chart i x ∈ O} ∈ 𝓝 x :=
    ((A.continuousOn_chart i).isOpen_inter_preimage (A.isOpen_domain i) hO).mem_nhds ⟨hx, hxO⟩
  obtain ⟨N', hN', hNo, hxN⟩ := _root_.mem_nhds_iff.1 (inter_mem hN h1)
  obtain ⟨y, hyN, hyf⟩ := (GaugeAnalysis.BifoldConnection.dense_setOf_isFree
    (A.axes i)).inter_open_nonempty _ hNo ⟨x, hxN⟩
  have hyr : A.IsRegularPoint i y := ⟨(hN' hyN).2.1, hyf⟩
  have h2 {z : Coord n} (hz : A.IsRegularPoint i z) : A.chart i z ∉ S := fun hS =>
    (A.chart_mem_iff i z hz.1).1 hS hz.2
  by_cases hyw : A.chart i y ∈ w
  · obtain ⟨W, -, hWN, -, z, hz, hzw⟩ := exists_isPreconnected hyr hyw
      (hL.2 _ ⟨⟨hyw, hOU (hN' hyN).2.2⟩, h2 hyr⟩).1
      (inter_mem (hNo.mem_nhds hyN) ((GaugeAnalysis.isOpen_setOf_isFree (A.axes i)).mem_nhds hyf))
    have hzr : A.IsRegularPoint i z := ⟨(hN' (hWN hz).1).2.1, (hWN hz).2⟩
    exact ⟨z, (hN' (hWN hz).1).1, hzr, hOU (hN' (hWN hz).1).2.2, fun h => h.elim (h2 hzr) hzw⟩
  · exact ⟨y, (hN' hyN).1, hyr, hOU (hN' hyN).2.2, fun h => h.elim (h2 hyr) hyw⟩

/-- **The quaternions over an automorphism.**  An automorphism of a marked bundle has continuous
quaternions over it at all points over the marked region, also at those over the curve and at
singular points.  The changes of frames carry them into each other. -/
theorem exists_quaternion {c : MarkedConnection A U w} {τ : FrameZeroForm A}
    (hτ : c.bundle.IsBundleIso c.bundle τ) (hc : c.spin.IsCompatible c.spin (U \ (S ∪ w)) τ)
    {O : Set M} (hO : IsOpen O) (hOU : O ⊆ U) : ∃ q : A.Index → Coord n → ℍ[ℝ],
      (∀ i, ContinuousOn (q i) {x ∈ A.domain i | A.chart i x ∈ O}) ∧
      (∀ i, ∀ x ∈ A.domain i, A.chart i x ∈ O → LiftsRotation (q i x) (τ i x)) ∧
      ∀ i j x y, A.IsRegularPoint i x → A.IsRegularPoint j y → A.chart i x = A.chart j y →
        A.chart i x ∈ O → q j y = turn (c.bundle.transition i j x y) (q i x) := by
  obtain ⟨u, hu⟩ := exists_isSystem hc
  let D (i : A.Index) : Set (Coord n) := {x | A.IsRegularPoint i x ∧ A.chart i x ∈ U \ (S ∪ w)}
  have hD (i : A.Index) : IsOpen {x ∈ A.domain i | A.chart i x ∈ O} :=
    (A.continuousOn_chart i).isOpen_inter_preimage (A.isOpen_domain i) hO
  have hcl {i : A.Index} {x : Coord n} (hx : x ∈ A.domain i) (hxO : A.chart i x ∈ O) :
      x ∈ closure (D i) := mem_closure_marked c.isMarking hO hOU hx hxO
  have h1 {i : A.Index} {x : Coord n} (hx : x ∈ A.domain i) (hxO : A.chart i x ∈ O) :
      ∃ v, LiftsRotation v (τ i x) ∧ Tendsto (reading c u i) (𝓝[D i] x) (𝓝 v) := by
    obtain ⟨N, ν, hN, hxN, hNd, hν, hlift⟩ := GaugeAnalysis.Marking.exists_continuousOn_lifts
      (A.isOpen_domain i) (hτ.1 i).continuousOn (hτ.2.1 i) hx
    obtain ⟨r, hr, hrN⟩ := Metric.mem_nhds_iff.1 (inter_mem (hN.mem_nhds hxN)
      ((hD i).mem_nhds ⟨hx, hxO⟩))
    have h2 : {y ∈ ball x r | A.IsRegularPoint i y ∧ A.chart i y ∈ U \ (S ∪ w)} ∈ 𝓝[D i] x :=
      inter_mem (nhdsWithin_le_nhds (ball_mem_nhds x hr)) self_mem_nhdsWithin
    have h3 : Tendsto ν (𝓝[D i] x) (𝓝 (ν x)) :=
      (hν.continuousAt (hN.mem_nhds hxN)).tendsto.mono_left nhdsWithin_le_nhds
    rcases exists_sign_reading hτ hu (isPreconnected_marked c.isMarking isOpen_ball
      (convex_ball x r) fun y hy => ⟨(hrN hy).2.1, hOU (hrN hy).2.2⟩) continuousOn_id
      (fun y hy => hy.2.1) (fun y hy => hy.2.2) (hν.mono fun y hy => (hrN hy.1).1)
      (fun y hy => hlift y (hrN hy.1).1) with h | h
    · exact ⟨ν x, hlift x hxN, h3.congr' (eventually_of_mem h2 fun y hy => (h y hy).symm)⟩
    · exact ⟨-ν x, ⟨(norm_neg _).trans (hlift x hxN).1, fun v => by
        rw [star_neg, mul_neg, neg_mul, neg_mul, neg_neg, (hlift x hxN).2]⟩, h3.neg.congr'
          (eventually_of_mem h2 fun y hy => (h y hy).symm)⟩
  have h2 (i : A.Index) : ContinuousOn (extendFrom (D i) (reading c u i))
      {x ∈ A.domain i | A.chart i x ∈ O} := continuousOn_extendFrom (fun x hx => hcl hx.1 hx.2)
    fun x hx => (h1 hx.1 hx.2).imp fun _ h => h.2
  have h3 {i : A.Index} {x : Coord n} (hx : x ∈ D i) :
      extendFrom (D i) (reading c u i) x = reading c u i x := extendFrom_eq (subset_closure hx)
    ((continuousAt_reading hu hx.1 hx.2).tendsto.mono_left nhdsWithin_le_nhds)
  refine ⟨fun i => extendFrom (D i) (reading c u i), h2, fun i x hx hxO => ?_,
    fun i j x y hx hy e hxO => ?_⟩ <;> beta_reduce
  · obtain ⟨v, hv, hv'⟩ := h1 hx hxO
    rwa [show extendFrom (D i) (reading c u i) x = v from extendFrom_eq (hcl hx hxO) hv']
  · obtain ⟨W, ψ, hW, hxW, hWi, hψx, hψj, hψ, hch⟩ := A.exists_lift i j x hx.1 y hy.1 e
    obtain ⟨h, hh, hh'⟩ := c.bundle.exists_extension i j W ψ ⟨hW, hWi, hψj, hψ, hch⟩
    have hψc := hψ.continuousOn.continuousAt (hW.mem_nhds hxW)
    have : (𝓝[D i] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hcl hx.1 hxO)
    have h4 : ContinuousAt (fun r => extendFrom (D j) (reading c u j) (ψ r)) x :=
      ContinuousAt.comp_of_eq ((h2 j).continuousAt ((hD j).mem_nhds ⟨hy.1, e ▸ hxO⟩)) hψc hψx
    have h5 : ContinuousAt (fun r => turn (h r) (extendFrom (D i) (reading c u i) r)) x :=
      continuousAt_turn (hh.continuousOn.continuousAt (hW.mem_nhds hxW))
        ((h2 i).continuousAt ((hD i).mem_nhds ⟨hx.1, hxO⟩))
    have h6 := tendsto_nhds_unique_of_eventuallyEq (h4.tendsto.mono_left nhdsWithin_le_nhds)
      (h5.tendsto.mono_left nhdsWithin_le_nhds) (l := 𝓝[D i] x) (by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hW.mem_nhds hxW)] with r hr hrW
        have hrj : ψ r ∈ D j := by
          refine ⟨⟨hψj hrW, not_not.1 fun hf => ?_⟩, by rw [hch r hrW]; exact hr.2⟩
          exact hr.2.2 (.inl (hch r hrW ▸ (A.chart_mem_iff j _ (hψj hrW)).2 hf))
        rw [h3 hr, h3 hrj, reading_change hu hr.1 hrj.1 hr.2 (hch r hrW).symm, hh' r hrW hr.1.2])
    rwa [hψx, hh' x hxW hx.2, hψx] at h6

end Supplements.StrongMarking

end
