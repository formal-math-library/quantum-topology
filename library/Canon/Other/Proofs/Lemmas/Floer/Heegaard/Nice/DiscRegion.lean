import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.DiscEnd
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.EdgeMap
import Mathlib.Geometry.Manifold.Metrizable

/-!
# The boundary of a disc region is one face

A germ at a point of the curves is a way into the complement from it: a side of a circle off the
crossings, or a quadrant at a crossing. Each has a face: the darts joined by edges to those on it.
The germs that lead into a region which is an open disc all have the same face.

## Main results

* `Canon.Floer.Heegaard.CurveSystem.CurveFrame.germ_eq_of_isDisc`: the faces agree;
* `Canon.Floer.Heegaard.CurveSystem.CurveFrame.sameFace_of_isDisc`: so do the darts;
* `Canon.Floer.Heegaard.CurveSystem.CurveFrame.exists_sameFace_onEdge`: every side in the boundary
  of a disc region with a corner lies on an edge of its face.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Floer.Heegaard.CurveSystem.CurveFrame

open Nice

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {m k : ℕ} {H : CurveSystem S m k}
  {o : ManifoldOrientation (𝓡 2) S} (F : H.CurveFrame o)

/-- Two darts of one face: they are joined by edges. -/
def SameFace (d d' : H.Dart) : Prop :=
  Relation.EqvGen (fun x y => ∃ a, F.edgeStep a x = y) d d'

/-- The face of a side of a circle at a time: empty if the circle is not crossed. -/
def sideFace (a : Bool) (i : Fin m) (u : ℝ) (v : Bool) : Set H.Dart :=
  {d' | ∃ d, F.OnEdge a i u v d ∧ F.SameFace d d'}

/-- A germ at `x`: a short way from `x` into a side or a quadrant, with its face. -/
inductive Germ (x : S) : (ℝ → S) → Set H.Dart → Prop
  | side (a : Bool) (i : Fin m) (u : ℝ) (v : Bool) (hu : u ∉ F.times a i) (hx : F.core a i u = x) :
      Germ x (fun w => F.band a i (u, sgn v * w)) (F.sideFace a i u v)
  | corner (d : H.Dart) (hx : (d.1 : S) = x) :
      Germ x (fun w => (dartChart F.isTransverse d.1).chart.symm (w • quadrant d.2))
        {d' | F.SameFace d d'}

variable {F}

theorem SameFace.symm {d d' : H.Dart} (h : F.SameFace d d') : F.SameFace d' d :=
  Relation.EqvGen.symm _ _ h

theorem SameFace.trans {d d' d'' : H.Dart} (h : F.SameFace d d') (h' : F.SameFace d' d'') :
    F.SameFace d d'' :=
  Relation.EqvGen.trans _ _ _ h h'

theorem sameFace_edgeStep (a : Bool) (d : H.Dart) : F.SameFace d (F.edgeStep a d) :=
  Relation.EqvGen.rel _ _ ⟨a, rfl⟩

theorem SameFace.dartRegion_eq {d d' : H.Dart} (h : F.SameFace d d') :
    dartRegion F.isTransverse d = dartRegion F.isTransverse d' := by
  induction h with
  | rel x y hxy => obtain ⟨a, rfl⟩ := hxy; exact (dartRegion_edgeStep a x).symm
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- A set of darts closed under both edge involutions is a union of faces. -/
theorem SameFace.mem_iff {T : Set H.Dart} (hT : ∀ a, ∀ d ∈ T, F.edgeStep a d ∈ T) {d d' : H.Dart}
    (h : F.SameFace d d') : d ∈ T ↔ d' ∈ T := by
  induction h with
  | rel x y hxy =>
    obtain ⟨a, rfl⟩ := hxy
    exact ⟨hT a x, fun hy => F.involutive_edgeStep a x ▸ hT a _ hy⟩
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

theorem OnEdge.sideFace_eq {a : Bool} {i : Fin m} {u : ℝ} {v : Bool} {d : H.Dart}
    (h : F.OnEdge a i u v d) : F.sideFace a i u v = {d' | F.SameFace d d'} := by
  ext d'
  refine ⟨fun ⟨d₁, h₁, hd₁⟩ => ?_, fun hd' => ⟨d, h, hd'⟩⟩
  rcases h.eq_or_eq_edgeStep h₁ with rfl | rfl
  exacts [hd₁, (sameFace_edgeStep a d).trans hd₁]

theorem sideFace_congr {a : Bool} {i : Fin m} {u u' : ℝ}
    (h : ∀ x ∈ uIcc u u', x ∉ F.times a i) (v : Bool) :
    F.sideFace a i u v = F.sideFace a i u' v := by
  ext d'
  exact ⟨fun ⟨d, hd, hd'⟩ => ⟨d, hd.congr h, hd'⟩,
    fun ⟨d, hd, hd'⟩ => ⟨d, hd.congr (uIcc_comm u u' ▸ h), hd'⟩⟩

theorem sideFace_add_int {a : Bool} {i : Fin m} {u : ℝ} (v : Bool) (n : ℤ) :
    F.sideFace a i (u + n) v = F.sideFace a i u v := by
  ext d'
  exact ⟨fun ⟨d, hd, hd'⟩ => ⟨d, by simpa using hd.add_int (-n), hd'⟩,
    fun ⟨d, hd, hd'⟩ => ⟨d, hd.add_int n, hd'⟩⟩

theorem quadrant_smul_mem {w : ℝ} (hw : 0 < w) (q : Fin 4) :
    w • quadrant q ∈ openQuadrant q := by
  constructor <;> fin_cases q <;> simp [quadrant, hw]

theorem Germ.tendsto {x : S} {f : ℝ → S} {L : Set H.Dart} (h : F.Germ x f L) :
    Tendsto f (𝓝[>] 0) (𝓝 x) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds ?_
  cases h with
  | side a i u v hu hx =>
    exact ((F.continuous_band a i).comp (continuous_const.prodMk
      (continuous_const.mul continuous_id))).tendsto' 0 x (by simpa using hx)
  | corner d hx =>
    refine ((dartChart F.isTransverse d.1).continuous_symm.comp
      (continuous_id.smul continuous_const)).tendsto' 0 x ?_
    simpa [(dartChart F.isTransverse d.1).symm_zero] using hx

variable (F)

include F in
theorem isOpen_complement : IsOpen H.complement :=
  ((F.isClosed_circleUnion true).union (F.isClosed_circleUnion false)).isOpen_compl

include F in
/-- A point off the curves in the closure of a region is in the region, as the component of such
a point is open. -/
theorem mem_regionSet_of_mem_closure {R : H.Region} {z : S} (hz : z ∈ H.complement)
    (hcl : z ∈ closure (H.regionSet R)) : z ∈ H.regionSet R := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  obtain ⟨w, hw, hwR⟩ := mem_closure_iff.1 hcl _ F.isOpen_complement.connectedComponentIn
    (mem_connectedComponentIn hz)
  exact subset_regionSet_of_isPreconnected isPreconnected_connectedComponentIn
    (connectedComponentIn_subset _ _) hw hwR (mem_connectedComponentIn hz)

/-- Small neighbourhoods of a point of the curves are cut by them into connected pieces, each
reached by a germ. -/
theorem exists_germ_nhd {y : S} (hy : y ∉ H.complement) {U : Set S} (hU : IsOpen U)
    (hyU : y ∈ U) : ∃ M : Set S, IsOpen M ∧ y ∈ M ∧ M ⊆ U ∧ ∀ z ∈ M ∩ H.complement,
      ∃ f L, F.Germ y f L ∧ ∃ T ⊆ M ∩ H.complement,
        IsPreconnected T ∧ z ∈ T ∧ ∀ᶠ w in 𝓝[>] 0, f w ∈ T := by
  by_cases hc : y ∈ H.crossings
  · set p : H.crossings := ⟨y, hc⟩
    set c := dartChart F.isTransverse p
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (hU.preimage c.continuous_symm) 0
      (by simpa [c.symm_zero] using hyU)
    refine ⟨c.chart.source ∩ c.chart ⁻¹' Metric.ball 0 r,
      c.chart.isOpen_inter_preimage Metric.isOpen_ball,
      ⟨c.mem_source, by simp [c.apply_eq_zero, p, hr]⟩, ?_, ?_⟩
    · rintro z ⟨hz, hzr⟩
      rw [← c.chart.left_inv hz]
      exact hball hzr
    rintro z ⟨⟨hzs, hzr⟩, hzc⟩
    obtain ⟨q, hq⟩ := exists_mem_openQuadrant
      (fun h0 => hzc (Or.inr ((c.beta_iff z hzs).2 h0)))
      (fun h0 => hzc (Or.inl ((c.alpha_iff z hzs).2 h0)))
    refine ⟨_, _, .corner (p, q) rfl, c.chart.symm '' (Metric.ball 0 r ∩ openQuadrant q), ?_,
      ((convex_ball _ _).inter (convex_openQuadrant q)).isPreconnected.image _
        c.continuous_symm.continuousOn, ⟨_, ⟨hzr, hq⟩, c.chart.left_inv hzs⟩, ?_⟩
    · rintro _ ⟨v, ⟨hv, hvq⟩, rfl⟩
      refine ⟨⟨c.symm_mem_source v, ?_⟩, c.symm_mem_complement
        (fun h0 => by simp [openQuadrant, h0] at hvq) (fun h0 => by simp [openQuadrant, h0] at hvq)⟩
      simpa [c.chart.right_inv (c.mem_target v)] using hv
    · have hlim : Tendsto (fun w : ℝ => w • quadrant q) (𝓝[>] 0) (𝓝 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds
          ((continuous_id.smul continuous_const).tendsto' 0 0 (by simp))
      filter_upwards [hlim.eventually (Metric.ball_mem_nhds 0 hr), self_mem_nhdsWithin] with w
          hw hw0
      exact ⟨_, ⟨hw, quadrant_smul_mem hw0 q⟩, rfl⟩
  · obtain ⟨a, ha⟩ := exists_circleUnion_of_notMem_complement hy
    obtain ⟨i, u, rfl⟩ := F.exists_core_eq ha
    have hu : u ∉ F.times a i := hc
    obtain ⟨ε, hε, hbox⟩ := F.exists_box hu hU hyU
    refine ⟨F.band a i '' (Ioo (u - ε) (u + ε) ×ˢ Ioo (-ε) ε),
      (F.isOrientedBand a i).1.isLocalDiffeomorph.isOpenMap _ (isOpen_Ioo.prod isOpen_Ioo),
      ⟨(u, 0), ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, rfl⟩, ?_, ?_⟩
    · rintro _ ⟨⟨u', w⟩, ⟨h1, h2⟩, rfl⟩
      exact (hbox u' w (abs_lt.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩) (abs_lt.2 h2)).1
    rintro _ ⟨⟨⟨u', w⟩, ⟨h1, h2⟩, rfl⟩, hzc⟩
    have hw : w ≠ 0 := fun h => ((mem_complement_iff a).1 hzc).1
      (by rw [h]; exact F.core_mem_circleUnion a i u')
    obtain ⟨v, hv⟩ := exists_sgn_mul_pos hw
    refine ⟨_, _, .side a i u v hu rfl,
      (fun q : ℝ × ℝ => F.band a i (q.1, sgn v * q.2)) '' (Ioo (u - ε) (u + ε) ×ˢ Ioo 0 ε), ?_,
      (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ ((F.continuous_band a i).comp
        (continuous_fst.prodMk (continuous_const.mul continuous_snd))).continuousOn,
      ⟨(u', sgn v * w), ⟨h1, hv, ?_⟩, ?_⟩, ?_⟩
    · rintro _ ⟨⟨u'', w'⟩, ⟨h1', h2'⟩, rfl⟩
      have hw' : sgn v * w' ∈ Ioo (-ε) ε := by
        cases v <;> simp only [sgn_true, sgn_false] <;> constructor <;> linarith [h2'.1, h2'.2]
      refine ⟨⟨(u'', sgn v * w'), ⟨h1', hw'⟩, rfl⟩, F.band_mem_complement
        (mul_ne_zero (by cases v <;> simp) h2'.1.ne') (hbox u'' _ ?_ (abs_lt.2 hw')).2⟩
      exact abs_lt.2 ⟨by linarith [h1'.1], by linarith [h1'.2]⟩
    · cases v <;> simp only [sgn_true, sgn_false] <;> linarith [h2.1, h2.2]
    · simp only [← mul_assoc, sgn_mul_self, one_mul]
    · filter_upwards [Ioo_mem_nhdsGT hε] with w' hw'
      exact ⟨(u, w'), ⟨⟨by linarith, by linarith⟩, hw'⟩, rfl⟩

/-- Near a point of the curves off the crossings the faces of germs are read off by a function
which is constant on connected sets off the curves. -/
theorem exists_label_side {x : S} (hx : x ∉ H.complement) (hc : x ∉ H.crossings) :
    ∃ N : Set S, IsOpen N ∧ x ∈ N ∧ ∃ lab : S → Set H.Dart,
      (∀ T ⊆ N ∩ H.complement, IsPreconnected T → ∀ z ∈ T, ∀ z' ∈ T, lab z = lab z') ∧
      ∀ y ∈ N, ∀ f L, F.Germ y f L → ∀ᶠ w in 𝓝[>] 0, lab (f w) = L := by
  classical
  obtain ⟨a, ha⟩ := exists_circleUnion_of_notMem_complement hx
  obtain ⟨i, u, rfl⟩ := F.exists_core_eq ha
  obtain ⟨ε, hε, hbox⟩ := F.exists_box (hc : u ∉ F.times a i) isOpen_univ (mem_univ _)
  have hav : ∀ u' w : ℝ, u' ∈ Ioo (u - ε) (u + ε) → w ∈ Ioo (-ε) ε →
      F.band a i (u', w) ∈ F.avoid a i := fun u' w h1 h2 =>
    (hbox u' w (abs_lt.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩) (abs_lt.2 h2)).2
  have hfree : ∀ u' ∈ Ioo (u - ε) (u + ε), u' ∉ F.times a i := fun u' hu' h =>
    hav u' 0 hu' ⟨by linarith, hε⟩ (Or.inl ((mem_crossings_iff a).1 h).2)
  have hopen := (F.isOrientedBand a i).1.isLocalDiffeomorph.isOpenMap
  set Q : Bool → Set S := fun v =>
    F.band a i '' (Ioo (u - ε) (u + ε) ×ˢ {w | w ∈ Ioo (-ε) ε ∧ 0 < sgn v * w}) with hQdef
  have hQo : ∀ v, IsOpen (Q v) := fun v =>
    hopen _ (isOpen_Ioo.prod (isOpen_Ioo.inter (isOpen_lt continuous_const
      (continuous_const.mul continuous_id))))
  have hQd : Disjoint (Q true) (Q false) := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨⟨u₁, w₁⟩, ⟨-, -, h₁⟩, rfl⟩ ⟨⟨u₂, w₂⟩, ⟨-, -, h₂⟩, h⟩
    have := (F.eq_of_band_eq h).1
    simp at h₁ h₂
    linarith
  refine ⟨F.band a i '' (Ioo (u - ε) (u + ε) ×ˢ Ioo (-ε) ε),
    hopen _ (isOpen_Ioo.prod isOpen_Ioo),
    ⟨(u, 0), ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, rfl⟩,
    fun z => if z ∈ Q true then F.sideFace a i u true else F.sideFace a i u false, ?_, ?_⟩
  · intro T hT hTc z hz z' hz'
    have hcov : T ⊆ Q true ∪ Q false := by
      intro y hy
      obtain ⟨⟨⟨u', w⟩, ⟨h1, h2⟩, rfl⟩, hyc⟩ := hT hy
      have hw : w ≠ 0 := fun h => ((mem_complement_iff a).1 hyc).1
        (by rw [h]; exact F.core_mem_circleUnion a i u')
      obtain ⟨v, hv⟩ := exists_sgn_mul_pos hw
      cases v
      exacts [Or.inr ⟨_, ⟨h1, h2, hv⟩, rfl⟩, Or.inl ⟨_, ⟨h1, h2, hv⟩, rfl⟩]
    have hiff : z ∈ Q true ↔ z' ∈ Q true := by
      constructor <;> intro h
      exacts [hTc.subset_left_of_subset_union (hQo _) (hQo _) hQd hcov ⟨z, hz, h⟩ hz',
        hTc.subset_left_of_subset_union (hQo _) (hQo _) hQd hcov ⟨z', hz', h⟩ hz]
    simp only [hiff]
  · rintro y ⟨⟨u', w₀⟩, ⟨h1, h2⟩, rfl⟩ f L hg
    have hy := hav u' w₀ h1 h2
    cases hg with
    | corner d hd => exact absurd (Or.inl ((mem_crossings_iff a).1 (hd ▸ d.1.2)).2) hy
    | side b j s v hs hsy =>
      have hmem := hsy ▸ F.core_mem_circleUnion b j s
      obtain rfl : b = a := by
        by_contra hne
        obtain rfl : b = !a := by cases a <;> cases b <;> simp_all
        exact hy (Or.inl hmem)
      obtain rfl : j = i := by
        by_contra hne
        exact hy (Or.inr (mem_iUnion.2 ⟨⟨j, hne⟩, hsy ▸ F.core_mem_circle b j s⟩))
      obtain ⟨-, n, rfl⟩ := F.eq_of_band_eq hsy.symm
      have hfu : ∀ x ∈ uIcc u' u, x ∉ F.times b j := fun x hx => hfree x
        ((convex_Ioo (u - ε) (u + ε)).ordConnected.uIcc_subset h1 ⟨by linarith, by linarith⟩ hx)
      filter_upwards [Ioo_mem_nhdsGT hε, eventually_sgn_mul_pos v] with w hw hpos
      rw [F.band_add_int, sideFace_add_int, sideFace_congr hfu]
      have hin : F.band b j (u', sgn v * w) ∈ Q v :=
        ⟨(u', sgn v * w), ⟨h1, by cases v <;> simp <;> constructor <;>
          linarith [hw.1, hw.2], hpos⟩, rfl⟩
      cases v
      · rw [if_neg fun h => Set.disjoint_left.1 hQd h hin]
      · rw [if_pos hin]

/-- Near a crossing a point of a circle through it is at a short time from it. -/
theorem exists_nhd_crossing (a : Bool) {p : S} (hp : p ∈ H.crossings) {G : ℝ → Prop}
    (hG : ∀ i t, F.core a i t = p → ∀ᶠ δ in 𝓝[≠] 0, G (t + δ)) :
    ∃ N : Set S, IsOpen N ∧ p ∈ N ∧ ∀ i u, F.core a i u ∈ N → u ∉ F.times a i →
      ∃ t δ : ℝ, ∃ n : ℤ, F.core a i t = p ∧ δ ≠ 0 ∧ G (t + δ) ∧ u = t + δ + n := by
  obtain ⟨i₀, t, ht⟩ := F.exists_core_eq (a := a) ((mem_crossings_iff a).1 hp).1
  obtain ⟨η, hη, hsub⟩ := Metric.mem_nhdsWithin_iff.1 (hG i₀ t ht)
  set C := (⋃ j : {j // j ≠ i₀}, H.circle a j) ∪ F.core a i₀ '' Icc (t + η) (t + 1 - η) with hCdef
  have hC : IsClosed C :=
    (isClosed_iUnion_of_finite fun j : {j // j ≠ i₀} => (F.isCompact_circle a j).isClosed).union
      (isCompact_Icc.image ((F.continuous_band a i₀).comp (Continuous.prodMk_left 0))).isClosed
  refine ⟨Cᶜ, hC.isOpen_compl, ?_, fun i u hu hut => ?_⟩
  · rintro (h | ⟨s, ⟨hs1, hs2⟩, hs⟩)
    · obtain ⟨⟨j, hj⟩, hjt⟩ := mem_iUnion.1 h
      exact Set.disjoint_left.1 (F.disjoint a hj) hjt (ht ▸ F.core_mem_circle a i₀ t)
    · obtain ⟨-, n, hn⟩ := F.eq_of_core_eq (ht.trans hs.symm)
      have h1 : ((0 : ℤ) : ℝ) < n ∧ (n : ℝ) < ((1 : ℤ) : ℝ) := by
          push_cast; constructor <;> linarith
      rw [Int.cast_lt, Int.cast_lt] at h1
      omega
  obtain rfl : i = i₀ := by
    by_contra hne
    exact hu (Or.inl (mem_iUnion.2 ⟨⟨i, hne⟩, F.core_mem_circle a i u⟩))
  have hf0 := Int.fract_nonneg (u - t)
  have hf1 := Int.fract_lt_one (u - t)
  have hdec : u = t + Int.fract (u - t) + (⌊u - t⌋ : ℝ) := by
    rw [add_assoc, Int.fract_add_floor, add_sub_cancel]
  have hout : ¬(η ≤ Int.fract (u - t) ∧ Int.fract (u - t) ≤ 1 - η) := fun h => hu (Or.inr
    ⟨t + Int.fract (u - t), ⟨by linarith [h.1], by linarith [h.2]⟩, by
      show F.band a i _ = F.band a i _
      rw [← F.band_add_int a i (t + Int.fract (u - t)) 0 ⌊u - t⌋, ← hdec]⟩)
  have hne : ∀ δ : ℝ, ∀ n : ℤ, u = t + δ + n → δ ≠ 0 := by
    rintro δ n rfl rfl
    exact hut ((F.times_add_int n).2 (show F.core a i (t + 0) ∈ H.crossings by
      rw [add_zero, ht]; exact hp))
  by_cases hlow : Int.fract (u - t) < η
  · refine ⟨t, _, _, ht, hne _ _ hdec, hsub ⟨?_, hne _ _ hdec⟩, hdec⟩
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hf0]
    exact hlow
  · have hdec' : u = t + (Int.fract (u - t) - 1) + ((⌊u - t⌋ + 1 : ℤ) : ℝ) := by
      push_cast; linarith
    refine ⟨t, _, _, ht, hne _ _ hdec', hsub ⟨?_, hne _ _ hdec'⟩, hdec'⟩
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    by_contra h
    exact hout ⟨not_lt.1 hlow, by linarith⟩

/-- Near a point of the curves the faces of germs are read off by a function which is constant on
connected sets off the curves. -/
theorem exists_label {x : S} (hx : x ∉ H.complement) :
    ∃ N : Set S, IsOpen N ∧ x ∈ N ∧ ∃ lab : S → Set H.Dart,
      (∀ T ⊆ N ∩ H.complement, IsPreconnected T → ∀ z ∈ T, ∀ z' ∈ T, lab z = lab z') ∧
      ∀ y ∈ N, ∀ f L, F.Germ y f L → ∀ᶠ w in 𝓝[>] 0, lab (f w) = L := by
  by_cases hc : x ∈ H.crossings
  swap
  · exact F.exists_label_side hx hc
  set p : H.crossings := ⟨x, hc⟩
  set c := dartChart F.isTransverse p
  let lab : S → Set H.Dart := fun z =>
    {d' | ∃ q, c.chart z ∈ openQuadrant q ∧ F.SameFace (p, q) d'}
  have hlab : ∀ {z q}, c.chart z ∈ openQuadrant q → lab z = {d' | F.SameFace (p, q) d'} := by
    intro z q hq
    ext d'
    exact ⟨fun ⟨q', hq', h⟩ => eq_of_mem_openQuadrant hq' hq ▸ h, fun h => ⟨q, hq, h⟩⟩
  -- near the crossing the germs of the circles through it are seen in the chart
  have key : ∀ a, ∃ N : Set S, IsOpen N ∧ x ∈ N ∧ ∀ i u, F.core a i u ∈ N → u ∉ F.times a i →
      ∀ v, ∀ᶠ w in 𝓝[>] 0, lab (F.band a i (u, sgn v * w)) = F.sideFace a i u v := by
    intro a
    have hG : ∀ i t, F.core a i t = x → ∀ᶠ δ in 𝓝[≠] 0, ∀ j v, F.core a j (t + δ) ≠ x →
        (∃ t', F.core a j t' = x) → ∀ᶠ w in 𝓝[>] 0,
          lab (F.band a j (t + δ, sgn v * w)) = F.sideFace a j (t + δ) v := by
      intro i t ht
      have htT : t ∈ F.times a i := show F.core a i t ∈ H.crossings from ht.symm ▸ hc
      obtain ⟨s, hs⟩ := F.exists_sign a i htT
      have hp : (⟨F.core a i t, htT⟩ : H.crossings) = p := Subtype.ext ht
      rw [hp] at hs
      filter_upwards [(eventually_all.2 fun σ => eventually_all.2 fun v =>
        (hs σ v).eventually_onEdge.and (hs σ v).2), self_mem_nhdsWithin] with δ hev hδ j v _ hjt
      obtain ⟨t', ht'⟩ := hjt
      obtain ⟨rfl, -⟩ := F.eq_of_core_eq (ht.trans ht'.symm)
      obtain ⟨σ, hσ⟩ := exists_sgn_mul_pos hδ
      obtain ⟨hedge, hq⟩ := hev σ v
      rw [(hedge hσ).sideFace_eq]
      filter_upwards [(tendsto_sgn_mul v).eventually hq, eventually_sgn_mul_pos v] with w hw hwpos
      exact hlab (hw hσ hwpos).2
    obtain ⟨N, hN, hxN, hNG⟩ := F.exists_nhd_crossing a hc
      (G := fun s => ∀ j v, F.core a j s ≠ x → (∃ t', F.core a j t' = x) →
        ∀ᶠ w in 𝓝[>] 0, lab (F.band a j (s, sgn v * w)) = F.sideFace a j s v) hG
    refine ⟨N, hN, hxN, fun i u hu hut v => ?_⟩
    obtain ⟨t, δ, n, ht, -, hδG, rfl⟩ := hNG i u hu hut
    have := hδG i v (fun h => hut ((F.times_add_int n).2
      (show F.core a i (t + δ) ∈ H.crossings from h.symm ▸ hc))) ⟨t, ht⟩
    simp only [F.band_add_int, sideFace_add_int]
    exact this
  choose N hN hxN hNlab using key
  refine ⟨c.chart.source ∩ (N true ∩ N false),
    c.chart.open_source.inter ((hN _).inter (hN _)), ⟨c.mem_source, hxN _, hxN _⟩, lab, ?_, ?_⟩
  · intro T hT hTc z hz z' hz'
    have hne : ∀ y ∈ T, ∃ q, c.chart y ∈ openQuadrant q := fun y hy => exists_mem_openQuadrant
      (fun h0 => (hT hy).2 (Or.inr ((c.beta_iff y (hT hy).1.1).2 h0)))
      (fun h0 => (hT hy).2 (Or.inl ((c.alpha_iff y (hT hy).1.1).2 h0)))
    obtain ⟨q, hq⟩ := hne z hz
    obtain ⟨q', hq'⟩ := hne z' hz'
    have hQo : ∀ r, IsOpen (c.chart.source ∩ c.chart ⁻¹' openQuadrant r) := fun r =>
      c.chart.isOpen_inter_preimage (isOpen_openQuadrant r)
    have hmem := hTc.subset_left_of_subset_union
      (u := c.chart.source ∩ c.chart ⁻¹' openQuadrant q)
      (v := ⋃ (r) (_ : r ≠ q), c.chart.source ∩ c.chart ⁻¹' openQuadrant r) (hQo q)
      (isOpen_iUnion fun r => isOpen_iUnion fun _ => hQo r)
      (Set.disjoint_left.2 fun y hy hy' => by
        obtain ⟨r, hr, hyr⟩ := mem_iUnion₂.1 hy'
        exact hr (eq_of_mem_openQuadrant hyr.2 hy.2))
      (fun y hy => by
        obtain ⟨r, hr⟩ := hne y hy
        by_cases hrq : r = q
        exacts [Or.inl ⟨(hT hy).1.1, hrq ▸ hr⟩, Or.inr (mem_iUnion₂.2 ⟨r, hrq, (hT hy).1.1, hr⟩)])
      ⟨z, hz, (hT hz).1.1, hq⟩ hz'
    rw [hlab hq, hlab hq', eq_of_mem_openQuadrant hq' hmem.2]
  · rintro y ⟨hys, hyT, hyF⟩ f L hg
    cases hg with
    | side a i u v hu hy => exact hNlab a i u (by cases a <;> rwa [hy]) hu v
    | corner d hd =>
      have hyc : y ∈ H.crossings := hd ▸ d.1.2
      have h0 : c.chart y = 0 := by
        ext j
        fin_cases j
        · exact (c.beta_iff y hys).1 hyc.2
        · exact (c.alpha_iff y hys).1 hyc.1
      obtain ⟨p', q⟩ := d
      obtain rfl : p' = p :=
          Subtype.ext (hd.trans (by rw [← c.chart.left_inv hys, h0, c.symm_zero]))
      filter_upwards [self_mem_nhdsWithin] with w hw
      refine hlab ?_
      show c.chart (c.chart.symm (w • quadrant q)) ∈ openQuadrant q
      rw [c.chart.right_inv (c.mem_target _)]
      exact quadrant_smul_mem hw q

variable [CompactSpace S]

/-- The germs that lead into a disc region have one face. -/
theorem germ_eq_of_isDisc {R : H.Region}
    (hR : Nonempty (H.regionSet R ≃ₜ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1))
    {y y' : S} (hy : y ∉ H.complement) (hy' : y' ∉ H.complement) {f f' : ℝ → S}
    {L L' : Set H.Dart} (hg : F.Germ y f L) (hg' : F.Germ y' f' L')
    (hf : ∀ᶠ w in 𝓝[>] 0, f w ∈ H.regionSet R) (hf' : ∀ᶠ w in 𝓝[>] 0, f' w ∈ H.regionSet R) :
    L = L' := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) S
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  let _ := TopologicalSpace.metrizableSpaceMetric S
  set c := {x : S // x ∉ H.complement}
  have key : ∀ x : c, ∃ N : Set S, IsOpen N ∧ (x : S) ∈ N ∧ ∃ lab : S → Set H.Dart,
      (∀ T ⊆ N ∩ H.complement, IsPreconnected T → ∀ z ∈ T, ∀ z' ∈ T, lab z = lab z') ∧
      ∀ y ∈ N, ∀ f L, F.Germ y f L → ∀ᶠ w in 𝓝[>] 0, lab (f w) = L := fun x => F.exists_label x.2
  choose N hN hxN lab hlab hgerm using key
  have key' : ∀ x : c, ∃ r > 0, Metric.ball (x : S) (3 * r) ⊆ N x := fun x => by
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 (hN x) x (hxN x)
    exact ⟨r / 3, by linarith, by rwa [mul_div_cancel₀ r (by norm_num : (3 : ℝ) ≠ 0)]⟩
  choose r hr hrN using key'
  choose M hM hxM hMr hbox using fun x : c =>
    F.exists_germ_nhd x.2 Metric.isOpen_ball (Metric.mem_ball_self (hr x))
  have hMN : ∀ x, M x ⊆ N x := fun x => (hMr x).trans
    ((Metric.ball_subset_ball (by linarith [hr x])).trans (hrN x))
  let ι := {q : c × S // q.2 ∈ M q.1 ∩ H.regionSet R}
  let P : ι → Set S := fun q => connectedComponentIn (M q.1.1 ∩ H.complement) q.1.2
  have hmemP : ∀ q : ι, q.1.2 ∈ P q := fun q =>
    mem_connectedComponentIn ⟨q.2.1, regionSet_subset_complement R q.2.2⟩
  have hPsub : ∀ q : ι, P q ⊆ M q.1.1 ∩ H.complement := fun q => connectedComponentIn_subset _ _
  -- the label of a piece is the face of a germ which leads into it
  have hPgerm : ∀ q : ι, ∀ x : c, (q.1.1 : S) ∈ N x → M q.1.1 ⊆ N x →
      lab x q.1.2 = lab q.1.1 q.1.2 := by
    intro q x hx hsub
    obtain ⟨g, G, hgG, T, hTsub, hT, hzT, hgT⟩ :=
      hbox q.1.1 q.1.2 ⟨q.2.1, regionSet_subset_complement R q.2.2⟩
    obtain ⟨w, hwT, hw1, hw2⟩ :=
      (hgT.and ((hgerm x _ hx _ _ hgG).and (hgerm q.1.1 _ (hxN _) _ _ hgG))).exists
    rw [hlab x T (fun z hz => ⟨hsub (hTsub hz).1, (hTsub hz).2⟩) hT _ hzT _ hwT,
      hlab q.1.1 T (fun z hz => ⟨hMN _ (hTsub hz).1, (hTsub hz).2⟩) hT _ hzT _ hwT, hw1, hw2]
  have hmeet : ∀ i j : ι, (P i ∩ P j).Nonempty → lab i.1.1 i.1.2 = lab j.1.1 j.1.2 := by
    suffices h : ∀ i j : ι, r j.1.1 ≤ r i.1.1 → (P i ∩ P j).Nonempty →
        lab i.1.1 i.1.2 = lab j.1.1 j.1.2 by
      intro i j hij
      rcases le_total (r j.1.1) (r i.1.1) with hle | hle
      exacts [h i j hle hij, (h j i hle (inter_comm (P i) (P j) ▸ hij)).symm]
    rintro i j hle ⟨z, hzi, hzj⟩
    have hzi' := hMr _ (hPsub i hzi).1
    have hzj' := hMr _ (hPsub j hzj).1
    rw [Metric.mem_ball] at hzi' hzj'
    have hd : dist (j.1.1 : S) i.1.1 < 2 * r i.1.1 :=
      calc dist (j.1.1 : S) i.1.1 ≤ dist z (j.1.1 : S) + dist z i.1.1 := dist_triangle_left _ _ _
        _ < 2 * r i.1.1 := by linarith
    have hjN : (j.1.1 : S) ∈ N i.1.1 := hrN _ (Metric.mem_ball.2 (by linarith [hr i.1.1]))
    have hMj : M j.1.1 ⊆ N i.1.1 := fun x hx => hrN _ (Metric.mem_ball.2 (by
      have hx' := Metric.mem_ball.1 (hMr _ hx)
      linarith [dist_triangle x (j.1.1 : S) i.1.1]))
    rw [← hPgerm j i.1.1 hjN hMj,
      hlab i.1.1 (P i) (fun x hx => ⟨hMN _ (hPsub i hx).1, (hPsub i hx).2⟩)
        isPreconnected_connectedComponentIn _ (hmemP i) _ hzi,
      ← hlab i.1.1 (P j) (fun x hx => ⟨hMj (hPsub j hx).1, (hPsub j hx).2⟩)
        isPreconnected_connectedComponentIn _ (hmemP j) _ hzj]
  have hK : IsCompact (closure (H.regionSet R) \ ⋃ x, M x) :=
    IsCompact.diff isClosed_closure.isCompact (isOpen_iUnion hM)
  have hKR : closure (H.regionSet R) \ ⋃ x, M x ⊆ H.regionSet R := by
    rintro z ⟨hz, hzM⟩
    have hzc : z ∈ H.complement := by
      by_contra h
      exact hzM (mem_iUnion.2 ⟨⟨z, h⟩, hxM _⟩)
    exact F.mem_regionSet_of_mem_closure hzc hz
  have hpick : ∀ {x : S} (hx : x ∉ H.complement) {g : ℝ → S} {G : Set H.Dart}, F.Germ x g G →
      (∀ᶠ w in 𝓝[>] 0, g w ∈ H.regionSet R) → ∃ q : ι, lab q.1.1 q.1.2 = G := by
    intro x hx g G hG hgR
    obtain ⟨w, hwR, hwM, hwl⟩ := (hgR.and ((hG.tendsto.eventually
      ((hM ⟨x, hx⟩).mem_nhds (hxM ⟨x, hx⟩))).and (hgerm ⟨x, hx⟩ x (hxN ⟨x, hx⟩) g G hG))).exists
    exact ⟨⟨(⟨x, hx⟩, g w), hwM, hwR⟩, hwl⟩
  obtain ⟨i, rfl⟩ := hpick hy hg hf
  obtain ⟨j, rfl⟩ := hpick hy' hg' hf'
  refine label_eq_of_isDisc hR hK hKR P
    (fun q => ((hM _).inter F.isOpen_complement).connectedComponentIn)
    (fun q => subset_regionSet_of_isPreconnected isPreconnected_connectedComponentIn
      ((hPsub q).trans inter_subset_right) (hmemP q) q.2.2) ?_ ?_ (fun q => lab q.1.1 q.1.2)
    hmeet i j
  · intro z hz
    by_cases hzM : z ∈ ⋃ x, M x
    · obtain ⟨x, hx⟩ := mem_iUnion.1 hzM
      exact Or.inr (mem_iUnion.2 ⟨⟨(x, z), hx, hz⟩, hmemP ⟨(x, z), hx, hz⟩⟩)
    · exact Or.inl ⟨subset_closure hz, hzM⟩
  · intro q hsub
    obtain ⟨g, G, hgG, T, hTsub, hT, hzT, hgT⟩ :=
      hbox q.1.1 q.1.2 ⟨q.2.1, regionSet_subset_complement R q.2.2⟩
    exact q.1.1.2 (regionSet_subset_complement R (hsub (mem_closure_of_tendsto hgG.tendsto
      (hgT.mono fun w hw => hT.subset_connectedComponentIn hzT hTsub hw))))

omit [T2Space S] [CompactSpace S] in
theorem eventually_corner_mem (d : H.Dart) : ∀ᶠ w in 𝓝[>] (0 : ℝ),
    (dartChart F.isTransverse d.1).chart.symm (w • quadrant d.2) ∈
      H.regionSet (dartRegion F.isTransverse d) := by
  filter_upwards [self_mem_nhdsWithin] with w hw
  refine mem_regionSet_dartRegion _ d ((dartChart F.isTransverse d.1).symm_mem_source _) ?_
  rw [(dartChart F.isTransverse d.1).chart.right_inv ((dartChart F.isTransverse d.1).mem_target _)]
  exact quadrant_smul_mem hw d.2

/-- The darts of a disc region form one face. -/
theorem sameFace_of_isDisc {d d' : H.Dart}
    (hR : Nonempty (H.regionSet (dartRegion F.isTransverse d) ≃ₜ
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1))
    (h : dartRegion F.isTransverse d' = dartRegion F.isTransverse d) : F.SameFace d d' := by
  have hL := F.germ_eq_of_isDisc hR (notMem_complement_of_crossing d.1)
    (notMem_complement_of_crossing d'.1) (.corner d rfl) (.corner d' rfl)
    (F.eventually_corner_mem d) (h ▸ F.eventually_corner_mem d')
  show d' ∈ {x | F.SameFace d x}
  rw [hL]
  exact Relation.EqvGen.refl d'

/-- A side in the boundary of a disc region with a corner is on an edge of its face. -/
theorem exists_sameFace_onEdge {d : H.Dart}
    (hR : Nonempty (H.regionSet (dartRegion F.isTransverse d) ≃ₜ
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1))
    {a : Bool} {i : Fin m} {u : ℝ} {v : Bool} (hu : u ∉ F.times a i)
    (h : F.SideMem a i u v (dartRegion F.isTransverse d)) :
    ∃ d', F.OnEdge a i u v d' ∧ F.SameFace d d' := by
  have hy : F.core a i u ∉ H.complement := fun hc =>
    ((mem_complement_iff a).1 hc).1 (F.core_mem_circleUnion a i u)
  have hL := F.germ_eq_of_isDisc hR hy (notMem_complement_of_crossing d.1)
    (.side a i u v hu rfl) (.corner d rfl) h (F.eventually_corner_mem d)
  have hd : d ∈ F.sideFace a i u v := hL ▸ (Relation.EqvGen.refl d)
  obtain ⟨d', hd', hface⟩ := hd
  exact ⟨d', hd', hface.symm⟩

omit [CompactSpace S] in
/-- A side at a point of the closure of a region off the crossings lies in the region. -/
theorem exists_sideMem_of_mem_closure {R : H.Region} {a : Bool} {i : Fin m} {u : ℝ}
    (hu : u ∉ F.times a i) (hcl : F.core a i u ∈ closure (H.regionSet R)) :
    ∃ v, F.SideMem a i u v R := by
  have hy : F.core a i u ∉ H.complement := fun hc =>
    ((mem_complement_iff a).1 hc).1 (F.core_mem_circleUnion a i u)
  obtain ⟨M, hM, hyM, -, hbox⟩ := F.exists_germ_nhd hy isOpen_univ (mem_univ _)
  obtain ⟨z, hzM, hzR⟩ := mem_closure_iff.1 hcl M hM hyM
  obtain ⟨f, L, hg, T, hTsub, hT, hzT, hfT⟩ :=
    hbox z ⟨hzM, regionSet_subset_complement R hzR⟩
  have hTR : T ⊆ H.regionSet R :=
    subset_regionSet_of_isPreconnected hT (hTsub.trans inter_subset_right) hzT hzR
  cases hg with
  | corner d hd => exact absurd (show F.core a i u ∈ H.crossings from hd ▸ d.1.2) hu
  | side b j s v hs hsy =>
    obtain rfl : b = a := by
      by_contra hne
      obtain rfl : b = !a := by cases a <;> cases b <;> simp_all
      exact hu ((mem_crossings_iff a).2
        ⟨F.core_mem_circleUnion a i u, hsy ▸ F.core_mem_circleUnion (!a) j s⟩)
    obtain ⟨rfl, n, rfl⟩ := F.eq_of_core_eq hsy.symm
    exact ⟨v, hfT.mono fun w hw => F.band_add_int b i u _ n ▸ hTR hw⟩

end Canon.Floer.Heegaard.CurveSystem.CurveFrame

end
