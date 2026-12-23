import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Finite
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Bands
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Darts

/-!
# Bands along the circles of a transverse system, and its darts

A frame of a transverse curve system is an oriented band along each circle. At each time at which
a circle meets a crossing the two directions along it and the two sides of it are the four darts
of the crossing; off these times each side of the circle lies in one region, the same along a gap.

## Main results

* `Canon.Floer.Heegaard.CurveSystem.exists_frame`: a frame exists;
* `Canon.Floer.Heegaard.CurveSystem.CurveFrame.exists_sign`: the darts at a time;
* `Canon.Floer.Heegaard.CurveSystem.CurveFrame.sideMem_congr`: the side is constant on gaps;
* `Canon.Floer.Heegaard.CurveSystem.CurveFrame.exists_next`: the next crossing.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Floer.Heegaard.CurveSystem

open Nice

/-- The linear map which turns the axis of a family of curves to the horizontal one. -/
def axisMap : Bool → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)
  | true => ContinuousLinearMap.id ℝ _
  | false => (pairEquiv.symm : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (-ContinuousLinearMap.fst ℝ ℝ ℝ)).comp
        (pairEquiv : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ))

theorem axisMap_false_apply (v : EuclideanSpace ℝ (Fin 2)) :
    axisMap false v 0 = v 1 ∧ axisMap false v 1 = -v 0 := by
  simp [axisMap]

theorem det_axisMap_pos : ∀ a, 0 < (axisMap a).det
  | true => by simp [axisMap, ContinuousLinearMap.det]
  | false => by
    rw [ContinuousLinearMap.det,
      ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, axisMap_false_apply]

/-- The signs of the coordinates along and across an axis decide the quadrant. -/
theorem mem_openQuadrant_quad {a σ v : Bool} {x : EuclideanSpace ℝ (Fin 2)}
    (h0 : 0 < sgn σ * axisMap a x 0) (h1 : 0 < sgn v * axisMap a x 1) :
    x ∈ openQuadrant (quad a σ v) := by
  cases a <;> simp only [axisMap_false_apply] at h0 h1 <;> cases σ <;> cases v <;>
    simp [axisMap] at h0 h1 <;> constructor <;> simp [quad, quadrant] <;> linarith

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {m k : ℕ}

/-- Oriented bands along the circles of a transverse system of disjoint circles. -/
structure CurveFrame (H : CurveSystem S m k) (o : ManifoldOrientation (𝓡 2) S) where
  /-- The system is transverse. -/
  isTransverse : H.IsTransverse o
  /-- The band along a circle of either family. -/
  band : Bool → Fin m → ℝ × ℝ → S
  isOrientedBand : ∀ a i, IsOrientedBand o (band a i)
  range_core : ∀ a i, (range fun t => band a i (t, (0 : ℝ))) = H.circle a i
  disjoint : ∀ a, Pairwise (Disjoint on H.circle a)

variable {H : CurveSystem S m k} {o : ManifoldOrientation (𝓡 2) S}

/-- A transverse system of disjoint smooth circles has a frame. -/
theorem exists_frame [T2Space S] (hT : H.IsTransverse o)
    (hA : ∀ i, ∃ f : Circle → S, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ f ∧ range f = H.alpha i)
    (hB : ∀ i, ∃ f : Circle → S, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ f ∧ range f = H.beta i)
    (hAd : Pairwise (Disjoint on H.alpha)) (hBd : Pairwise (Disjoint on H.beta)) :
    Nonempty (H.CurveFrame o) := by
  have h : ∀ a i, ∃ e, IsOrientedBand o e ∧ (range fun t => e (t, (0 : ℝ))) = H.circle a i := by
    intro a i
    obtain ⟨f, hf, hr⟩ : ∃ f : Circle → S,
        Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ f ∧ range f = H.circle a i := by
      cases a
      exacts [hB i, hA i]
    exact hr ▸ exists_orientedBand o hf
  choose e he hr using h
  exact ⟨⟨hT, e, he, hr, fun a => by cases a; exacts [hBd, hAd]⟩⟩

namespace CurveFrame

variable (F : H.CurveFrame o)

/-- The point of a circle at a time. -/
abbrev core (a : Bool) (i : Fin m) (t : ℝ) : S := F.band a i (t, 0)

/-- The times at which a circle is at a crossing. -/
def times (a : Bool) (i : Fin m) : Set ℝ := {t | F.core a i t ∈ H.crossings}

/-- The points off the other family and off the other circles of the same family. -/
def avoid (_F : H.CurveFrame o) (a : Bool) (i : Fin m) : Set S :=
  (H.circleUnion (!a) ∪ ⋃ j : {j // j ≠ i}, H.circle a j)ᶜ

theorem continuous_band (a : Bool) (i : Fin m) : Continuous (F.band a i) :=
  (F.isOrientedBand a i).1.contMDiff.continuous

theorem band_add_int (a : Bool) (i : Fin m) (t w : ℝ) (n : ℤ) :
    F.band a i (t + n, w) = F.band a i (t, w) :=
  (F.isOrientedBand a i).1.apply_add_int t w n

theorem eq_of_band_eq {a : Bool} {i : Fin m} {t w t' w' : ℝ}
    (h : F.band a i (t, w) = F.band a i (t', w')) : w = w' ∧ ∃ n : ℤ, t' = t + n :=
  (F.isOrientedBand a i).1.injective_mod _ _ h

theorem core_mem_circle (a : Bool) (i : Fin m) (t : ℝ) : F.core a i t ∈ H.circle a i :=
  F.range_core a i ▸ mem_range_self t

theorem core_mem_circleUnion (a : Bool) (i : Fin m) (t : ℝ) : F.core a i t ∈ H.circleUnion a :=
  mem_iUnion.2 ⟨i, F.core_mem_circle a i t⟩

theorem exists_core_eq {a : Bool} {x : S} (hx : x ∈ H.circleUnion a) :
    ∃ i t, F.core a i t = x := by
  obtain ⟨i, hi⟩ := mem_iUnion.1 hx
  rw [← F.range_core a i] at hi
  exact ⟨i, hi⟩

theorem eq_of_core_eq {a : Bool} {i j : Fin m} {t t' : ℝ} (h : F.core a i t = F.core a j t') :
    i = j ∧ ∃ n : ℤ, t' = t + n := by
  obtain rfl : i = j := by
    by_contra hne
    exact Set.disjoint_left.1 (F.disjoint a hne) (F.core_mem_circle a i t)
      (h ▸ F.core_mem_circle a j t')
  exact ⟨rfl, (F.eq_of_band_eq h).2⟩

include F in
theorem isCompact_circle (a : Bool) (i : Fin m) : IsCompact (H.circle a i) := by
  have h : H.circle a i = F.core a i '' Icc 0 1 := by
    rw [← F.range_core a i]
    refine Subset.antisymm ?_ (image_subset_range _ _)
    rintro _ ⟨t, rfl⟩
    refine ⟨Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, ?_⟩
    show F.band a i (Int.fract t, 0) = F.band a i (t, 0)
    rw [← F.band_add_int a i (Int.fract t) 0 ⌊t⌋, Int.fract_add_floor]
  rw [h]
  exact isCompact_Icc.image ((F.continuous_band a i).comp (Continuous.prodMk_left 0))

variable [T2Space S]

include F in
theorem isClosed_circleUnion (a : Bool) : IsClosed (H.circleUnion a) :=
  isClosed_iUnion_of_finite fun i => (F.isCompact_circle a i).isClosed

include F in
theorem finite_crossings : H.crossings.Finite :=
  CurveSystem.finite_crossings (F.isCompact_circle true) (F.isCompact_circle false) F.isTransverse

theorem isOpen_avoid (a : Bool) (i : Fin m) : IsOpen (F.avoid a i) :=
  ((F.isClosed_circleUnion !a).union
    (isClosed_iUnion_of_finite fun j : {j // j ≠ i} =>
      (F.isCompact_circle a j).isClosed)).isOpen_compl

omit [T2Space S] in
theorem core_mem_avoid {a : Bool} {i : Fin m} {t : ℝ} (ht : t ∉ F.times a i) :
    F.core a i t ∈ F.avoid a i := by
  rintro (h | h)
  · exact ht ((mem_crossings_iff a).2 ⟨F.core_mem_circleUnion a i t, h⟩)
  · obtain ⟨⟨j, hj⟩, hjt⟩ := mem_iUnion.1 h
    exact Set.disjoint_left.1 (F.disjoint a hj) hjt (F.core_mem_circle a i t)

omit [T2Space S] in
theorem band_mem_complement {a : Bool} {i : Fin m} {t w : ℝ} (hw : w ≠ 0)
    (h : F.band a i (t, w) ∈ F.avoid a i) : F.band a i (t, w) ∈ H.complement := by
  refine (mem_complement_iff a).2 ⟨fun hz => ?_, fun hz => h (Or.inl hz)⟩
  obtain ⟨j, s, hs⟩ := F.exists_core_eq hz
  by_cases hj : j = i
  · subst hj
    exact hw (F.eq_of_band_eq hs).1.symm
  · exact h (Or.inr (mem_iUnion.2 ⟨⟨j, hj⟩, hs ▸ F.core_mem_circle a j s⟩))

/-- Around a time off the crossings a small square of the band stays in a given neighbourhood and
meets the curves on the core alone. -/
theorem exists_box {a : Bool} {i : Fin m} {u : ℝ} (hu : u ∉ F.times a i) {U : Set S}
    (hU : IsOpen U) (huU : F.core a i u ∈ U) :
    ∃ ε > (0 : ℝ), ∀ u' w : ℝ, |u' - u| < ε → |w| < ε →
      F.band a i (u', w) ∈ U ∩ F.avoid a i := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1
    ((hU.inter (F.isOpen_avoid a i)).preimage (F.continuous_band a i)) (u, 0)
    ⟨huU, F.core_mem_avoid hu⟩
  refine ⟨ε, hε, fun u' w h1 h2 => hb ?_⟩
  simp only [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, sub_zero, max_lt_iff]
  exact ⟨h1, h2⟩

/-- One side of the band near a time lies in a region. -/
def SideMem (a : Bool) (i : Fin m) (u : ℝ) (v : Bool) (R : H.Region) : Prop :=
  ∀ᶠ w in 𝓝[>] 0, F.band a i (u, sgn v * w) ∈ H.regionSet R

omit [T2Space S] in
theorem sideMem_unique {a : Bool} {i : Fin m} {u : ℝ} {v : Bool} {R R' : H.Region}
    (h : F.SideMem a i u v R) (h' : F.SideMem a i u v R') : R = R' := by
  obtain ⟨w, hw, hw'⟩ := (h.and h').exists
  exact eq_of_mem_regionSet hw hw'

theorem exists_eventually_sideMem {a : Bool} {i : Fin m} {u : ℝ} (hu : u ∉ F.times a i)
    (v : Bool) : ∃ R, ∀ᶠ u' in 𝓝 u, F.SideMem a i u' v R := by
  obtain ⟨ε, hε, hbox⟩ := F.exists_box hu isOpen_univ (mem_univ _)
  set g : ℝ × ℝ → S := fun q => F.band a i (q.1, sgn v * q.2)
  set T := g '' (Ioo (u - ε) (u + ε) ×ˢ Ioo 0 ε)
  have hT : IsPreconnected T := (isPreconnected_Ioo.prod isPreconnected_Ioo).image _
    ((F.continuous_band a i).comp
      (continuous_fst.prodMk (continuous_const.mul continuous_snd))).continuousOn
  have hsub : T ⊆ H.complement := by
    rintro _ ⟨⟨u', w⟩, ⟨⟨h1, h2⟩, hw, hwε⟩, rfl⟩
    have hne : sgn v * w ≠ 0 := mul_ne_zero (by cases v <;> simp) hw.ne'
    refine F.band_mem_complement hne (hbox u' _ ?_ ?_).2
    · rw [abs_lt]; constructor <;> linarith
    · rw [abs_mul, show |sgn v| = 1 by cases v <;> simp, one_mul, abs_of_pos hw]; exact hwε
  have hz : g (u, ε / 2) ∈ T :=
    ⟨_, ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, rfl⟩
  refine ⟨ConnectedComponents.mk ⟨_, hsub hz⟩, ?_⟩
  filter_upwards [Ioo_mem_nhds (show u - ε < u by linarith) (show u < u + ε by linarith)]
    with u' hu'
  filter_upwards [Ioo_mem_nhdsGT hε] with w hw
  exact subset_regionSet_of_isPreconnected hT hsub hz (mem_regionSet.2 ⟨_, rfl⟩)
    ⟨(u', w), ⟨hu', hw⟩, rfl⟩

theorem exists_sideMem {a : Bool} {i : Fin m} {u : ℝ} (hu : u ∉ F.times a i) (v : Bool) :
    ∃ R, F.SideMem a i u v R :=
  let ⟨R, hR⟩ := F.exists_eventually_sideMem hu v
  ⟨R, hR.self_of_nhds⟩

/-- Along a piece of a circle free of crossings a side stays in one region. -/
theorem sideMem_congr {a : Bool} {i : Fin m} {u u' : ℝ} (h : ∀ x ∈ uIcc u u', x ∉ F.times a i)
    {v : Bool} {R : H.Region} (hR : F.SideMem a i u v R) : F.SideMem a i u' v R := by
  set A := {x | ∀ᶠ y in 𝓝 x, F.SideMem a i y v R}
  set B := {x | ∃ R', R' ≠ R ∧ ∀ᶠ y in 𝓝 x, F.SideMem a i y v R'}
  have hA : IsOpen A := isOpen_setOfPred_eventually_nhds
  have hB : IsOpen B := by
    rw [show B = ⋃ (R') (_ : R' ≠ R), {x | ∀ᶠ y in 𝓝 x, F.SideMem a i y v R'} by ext; simp [B]]
    exact isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_setOfPred_eventually_nhds
  have hAB : Disjoint A B := Set.disjoint_left.2 fun x hx ⟨R', hne, hx'⟩ =>
    hne (F.sideMem_unique hx'.self_of_nhds hx.self_of_nhds)
  have hcov : uIcc u u' ⊆ A ∪ B := fun x hx => by
    obtain ⟨R', hR'⟩ := F.exists_eventually_sideMem (h x hx) v
    by_cases hRR : R' = R
    · subst hRR
      exact Or.inl hR'
    · exact Or.inr ⟨R', hRR, hR'⟩
  have hu : u ∈ A := by
    obtain ⟨R', hR'⟩ := F.exists_eventually_sideMem (h u left_mem_uIcc) v
    show ∀ᶠ y in 𝓝 u, F.SideMem a i y v R
    rwa [F.sideMem_unique hR hR'.self_of_nhds]
  have hsub : uIcc u u' ⊆ A :=
    (isPreconnected_uIcc).subset_left_of_subset_union hA hB hAB hcov ⟨u, left_mem_uIcc, hu⟩
  exact (hsub right_mem_uIcc).self_of_nhds

/-- The parity of a quadrant named by signs with a common factor. -/
theorem quad_mod_two : ∀ a s σ v : Bool,
    (quad a (s == σ) (s == v)).val % 2 = if (σ == v) == a then 0 else 1 := by decide

/-- The quadrant of the dart `d` holds the part of the band in direction `σ` and on side `v` of
the time `t`. -/
def DartAt (a : Bool) (i : Fin m) (t : ℝ) (σ v : Bool) (d : H.Dart) : Prop :=
  (d.1 : S) = F.core a i t ∧ ∀ᶠ u in 𝓝[≠] (0 : ℝ), ∀ᶠ w in 𝓝[≠] (0 : ℝ),
    0 < sgn σ * u → 0 < sgn v * w →
      F.band a i (t + u, w) ∈ (dartChart F.isTransverse d.1).chart.source ∧
        (dartChart F.isTransverse d.1).chart (F.band a i (t + u, w)) ∈ openQuadrant d.2

variable {F}

omit [T2Space S] in
theorem DartAt.mem_times {a : Bool} {i : Fin m} {t : ℝ} {σ v : Bool} {d : H.Dart}
    (h : F.DartAt a i t σ v d) : t ∈ F.times a i :=
  show F.core a i t ∈ H.crossings from h.1 ▸ d.1.2

theorem tendsto_sgn_mul (v : Bool) :
    Tendsto (fun w : ℝ => sgn v * w) (𝓝[>] 0) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · exact tendsto_nhdsWithin_of_tendsto_nhds
      ((continuous_const.mul continuous_id).tendsto' 0 0 (mul_zero _))
  · exact eventually_nhdsWithin_of_forall fun w hw =>
      mul_ne_zero (by cases v <;> simp) (ne_of_gt hw)

theorem eventually_sgn_mul_pos (v : Bool) :
    ∀ᶠ w : ℝ in 𝓝[>] 0, 0 < sgn v * (sgn v * w) :=
  eventually_nhdsWithin_of_forall fun w hw => by rwa [← mul_assoc, sgn_mul_self, one_mul]

omit [T2Space S] in
theorem DartAt.eq {a : Bool} {i : Fin m} {t : ℝ} {σ v : Bool} {d d' : H.Dart}
    (h : F.DartAt a i t σ v d) (h' : F.DartAt a i t σ v d') : d = d' := by
  obtain ⟨u, ⟨hu, hu'⟩, hpos⟩ :=
    (((tendsto_sgn_mul σ).eventually (h.2.and h'.2)).and (eventually_sgn_mul_pos σ)).exists
  obtain ⟨w, ⟨hw, hw'⟩, hwpos⟩ :=
    (((tendsto_sgn_mul v).eventually (hu.and hu')).and (eventually_sgn_mul_pos v)).exists
  have h1 : d.1 = d'.1 := Subtype.ext (h.1.trans h'.1.symm)
  obtain ⟨p, q⟩ := d
  obtain ⟨p', q'⟩ := d'
  obtain rfl : p = p' := h1
  exact Prod.ext rfl (eq_of_mem_openQuadrant (hw hpos hwpos).2 (hw' hpos hwpos).2)

variable (F)

omit [T2Space S] in
/-- The darts at a time: up to one common sign, direction and side are the signs in the chart. -/
theorem exists_sign (a : Bool) (i : Fin m) {t : ℝ} (ht : t ∈ F.times a i) :
    ∃ s : Bool, ∀ σ v, F.DartAt a i t σ v (⟨_, ht⟩, quad a (s == σ) (s == v)) := by
  set c := dartChart F.isTransverse (⟨_, ht⟩ : H.crossings)
  have hs : F.core a i t ∈ c.chart.source := c.mem_source
  have haxis : ∀ᶠ t' in 𝓝 t, axisMap a (c.chart (F.core a i t')) 1 = 0 := by
    have hW : IsOpen ((fun t' => F.core a i t') ⁻¹' c.chart.source) :=
      c.chart.open_source.preimage ((F.continuous_band a i).comp (Continuous.prodMk_left 0))
    filter_upwards [hW.mem_nhds hs] with t' ht'
    cases a
    · simp only [axisMap_false_apply, neg_eq_zero]
      exact (c.beta_iff _ ht').1 (F.core_mem_circleUnion false i t')
    · simp only [axisMap, ContinuousLinearMap.id_apply]
      exact (c.alpha_iff _ ht').1 (F.core_mem_circleUnion true i t')
  obtain ⟨s, hsign⟩ := (F.isOrientedBand a i).exists_sign c.isPositive (axisMap a)
    (det_axisMap_pos a) hs c.apply_eq_zero haxis
  refine ⟨s, fun σ v => ⟨rfl, hsign.mono fun u hu => hu.mono fun w hw hσ hv => ?_⟩⟩
  have key : ∀ (b : Bool) (x y : ℝ), 0 < sgn s * x * y → 0 < sgn b * x →
      0 < sgn (s == b) * y := fun b x y h1 h2 => by
    rw [sgn_beq]
    refine pos_of_mul_pos_left (b := x * x) ?_ (mul_self_nonneg x)
    calc (0 : ℝ) < (sgn s * x * y) * (sgn b * x) := mul_pos h1 h2
      _ = sgn s * sgn b * y * (x * x) := by ring
  exact ⟨hw.1, mem_openQuadrant_quad (key σ u _ hw.2.1 hσ) (key v w _ hw.2.2 hv)⟩

omit [T2Space S] in
/-- Every dart is at a time of the circle of either family through its crossing. -/
theorem exists_dartAt (a : Bool) (d : H.Dart) : ∃ i t σ v, F.DartAt a i t σ v d := by
  obtain ⟨i, t, ht⟩ := F.exists_core_eq (a := a) ((mem_crossings_iff a).1 d.1.2).1
  have htt : t ∈ F.times a i := show F.core a i t ∈ H.crossings from ht ▸ d.1.2
  obtain ⟨s, hs⟩ := F.exists_sign a i htt
  obtain ⟨σ', v', hq⟩ := exists_quad_eq a d.2
  refine ⟨i, t, s == σ', s == v', ?_⟩
  have hd : d = (⟨_, htt⟩, quad a σ' v') := Prod.ext (Subtype.ext ht.symm) hq.symm
  have key : ∀ b : Bool, (s == (s == b)) = b := fun b => by cases s <;> cases b <;> rfl
  have := hs (s == σ') (s == v')
  rw [key, key] at this
  exact hd ▸ this

variable {F}

theorem beq_cancel : ∀ {s b b' : Bool}, (s == b) = (s == b') → b = b' := by decide

omit [T2Space S] in
theorem DartAt.add_int {a : Bool} {i : Fin m} {t : ℝ} {σ v : Bool} {d : H.Dart}
    (h : F.DartAt a i t σ v d) (n : ℤ) : F.DartAt a i (t + n) σ v d := by
  refine ⟨h.1.trans (F.band_add_int a i t 0 n).symm, ?_⟩
  simp only [add_right_comm t (n : ℝ), F.band_add_int]
  exact h.2

omit [T2Space S] in
/-- A dart is at only one time, direction and side of one circle of each family. -/
theorem DartAt.rep_eq {a : Bool} {i i' : Fin m} {t t' : ℝ} {σ σ' v v' : Bool} {d : H.Dart}
    (h : F.DartAt a i t σ v d) (h' : F.DartAt a i' t' σ' v' d) :
    i' = i ∧ σ' = σ ∧ v' = v ∧ ∃ n : ℤ, t' = t + n := by
  obtain ⟨rfl, n, rfl⟩ := F.eq_of_core_eq (h.1.symm.trans h'.1)
  obtain ⟨s, hs⟩ := F.exists_sign a i h'.mem_times
  have e : quad a (s == σ) (s == v) = quad a (s == σ') (s == v') :=
    congrArg Prod.snd (((hs σ v).eq (h.add_int n)).trans ((hs σ' v').eq h').symm)
  obtain ⟨e1, e2⟩ := quad_injective _ _ _ _ _ e
  exact ⟨rfl, (beq_cancel e1).symm, (beq_cancel e2).symm, n, rfl⟩

omit [T2Space S] in
theorem DartAt.flip_side {a : Bool} {i : Fin m} {t : ℝ} {σ v : Bool} {d : H.Dart}
    (h : F.DartAt a i t σ v d) : F.DartAt a i t σ (!v) (H.flipDart a d) := by
  obtain ⟨s, hs⟩ := F.exists_sign a i h.mem_times
  rw [h.eq (hs σ v)]
  convert hs σ (!v) using 1
  simp only [flipDart, ← quad_not]
  congr 1
  cases s <;> cases v <;> rfl

omit [T2Space S] in
theorem DartAt.flip_direction {a : Bool} {i : Fin m} {t : ℝ} {σ v : Bool} {d : H.Dart}
    (h : F.DartAt a i t σ v d) : F.DartAt a i t (!σ) v (H.flipDart (!a) d) := by
  obtain ⟨s, hs⟩ := F.exists_sign a i h.mem_times
  rw [h.eq (hs σ v)]
  convert hs (!σ) v using 1
  simp only [flipDart, ← quad_not_left]
  congr 1
  cases s <;> cases σ <;> rfl

omit [T2Space S] in
/-- The quadrant parity of a dart, read from its direction and side. -/
theorem DartAt.parity {a : Bool} {i : Fin m} {t : ℝ} {σ v : Bool} {d : H.Dart}
    (h : F.DartAt a i t σ v d) : d.2.val % 2 = if (σ == v) == a then 0 else 1 := by
  obtain ⟨s, hs⟩ := F.exists_sign a i h.mem_times
  rw [h.eq (hs σ v)]
  exact quad_mod_two a s σ v

omit [T2Space S] in
theorem DartAt.eventually_sideMem {a : Bool} {i : Fin m} {t : ℝ} {σ v : Bool} {d : H.Dart}
    (h : F.DartAt a i t σ v d) :
    ∀ᶠ u in 𝓝[≠] 0, 0 < sgn σ * u → F.SideMem a i (t + u) v (dartRegion F.isTransverse d) := by
  filter_upwards [h.2] with u hu hpos
  filter_upwards [(tendsto_sgn_mul v).eventually hu, eventually_sgn_mul_pos v] with w hw hwpos
  exact mem_regionSet_dartRegion _ d (hw hpos hwpos).1 (hw hpos hwpos).2

variable (F)

omit [T2Space S] in
theorem times_add_int {a : Bool} {i : Fin m} {t : ℝ} (n : ℤ) :
    t + n ∈ F.times a i ↔ t ∈ F.times a i := by
  simp only [times, mem_ofPred_eq, core, F.band_add_int]

theorem isClosed_times (a : Bool) (i : Fin m) : IsClosed (F.times a i) :=
  F.finite_crossings.isClosed.preimage ((F.continuous_band a i).comp (Continuous.prodMk_left 0))

theorem eventually_notMem_times (a : Bool) (i : Fin m) (t : ℝ) :
    ∀ᶠ u in 𝓝[≠] (0 : ℝ), t + u ∉ F.times a i := by
  set g := fun u : ℝ => F.core a i (t + u)
  have hg : Continuous g :=
    ((F.continuous_band a i).comp (Continuous.prodMk_left 0)).comp (by fun_prop)
  have hopen : IsOpen (H.crossings \ {F.core a i t})ᶜ :=
    (F.finite_crossings.subset sdiff_subset).isClosed.isOpen_compl
  have h0 : g 0 ∈ (H.crossings \ {F.core a i t})ᶜ := by simp [g]
  filter_upwards [nhdsWithin_le_nhds (hg.continuousAt.preimage_mem_nhds (hopen.mem_nhds h0)),
    nhdsWithin_le_nhds (Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos),
    self_mem_nhdsWithin] with u h1 h2 h3 h4
  have heq : F.core a i t = g u := by
    by_contra hne
    exact h1 ⟨h4, fun h => hne h.symm⟩
  obtain ⟨-, n, hn⟩ := F.eq_of_band_eq heq
  have hu : (n : ℝ) = u := by linarith
  have hn0 : n = 0 := by
    have h5 : ((-1 : ℤ) : ℝ) < n ∧ (n : ℝ) < ((1 : ℤ) : ℝ) := by
      push_cast; constructor <;> linarith [h2.1, h2.2]
    rw [Int.cast_lt, Int.cast_lt] at h5
    omega
  exact h3 (by rw [← hu, hn0, Int.cast_zero]; exact rfl)

/-- On a crossed circle each time has a next crossing in either direction. -/
theorem exists_next {a : Bool} {i : Fin m} (hne : (F.times a i).Nonempty) (u : ℝ) (σ : Bool) :
    ∃ t ∈ F.times a i, 0 < sgn σ * (t - u) ∧
      ∀ x, 0 < sgn σ * (x - u) → 0 < sgn σ * (t - x) → x ∉ F.times a i := by
  obtain ⟨t₀, ht₀⟩ := hne
  obtain ⟨δ, hδ, hfree⟩ := Metric.mem_nhdsWithin_iff.1 (F.eventually_notMem_times a i u)
  set g := fun x => sgn σ * (x - u)
  obtain ⟨x₀, hx₀, hx₀1, hx₀2⟩ :
      ∃ x ∈ F.times a i, 0 < sgn σ * (x - u) ∧ sgn σ * (x - u) ≤ 1 := by
    cases σ
    · refine ⟨t₀ + ((-⌊t₀ - u⌋ - 1 : ℤ) : ℝ), (F.times_add_int _).2 ht₀, ?_, ?_⟩ <;>
        push_cast <;> simp only [sgn_false] <;>
        nlinarith [Int.floor_le (t₀ - u), Int.lt_floor_add_one (t₀ - u)]
    · refine ⟨t₀ + ((-⌈t₀ - u⌉ + 1 : ℤ) : ℝ), (F.times_add_int _).2 ht₀, ?_, ?_⟩ <;>
        push_cast <;> simp only [sgn_true] <;>
        nlinarith [Int.le_ceil (t₀ - u), Int.ceil_lt_add_one (t₀ - u)]
  have hnear : ∀ x ∈ F.times a i, 0 < g x → δ ≤ g x := fun x hx h0 => by
    by_contra! hlt
    have habs : |x - u| = g x := by
      rw [← abs_of_pos h0, abs_mul, show |sgn σ| = 1 by cases σ <;> simp, one_mul]
    refine hfree ⟨?_, ?_⟩ (show u + (x - u) ∈ F.times a i by rwa [add_sub_cancel])
    · rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, habs]; exact hlt
    · intro h
      have hh : x - u = 0 := h
      simp [g, hh] at h0
  have hK : IsCompact (F.times a i ∩ Icc (u - 1) (u + 1) ∩ {x | δ ≤ g x}) :=
    ((isCompact_Icc.inter_left (F.isClosed_times a i))).inter_right
      (isClosed_le continuous_const (by fun_prop))
  have hx₀K : x₀ ∈ F.times a i ∩ Icc (u - 1) (u + 1) ∩ {x | δ ≤ g x} := by
    refine ⟨⟨hx₀, ?_⟩, hnear _ hx₀ hx₀1⟩
    cases σ <;> simp only [sgn_true, sgn_false] at hx₀1 hx₀2 <;> constructor <;> linarith
  obtain ⟨t, ⟨⟨ht, -⟩, htδ⟩, hmin⟩ :=
    hK.exists_isMinOn ⟨x₀, hx₀K⟩ (show Continuous g by fun_prop).continuousOn
  refine ⟨t, ht, hδ.trans_le htδ, fun x h1 h2 hx => ?_⟩
  have hlt : g x < g t := by simp only [g]; cases σ <;> simp at h2 ⊢ <;> linarith
  have hle : g t ≤ g x₀ := hmin hx₀K
  have hxK : x ∈ F.times a i ∩ Icc (u - 1) (u + 1) ∩ {x | δ ≤ g x} := by
    refine ⟨⟨hx, ?_⟩, hnear _ hx h1⟩
    simp only [g] at hlt hle
    cases σ <;> simp only [sgn_true, sgn_false] at h1 hx₀2 hlt hle <;> constructor <;> linarith
  exact (not_le.2 hlt) (hmin hxK)

end CurveFrame

end Canon.Floer.Heegaard.CurveSystem

end
