/-
The times at which trajectories cross an adapted surface are bounded.
-/
import Canon.Geometry.Manifold.Euclidean.Boundary.Orientation.Charts
import Canon.Lemmas.Manifold.CurveReach
import Canon.Lemmas.Sutured.Decomposition.DecomposedDiagram.HeightAlongCurves
import Canon.Lemmas.Sutured.DiagramOfField.Reach

/-!
# A bound for crossing times

Suppose the crossing times of trajectories from the level zero were unbounded above.  In the limit
a crossing would be a point of the surface on the boundary, the foot of an endless backward
curve from a zero above the level.  Such feet are finitely many, and the nearby boundary points
of the surface are crossings of points of the first edges; these would accumulate at the circle
of the zero, which misses the first edges.  The data used are kept in one structure, so that the
bound below follows from the one above for the opposite field.

## Main definitions and results

* `Sutured.IsCrossingSide`: the data.
* `Sutured.IsCrossingSide.exists_bound`: the bound.
* `Sutured.IsHeightFlow.finite_feet`: the feet of endless curves from a saddle are finitely many.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Manifold

noncomputable section

namespace Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- What bounds the crossing times from above: the field `u` with height `g`, the starting points
`W` of level zero with their crossings of the closed set `Sc`, the starting points `A` of those
that end on the boundary, and the traces `Uc` of the endless curves. -/
structure IsCrossingSide (u : ∀ q : M, TangentSpace (𝓡∂ 3) q) (g : M → ℝ) (W A Uc Sc : Set M) :
    Prop where
  /-- The field is smooth. -/
  contMDiff : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ fun q => (⟨q, u q⟩ : TangentBundle (𝓡∂ 3) M)
  /-- The height is continuous. -/
  continuous : Continuous g
  /-- It increases along the field. -/
  height_lt : ∀ (c : ℝ → M) (a b : ℝ), a < b → IsMIntegralCurveOn c u (Icc a b) → u (c a) ≠ 0 →
    g (c a) < g (c b)
  /-- It decreases along the opposite field. -/
  height_lt_neg : ∀ (c : ℝ → M) (a b : ℝ), a < b →
    IsMIntegralCurveOn c (fun q => -u q) (Icc a b) → -u (c a) ≠ 0 → -g (c a) < -g (c b)
  /-- Between heights that are not extreme no curve leaves the interior. -/
  mem_interior_iff : ∀ (c : ℝ → M) (a b : ℝ), a ≤ b → IsMIntegralCurveOn c u (Icc a b) →
    |g (c a)| < 1 → |g (c b)| < 1 → (c a ∈ (𝓡∂ 3).interior M ↔ c b ∈ (𝓡∂ 3).interior M)
  /-- The zeros are finitely many. -/
  finite_zeros : {q | u q = 0}.Finite
  /-- They are interior, off the level zero and the extreme levels, and off the surface. -/
  of_zero : ∀ p, u p = 0 → p ∈ (𝓡∂ 3).interior M ∧ |g p| < 1 ∧ g p ≠ 0 ∧ p ∉ Sc
  /-- Each zero above has finitely many feet. -/
  finite_feet : ∀ p, u p = 0 → 0 < g p → {y | y ∈ (𝓡∂ 3).boundary M ∧ ∃ c : ℝ → M,
    IsMIntegralCurveOn c (fun q => -u q) (Ici 0) ∧ c 0 = y ∧ Tendsto c atTop (𝓝 p)}.Finite
  /-- An endless curve from the level zero starts on a trace. -/
  mem_trace : ∀ (c : ℝ → M) (p : M), IsMIntegralCurveOn c u (Ici 0) → g (c 0) = 0 →
    c 0 ∈ (𝓡∂ 3).interior M → u p = 0 → Tendsto c atTop (𝓝 p) → c 0 ∈ Uc
  /-- The starting points are on the level zero. -/
  height_eq_zero : ∀ q ∈ W, g q = 0
  /-- The surface is closed. -/
  isClosed : IsClosed Sc
  /-- Its interior points are dense. -/
  subset_closure_interior : Sc ⊆ closure (Sc ∩ (𝓡∂ 3).interior M)
  /-- Its boundary points are not isolated. -/
  mem_closure_boundary : ∀ y ∈ Sc ∩ (𝓡∂ 3).boundary M,
    y ∈ closure ((Sc ∩ (𝓡∂ 3).boundary M) \ {y})
  /-- Its interior points are crossings. -/
  exists_start : ∀ y ∈ Sc ∩ (𝓡∂ 3).interior M, ∃ q ∈ W, ∃ t, CurveReaches u q t y
  /-- No curve crosses it twice. -/
  eq_of_mem : ∀ q t t', ∀ y ∈ Sc, ∀ y' ∈ Sc, CurveReaches u q t y → CurveReaches u q t' y' →
    t = t'
  /-- Every starting point has a crossing in the interior. -/
  exists_crossing : ∀ q ∈ W, ∃ t, ∃ y ∈ Sc ∩ (𝓡∂ 3).interior M, CurveReaches u q t y
  /-- The interior limits of starting points are starting points, in `A`, or cross backwards. -/
  of_mem_closure : ∀ q ∈ closure W, q ∈ (𝓡∂ 3).interior M →
    q ∈ W ∨ q ∈ A ∨ ∃ t < 0, ∃ y ∈ Sc, CurveReaches u q t y
  /-- The set `A` is closed in the interior. -/
  closure_subset : closure A ∩ (𝓡∂ 3).interior M ⊆ A
  /-- The traces miss `A`. -/
  disjoint_trace : Disjoint Uc A

omit [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] in
/-- An ultrafilter converges along every map to a compact manifold. -/
theorem exists_tendsto_ultrafilter [CompactSpace M] {ι : Type*} (l : Ultrafilter ι) (f : ι → M) :
    ∃ x, Tendsto f l (𝓝 x) := by
  obtain ⟨x, -, hx⟩ := isCompact_univ.ultrafilter_le_nhds (l.map f) (by simp)
  exact ⟨x, hx⟩

namespace IsCrossingSide

variable [CompactSpace M] [T2Space M] {u : ∀ q : M, TangentSpace (𝓡∂ 3) q} {g : M → ℝ}
  {W A Uc Sc : Set M} (hs : IsCrossingSide u g W A Uc Sc)

include hs

omit [CompactSpace M] [T2Space M] in
/-- The opposite field is smooth. -/
theorem contMDiff_neg : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞
    fun q => (⟨q, -u q⟩ : TangentBundle (𝓡∂ 3) M) := by
  simpa using hs.contMDiff.const_smul_section (a := (-1 : ℝ))

omit [CompactSpace M] [T2Space M] in
/-- A point of level zero is not a zero. -/
theorem ne_zero_of_height_eq_zero {q : M} (hq : g q = 0) : u q ≠ 0 := fun h =>
  (hs.of_zero q h).2.2.1 hq

omit [CompactSpace M] [T2Space M] in
/-- Reaching in positive time raises the height. -/
theorem height_lt_of_reaches {q y : M} {t : ℝ} (ht : 0 < t) (hq : u q ≠ 0)
    (h : CurveReaches u q t y) : g q < g y := by
  obtain ⟨c, hc, rfl, rfl⟩ := h
  rw [uIcc_of_le ht.le] at hc
  exact hs.height_lt c 0 t ht hc hq

/-- Endless crossings: the limit crossing is reached from no point of level zero in
non-negative time, and an endless curve runs back from it to a zero above. -/
theorem exists_back {ι : Type*} {l : Filter ι} [l.NeBot] {qs ys : ι → M} {ts : ι → ℝ} {x : M}
    (h : ∀ᶠ i in l, g (qs i) = 0 ∧ CurveReaches u (qs i) (ts i) (ys i)) (hx : x ∈ Sc)
    (hy : Tendsto ys l (𝓝 x)) (ht : Tendsto ts l atTop) :
    (∀ q t, g q = 0 → 0 ≤ t → ¬ CurveReaches u q t x) ∧ 0 < g x ∧
      ∃ p, u p = 0 ∧ 0 < g p ∧ ∃ c : ℝ → M,
        IsMIntegralCurveOn c (fun q => -u q) (Ici 0) ∧ c 0 = x ∧ Tendsto c atTop (𝓝 p) := by
  have hback : ∀ᶠ i in l, CurveReaches (fun q => -u q) (ys i) (ts i) (qs i) :=
    h.mono fun i hi => by simpa using hi.2.symm.neg
  obtain ⟨C, hC, hC0, hlim⟩ := exists_endless_of_tendsto hs.contMDiff_neg hback hy ht
  have hge : ∀ r, 0 ≤ r → 0 ≤ g (C r) := fun r hr => by
    classical
    let zs : ι → M := fun i =>
      if hi : ∃ z, CurveReaches (fun q => -u q) (ys i) r z ∧ 0 ≤ g z then hi.choose else x
    have hz : ∀ᶠ i in l, CurveReaches (fun q => -u q) (ys i) r (zs i) ∧ 0 ≤ g (zs i) := by
      filter_upwards [h, ht.eventually_ge_atTop r] with i ⟨hq, c, hc, hc0, hct⟩ hri
      have hmem : ts i - r ∈ uIcc 0 (ts i) := by
        rw [uIcc_of_le (hr.trans hri)]
        exact ⟨sub_nonneg.2 hri, sub_le_self _ hr⟩
      have hex : ∃ z, CurveReaches (fun q => -u q) (ys i) r z ∧ 0 ≤ g z := by
        refine ⟨c (ts i - r), ?_, ?_⟩
        · have h1 := CurveReaches.of_curve hc ordConnected_uIcc hmem right_mem_uIcc
          rw [sub_sub_cancel, hct] at h1
          simpa using h1.symm.neg
        · rcases (sub_nonneg.2 hri).eq_or_lt with h0 | h0
          · rw [← h0, hc0, hq]
          · refine (hq.symm.le.trans_eq (congrArg g hc0).symm).trans
              (hs.height_lt c 0 _ h0 (hc.mono ?_) ?_).le
            · rw [uIcc_of_le (hr.trans hri)]
              exact Icc_subset_Icc_right (sub_le_self _ hr)
            · rw [hc0]
              exact hs.ne_zero_of_height_eq_zero hq
      simp only [zs, dif_pos hex]
      exact hex.choose_spec
    exact ge_of_tendsto ((hs.continuous.tendsto _).comp
      (hlim r hr zs (hz.mono fun i hi => hi.1))) (hz.mono fun i hi => hi.2)
  have hux : u x ≠ 0 := fun h0 => (hs.of_zero x h0).2.2.2 hx
  obtain ⟨p, hp, hlt, hlimp⟩ := exists_tendsto_zero_of_strict hs.contMDiff_neg hs.continuous.neg
    (by simpa using hs.finite_zeros) hs.height_lt_neg hC
    (by rw [hC0]; simpa using hux)
  rw [neg_eq_zero] at hp
  simp only [hC0, Pi.neg_apply, neg_lt_neg_iff] at hlt
  have hgp : 0 < g p := by
    refine lt_of_le_of_ne ?_ (hs.of_zero p hp).2.2.1.symm
    exact ge_of_tendsto ((hs.continuous.tendsto p).comp hlimp)
      ((eventually_ge_atTop 0).mono hge)
  refine ⟨fun q t hq ht0 hr => ?_, hgp.trans hlt, p, hp, hgp, C, hC, hC0, hlimp⟩
  have h1 : CurveReaches (fun q => -u q) x t (C t) := by
    simpa [hC0] using CurveReaches.of_curve hC ordConnected_Ici self_mem_Ici (mem_Ici.2 ht0)
  have h2 : CurveReaches (fun q => -u q) x t q := by simpa using hr.symm.neg
  rw [← (h1.eq hs.contMDiff_neg h2)] at hq
  refine absurd hq (ne_of_gt (hgp.trans_le ?_))
  refine le_of_tendsto ((hs.continuous.tendsto p).comp hlimp) ?_
  filter_upwards [eventually_gt_atTop t] with r hr'
  have hne : -u (C t) ≠ 0 := fun h0 => hs.ne_zero_of_height_eq_zero hq (neg_eq_zero.1 h0)
  exact (neg_lt_neg_iff.1 (hs.height_lt_neg C t r hr'
    (hC.mono fun s hs' => ht0.trans hs'.1) hne)).le

/-- A sequence of unboundedly late crossings from interior limit starts ends on a trace. -/
theorem exists_trace {ι : Type*} {l : Filter ι} [l.NeBot] {qs ys : ι → M} {ts : ι → ℝ} {q : M}
    (h : ∀ᶠ i in l, g (qs i) = 0 ∧ CurveReaches u (qs i) (ts i) (ys i))
    (hq : Tendsto qs l (𝓝 q)) (ht : Tendsto ts l atTop) :
    q ∈ (𝓡∂ 3).interior M ∧ q ∈ Uc := by
  obtain ⟨C, hC, hC0, -⟩ := exists_endless_of_tendsto hs.contMDiff (h.mono fun i hi => hi.2) hq ht
  have hg : g q = 0 := tendsto_nhds_unique ((hs.continuous.tendsto q).comp hq)
    (tendsto_const_nhds.congr' (h.mono fun i hi => hi.1.symm))
  have hne : u (C 0) ≠ 0 := hC0.symm ▸ hs.ne_zero_of_height_eq_zero hg
  obtain ⟨p, hp, hlt, hlimp⟩ := exists_tendsto_zero_of_strict hs.contMDiff hs.continuous
    hs.finite_zeros hs.height_lt hC hne
  have hgp := (abs_lt.1 (hs.of_zero p hp).2.1).2
  obtain ⟨r, hr0, hri, hr1⟩ : ∃ r, 0 < r ∧ C r ∈ (𝓡∂ 3).interior M ∧ g (C r) < 1 :=
    ((eventually_gt_atTop 0).and ((hlimp.eventually
      (((𝓡∂ 3).isOpen_interior (M := M) (n := ∞) (by simp)).mem_nhds (hs.of_zero p hp).1)).and
      (((hs.continuous.tendsto p).comp hlimp).eventually (eventually_lt_nhds hgp)))).exists
  have hr1' : |g (C r)| < 1 := abs_lt.2 ⟨by
    linarith [hs.height_lt C 0 r hr0 (hC.mono fun s hs' => hs'.1) hne,
      show g (C 0) = 0 from hC0.symm ▸ hg], hr1⟩
  have hint : C 0 ∈ (𝓡∂ 3).interior M := (hs.mem_interior_iff C 0 r hr0.le
    (hC.mono fun s hs' => hs'.1) (by rw [hC0, hg]; simp) hr1').2 hri
  exact ⟨hC0 ▸ hint, hC0 ▸ hs.mem_trace C p hC (hC0.symm ▸ hg) hint hp hlimp⟩

/-- A boundary point of the surface above the level that is not a foot is a crossing from a limit
of starting points. -/
theorem exists_start_of_boundary {z : M} (hz : z ∈ Sc ∩ (𝓡∂ 3).boundary M) (hgz : 0 < g z)
    (hF : ∀ p, u p = 0 → 0 < g p → ¬ ∃ c : ℝ → M,
      IsMIntegralCurveOn c (fun q => -u q) (Ici 0) ∧ c 0 = z ∧ Tendsto c atTop (𝓝 p)) :
    ∃ q ∈ closure W, ∃ t, 0 ≤ t ∧ g q = 0 ∧ CurveReaches u q t z := by
  classical
  have : (𝓝[Sc ∩ (𝓡∂ 3).interior M] z).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (hs.subset_closure_interior hz.1)
  let l : Ultrafilter M := Ultrafilter.of (𝓝[Sc ∩ (𝓡∂ 3).interior M] z)
  have hl : (l : Filter M) ≤ 𝓝[Sc ∩ (𝓡∂ 3).interior M] z := Ultrafilter.of_le _
  let qs : M → M := fun y => if hy : ∃ q ∈ W, ∃ t, CurveReaches u q t y then hy.choose else y
  let ts : M → ℝ := fun y =>
    if hy : ∃ q ∈ W, ∃ t, CurveReaches u q t y then hy.choose_spec.2.choose else 0
  have hr : ∀ᶠ y in (l : Filter M), qs y ∈ W ∧ CurveReaches u (qs y) (ts y) y := by
    filter_upwards [hl eventually_mem_nhdsWithin] with y hy
    have h := hs.exists_start y hy
    simp only [qs, ts, dif_pos h]
    exact ⟨h.choose_spec.1, h.choose_spec.2.choose_spec⟩
  have hr' : ∀ᶠ y in (l : Filter M), g (qs y) = 0 ∧ CurveReaches u (qs y) (ts y) (id y) :=
    hr.mono fun y hy => ⟨hs.height_eq_zero _ hy.1, hy.2⟩
  have hid : Tendsto id (l : Filter M) (𝓝 z) := hl.trans nhdsWithin_le_nhds
  have hpos : ∀ᶠ y in (l : Filter M), 0 ≤ ts y := by
    filter_upwards [hr', (hs.continuous.tendsto z).comp hid |>.eventually (eventually_gt_nhds hgz)]
      with y ⟨hq, hy⟩ hgy
    by_contra hneg
    have hne : u y ≠ 0 := fun h0 => by
      obtain ⟨c, hc, hc0, hct⟩ := hy
      refine hs.ne_zero_of_height_eq_zero hq ?_
      rw [← hc0, apply_eq_of_field_eq_zero hs.contMDiff ordConnected_uIcc hc right_mem_uIcc
        left_mem_uIcc (by rw [hct]; exact h0), hct]
      exact h0
    have := hs.height_lt_of_reaches (neg_pos.2 (not_le.1 hneg)) hne hy.symm
    simp only [id, Function.comp_apply] at hgy this
    linarith
  by_cases htop : Tendsto ts (l : Filter M) atTop
  · obtain ⟨-, -, p, hp, hgp, hfoot⟩ := hs.exists_back hr' hz.1 hid htop
    exact absurd hfoot (hF p hp hgp)
  obtain ⟨B, hB⟩ : ∃ B, ∀ᶠ y in (l : Filter M), ts y ∈ Icc 0 B := by
    rw [tendsto_atTop] at htop
    push Not at htop
    obtain ⟨B, hB⟩ := htop
    exact ⟨B, hpos.and (hB.mono fun y hy => hy.le)⟩
  obtain ⟨τ, hτ, hτl⟩ := isCompact_Icc.ultrafilter_le_nhds (l.map ts)
    (le_principal_iff.2 hB)
  obtain ⟨q, hq⟩ := exists_tendsto_ultrafilter l qs
  obtain ⟨y₀, hy₀, hy₀l⟩ :=
    exists_curveReaches_of_tendsto hs.contMDiff (hr.mono fun y hy => hy.2) hq hτl
  rw [tendsto_nhds_unique hy₀l hid] at hy₀
  exact ⟨q, mem_closure_of_tendsto hq (hr.mono fun y hy => hy.1), τ, hτ.1,
    tendsto_nhds_unique ((hs.continuous.tendsto q).comp hq)
      (tendsto_const_nhds.congr' (hr'.mono fun y hy => hy.1.symm)), hy₀⟩

/-- **The bound**: crossings from the starting points are not arbitrarily late. -/
theorem exists_bound : ∃ B : ℝ, ∀ q ∈ W, ∀ t, ∀ y ∈ Sc, CurveReaches u q t y → t ≤ B := by
  classical
  by_contra hcon
  push Not at hcon
  choose qs hqs ts ys hys hr hts using fun n : ℕ => hcon n
  let l : Ultrafilter ℕ := Ultrafilter.of atTop
  have ht : Tendsto ts (l : Filter ℕ) atTop :=
    (tendsto_atTop_mono (fun n => (hts n).le) tendsto_natCast_atTop_atTop).mono_left
      (Ultrafilter.of_le _)
  obtain ⟨x, hx⟩ := exists_tendsto_ultrafilter l ys
  have hxS : x ∈ Sc := hs.isClosed.mem_of_tendsto hx (.of_forall hys)
  obtain ⟨hno, hgx, -⟩ := hs.exists_back
    (.of_forall fun n => ⟨hs.height_eq_zero _ (hqs n), hr n⟩) hxS hx ht
  have hxb : x ∈ (𝓡∂ 3).boundary M := by
    rw [← ModelWithCorners.compl_interior]
    intro hxi
    obtain ⟨q, hq, t, ht'⟩ := hs.exists_start x ⟨hxS, hxi⟩
    refine hno q t (hs.height_eq_zero q hq) (not_lt.1 fun hneg => ?_) ht'
    have := hs.height_lt_of_reaches (neg_pos.2 hneg) (fun h0 => (hs.of_zero x h0).2.2.2 hxS)
      ht'.symm
    rw [hs.height_eq_zero q hq] at this
    linarith
  -- nearby boundary points of the surface that are not feet
  set F := ⋃ p ∈ {p | u p = 0 ∧ 0 < g p}, {y | y ∈ (𝓡∂ 3).boundary M ∧ ∃ c : ℝ → M,
    IsMIntegralCurveOn c (fun q => -u q) (Ici 0) ∧ c 0 = y ∧ Tendsto c atTop (𝓝 p)} with hFdef
  have hF : F.Finite := (hs.finite_zeros.subset fun p hp => hp.1).biUnion
    fun p hp => hs.finite_feet p hp.1 hp.2
  set T := ((Sc ∩ (𝓡∂ 3).boundary M) ∩ {y | 0 < g y}) \ F with hTdef
  have : (𝓝[T] x).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 (mem_closure_iff_nhds.2 fun U hU => ?_)
    have hU' : U ∩ ({y | 0 < g y} ∩ (F \ {x})ᶜ) ∈ 𝓝 x := inter_mem hU (inter_mem
      ((hs.continuous.tendsto x).eventually (eventually_gt_nhds hgx))
      ((hF.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp)))
    obtain ⟨y, ⟨hyU, hy0, hyF⟩, hy, hyx⟩ :=
      mem_closure_iff_nhds.1 (hs.mem_closure_boundary x ⟨hxS, hxb⟩) _ hU'
    exact ⟨y, hyU, ⟨hy, hy0⟩, fun h => hyF ⟨h, hyx⟩⟩
  let m : Ultrafilter M := Ultrafilter.of (𝓝[T] x)
  have hm : (m : Filter M) ≤ 𝓝[T] x := Ultrafilter.of_le _
  have hex : ∀ z ∈ T, ∃ q ∈ closure W, ∃ t, 0 ≤ t ∧ g q = 0 ∧ CurveReaches u q t z :=
    fun z hz => hs.exists_start_of_boundary hz.1.1 hz.1.2 fun p hp hgp hfoot =>
      hz.2 (mem_biUnion ⟨hp, hgp⟩ ⟨hz.1.1.2, hfoot⟩)
  let qz : M → M := fun z => if hz : z ∈ T then (hex z hz).choose else z
  let tz : M → ℝ := fun z => if hz : z ∈ T then (hex z hz).choose_spec.2.choose else 0
  have hz : ∀ᶠ z in (m : Filter M), z ∈ T ∧ qz z ∈ closure W ∧ 0 ≤ tz z ∧ g (qz z) = 0 ∧
      CurveReaches u (qz z) (tz z) z := by
    filter_upwards [hm eventually_mem_nhdsWithin] with z hz
    simp only [qz, tz, dif_pos hz]
    exact ⟨hz, (hex z hz).choose_spec.1, (hex z hz).choose_spec.2.choose_spec⟩
  have hz' : ∀ᶠ z in (m : Filter M), g (qz z) = 0 ∧ CurveReaches u (qz z) (tz z) (id z) :=
    hz.mono fun z h => h.2.2.2
  have hid : Tendsto id (m : Filter M) (𝓝 x) := hm.trans nhdsWithin_le_nhds
  obtain ⟨q, hq⟩ := exists_tendsto_ultrafilter m qz
  by_cases htop : Tendsto tz (m : Filter M) atTop
  · obtain ⟨hqi, hqU⟩ := hs.exists_trace hz' hq htop
    have hqA : ∀ᶠ z in (m : Filter M), qz z ∈ A := by
      filter_upwards [hz, hq.eventually
        (((𝓡∂ 3).isOpen_interior (M := M) (n := ∞) (by simp)).mem_nhds hqi)]
        with z ⟨hzT, hzW, hz0, _, hzr⟩ hzi
      rcases hs.of_mem_closure _ hzW hzi with hW | hA | ⟨t, ht, y, hy, hty⟩
      · obtain ⟨t, y, hy, hty⟩ := hs.exists_crossing _ hW
        obtain rfl := hs.eq_of_mem _ _ _ y hy.1 z hzT.1.1.1 hty hzr
        have he := hty.eq hs.contMDiff hzr
        exact absurd hzT.1.1.2 (by
          rw [← ModelWithCorners.compl_interior, mem_compl_iff, not_not, ← he]
          exact hy.2)
      · exact hA
      · exact absurd (hs.eq_of_mem _ _ _ y hy z hzT.1.1.1 hty hzr) (by linarith)
    exact disjoint_left.1 hs.disjoint_trace hqU
      (hs.closure_subset ⟨mem_closure_of_tendsto hq hqA, hqi⟩)
  obtain ⟨B, hB⟩ : ∃ B, ∀ᶠ z in (m : Filter M), tz z ∈ Icc 0 B := by
    rw [tendsto_atTop] at htop
    push Not at htop
    obtain ⟨B, hB⟩ := htop
    exact ⟨B, (hz.mono fun z h => h.2.2.1).and (hB.mono fun y hy => hy.le)⟩
  obtain ⟨τ, hτ, hτl⟩ := isCompact_Icc.ultrafilter_le_nhds (m.map tz) (le_principal_iff.2 hB)
  obtain ⟨y₀, hy₀, hy₀l⟩ :=
    exists_curveReaches_of_tendsto hs.contMDiff (hz'.mono fun z h => h.2) hq hτl
  rw [tendsto_nhds_unique hy₀l hid] at hy₀
  exact hno q τ (tendsto_nhds_unique ((hs.continuous.tendsto q).comp hq)
    (tendsto_const_nhds.congr' (hz'.mono fun z h => h.1.symm))) hτ.1 hy₀

end IsCrossingSide

variable [CompactSpace M] [T2Space M]

/-- The boundary points from which endless curves of the opposite field run to a saddle above
the level are finitely many. -/
theorem IsHeightFlow.finite_feet {u v : ∀ q : M, TangentSpace (𝓡∂ 3) q} {g : M → ℝ}
    {Θ : ℝ → M → M} {s : ℝ} {p : M} {k : Fin 3}
    {Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))} (h : IsHeightFlow v g Θ)
    (hu : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ fun q => (⟨q, u q⟩ : TangentBundle (𝓡∂ 3) M))
    (hlt : ∀ (c : ℝ → M) (a b : ℝ), a < b → IsMIntegralCurveOn c u (Icc a b) → u (c a) ≠ 0 →
      g (c a) < g (c b))
    (hltn : ∀ (c : ℝ → M) (a b : ℝ), a < b → IsMIntegralCurveOn c (fun q => -u q) (Icc a b) →
      -u (c a) ≠ 0 → -g (c a) < -g (c b))
    (hint : ∀ (c : ℝ → M) (a b : ℝ), a ≤ b → IsMIntegralCurveOn c u (Icc a b) →
      |g (c a)| < 1 → |g (c b)| < 1 → (c a ∈ (𝓡∂ 3).interior M ↔ c b ∈ (𝓡∂ 3).interior M))
    (hle : ∀ q, |g q| ≤ 1) (hsv : ∀ q, |g q| ≤ s → v q = u q) (hs : s < 1)
    (hp : p ∈ (𝓡∂ 3).interior M) (hv : v p = 0) (hgp : 0 < g p) (hgs : g p < s)
    (hΦ : IsSaddleChart (fun q => -v q) p k Φ) :
    {y | y ∈ (𝓡∂ 3).boundary M ∧ ∃ c : ℝ → M,
      IsMIntegralCurveOn c (fun q => -u q) (Ici 0) ∧ c 0 = y ∧ Tendsto c atTop (𝓝 p)}.Finite := by
  classical
  have hgc := h.contMDiff_height.continuous
  set F := {y | y ∈ (𝓡∂ 3).boundary M ∧ ∃ c : ℝ → M,
    IsMIntegralCurveOn c (fun q => -u q) (Ici 0) ∧ c 0 = y ∧ Tendsto c atTop (𝓝 p)}
  have hup : u p = 0 := by rw [← hsv p (by rw [abs_of_pos hgp]; exact hgs.le)]; exact hv
  have hneg : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      fun q => (⟨q, -u q⟩ : TangentBundle (𝓡∂ 3) M) := by
    simpa using hu.const_smul_section (a := (-1 : ℝ))
  -- along such a curve the height falls to that of the saddle, and the boundary is left at the top
  have key : ∀ y ∈ F, g y = 1 ∧ ∃ r z, 0 ≤ r ∧ CurveReaches u z r y ∧ g z = s ∧ v z ≠ 0 ∧
      Tendsto (fun t => Θ (-t) z) atTop (𝓝 p) := by
    rintro y ⟨hy, C, hC, hC0, hlim⟩
    have hyne : u y ≠ 0 := fun h0 => by
      have hcon : ∀ r, 0 ≤ r → C r = C 0 := fun r hr => apply_eq_of_field_eq_zero hneg
        ordConnected_Ici hC self_mem_Ici hr (by rw [hC0, h0, neg_zero])
      have : p = y := tendsto_nhds_unique hlim (tendsto_const_nhds.congr'
        ((eventually_ge_atTop 0).mono fun r hr => ((hcon r hr).trans hC0).symm))
      exact ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint p).1 hp (this ▸ hy)
    have hrev : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → IsMIntegralCurveOn (fun t => C (-t)) u
        (Icc (-b) (-a)) := fun {a b} ha hab => by
      rw [show (fun t => C (-t)) = C ∘ fun t => t * (-1) from funext fun t => by simp]
      refine (show IsMIntegralCurveOn (C ∘ fun t => t * (-1)) u {t | t * (-1) ∈ Ici (0 : ℝ)} by
        simpa [Pi.smul_def, Pi.neg_def] using hC.comp_mul (-1)).mono fun t ht => ?_
      show 0 ≤ t * (-1)
      linarith [ht.2]
    have hanti : ∀ a b, 0 ≤ a → a < b → g (C b) < g (C a) := fun a b ha hab => by
      refine neg_lt_neg_iff.1 (hltn C a b hab (hC.mono fun t ht => ha.trans ht.1) fun h0 => ?_)
      refine hyne ?_
      rw [← hC0, apply_eq_of_field_eq_zero hneg ordConnected_Ici hC (mem_Ici.2 ha) self_mem_Ici h0]
      exact neg_eq_zero.1 h0
    have hglim : Tendsto (fun r => g (C r)) atTop (𝓝 (g p)) := (hgc.tendsto p).comp hlim
    have hgtp : ∀ r, 0 ≤ r → g p < g (C r) := fun r hr =>
      (le_of_tendsto hglim ((eventually_gt_atTop (r + 1)).mono fun b hb =>
        (hanti (r + 1) b (by linarith) hb).le)).trans_lt (hanti r (r + 1) hr (by linarith))
    obtain ⟨R, hR, hRi, hR1⟩ : ∃ R, 0 < R ∧ C R ∈ (𝓡∂ 3).interior M ∧ g (C R) < s :=
      ((eventually_gt_atTop 0).and ((hlim.eventually
        (((𝓡∂ 3).isOpen_interior (M := M) (n := ∞) (by simp)).mem_nhds hp)).and
          (hglim.eventually (eventually_lt_nhds hgs)))).exists
    have hR' : |g (C R)| < 1 := abs_lt.2 ⟨by linarith [hgtp R hR.le], hR1.trans hs⟩
    have hy1 : g y = 1 := by
      refine (abs_le.1 (hle y)).2.antisymm (not_lt.1 fun hlt' => ?_)
      have h1 := hint (fun t => C (-t)) (-R) (-0) (by linarith) (hrev le_rfl hR.le)
        (by simpa using hR') (by
          simp only [neg_zero, hC0]
          exact abs_lt.2 ⟨by linarith [hgtp 0 le_rfl, hC0 ▸ hgtp 0 le_rfl], hlt'⟩)
      simp only [neg_neg, neg_zero, hC0] at h1
      exact ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint y).1 (h1.1 hRi) hy
    refine ⟨hy1, ?_⟩
    obtain ⟨r, hr, hrs⟩ := intermediate_value_Icc' hR.le
      (hgc.comp_continuousOn (hC.continuousOn.mono fun t ht => ht.1))
      ⟨hR1.le, by simp only [Function.comp_apply, hC0, hy1]; exact hs.le⟩
    have hreach : CurveReaches u (C r) r y := by
      have h1 := CurveReaches.of_curve hC ordConnected_Ici self_mem_Ici (mem_Ici.2 hr.1)
      rw [hC0, sub_zero] at h1
      simpa using h1.symm.neg
    have hrs' : g (C r) = s := hrs
    have hvr : v (C r) ≠ 0 := fun h0 => by
      have : C r = p → False := fun e => by linarith [e ▸ hrs']
      have hc : ∀ t, r ≤ t → C t = C r := fun t ht => apply_eq_of_field_eq_zero hneg
        ordConnected_Ici hC (mem_Ici.2 hr.1) (mem_Ici.2 (hr.1.trans ht))
        (by rw [← hsv _ (by rw [hrs', abs_of_pos (hgp.trans hgs)]), h0, neg_zero])
      exact this (tendsto_nhds_unique (tendsto_const_nhds.congr'
        ((eventually_ge_atTop r).mono fun t ht => (hc t ht).symm)) hlim)
    refine ⟨r, C r, hr.1, hreach, hrs', hvr, ?_⟩
    -- beyond that level the curve is an orbit
    have horb : ∀ t, 0 ≤ t → C (r + t) = Θ (-t) (C r) := fun t ht => by
      have hc : IsMIntegralCurveOn C (fun q => -v q) (Icc r (r + t)) := fun a ha => by
        have hab : |g (C a)| ≤ s := by
          have hle' : g (C a) ≤ g (C r) := ha.1.eq_or_lt.elim (fun e => e ▸ le_rfl)
            fun h' => (hanti r a hr.1 h').le
          exact abs_le.2 ⟨by linarith [hgtp a (hr.1.trans ha.1)], hrs' ▸ hle'⟩
        show HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 3) C (Icc r (r + t)) a
          ((1 : ℝ →L[ℝ] ℝ).smulRight (-v (C a)))
        rw [hsv _ hab]
        exact (hC a (hr.1.trans ha.1)).mono fun b hb => hr.1.trans hb.1
      simpa using h.neg.eq_flow_of_Icc hc (t := r + t) (right_mem_Icc.2 (by linarith))
    exact ((hlim.comp (tendsto_atTop_add_const_left atTop r tendsto_id)).congr'
      ((eventually_ge_atTop 0).mono fun t ht => horb t ht))
  -- such a curve is determined by its point of level `s`
  choose! rf zf hzf' using fun y (hy : y ∈ F) => (key y hy).2
  have hzf : ∀ y ∈ F, ∃ r, 0 ≤ r ∧ CurveReaches u (zf y) r y ∧ g (zf y) = s ∧ v (zf y) ≠ 0 ∧
      Tendsto (fun t => Θ (-t) (zf y)) atTop (𝓝 p) := fun y hy => ⟨rf y, hzf' y hy⟩
  refine Set.Finite.of_finite_image (f := zf) ?_ ?_
  · refine (hΦ.finite_descending_level h.neg (neg_eq_zero.2 hv) (-s)).1.subset ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨r, -, -, h1, h2, h3⟩ := hzf y hy
    exact ⟨neg_ne_zero.2 h2, congrArg Neg.neg h1, h3⟩
  · intro y hy y' hy' hyy'
    obtain ⟨r, hr, hry, hg1, hv1, -⟩ := hzf y hy
    obtain ⟨r', hr', hry', -, -, -⟩ := hzf y' hy'
    have hne : u (zf y) ≠ 0 := by
      rwa [← hsv _ (by rw [hg1, abs_of_pos (hgp.trans hgs)])]
    rw [← hyy'] at hry'
    rcases lt_trichotomy r r' with hlt' | rfl | hlt'
    · exfalso
      obtain ⟨c, hc, hc0, hcr⟩ := hry'
      rw [uIcc_of_le hr'] at hc
      have h1 : CurveReaches u (zf y) r (c r) := by
        simpa [hc0] using CurveReaches.of_curve hc ordConnected_Icc (left_mem_Icc.2 hr')
          ⟨hr, hlt'.le⟩
      have he : c r = y := h1.eq hu hry
      have h2 := hlt c r r' hlt' (hc.mono (Icc_subset_Icc_left hr)) fun h0 => hne <| by
        rw [← hc0, apply_eq_of_field_eq_zero hu ordConnected_Icc hc ⟨hr, hlt'.le⟩
          (left_mem_Icc.2 hr') h0]
        exact h0
      rw [he, hcr, (key y hy).1, (key y' hy').1] at h2
      exact lt_irrefl _ h2
    · exact hry.eq hu hry'
    · exfalso
      obtain ⟨c, hc, hc0, hcr⟩ := hry
      rw [uIcc_of_le hr] at hc
      have h1 : CurveReaches u (zf y) r' (c r') := by
        simpa [hc0] using CurveReaches.of_curve hc ordConnected_Icc (left_mem_Icc.2 hr)
          ⟨hr', hlt'.le⟩
      have he : c r' = y' := h1.eq hu hry'
      have h2 := hlt c r' r hlt' (hc.mono (Icc_subset_Icc_left hr')) fun h0 => hne <| by
        rw [← hc0, apply_eq_of_field_eq_zero hu ordConnected_Icc hc ⟨hr', hlt'.le⟩
          (left_mem_Icc.2 hr) h0]
        exact h0
      rw [he, hcr, (key y hy).1, (key y' hy').1] at h2
      exact lt_irrefl _ h2

end Sutured
