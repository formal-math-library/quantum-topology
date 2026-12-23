import Canon.Other.Proofs.Lemmas.Manifold.Cylinder.Shear
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Level.PlanarLevel
import Canon.Other.Proofs.Lemmas.Topology.InvarianceOfDomain
import Canon.Other.Proofs.Lemmas.Topology.InverseOn
import Mathlib.Order.Interval.Set.LinearOrder
import Mathlib.Topology.Order.IntermediateValue

/-!
# Bands of level arcs in a plane domain

Where a function on a plane domain is a coordinate, inside as well as along the frontier, an arc of
one of its levels from frontier to frontier has an open band of such arcs about it, one at each
nearby level. Sliding along the band carries one of the arcs to another by a map of the domain to
itself.

## Main definitions

* `Canon.IsLevelCoordinateAt`: the function is a coordinate at a point of the domain.

## Main results

* `Canon.exists_levelArcBand`: the band.
* `Canon.exists_levelArcSlide`: the slide along the band.
-/

noncomputable section

open Set Filter Topology Metric Function

namespace Canon

/-- `G` is a coordinate on `Ω` at `z`: in a chart about `z`, which is inside `Ω` or has it as the
upper half plane, `G` is a strictly increasing function of the real part. -/
def IsLevelCoordinateAt (Ω : Set ℂ) (G : ℂ → ℝ) (z : ℂ) : Prop :=
  ∃ (ψ : ℂ → ℂ) (φ : ℝ → ℝ), IsOpenEmbedding ψ ∧ ψ 0 = z ∧ StrictMono φ ∧
    ((∀ w, ψ w ∈ Ω) ∨ ∀ w, ψ w ∈ Ω ↔ 0 ≤ w.im) ∧ ∀ w, ψ w ∈ Ω → G (ψ w) = φ w.re

variable {Ω : Set ℂ} {G : ℂ → ℝ}

/-- The range of a continuous strictly increasing function on the line is open, and the inverse is
continuous on it. -/
private theorem isOpen_range_and_continuousOn_invFun {φ : ℝ → ℝ} (hφ : StrictMono φ)
    (hc : Continuous φ) : IsOpen (range φ) ∧ ContinuousOn (invFun φ) (range φ) := by
  have hmem : ∀ x : ℝ, φ '' Ioo (x - 1) (x + 1) = Ioo (φ (x - 1)) (φ (x + 1)) := fun x =>
    hc.continuousOn.image_Ioo_of_strictMonoOn (by linarith) (hφ.strictMonoOn _)
  refine ⟨isOpen_iff_mem_nhds.2 ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    refine mem_of_superset (Ioo_mem_nhds (hφ (by linarith : x - 1 < x))
      (hφ (by linarith : x < x + 1))) ?_
    rw [← hmem x]
    exact image_subset_range _ _
  · rintro _ ⟨x, rfl⟩
    rw [ContinuousWithinAt, leftInverse_invFun hφ.injective x]
    refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
    · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (hφ ha)), self_mem_nhdsWithin]
      rintro _ h ⟨y, rfl⟩
      rw [leftInverse_invFun hφ.injective y]
      exact hφ.lt_iff_lt.1 h
    · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (hφ ha)), self_mem_nhdsWithin]
      rintro _ h ⟨y, rfl⟩
      rw [leftInverse_invFun hφ.injective y]
      exact hφ.lt_iff_lt.1 h

/-- Coordinates of the level `G` about a point: the point at a level and a place along it, and the
place of a point. -/
private structure LevelCoordinates (Ω : Set ℂ) (G : ℂ → ℝ) where
  /-- The open set they cover. -/
  dom : Set ℂ
  /-- The levels they reach. -/
  levels : Set ℝ
  /-- The point at a level and a place. -/
  point : ℝ → ℝ → ℂ
  /-- The place of a point along its level. -/
  place : ℂ → ℝ
  isOpen_dom : IsOpen dom
  isOpen_levels : IsOpen levels
  continuousOn_place : ContinuousOn place dom
  continuousOn_point : ContinuousOn (uncurry point) (levels ×ˢ univ)
  point_mem : ∀ a ∈ levels, ∀ t, point a t ∈ dom
  place_point : ∀ a ∈ levels, ∀ t, place (point a t) = t
  level_point : ∀ a ∈ levels, ∀ t, point a t ∈ Ω → G (point a t) = a
  point_place : ∀ p ∈ dom, p ∈ Ω → G p ∈ levels ∧ point (G p) (place p) = p
  mem_level : ∀ a ∈ levels, ∀ b ∈ levels, ∀ t, point a t ∈ Ω → point b t ∈ Ω ∧
    (point a t ∈ frontier Ω → point b t ∈ frontier Ω) ∧
    (point a t ∈ interior Ω → point b t ∈ interior Ω)
  between : ∀ a ∈ levels, ∀ t t', t < t' → point a t ∈ Ω → point a t' ∈ Ω →
    ∀ s ∈ Ioo t t', point a s ∈ interior Ω
  le_of_frontier : ∀ a ∈ levels, ∀ t t', point a t ∈ frontier Ω → point a t' ∈ Ω → t ≤ t'

private theorem IsLevelCoordinateAt.exists_coordinates (hΩ : IsClosed Ω) (hG : ContinuousOn G Ω)
    {z : ℂ} (h : IsLevelCoordinateAt Ω G z) : ∃ c : LevelCoordinates Ω G, z ∈ c.dom := by
  obtain ⟨ψ, φ, hψ, h0, hφ, hcase, hval⟩ := h
  have hline : ∀ x : ℝ, ψ x ∈ Ω := fun x =>
    hcase.elim (fun h => h _) fun h => (h _).2 (by simp)
  have hφc : Continuous φ := by
    have : φ = fun x : ℝ => G (ψ x) := funext fun x => by simp [hval _ (hline x)]
    rw [this]
    exact hG.comp_continuous (hψ.continuous.comp Complex.continuous_ofReal) hline
  obtain ⟨hrange, hinv⟩ := isOpen_range_and_continuousOn_invFun hφ hφc
  have hl := leftInverse_invFun hφ.injective
  have : Nonempty ℂ := ⟨0⟩
  set e := hψ.toOpenPartialHomeomorph ψ
  have he : ∀ w, e.symm (ψ w) = w := fun w => e.left_inv (mem_univ w)
  have he' : ∀ p ∈ range ψ, ψ (e.symm p) = p := fun p ⟨w, hw⟩ => by rw [← hw, he]
  have hr : ∀ a ∈ range φ, φ (invFun φ a) = a := fun a ha => invFun_eq ha
  refine ⟨{
    dom := range ψ
    levels := range φ
    point := fun a t => ψ ⟨invFun φ a, t⟩
    place := fun p => (e.symm p).im
    isOpen_dom := hψ.isOpen_range
    isOpen_levels := hrange
    continuousOn_place := Complex.continuous_im.comp_continuousOn
      (e.continuousOn_symm.mono fun p ⟨w, hw⟩ => hw ▸ e.map_source (mem_univ w))
    continuousOn_point := hψ.continuous.comp_continuousOn
      (Complex.equivRealProdCLM.symm.continuous.comp_continuousOn
        ((hinv.comp continuousOn_fst fun q hq => hq.1).prodMk continuousOn_snd))
    point_mem := fun _ _ _ => mem_range_self _
    place_point := fun a _ t => by rw [he]
    level_point := fun a ha t hm => by rw [hval _ hm, hr a ha]
    point_place := fun p hp hpΩ => by
      obtain ⟨w, rfl⟩ := hp
      rw [hval _ hpΩ, he, hl]
      exact ⟨mem_range_self _, rfl⟩
    mem_level := fun a _ b _ t hm => ?_
    between := fun a _ t t' htt hm hm' s hs => ?_
    le_of_frontier := fun a _ t t' hm hm' => ?_ }, 0, h0⟩
  · rcases hcase with hi | hb
    · have hint : ∀ w, ψ w ∈ interior Ω := fun w =>
        interior_maximal (range_subset_iff.2 hi) hψ.isOpen_range (mem_range_self w)
      exact ⟨hi _, fun hf => absurd (hint _) hf.2, fun _ => hint _⟩
    · exact ⟨(hb _).2 (((hb _).1 hm :) : (0 : ℝ) ≤ t),
        fun hf => (mem_frontier_iff_of_chart hψ hb hΩ _).2
          ((mem_frontier_iff_of_chart hψ hb hΩ _).1 hf :),
        fun hf => (mem_interior_iff_of_chart hψ hb _).2
          ((mem_interior_iff_of_chart hψ hb _).1 hf :)⟩
  · rcases hcase with hi | hb
    · exact interior_maximal (range_subset_iff.2 hi) hψ.isOpen_range (mem_range_self _)
    · exact (mem_interior_iff_of_chart hψ hb _).2
        ((show (0 : ℝ) ≤ t from (hb _).1 hm).trans_lt hs.1)
  · rcases hcase with hi | hb
    · exact absurd (interior_maximal (range_subset_iff.2 hi) hψ.isOpen_range (mem_range_self _))
        hm.2
    · rw [show t = 0 from (mem_frontier_iff_of_chart hψ hb hΩ _).1 hm]
      exact (hb _).1 hm'

/-- A band of levels about a piece of an arc of the level `a₀`: at each level near it a piece in
it. -/
private structure IsBandTo (Ω : Set ℂ) (G : ℂ → ℝ) (e : ℝ → ℂ) (a₀ : ℝ) (s : ℝ) (J : Set ℝ)
    (Θ : ℝ → ℝ → ℂ) : Prop where
  continuousOn : ContinuousOn (uncurry Θ) (Icc 0 s ×ˢ J)
  base : ∀ r ∈ Icc 0 s, Θ r a₀ = e r
  injOn : ∀ a ∈ J, InjOn (fun r => Θ r a) (Icc 0 s)
  mem : ∀ a ∈ J, ∀ r ∈ Icc 0 s, Θ r a ∈ Ω
  level : ∀ a ∈ J, ∀ r ∈ Icc 0 s, G (Θ r a) = a
  frontier_iff : ∀ a ∈ J, ∀ r ∈ Icc 0 s, Θ r a ∈ frontier Ω ↔ r = 0 ∨ r = 1

section Arc

variable {e : ℝ → ℂ} {a₀ : ℝ}

/-- The coordinates along a piece of the arc in their domain. -/
private theorem LevelCoordinates.along (c : LevelCoordinates Ω G) {u v : ℝ}
    (hec : ContinuousOn e (Icc u v)) (hei : InjOn e (Icc u v))
    (hem : ∀ r ∈ Icc u v, e r ∈ c.dom ∧ e r ∈ Ω ∧ G (e r) = a₀) :
    ContinuousOn (fun r => c.place (e r)) (Icc u v) ∧
      InjOn (fun r => c.place (e r)) (Icc u v) ∧
      ∀ r ∈ Icc u v, a₀ ∈ c.levels ∧ c.point a₀ (c.place (e r)) = e r := by
  have key : ∀ r ∈ Icc u v, a₀ ∈ c.levels ∧ c.point a₀ (c.place (e r)) = e r := fun r hr => by
    obtain ⟨hd, hm, hl⟩ := hem r hr
    simpa [hl] using c.point_place _ hd hm
  refine ⟨c.continuousOn_place.comp hec fun r hr => (hem r hr).1,
    fun r hr r' hr' h => hei hr hr' ?_,
    key⟩
  rw [← (key r hr).2, ← (key r' hr').2]
  exact congrArg _ h

/-- The first piece of a band. -/
private theorem LevelCoordinates.exists_isBandTo (c : LevelCoordinates Ω G) {s : ℝ} (hs : 0 ≤ s)
    (hs1 : s ≤ 1) (hΩ : IsClosed Ω) (hec : ContinuousOn e (Icc 0 1)) (hei : InjOn e (Icc 0 1))
    (hem : ∀ r ∈ Icc (0 : ℝ) 1, e r ∈ Ω ∧ G (e r) = a₀)
    (hef : ∀ r ∈ Icc (0 : ℝ) 1, e r ∈ frontier Ω ↔ r = 0 ∨ r = 1)
    (hsub : ∀ r ∈ Icc 0 s, e r ∈ c.dom) :
    ∃ J ∈ 𝓝 a₀, ∃ Θ, IsBandTo Ω G e a₀ s J Θ := by
  have hI : Icc (0 : ℝ) s ⊆ Icc 0 1 := Icc_subset_Icc le_rfl hs1
  obtain ⟨hfc, hfi, hkey⟩ := c.along (hec.mono hI) (hei.mono hI)
    fun r hr => ⟨hsub r hr, hem r (hI hr)⟩
  have ha₀ : a₀ ∈ c.levels := (hkey 0 ⟨le_rfl, hs⟩).1
  refine ⟨c.levels, c.isOpen_levels.mem_nhds ha₀, fun r a => c.point a (c.place (e r)), ?_,
    fun r hr => (hkey r hr).2, fun a ha r hr r' hr' h => hfi hr hr' ?_, ?_, ?_, ?_⟩
  · exact c.continuousOn_point.comp
      (f := fun q : ℝ × ℝ => (q.2, c.place (e q.1)))
      (continuousOn_snd.prodMk (hfc.comp continuousOn_fst fun q hq => hq.1))
      fun q hq => ⟨hq.2, mem_univ _⟩
  · simpa [c.place_point a ha] using congrArg c.place h
  · intro a ha r hr
    refine (c.mem_level a₀ ha₀ a ha _ ?_).1
    rw [(hkey r hr).2]
    exact (hem r (hI hr)).1
  · intro a ha r hr
    refine c.level_point a ha _ (c.mem_level a₀ ha₀ a ha _ ?_).1
    rw [(hkey r hr).2]
    exact (hem r (hI hr)).1
  · intro a ha r hr
    have h0 : c.point a₀ (c.place (e r)) ∈ Ω := by rw [(hkey r hr).2]; exact (hem r (hI hr)).1
    obtain ⟨hmem, hfa, hia⟩ := c.mem_level a₀ ha₀ a ha _ h0
    rw [(hkey r hr).2] at hfa hia
    refine ⟨fun h => ?_, fun h => hfa ((hef r (hI hr)).2 h)⟩
    by_contra hne
    have hint : e r ∈ interior Ω := by
      by_contra hi
      exact hne ((hef r (hI hr)).1 (hΩ.frontier_eq ▸ ⟨(hem r (hI hr)).1, hi⟩))
    exact h.2 (hia hint)

/-- A band is continued over a piece of the arc in one domain of coordinates. -/
private theorem IsBandTo.exists_extend {s s' : ℝ} (hs : 0 < s) (hss : s < s') (hs1 : s' ≤ 1)
    (hΩ : IsClosed Ω) (hec : ContinuousOn e (Icc 0 1)) (hei : InjOn e (Icc 0 1))
    (hem : ∀ r ∈ Icc (0 : ℝ) 1, e r ∈ Ω ∧ G (e r) = a₀)
    (hef : ∀ r ∈ Icc (0 : ℝ) 1, e r ∈ frontier Ω ↔ r = 0 ∨ r = 1)
    {J : Set ℝ} (hJ : J ∈ 𝓝 a₀) {Θ : ℝ → ℝ → ℂ} (h : IsBandTo Ω G e a₀ s J Θ)
    (c : LevelCoordinates Ω G) (hsub : ∀ r ∈ Icc s s', e r ∈ c.dom) :
    ∃ J' ∈ 𝓝 a₀, ∃ Θ', IsBandTo Ω G e a₀ s' J' Θ' := by
  -- a little to the left of `s` the arc is still in the domain
  obtain ⟨u, hu, hus, hsubu⟩ : ∃ u, 0 ≤ u ∧ u < s ∧ ∀ r ∈ Icc u s', e r ∈ c.dom := by
    have hev : ∀ᶠ r in 𝓝[Icc 0 1] s, e r ∈ c.dom :=
      (hec s ⟨hs.le, by linarith⟩).preimage_mem_nhdsWithin
        (c.isOpen_dom.mem_nhds (hsub s ⟨le_rfl, hss.le⟩))
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
    refine ⟨max 0 (s - ε / 2), le_max_left _ _, max_lt hs (by linarith), fun r hr => ?_⟩
    rcases le_or_gt s r with h' | h'
    · exact hsub r ⟨h', hr.2⟩
    · refine hball ⟨?_, (le_max_left _ _).trans hr.1, h'.le.trans (by linarith)⟩
      rw [mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [(le_max_right _ _).trans hr.1]
  have hI : Icc u s' ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hu hs1
  have hIl : Icc u s ⊆ Icc 0 s := Icc_subset_Icc hu le_rfl
  obtain ⟨hfc, hfi, hkey⟩ := c.along (hec.mono hI) (hei.mono hI)
    fun r hr => ⟨hsubu r hr, hem r (hI hr)⟩
  set f := fun r => c.place (e r)
  have hu' : u ∈ Icc u s' := ⟨le_rfl, by linarith⟩
  have hs' : s ∈ Icc u s' := ⟨hus.le, hss.le⟩
  have he' : s' ∈ Icc u s' := ⟨by linarith, le_rfl⟩
  have ha₀ : a₀ ∈ c.levels := (hkey s hs').1
  have hfne : f s' - f s ≠ 0 := sub_ne_zero.2 fun h' => hss.ne' (hfi he' hs' h')
  have hfdir : 0 < (f s' - f s) * (f s - f u) := by
    rcases hfc.strictMonoOn_of_injOn_Icc' (by linarith) hfi with hm | hm
    · exact mul_pos (sub_pos.2 (hm hs' he' hss)) (sub_pos.2 (hm hu' hs' hus))
    · exact mul_pos_of_neg_of_neg (sub_neg.2 (hm hs' he' hss)) (sub_neg.2 (hm hu' hs' hus))
  -- the coordinate of the old band
  set g : ℝ → ℝ → ℝ := fun r a => c.place (Θ r a)
  have hnear : ∀ᶠ a in 𝓝 a₀, ∀ r ∈ Icc u s, Θ r a ∈ c.dom := by
    refine (IsCompact.eventually_forall_of_forall_eventually isCompact_Icc
      (P := fun a r => r ∈ Icc u s → a ∈ J → Θ r a ∈ c.dom) fun r hr => ?_).and hJ |>.mono
        fun a ha r hr => ha.1 r hr hr ha.2
    have hc' := (h.continuousOn (r, a₀) ⟨hIl hr, mem_of_mem_nhds hJ⟩).preimage_mem_nhdsWithin
      (c.isOpen_dom.mem_nhds (show Θ r a₀ ∈ c.dom from
        (h.base r (hIl hr)).symm ▸ hsubu r ⟨hr.1, hr.2.trans hss.le⟩))
    have hswap : Tendsto (fun z : ℝ × ℝ => (z.2, z.1)) (𝓝 (a₀, r)) (𝓝 (r, a₀)) :=
      (continuous_snd.prodMk continuous_fst).tendsto _
    filter_upwards [hswap.eventually (eventually_nhdsWithin_iff.1 hc')] with z hz hr' ha'
    exact hz ⟨hIl hr', ha'⟩
  have hcont : ∀ r ∈ Icc u s, ContinuousAt (fun a => g r a) a₀ := fun r hr => by
    have h₁ : ContinuousAt (fun a => Θ r a) a₀ :=
      ((h.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        fun a ha => ⟨hIl hr, ha⟩).continuousAt hJ :)
    refine (c.continuousOn_place.continuousAt (c.isOpen_dom.mem_nhds ?_)).comp h₁
    rw [h.base r (hIl hr)]
    exact hsubu r ⟨hr.1, hr.2.trans hss.le⟩
  have hgu : g u a₀ = f u := congrArg c.place (h.base u ⟨hu, hus.le⟩)
  have hgs : g s a₀ = f s := congrArg c.place (h.base s ⟨hs.le, le_rfl⟩)
  have hdir : ∀ᶠ a in 𝓝 a₀, 0 < (f s' - g s a) * (g s a - g u a) := by
    refine ((continuousAt_const.sub (hcont s ⟨hus.le, le_rfl⟩)).mul
      ((hcont s ⟨hus.le, le_rfl⟩).sub (hcont u ⟨le_rfl, hus.le⟩))).eventually_mem
      (Ioi_mem_nhds ?_)
    show 0 < (f s' - g s a₀) * (g s a₀ - g u a₀)
    rwa [hgu, hgs]
  set w : ℝ → ℝ := fun r => (f r - f s) / (f s' - f s)
  set Θ' : ℝ → ℝ → ℂ := fun r a =>
    if r ≤ s then Θ r a else c.point a (g s a + w r * (f s' - g s a))
  have hw : ∀ r ∈ Icc s s', w r ∈ Icc (0 : ℝ) 1 ∧ (r ≠ s → w r ≠ 0) ∧ (r ≠ s' → w r ≠ 1) := by
    intro r hr
    have hr' : r ∈ Icc u s' := ⟨hus.le.trans hr.1, hr.2⟩
    refine ⟨?_, fun hne h0 => hne (hfi hr' hs' (sub_eq_zero.1
      ((div_eq_zero_iff.1 h0).resolve_right hfne))), fun hne h1 => hne (hfi hr' he' ?_)⟩
    · rcases hfc.strictMonoOn_of_injOn_Icc' (by linarith) hfi with hm | hm
      · have h1 := hm.monotoneOn hs' hr' hr.1
        have h2 := hm.monotoneOn hr' he' hr.2
        have h3 := sub_pos.2 (hm hs' he' hss)
        exact ⟨div_nonneg (sub_nonneg.2 h1) h3.le, (div_le_one h3).2 (by linarith)⟩
      · have h1 := hm.antitoneOn hs' hr' hr.1
        have h2 := hm.antitoneOn hr' he' hr.2
        have h3 := sub_neg.2 (hm hs' he' hss)
        exact ⟨div_nonneg_of_nonpos (sub_nonpos.2 h1) h3.le,
          (div_le_one_of_neg h3).2 (by linarith)⟩
    · rw [div_eq_one_iff_eq hfne] at h1
      linarith
  -- the old band stays off the new piece
  have hoff : ∀ᶠ a in 𝓝 a₀, ∀ q ∈ Icc 0 u ×ˢ Icc s s',
      a ∈ J → a ∈ c.levels → Θ q.1 a ≠ c.point a (g s a + w q.2 * (f s' - g s a)) := by
    refine (IsCompact.eventually_forall_of_forall_eventually (isCompact_Icc.prod isCompact_Icc)
      (P := fun a q => q ∈ Icc 0 u ×ˢ Icc s s' → a ∈ J → a ∈ c.levels →
        Θ q.1 a ≠ c.point a (g s a + w q.2 * (f s' - g s a))) fun q hq => ?_).mono
        fun a ha q hq => ha q hq hq
    have hwc : ContinuousOn w (Icc u s') := (hfc.sub continuousOn_const).div_const _
    have hne : Θ q.1 a₀ ≠ c.point a₀ (g s a₀ + w q.2 * (f s' - g s a₀)) := by
      have e1 : g s a₀ + w q.2 * (f s' - g s a₀) = f q.2 := by
        rw [hgs, div_mul_cancel₀ _ hfne, add_sub_cancel]
      have hq2 : q.2 ∈ Icc u s' := ⟨hus.le.trans hq.2.1, hq.2.2⟩
      rw [e1, (hkey _ hq2).2, h.base _ ⟨hq.1.1, hq.1.2.trans hus.le⟩]
      intro he
      have := hei ⟨hq.1.1, by linarith [hq.1.2]⟩ (hI hq2) he
      linarith [hq.1.2, hq.2.1]
    have hA : ContinuousWithinAt (fun z : ℝ × ℝ × ℝ => Θ z.2.1 z.1)
        (J ×ˢ (Icc 0 u ×ˢ Icc s s')) (a₀, q) :=
      (h.continuousOn.comp (continuousOn_snd.fst.prodMk continuousOn_fst)
        fun z hz => ⟨⟨hz.2.1.1, hz.2.1.2.trans hus.le⟩, hz.1⟩) _ ⟨mem_of_mem_nhds hJ, hq⟩
    have hB : ContinuousWithinAt
        (fun z : ℝ × ℝ × ℝ => c.point z.1 (g s z.1 + w z.2.2 * (f s' - g s z.1)))
        (c.levels ×ˢ (Icc 0 u ×ˢ Icc s s')) (a₀, q) := by
      have hg1 : ContinuousAt (fun z : ℝ × ℝ × ℝ => g s z.1) (a₀, q) :=
        (hcont s ⟨hus.le, le_rfl⟩).comp' continuousAt_fst
      have hw1 : ContinuousWithinAt (fun z : ℝ × ℝ × ℝ => w z.2.2)
          (c.levels ×ˢ (Icc 0 u ×ˢ Icc s s')) (a₀, q) :=
        (hwc.comp continuousOn_snd.snd fun z hz => ⟨hus.le.trans hz.2.2.1, hz.2.2.2⟩) _ ⟨ha₀, hq⟩
      exact ContinuousWithinAt.comp (g := uncurry c.point)
        (f := fun z : ℝ × ℝ × ℝ => (z.1, g s z.1 + w z.2.2 * (f s' - g s z.1)))
        (t := c.levels ×ˢ univ) (c.continuousOn_point _ ⟨ha₀, mem_univ _⟩)
        (continuousWithinAt_fst.prodMk (hg1.continuousWithinAt.add
          (hw1.mul (continuousWithinAt_const.sub hg1.continuousWithinAt))))
        fun z hz => ⟨hz.1, mem_univ _⟩
    have hev := (hA.mono (inter_subset_left (t := c.levels ×ˢ (Icc 0 u ×ˢ Icc s s')))).prodMk
      (hB.mono inter_subset_right) |>.eventually
        ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hne)
    filter_upwards [eventually_nhdsWithin_iff.1 hev] with z hz hq' hJ' hl'
    exact hz ⟨⟨hJ', hq'⟩, hl', hq'⟩
  obtain ⟨J', hJ', hprop⟩ := ((hnear.and hdir).and (hoff.and
    ((show ∀ᶠ a in 𝓝 a₀, a ∈ J from hJ).and (show ∀ᶠ a in 𝓝 a₀, a ∈ c.levels from
      c.isOpen_levels.mem_nhds ha₀)))).exists_mem
  have hJJ : ∀ a ∈ J', a ∈ J := fun a ha => (hprop a ha).2.2.1
  have hJl : ∀ a ∈ J', a ∈ c.levels := fun a ha => (hprop a ha).2.2.2
  -- the ends of the new piece
  have hends : ∀ a ∈ J', c.point a (g s a) = Θ s a ∧ c.point a (g s a) ∈ Ω ∧
      c.point a (f s') ∈ Ω ∧ (c.point a (f s') ∈ frontier Ω ↔ s' = 1) := by
    intro a ha
    have hmem := h.mem a (hJJ a ha) s ⟨hs.le, le_rfl⟩
    have hp := (c.point_place _ ((hprop a ha).1.1 s ⟨hus.le, le_rfl⟩) hmem).2
    rw [h.level a (hJJ a ha) s ⟨hs.le, le_rfl⟩] at hp
    have h0 : c.point a₀ (f s') ∈ Ω := by rw [(hkey s' he').2]; exact (hem s' (hI he')).1
    obtain ⟨hm', hfa, hia⟩ := c.mem_level a₀ ha₀ a (hJl a ha) _ h0
    rw [(hkey s' he').2] at hfa hia
    refine ⟨hp, hp.symm ▸ hmem, hm', fun hh => ?_, fun hh => hfa ((hef s' (hI he')).2 (.inr hh))⟩
    by_contra hne
    refine hh.2 (hia ?_)
    by_contra hi
    rcases (hef s' (hI he')).1 (hΩ.frontier_eq ▸ ⟨(hem s' (hI he')).1, hi⟩) with h' | h'
    exacts [(hs.trans hss).ne' h', hne h']
  have hval : ∀ a ∈ J', ∀ r ∈ Icc s s', Θ' r a = c.point a (g s a + w r * (f s' - g s a)) := by
    intro a ha r hr
    show ite _ _ _ = _
    rcases hr.1.eq_or_lt with rfl | hlt
    · rw [if_pos le_rfl, show w s = 0 by simp [w], zero_mul, add_zero, (hends a ha).1]
    · rw [if_neg hlt.not_ge]
  have hold : ∀ a, ∀ r ≤ s, Θ' r a = Θ r a := fun a r hr => if_pos hr
  have hgne : ∀ a ∈ J', f s' - g s a ≠ 0 := fun a ha h0 => by
    have := (hprop a ha).1.2
    rw [h0, zero_mul] at this
    exact lt_irrefl _ this
  have hnew : ∀ a ∈ J', ∀ r ∈ Ioo s s', Θ' r a ∈ interior Ω := by
    intro a ha r hr
    rw [hval a ha r (Ioo_subset_Icc_self hr)]
    obtain ⟨⟨w0, w1⟩, w2, w3⟩ := hw r (Ioo_subset_Icc_self hr)
    have w0' : 0 < w r := w0.lt_of_ne' (w2 hr.1.ne')
    have w1' : w r < 1 := w1.lt_of_ne (w3 hr.2.ne)
    rcases lt_or_gt_of_ne (hgne a ha) with h' | h'
    · exact c.between a (hJl a ha) _ _ (by linarith) (hends a ha).2.2.1 (hends a ha).2.1 _
        ⟨by nlinarith, by nlinarith⟩
    · exact c.between a (hJl a ha) _ _ (by linarith) (hends a ha).2.1 (hends a ha).2.2.1 _
        ⟨by nlinarith, by nlinarith⟩
  have hcase : ∀ a ∈ J', ∀ r ∈ Icc 0 s', r ≤ s ∨ r ∈ Ioo s s' ∨ r = s' := fun a _ r hr => by
    rcases le_or_gt r s with h' | h'
    · exact .inl h'
    · exact .inr (hr.2.eq_or_lt.symm.imp (fun h'' => ⟨h', h''⟩) id)
  have hlast : ∀ a ∈ J', Θ' s' a = c.point a (f s') := fun a ha => by
    rw [hval a ha s' ⟨hss.le, le_rfl⟩, show w s' = 1 by simp [w, hfne], one_mul, add_sub_cancel]
  have hmem : ∀ a ∈ J', ∀ r ∈ Icc 0 s', Θ' r a ∈ Ω := by
    intro a ha r hr
    rcases hcase a ha r hr with h' | h' | rfl
    · exact (hold a r h').symm ▸ h.mem a (hJJ a ha) r ⟨hr.1, h'⟩
    · exact interior_subset (hnew a ha r h')
    · exact (hlast a ha).symm ▸ (hends a ha).2.2.1
  refine ⟨J', hJ', Θ', ⟨?_, fun r hr => ?_, ?_, hmem, fun a ha r hr => ?_, fun a ha r hr => ?_⟩⟩
  · have h1 : ContinuousOn (uncurry Θ') (Icc 0 s ×ˢ J') :=
      (h.continuousOn.mono (prod_mono_right hJJ)).congr fun q hq => hold q.2 q.1 hq.1.2
    have h2 : ContinuousOn (uncurry Θ') (Icc s s' ×ˢ J') := by
      refine ContinuousOn.congr ?_ fun q hq => hval q.2 hq.2 q.1 hq.1
      have hgc : ContinuousOn (fun a => g s a) J' :=
        c.continuousOn_place.comp (h.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
          fun a ha => ⟨⟨hs.le, le_rfl⟩, hJJ a ha⟩) fun a ha => (hprop a ha).1.1 s ⟨hus.le, le_rfl⟩
      have hwc : ContinuousOn w (Icc s s') :=
        ((hfc.sub continuousOn_const).div_const _).mono (Icc_subset_Icc hus.le le_rfl)
      exact c.continuousOn_point.comp
        (f := fun q : ℝ × ℝ => (q.2, g s q.2 + w q.1 * (f s' - g s q.2)))
        (continuousOn_snd.prodMk ((hgc.comp continuousOn_snd fun q hq => hq.2).add
          ((hwc.comp continuousOn_fst fun q hq => hq.1).mul
            (continuousOn_const.sub (hgc.comp continuousOn_snd fun q hq => hq.2)))))
        fun q hq => ⟨hJl _ hq.2, mem_univ _⟩
    have hcl : ∀ q, q ∈ closure (Icc (0 : ℝ) s ×ˢ J') → q ∈ Icc 0 s' ×ˢ J' →
        q ∈ Icc 0 s ×ˢ J' := fun q hq hq' => by
      rw [closure_prod_eq, closure_Icc] at hq
      exact ⟨hq.1, hq'.2⟩
    have hsplit : Icc 0 s' ×ˢ J' = Icc 0 s ×ˢ J' ∪ Icc s s' ×ˢ J' := by
      rw [← union_prod, Icc_union_Icc_eq_Icc hs.le hss.le]
    intro q hq
    rw [hsplit]
    refine ContinuousWithinAt.union ?_ ?_
    · by_cases hq1 : q.1 ≤ s
      · exact h1 q ⟨⟨hq.1.1, hq1⟩, hq.2⟩
      · exact continuousWithinAt_of_notMem_closure fun hc => hq1 (hcl q hc hq).1.2
    · by_cases hq1 : s ≤ q.1
      · exact h2 q ⟨⟨hq1, hq.1.2⟩, hq.2⟩
      · refine continuousWithinAt_of_notMem_closure fun hc => hq1 ?_
        rw [closure_prod_eq, closure_Icc] at hc
        exact hc.1.1
  · rcases le_or_gt r s with h' | h'
    · exact (hold a₀ r h').trans (h.base r ⟨hr.1, h'⟩)
    · have hr' : r ∈ Icc u s' := ⟨(hus.trans h').le, hr.2⟩
      show ite _ _ _ = _
      rw [if_neg h'.not_ge, hgs, div_mul_cancel₀ _ hfne, add_sub_cancel]
      exact (hkey r hr').2
  · intro a ha
    have hfib : ∀ r ∈ Icc u s, c.point a (g r a) = Θ r a := fun r hr => by
      have hp := (c.point_place _ ((hprop a ha).1.1 r hr) (h.mem a (hJJ a ha) r (hIl hr))).2
      rwa [h.level a (hJJ a ha) r (hIl hr)] at hp
    have hside : ∀ r₁ ∈ Icc 0 s, ∀ r₂ ∈ Ioc s s', Θ' r₁ a ≠ Θ' r₂ a := by
      intro r₁ h₁ r₂ h₂ he
      rw [hold a r₁ h₁.2, hval a ha r₂ (Ioc_subset_Icc_self h₂)] at he
      rcases le_or_gt r₁ u with hru | hru
      · exact (hprop a ha).2.1 (r₁, r₂) ⟨⟨h₁.1, hru⟩, Ioc_subset_Icc_self h₂⟩ (hJJ a ha)
          (hJl a ha) he
      have hr₁ : r₁ ∈ Icc u s := ⟨hru.le, h₁.2⟩
      have hgc : ContinuousOn (fun r => g r a) (Icc u s) :=
        c.continuousOn_place.comp (h.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
          fun r hr => ⟨hIl hr, hJJ a ha⟩) fun r hr => (hprop a ha).1.1 r hr
      have hgi : InjOn (fun r => g r a) (Icc u s) := fun x hx y hy hxy =>
        h.injOn a (hJJ a ha) (hIl hx) (hIl hy) (show Θ x a = Θ y a by
          rw [← hfib x hx, ← hfib y hy]; exact congrArg _ hxy)
      have hd := (hprop a ha).1.2
      have hpos : 0 < w r₂ := ((hw r₂ (Ioc_subset_Icc_self h₂)).1.1).lt_of_ne'
        ((hw r₂ (Ioc_subset_Icc_self h₂)).2.1 h₂.1.ne')
      have he' : g r₁ a = g s a + w r₂ * (f s' - g s a) :=
        (congrArg c.place he).trans (c.place_point a (hJl a ha) _)
      have hu2 : u ∈ Icc u s := ⟨le_rfl, hus.le⟩
      have hs2 : s ∈ Icc u s := ⟨hus.le, le_rfl⟩
      rcases hgc.strictMonoOn_of_injOn_Icc' hus.le hgi with hm | hm
      · have hlt : g u a < g s a := hm hu2 hs2 hus
        have hle : g r₁ a ≤ g s a := hm.monotoneOn hr₁ hs2 h₁.2
        nlinarith [mul_pos hpos ((pos_iff_pos_of_mul_pos hd).2 (sub_pos.2 hlt))]
      · have hlt : g s a < g u a := hm hu2 hs2 hus
        have hle : g s a ≤ g r₁ a := hm.antitoneOn hr₁ hs2 h₁.2
        nlinarith [mul_neg_of_pos_of_neg hpos ((neg_iff_neg_of_mul_pos hd).2 (sub_neg.2 hlt))]
    intro r₁ h₁ r₂ h₂ he
    replace he : Θ' r₁ a = Θ' r₂ a := he
    rcases le_or_gt r₁ s with k₁ | k₁ <;> rcases le_or_gt r₂ s with k₂ | k₂
    · rw [hold a r₁ k₁, hold a r₂ k₂] at he
      exact h.injOn a (hJJ a ha) ⟨h₁.1, k₁⟩ ⟨h₂.1, k₂⟩ he
    · exact absurd he (hside r₁ ⟨h₁.1, k₁⟩ r₂ ⟨k₂, h₂.2⟩)
    · exact absurd he.symm (hside r₂ ⟨h₂.1, k₂⟩ r₁ ⟨k₁, h₁.2⟩)
    · rw [hval a ha r₁ ⟨k₁.le, h₁.2⟩, hval a ha r₂ ⟨k₂.le, h₂.2⟩] at he
      have h' := congrArg c.place he
      rw [c.place_point a (hJl a ha), c.place_point a (hJl a ha)] at h'
      have h'' : w r₁ = w r₂ := mul_right_cancel₀ (hgne a ha) (add_left_cancel h')
      exact hfi ⟨(hus.trans k₁).le, h₁.2⟩ ⟨(hus.trans k₂).le, h₂.2⟩
        (sub_left_inj.1 ((div_left_inj' hfne).1 h''))
  · rcases le_or_gt r s with h' | h'
    · exact (hold a r h').symm ▸ h.level a (hJJ a ha) r ⟨hr.1, h'⟩
    · rw [hval a ha r ⟨h'.le, hr.2⟩]
      refine c.level_point a (hJl a ha) _ ?_
      rw [← hval a ha r ⟨h'.le, hr.2⟩]
      exact hmem a ha r hr
  · rcases hcase a ha r hr with h' | h' | rfl
    · rw [hold a r h']
      exact h.frontier_iff a (hJJ a ha) r ⟨hr.1, h'⟩
    · refine ⟨fun hf => absurd (hnew a ha r h') hf.2, ?_⟩
      rintro (rfl | rfl) <;> linarith [h'.1, h'.2]
    · rw [hlast a ha, (hends a ha).2.2.2]
      exact ⟨.inr, fun h => h.resolve_left (hs.trans hss).ne'⟩

/-- The band over the whole arc. -/
private theorem exists_isBandTo_one (hΩ : IsClosed Ω) (hG : ContinuousOn G Ω)
    (hec : ContinuousOn e (Icc 0 1)) (hei : InjOn e (Icc 0 1))
    (hem : ∀ r ∈ Icc (0 : ℝ) 1, e r ∈ Ω ∧ G (e r) = a₀)
    (hef : ∀ r ∈ Icc (0 : ℝ) 1, e r ∈ frontier Ω ↔ r = 0 ∨ r = 1)
    (hreg : ∀ r ∈ Icc (0 : ℝ) 1, IsLevelCoordinateAt Ω G (e r)) :
    ∃ J ∈ 𝓝 a₀, ∃ Θ, IsBandTo Ω G e a₀ 1 J Θ := by
  choose c hc using fun r : Icc (0 : ℝ) 1 => (hreg r r.2).exists_coordinates hΩ hG
  choose o ho hoeq using fun r => continuousOn_iff'.1 hec (c r).dom (c r).isOpen_dom
  have hcover : Icc (0 : ℝ) 1 ⊆ ⋃ r, o r := fun r hr => mem_iUnion.2 ⟨⟨r, hr⟩,
    ((hoeq ⟨r, hr⟩).subset ⟨hc ⟨r, hr⟩, hr⟩).1⟩
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric isCompact_Icc ho hcover
  obtain ⟨N, hN⟩ := exists_nat_gt δ⁻¹
  have hN0 : (0 : ℝ) < N := (inv_pos.2 hδ).trans hN
  have hstep : (N : ℝ)⁻¹ < δ := inv_lt_of_inv_lt₀ hδ hN
  -- pieces of the length `1 / N` are in one domain each
  have hpiece : ∀ n < N, ∃ i, ∀ r ∈ Icc ((n : ℝ) / N) ((n + 1 : ℕ) / N), e r ∈ (c i).dom := by
    intro n hn
    have hn' : ((n + 1 : ℕ) : ℝ) / N ≤ 1 := (div_le_one hN0).2 (by exact_mod_cast hn)
    have h0 : (0 : ℝ) ≤ (n : ℝ) / N := by positivity
    have hlen : ((n + 1 : ℕ) : ℝ) / N = n / N + (N : ℝ)⁻¹ := by push_cast; ring
    obtain ⟨i, hi⟩ := hball (n / N) ⟨h0, by linarith [inv_pos.2 hN0]⟩
    refine ⟨i, fun r hr => ((hoeq i).symm.subset ⟨hi ?_, h0.trans hr.1, hr.2.trans hn'⟩).1⟩
    rw [mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hr.1)]
    linarith [hr.2]
  have hind : ∀ n < N, ∃ J ∈ 𝓝 a₀, ∃ Θ, IsBandTo Ω G e a₀ ((n + 1 : ℕ) / N) J Θ := by
    intro n hn
    have hle : ∀ m < N, ((m + 1 : ℕ) : ℝ) / N ≤ 1 := fun m hm =>
      (div_le_one hN0).2 (by exact_mod_cast hm)
    induction n with
    | zero =>
      obtain ⟨i, hi⟩ := hpiece 0 hn
      exact (c i).exists_isBandTo (by positivity) (hle 0 hn) hΩ hec hei hem hef
        (by simpa using hi)
    | succ n ih =>
      obtain ⟨i, hi⟩ := hpiece (n + 1) hn
      obtain ⟨J, hJ, Θ, hΘ⟩ := ih (by omega)
      exact hΘ.exists_extend (by positivity)
        (div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self _) hN0) (hle _ hn)
        hΩ hec hei hem hef hJ (c i) hi
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 :=
    ⟨N - 1, by have : 0 < N := by exact_mod_cast hN0
               omega⟩
  have h := hind n (Nat.lt_succ_self n)
  rwa [div_self hN0.ne'] at h

/-- Near the end of an arc the band covers the domain. -/
private theorem IsBandTo.eventually_image_mem_nhdsWithin {J : Set ℝ} {Θ : ℝ → ℝ → ℂ}
    (h : IsBandTo Ω G e a₀ 1 J Θ) (hJ : J ∈ 𝓝 a₀) (hG : ContinuousOn G Ω)
    (c : LevelCoordinates Ω G) {q : ℝ} (hq : q = 0 ∨ q = 1) (hqd : e q ∈ c.dom) :
    ∀ᶠ a in 𝓝 a₀, uncurry Θ '' (Icc 0 1 ×ˢ J) ∈ 𝓝[Ω] (Θ q a) := by
  have hqI : q ∈ Icc (0 : ℝ) 1 := by rcases hq with rfl | rfl <;> norm_num
  -- a short piece at the end stays in the domain at nearby levels
  have hin : ∀ᶠ z in 𝓝[Icc 0 1 ×ˢ J] (q, a₀), Θ z.1 z.2 ∈ c.dom :=
    (h.continuousOn (q, a₀) ⟨hqI, mem_of_mem_nhds hJ⟩).preimage_mem_nhdsWithin
      (c.isOpen_dom.mem_nhds (show Θ q a₀ ∈ c.dom by rwa [h.base q hqI]))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 hin
  obtain ⟨η, hη, hηI, hηq⟩ : ∃ η ∈ Ioo (0 : ℝ) 1, uIcc q η ⊆ Icc 0 1 ∧
      ∀ r ∈ uIcc q η, |r - q| < ε := by
    have hmin : 0 < min (ε / 2) (1 / 2) := by positivity
    have h1 : min (ε / 2) (1 / 2) ≤ ε / 2 := min_le_left _ _
    have h2 : min (ε / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
    rcases hq with rfl | rfl
    · refine ⟨_, ⟨hmin, by linarith⟩, ?_, fun r hr => ?_⟩
      · rw [uIcc_of_le hmin.le]
        exact Icc_subset_Icc le_rfl (by linarith)
      · rw [uIcc_of_le hmin.le] at hr
        rw [abs_lt]
        constructor <;> linarith [hr.1, hr.2]
    · refine ⟨1 - min (ε / 2) (1 / 2), ⟨by linarith, by linarith⟩, ?_, fun r hr => ?_⟩
      · rw [uIcc_of_ge (by linarith)]
        exact Icc_subset_Icc (by linarith) le_rfl
      · rw [uIcc_of_ge (by linarith)] at hr
        rw [abs_lt]
        constructor <;> linarith [hr.1, hr.2]
  obtain ⟨O, hOsub, hO, ha₀⟩ := _root_.mem_nhds_iff.1
    (inter_mem (inter_mem hJ (ball_mem_nhds a₀ hε))
    (c.isOpen_levels.mem_nhds (show a₀ ∈ c.levels by
      have := (c.point_place _ hqd (h.base q hqI ▸ h.mem a₀ (mem_of_mem_nhds hJ) q hqI)).1
      rwa [← h.base q hqI, h.level a₀ (mem_of_mem_nhds hJ) q hqI] at this)))
  have hdom : ∀ a ∈ O, ∀ r ∈ uIcc q η, Θ r a ∈ c.dom := fun a ha r hr => hball (a := (r, a))
    ⟨by rw [mem_ball, Prod.dist_eq]; exact max_lt (hηq r hr) (hOsub ha).1.2,
      hηI hr, (hOsub ha).1.1⟩
  set g : ℝ → ℝ → ℝ := fun r a => c.place (Θ r a)
  have hfib : ∀ a ∈ O, ∀ r ∈ uIcc q η, c.point a (g r a) = Θ r a := fun a ha r hr => by
    have hp := (c.point_place _ (hdom a ha r hr) (h.mem a (hOsub ha).1.1 r (hηI hr))).2
    rwa [h.level a (hOsub ha).1.1 r (hηI hr)] at hp
  have hle : ∀ a ∈ O, ∀ p ∈ c.dom, p ∈ Ω → G p = a → g q a ≤ c.place p := by
    intro a ha p hp hpΩ hpa
    refine c.le_of_frontier a (hOsub ha).2 _ _ ?_ ?_
    · rw [hfib a ha q left_mem_uIcc]
      exact (h.frontier_iff a (hOsub ha).1.1 q hqI).2 hq
    · rw [← hpa, (c.point_place p hp hpΩ).2]
      exact hpΩ
  filter_upwards [hO.mem_nhds ha₀] with a ha
  have hlt : g q a < g η a := by
    refine (hle a ha _ (hdom a ha η right_mem_uIcc) (h.mem a (hOsub ha).1.1 η (hηI right_mem_uIcc))
      (h.level a (hOsub ha).1.1 η (hηI right_mem_uIcc))).lt_of_ne fun he => ?_
    have := h.injOn a (hOsub ha).1.1 hqI (hηI right_mem_uIcc) (show Θ q a = Θ η a by
      rw [← hfib a ha q left_mem_uIcc, ← hfib a ha η right_mem_uIcc, he])
    rcases hq with rfl | rfl
    exacts [hη.1.ne this, hη.2.ne this.symm]
  have hqΩ : Θ q a ∈ Ω := h.mem a (hOsub ha).1.1 q hqI
  have hp1 : ∀ᶠ p in 𝓝[Ω] Θ q a, p ∈ c.dom :=
    nhdsWithin_le_nhds (c.isOpen_dom.mem_nhds (hdom a ha q left_mem_uIcc))
  have hp2 : Tendsto G (𝓝[Ω] Θ q a) (𝓝 a) := by
    have := (hG _ hqΩ).tendsto
    rwa [h.level a (hOsub ha).1.1 q hqI] at this
  have hp3 : ∀ᶠ p in 𝓝[Ω] Θ q a, c.place p < g η (G p) := by
    have hT : Tendsto c.place (𝓝[Ω] Θ q a) (𝓝 (g q a)) :=
      ((c.continuousOn_place.continuousAt (c.isOpen_dom.mem_nhds
        (hdom a ha q left_mem_uIcc))).tendsto).mono_left nhdsWithin_le_nhds
    have hgη : ContinuousAt (fun b => g η b) a := by
      have h₁ : ContinuousOn (fun b => Θ η b) O := h.continuousOn.comp
        (continuousOn_const.prodMk continuousOn_id)
        fun b hb => ⟨hηI right_mem_uIcc, (hOsub hb).1.1⟩
      exact (c.continuousOn_place.comp h₁ fun b hb => hdom b hb η right_mem_uIcc).continuousAt
        (hO.mem_nhds ha)
    exact hT.eventually_lt (hgη.tendsto.comp hp2) hlt
  filter_upwards [hp1, hp2.eventually (hO.mem_nhds ha), hp3, self_mem_nhdsWithin]
    with p hpd hpO hplt hpΩ
  have hgc : ContinuousOn (fun r => g r (G p)) (uIcc q η) :=
    c.continuousOn_place.comp (h.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
      fun r hr => ⟨hηI hr, (hOsub hpO).1.1⟩) (hdom _ hpO)
  obtain ⟨r, hr, hre⟩ := intermediate_value_uIcc hgc
    (mem_uIcc_of_le (hle _ hpO p hpd hpΩ rfl) hplt.le)
  refine ⟨(r, G p), ⟨hηI hr, (hOsub hpO).1.1⟩, ?_⟩
  show Θ r (G p) = p
  rw [← hfib _ hpO r hr, show g r (G p) = c.place p from hre, (c.point_place p hpd hpΩ).2]

/-- **The band.** An arc of a level from frontier to frontier along which the function is a
coordinate is the middle one of an open band of such arcs, one at each nearby level. -/
theorem exists_levelArcBand (hΩ : IsClosed Ω) (hG : ContinuousOn G Ω)
    (hec : ContinuousOn e (Icc 0 1)) (hei : InjOn e (Icc 0 1))
    (hem : ∀ r ∈ Icc (0 : ℝ) 1, e r ∈ Ω ∧ G (e r) = a₀)
    (hef : ∀ r ∈ Icc (0 : ℝ) 1, e r ∈ frontier Ω ↔ r = 0 ∨ r = 1)
    (hreg : ∀ r ∈ Icc (0 : ℝ) 1, IsLevelCoordinateAt Ω G (e r)) :
    ∃ δ > 0, ∃ (Θ : ℝ × ℝ → ℂ) (W : Set ℂ), IsOpen W ∧
      W ∩ Ω = Θ '' (Icc 0 1 ×ˢ Ioo (a₀ - δ) (a₀ + δ)) ∧
      ContinuousOn Θ (Icc 0 1 ×ˢ Ioo (a₀ - δ) (a₀ + δ)) ∧
      InjOn Θ (Icc 0 1 ×ˢ Ioo (a₀ - δ) (a₀ + δ)) ∧
      (∀ r ∈ Icc (0 : ℝ) 1, Θ (r, a₀) = e r) ∧
      ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Ioo (a₀ - δ) (a₀ + δ),
        G (Θ q) = q.2 ∧ (Θ q ∈ frontier Ω ↔ q.1 = 0 ∨ q.1 = 1) := by
  obtain ⟨J, hJ, Θ, h⟩ := exists_isBandTo_one hΩ hG hec hei hem hef hreg
  obtain ⟨c₀, hc₀⟩ := (hreg 0 ⟨le_rfl, zero_le_one⟩).exists_coordinates hΩ hG
  obtain ⟨c₁, hc₁⟩ := (hreg 1 ⟨zero_le_one, le_rfl⟩).exists_coordinates hΩ hG
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.1 (inter_mem hJ
    ((h.eventually_image_mem_nhdsWithin hJ hG c₀ (.inl rfl) hc₀).and
      (h.eventually_image_mem_nhdsWithin hJ hG c₁ (.inr rfl) hc₁)))
  rw [Real.ball_eq_Ioo] at hsub
  set B := Icc (0 : ℝ) 1 ×ˢ Ioo (a₀ - δ) (a₀ + δ)
  have hBJ : B ⊆ Icc 0 1 ×ˢ J := prod_mono_right fun a ha => (hsub ha).1
  have hlev : ∀ q ∈ B, G (uncurry Θ q) = q.2 := fun q hq => h.level q.2 (hsub hq.2).1 q.1 hq.1
  have hinj : InjOn (uncurry Θ) (Icc 0 1 ×ˢ J) := fun q hq q' hq' he => by
    have hl : q.2 = q'.2 := (h.level q.2 hq.2 q.1 hq.1).symm.trans
      ((congrArg G he).trans (h.level q'.2 hq'.2 q'.1 hq'.1))
    refine Prod.ext (h.injOn q.2 hq.2 hq.1 hq'.1 ?_) hl
    show Θ q.1 q.2 = Θ q'.1 q.2
    conv_rhs => rw [hl]
    exact he
  -- the image is a neighbourhood of each of its points in the domain
  have hnhds : ∀ p ∈ uncurry Θ '' B, uncurry Θ '' B ∈ 𝓝[Ω] p := by
    rintro _ ⟨⟨r, a⟩, ⟨hr, ha⟩, rfl⟩
    have hlevel : ∀ᶠ p in 𝓝[Ω] Θ r a, G p ∈ Ioo (a₀ - δ) (a₀ + δ) := by
      refine (hG _ (h.mem a (hsub ha).1 r hr)).tendsto.eventually (isOpen_Ioo.mem_nhds ?_)
      rwa [h.level a (hsub ha).1 r hr]
    suffices uncurry Θ '' (Icc 0 1 ×ˢ J) ∈ 𝓝[Ω] Θ r a by
      filter_upwards [this, hlevel]
      rintro _ ⟨q, hq, rfl⟩ hG'
      exact ⟨q, ⟨hq.1, h.level q.2 hq.2 q.1 hq.1 ▸ hG'⟩, rfl⟩
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hr with rfl | rfl | hr'
    · exact (hsub ha).2.1
    · exact (hsub ha).2.2
    · set F : ℂ → ℂ := fun w => Θ w.re w.im
      set V : Set ℂ := Ioo 0 1 ×ℂ Ioo (a₀ - δ) (a₀ + δ)
      have hV : MapsTo (fun w : ℂ => (w.re, w.im)) V (Icc 0 1 ×ˢ J) := fun w hw =>
        ⟨Ioo_subset_Icc_self hw.1, (hsub hw.2).1⟩
      have hopen : IsOpen (F '' V) :=
        isOpen_image_of_continuousOn_injOn (isOpen_Ioo.reProdIm isOpen_Ioo)
          (h.continuousOn.comp (Complex.continuous_re.prodMk Complex.continuous_im).continuousOn
            hV)
          fun w hw w' hw' he => by
            have := hinj (hV hw) (hV hw') he
            exact Complex.ext (Prod.ext_iff.1 this).1 (Prod.ext_iff.1 this).2
      refine mem_of_superset (nhdsWithin_le_nhds (hopen.mem_nhds ⟨⟨r, a⟩, ⟨hr', ha⟩, rfl⟩)) ?_
      rintro _ ⟨w, hw, rfl⟩
      exact ⟨(w.re, w.im), hV hw, rfl⟩
  refine ⟨δ, hδ, uncurry Θ, interior (uncurry Θ '' B ∪ Ωᶜ), isOpen_interior, ?_,
    h.continuousOn.mono hBJ, hinj.mono hBJ, h.base,
    fun q hq => ⟨hlev q hq, h.frontier_iff q.2 (hsub hq.2).1 q.1 hq.1⟩⟩
  refine Subset.antisymm (fun p hp => (interior_subset hp.1).resolve_right (not_not.2 hp.2))
    fun p hp => ⟨mem_interior_iff_mem_nhds.2 ?_, ?_⟩
  · filter_upwards [eventually_nhdsWithin_iff.1 (hnhds p hp)] with x hx
    exact (em (x ∈ Ω)).imp hx id
  · obtain ⟨q, hq, rfl⟩ := hp
    exact h.mem q.2 (hsub hq.2).1 q.1 hq.1

/-- **The slide along the band.** Near the arc any nearby level is carried to any other by a map of
the domain to itself which keeps inside and frontier: every connected part of the first that meets
the neighbourhood goes into the second, and the two are joined within the levels between. -/
theorem exists_levelArcSlide (hΩ : IsClosed Ω) (hG : ContinuousOn G Ω)
    (hec : ContinuousOn e (Icc 0 1)) (hei : InjOn e (Icc 0 1))
    (hem : ∀ r ∈ Icc (0 : ℝ) 1, e r ∈ Ω ∧ G (e r) = a₀)
    (hef : ∀ r ∈ Icc (0 : ℝ) 1, e r ∈ frontier Ω ↔ r = 0 ∨ r = 1)
    (hreg : ∀ r ∈ Icc (0 : ℝ) 1, IsLevelCoordinateAt Ω G (e r)) :
    ∃ δ > 0, ∃ W, IsOpen W ∧ (∀ r ∈ Icc (0 : ℝ) 1, e r ∈ W) ∧
      ∀ a ∈ Ioo (a₀ - δ) (a₀ + δ), ∀ b ∈ Ioo (a₀ - δ) (a₀ + δ), ∃ h : ℂ → ℂ,
        ContinuousOn h Ω ∧ InjOn h Ω ∧ MapsTo h (interior Ω) (interior Ω) ∧
        MapsTo h (frontier Ω) (frontier Ω) ∧
        ∀ S, IsPreconnected S → S ⊆ Ω ∩ G ⁻¹' {a} → (S ∩ W).Nonempty →
          (∀ p ∈ S, G (h p) = b) ∧ ∃ T, IsPreconnected T ∧ S ⊆ T ∧ h '' S ⊆ T ∧
            T ⊆ Ω ∩ G ⁻¹' uIcc a b := by
  classical
  obtain ⟨δ, hδ, Θ, W, hW, hWeq, hc, hi, hbase, hΘ⟩ :=
    exists_levelArcBand hΩ hG hec hei hem hef hreg
  refine ⟨δ, hδ, W, hW, fun r hr => (hWeq.symm.subset
    ⟨(r, a₀), ⟨hr, by linarith, by linarith⟩, hbase r hr⟩).1, fun a ha b hb => ?_⟩
  obtain ⟨l, hl, hla, hlb⟩ : ∃ l, a₀ - δ < l ∧ l < a ∧ l < b :=
    ⟨(a₀ - δ + min a b) / 2,
      by rcases min_choice a b with h | h <;> rw [h] <;> linarith [ha.1, hb.1],
      by linarith [min_le_left a b, ha.1], by linarith [min_le_right a b, hb.1]⟩
  obtain ⟨u, hu, hua, hub⟩ : ∃ u, u < a₀ + δ ∧ a < u ∧ b < u :=
    ⟨(a₀ + δ + max a b) / 2,
      by rcases max_choice a b with h | h <;> rw [h] <;> linarith [ha.2, hb.2],
      by linarith [le_max_left a b, ha.2], by linarith [le_max_right a b, hb.2]⟩
  obtain ⟨ρ, hρ, hρfix, hρv, -⟩ := exists_levelShift (lo := l) (hi := u) (a := a) (b := b)
    ⟨hla, hua⟩ ⟨hlb, hub⟩
  have hρl : ρ l = l := hρfix l fun h => h.1.false
  have hρu : ρ u = u := hρfix u fun h => h.2.false
  have hρa : ρ a = b := by
    rw [hρv a ⟨hla.le, le_rfl⟩, div_self (sub_pos.2 hla).ne', mul_one, add_sub_cancel]
  set B := Icc (0 : ℝ) 1 ×ˢ Icc l u
  have hBsub : B ⊆ Icc 0 1 ×ˢ Ioo (a₀ - δ) (a₀ + δ) :=
    prod_mono_right (Icc_subset_Ioo hl hu)
  have hB : IsCompact B := isCompact_Icc.prod isCompact_Icc
  have hmemΩ : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Ioo (a₀ - δ) (a₀ + δ), Θ q ∈ W ∧ Θ q ∈ Ω := fun q hq =>
    hWeq.symm.subset ⟨q, hq, rfl⟩
  have hρI : ∀ x ∈ Icc l u, ρ x ∈ Icc l u := fun x hx =>
    ⟨hρl ▸ hρ.monotone hx.1, hρu ▸ hρ.monotone hx.2⟩
  set σ : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, ρ q.2)
  have hσ : MapsTo σ B B := fun q hq => ⟨hq.1, hρI _ hq.2⟩
  set inv := invFunOn Θ B
  have hinv : ∀ q ∈ B, inv (Θ q) = q := fun q hq => (hi.mono hBsub).leftInvOn_invFunOn hq
  set h : ℂ → ℂ := fun p => if p ∈ Θ '' B then Θ (σ (inv p)) else p
  have happ : ∀ q ∈ B, h (Θ q) = Θ (σ q) := fun q hq => by
    show ite _ _ _ = _
    rw [if_pos (mem_image_of_mem Θ hq), hinv q hq]
  -- off the levels strictly between the map is the identity
  have hout : ∀ p ∈ Ω, ¬(p ∈ W ∧ G p ∈ Ioo l u) → h p = p := by
    intro p _ hp
    show ite _ _ _ = _
    by_cases hpB : p ∈ Θ '' B
    · obtain ⟨q, hq, rfl⟩ := hpB
      rw [if_pos (mem_image_of_mem Θ hq), hinv q hq]
      have hq2 : q.2 = l ∨ q.2 = u := by
        by_contra hne
        rw [not_or] at hne
        refine hp ⟨(hmemΩ q (hBsub hq)).1, ?_⟩
        rw [(hΘ q (hBsub hq)).1]
        exact ⟨hq.2.1.lt_of_ne (Ne.symm hne.1), hq.2.2.lt_of_ne hne.2⟩
      refine congrArg Θ (Prod.ext rfl ?_)
      rcases hq2 with e | e <;> simp [σ, e, hρl, hρu]
    · exact if_neg hpB
  have hband : ∀ p ∈ Ω, p ∈ W → G p ∈ Ioo l u → ∃ q ∈ B, Θ q = p ∧ q.2 ∈ Ioo l u := by
    intro p hp hpW hpG
    obtain ⟨q, hq, rfl⟩ := hWeq.subset ⟨hpW, hp⟩
    rw [(hΘ q hq).1] at hpG
    exact ⟨q, ⟨hq.1, Ioo_subset_Icc_self hpG⟩, rfl, hpG⟩
  have hmove : ∀ q ∈ B, q.2 ∈ Ioo l u → Θ (σ q) ∈ W ∧ G (Θ (σ q)) ∈ Ioo l u := fun q hq hq2 => by
    refine ⟨(hmemΩ _ (hBsub (hσ hq))).1, ?_⟩
    rw [(hΘ _ (hBsub (hσ hq))).1]
    exact ⟨hρl ▸ hρ hq2.1, hρu ▸ hρ hq2.2⟩
  -- the two pieces of the domain
  have hΩB : ∀ p ∈ Ω, p ∉ Θ '' B → ¬(p ∈ W ∧ G p ∈ Ioo l u) := fun p hp hpB hpW =>
    hpB (let ⟨q, hq, e, _⟩ := hband p hp hpW.1 hpW.2; ⟨q, hq, e⟩)
  have hfront : ∀ p ∈ Ω, h p ∈ Ω ∧ (h p ∈ frontier Ω ↔ p ∈ frontier Ω) := fun p hp => by
    by_cases hpB : p ∈ Θ '' B
    · obtain ⟨q, hq, rfl⟩ := hpB
      rw [happ q hq]
      exact ⟨(hmemΩ _ (hBsub (hσ hq))).2,
        (hΘ _ (hBsub (hσ hq))).2.trans (hΘ q (hBsub hq)).2.symm⟩
    · rw [show h p = p from if_neg hpB]
      exact ⟨hp, Iff.rfl⟩
  refine ⟨h, ?_, fun p hp p' hp' he => ?_, fun p hp => ?_,
    fun p hp => (hfront p (hΩ.frontier_subset hp)).2.2 hp, fun S hS hSa hSW => ?_⟩
  · have hKc : IsClosed (Θ '' B) := (hB.image_of_continuousOn (hc.mono hBsub)).isClosed
    obtain ⟨O, hO, hOeq⟩ := continuousOn_iff'.1 hG (Ioo l u) isOpen_Ioo
    have hcl : IsClosed (Ω ∩ (W ∩ O)ᶜ) := hΩ.inter (hW.inter hO).isClosed_compl
    have hsplit : Ω ⊆ Θ '' B ∪ Ω ∩ (W ∩ O)ᶜ := fun p hp => by
      by_cases hpW : p ∈ W ∩ O
      · obtain ⟨q, hq, e, -⟩ := hband p hp hpW.1 (hOeq.symm.subset ⟨hpW.2, hp⟩).1
        exact .inl ⟨q, hq, e⟩
      · exact .inr ⟨hp, hpW⟩
    refine (ContinuousOn.union_of_isClosed ?_ ?_ hKc hcl).mono hsplit
    · exact ((hc.mono hBsub).comp
      ((continuous_fst.prodMk (ρ.continuous.comp continuous_snd)).comp_continuousOn
        (continuousOn_invFunOn hB (hc.mono hBsub) (hi.mono hBsub)))
        fun p hp => hσ (invFunOn_mem hp)).congr fun p hp => if_pos hp
    · refine continuousOn_id.congr fun p hp => hout p hp.1 fun hpW => hp.2 ⟨hpW.1, ?_⟩
      exact (hOeq.subset ⟨hpW.2, hp.1⟩).1
  · by_cases h₁ : p ∈ W ∧ G p ∈ Ioo l u <;> by_cases h₂ : p' ∈ W ∧ G p' ∈ Ioo l u
    · obtain ⟨q, hq, rfl, -⟩ := hband p hp h₁.1 h₁.2
      obtain ⟨q', hq', rfl, -⟩ := hband p' hp' h₂.1 h₂.2
      rw [happ q hq, happ q' hq'] at he
      have e' := hi (hBsub (hσ hq)) (hBsub (hσ hq')) he
      exact congrArg Θ (Prod.ext (Prod.ext_iff.1 e').1 (hρ.injective (Prod.ext_iff.1 e').2))
    · obtain ⟨q, hq, rfl, hq2⟩ := hband p hp h₁.1 h₁.2
      rw [happ q hq, hout p' hp' h₂] at he
      exact absurd (he ▸ hmove q hq hq2) h₂
    · obtain ⟨q, hq, rfl, hq2⟩ := hband p' hp' h₂.1 h₂.2
      rw [happ q hq, hout p hp h₁] at he
      exact absurd (he ▸ hmove q hq hq2) h₁
    · rwa [hout p hp h₁, hout p' hp' h₂] at he
  · obtain ⟨hm, hf⟩ := hfront p (interior_subset hp)
    by_contra hni
    exact (hf.1 (hΩ.frontier_eq ▸ ⟨hm, hni⟩)).2 hp
  · -- a connected part of the level in the band is on its arc there
    set A := Θ '' (Icc 0 1 ×ˢ {a})
    have hAc : IsClosed A := ((isCompact_Icc.prod isCompact_singleton).image_of_continuousOn
      (hc.mono (prod_mono_right (singleton_subset_iff.2 ha)))).isClosed
    have hWA : ∀ p ∈ S, p ∈ W → p ∈ A := fun p hp hpW => by
      obtain ⟨q, hq, rfl⟩ := hWeq.subset ⟨hpW, (hSa hp).1⟩
      exact ⟨q, ⟨hq.1, (hΘ q hq).1.symm.trans (hSa hp).2⟩, rfl⟩
    have hSA : S ⊆ A := by
      intro p hp
      by_contra hpA
      obtain ⟨x, hx, hx₁, hx₂⟩ := hS W Aᶜ hW hAc.isOpen_compl
        (fun y hy => by
          by_cases hyA : y ∈ A
          · obtain ⟨q, hq, rfl⟩ := hyA
            exact .inl (hmemΩ q ⟨hq.1, hq.2.symm ▸ ha⟩).1
          · exact .inr hyA)
        hSW ⟨p, hp, hpA⟩
      exact hx₂ (hWA x hx hx₁)
    have haI : a ∈ Icc l u := ⟨hla.le, hua.le⟩
    have himg : ∀ p ∈ S, ∃ r ∈ Icc (0 : ℝ) 1, Θ (r, a) = p ∧ h p = Θ (r, b) := fun p hp => by
      obtain ⟨⟨r, a'⟩, ⟨hr, ha' : a' = a⟩, rfl⟩ := hSA hp
      subst ha'
      exact ⟨r, hr, rfl, (happ _ ⟨hr, haI⟩).trans (by rw [← hρa])⟩
    have hab : uIcc a b ⊆ Ioo (a₀ - δ) (a₀ + δ) := (ordConnected_Ioo).uIcc_subset ha hb
    refine ⟨fun p hp => ?_, Θ '' (Icc 0 1 ×ˢ uIcc a b),
      (isPreconnected_Icc.prod isPreconnected_uIcc).image Θ (hc.mono (prod_mono_right hab)),
      fun p hp => ?_, ?_, ?_⟩
    · obtain ⟨r, hr, -, e⟩ := himg p hp
      rw [e, (hΘ (r, b) ⟨hr, hb⟩).1]
    · obtain ⟨r, hr, e, -⟩ := himg p hp
      exact ⟨(r, a), ⟨hr, left_mem_uIcc⟩, e⟩
    · rintro _ ⟨p, hp, rfl⟩
      obtain ⟨r, hr, -, e⟩ := himg p hp
      exact ⟨(r, b), ⟨hr, right_mem_uIcc⟩, e.symm⟩
    · rintro _ ⟨q, hq, rfl⟩
      exact ⟨(hmemΩ q ⟨hq.1, hab hq.2⟩).2, show G (Θ q) ∈ uIcc a b from
        ((hΘ q ⟨hq.1, hab hq.2⟩).1).symm ▸ hq.2⟩

end Arc

end Canon

end
