/-
The tubes round the stems of the corners in the bands of a folding.
-/
import Canon.Lemmas.Surface.FatGraph.Gluing.Frame
import Canon.Lemmas.Topology.ArcCollapse
import Canon.Lemmas.Topology.InvarianceOfDomainPlane

/-!
# Tubes round stems

A side of a frame is one of its two profiles with the bands into which its cone is read.  Round
every stem a narrow strip of the cone is read into the band; it is the middle segment at `0`, the
top line near the corner at the top, and at a base it narrows to one point at the foot.  The strip
of the side of the base and, downwards, that of the other side make up a tube, and these tubes
meet only in their bases.

These are auxiliary definitions for the proof of the classification of mapping classes; none of
them is a notion of a source.

## Main definitions

* `Surface.FatGraph.BandSide`, `Surface.FatGraph.BandSide.val`: a side and its strips.
* `Surface.FatGraph.FatMap.Folding.Frame.side`: the two sides of a frame.

## Main results

* `Surface.FatGraph.FatMap.Folding.Frame.exists_tubes`: the tubes round the stems.
-/

noncomputable section

open Classical Set Filter
open scoped Topology

namespace Surface

namespace FatGraph

variable {G : FatGraph} {H : ℝ}

/-- A contour of a fat graph with tips, the bands into which its cone is read up to the level `H`,
and the corners at which strips round its stems end in points. -/
structure BandSide (G : FatGraph) (H : ℝ) where
  /-- The permutation along whose circles the side runs. -/
  π : Equiv.Perm G.Dart
  /-- The lengths of the arcs. -/
  ℓ : G.Dart → ℝ
  /-- The contour. -/
  contour : Contour π ℓ
  /-- The tips. -/
  tips : contour.Tips
  /-- The bands. -/
  band : G.Dart → ℝ → ℝ → OnePoint G.blowUp.Thickening
  /-- The bases. -/
  base : G.Dart → Prop
  pos : ∀ d, 0 < ℓ d
  top_lt : tips.top < H
  band_continuousOn : ∀ d, ContinuousOn (fun p : ℝ × ℝ => band d p.1 p.2) (univ ×ˢ Icc 0 1)
  band_zero : ∀ d θ θ', band d θ 0 = band d θ' 0
  /-- Between the ends of a band the places are those of the line. -/
  band_inj : ∀ {d d' : G.Dart} {θ θ' s s' : ℝ}, s ∈ Ioo (0 : ℝ) 1 → s' ∈ Ioo (0 : ℝ) 1 →
    band d θ s = band d' θ' s' → s = s' ∧ ∃ n : ℤ, (π ^ n) d = d' ∧ θ = θ' + 2 * n
  band_level : ∀ {d d' : G.Dart} {θ θ' s s' : ℝ}, s ∈ Icc (0 : ℝ) 1 → s' ∈ Icc (0 : ℝ) 1 →
    band d θ s = band d' θ' s' → s = s'
  band_top_inj : ∀ {d d' : G.Dart} {v v' : ℝ}, |v| < 1 → |v'| < 1 →
    band d v 1 = band d' v' 1 → d = d' ∧ v = v'
  sep : ∀ e e', ¬ contour.IsPeak e → ¬ contour.IsPeak e' → ¬ (base e ∧ base e') →
    contour.Rel (e, 0) (e', 0) → e = e'
  ne_zero : ∀ e, ¬ base e → ¬ contour.IsPeak e → contour.height e 0 ≠ 0

namespace BandSide

variable (S : BandSide G H)

theorem isHeight (e : G.Dart) : Collar.IsHeight (2 * orderOf S.π) (S.tips.profile e) :=
  S.tips.isHeight_profile S.pos e

theorem profile_lt (e : G.Dart) (U : ℝ) : S.tips.profile e U < H :=
  Contour.Tips.profile_lt S.pos S.top_lt e U

theorem foot_lt (e : G.Dart) : S.tips.foot e < H :=
  (S.tips.foot_le_top e).trans_lt S.top_lt

theorem level_pos (S : BandSide G H) (e : G.Dart) : 0 < H :=
  (S.tips.foot_nonneg e).trans_lt (S.foot_lt e)

/-- How far the point `η * z` of the top line is from the stem. -/
def offset (η : ℝ) (e : G.Dart) (z : ℝ) : ℝ :=
  Collar.coneX (S.tips.profile e) (η * z) H - S.tips.stemX H e

/-- The point of the band of the place `z` of the strip round a stem at a level. -/
def val (η : ℝ) (e : G.Dart) (z s : ℝ) : OnePoint G.blowUp.Thickening :=
  S.band e (Collar.rayAngle (S.tips.profile e) H
    (S.tips.stemX H e + S.offset η e z * S.tips.stripWeight S.base H e s) s) (s / H)

theorem offset_zero (η : ℝ) (e : G.Dart) : S.offset η e 0 = 0 := by
  simp [offset, Contour.Tips.stemX]

theorem stripWeight_top (e : G.Dart) : S.tips.stripWeight S.base H e H = 1 := by
  unfold Contour.Tips.stripWeight
  split_ifs
  · exact div_self (sub_pos.2 (S.foot_lt e)).ne'
  · rfl

theorem val_top (η : ℝ) (e : G.Dart) (z : ℝ) : S.val η e z H = S.band e (η * z) 1 := by
  rw [val, S.stripWeight_top, mul_one, offset, add_sub_cancel,
    (S.isHeight e).rayAngle_top (S.profile_lt e), div_self (S.level_pos e).ne']

theorem val_zero (η : ℝ) (e : G.Dart) {s : ℝ} (hs : s ∈ Icc (S.tips.foot e) H) :
    S.val η e 0 s = Collar.coneRead (S.band e) (S.tips.profile e) H 0 s := by
  rw [val, S.offset_zero, zero_mul, add_zero, Collar.coneRead, Collar.angle,
    Contour.Tips.coneX_stem S.pos e hs]

theorem val_foot {e : G.Dart} (hb : S.base e) (η z : ℝ) :
    S.val η e z (S.tips.foot e) = S.val η e 0 (S.tips.foot e) := by
  simp [val, Contour.Tips.stripWeight, hb]

theorem strip_subset {ε : ℝ} {e : G.Dart} (hε : ¬ S.base e → ε < S.tips.foot e) {s : ℝ}
    (hs : S.tips.InStrip S.base H ε e s) :
    s ∈ Icc 0 H ∧ (s = 0 → S.base e ∧ S.tips.foot e = 0) := by
  unfold Contour.Tips.InStrip at hs
  split_ifs at hs with hb
  · exact ⟨⟨(S.tips.foot_nonneg e).trans hs.1, hs.2⟩, fun h =>
      ⟨hb, le_antisymm (h ▸ hs.1) (S.tips.foot_nonneg e)⟩⟩
  · exact ⟨⟨by linarith [hs.1, hε hb], hs.2⟩, fun h =>
      absurd hs.1 (by linarith [hε hb])⟩

theorem share_mem (S : BandSide G H) (e : G.Dart) {s : ℝ} (hs : s ∈ Icc 0 H) :
    s / H ∈ Icc (0 : ℝ) 1 :=
  ⟨div_nonneg hs.1 (S.level_pos e).le, (div_le_one (S.level_pos e)).2 hs.2⟩

theorem continuous_offset (η : ℝ) (e : G.Dart) : Continuous (S.offset η e) :=
  (((S.isHeight e).continuous_coneX_left H).comp (continuous_const.mul continuous_id)).sub
    continuous_const

theorem continuousOn_val {ε : ℝ} (η : ℝ) {e : G.Dart} (hε : ¬ S.base e → ε < S.tips.foot e) :
    ContinuousOn (fun p : ℝ × ℝ => S.val η e p.1 p.2)
      (univ ×ˢ {s | S.tips.InStrip S.base H ε e s}) := by
  have hpos := S.level_pos e
  by_cases hz : S.base e ∧ S.tips.foot e = 0
  · -- the strip at a foot on the bottom is a cone over the top
    obtain ⟨hb, hf⟩ := hz
    have h0 : S.tips.stemX H e = 0 := by
      rw [← Contour.Tips.coneX_stem S.pos e (s := 0) ⟨hf.le, hpos.le⟩, Collar.IsHeight.coneX_zero]
    refine ((S.band_continuousOn e).comp (f := fun p : ℝ × ℝ => (η * p.1, p.2 / H))
      (by fun_prop) fun p hp => ⟨trivial, S.share_mem e (S.strip_subset hε hp.2).1⟩).congr
      fun p hp => ?_
    rcases (S.strip_subset hε hp.2).1.1.eq_or_lt with e0 | e0
    · show S.band e _ (p.2 / H) = S.band e _ (p.2 / H)
      rw [← e0, zero_div]
      exact S.band_zero e _ _
    · show S.val η e p.1 p.2 = S.band e (η * p.1) (p.2 / H)
      rw [val, Contour.Tips.stripWeight, if_pos hb, hf, offset, h0]
      congr 1
      refine (S.isHeight e).rayAngle_eq (S.profile_lt e) ?_
      have := hpos.ne'
      have := e0.ne'
      field_simp
      ring
  · have hs0 : ∀ s, S.tips.InStrip S.base H ε e s → s ≠ 0 := fun s hs h =>
      hz ((S.strip_subset hε hs).2 h)
    have hw : Continuous (S.tips.stripWeight S.base H e) := by
      unfold Contour.Tips.stripWeight
      split_ifs <;> fun_prop
    refine (S.band_continuousOn e).comp (f := fun p : ℝ × ℝ =>
      (Collar.rayAngle (S.tips.profile e) H
        (S.tips.stemX H e + S.offset η e p.1 * S.tips.stripWeight S.base H e p.2) p.2,
        p.2 / H)) (ContinuousOn.prodMk ?_ (by fun_prop))
      fun p hp => ⟨trivial, S.share_mem e (S.strip_subset hε hp.2).1⟩
    exact ((S.isHeight e).continuousOn_rayAngle (S.profile_lt e)).comp
      (f := fun p : ℝ × ℝ =>
        (S.tips.stemX H e + S.offset η e p.1 * S.tips.stripWeight S.base H e p.2, p.2))
      ((continuous_const.add (((S.continuous_offset η e).comp continuous_fst).mul
        (hw.comp continuous_snd))).prodMk continuous_snd).continuousOn fun p hp => hs0 _ hp.2

/-- Narrow strips of one side meet only in the feet of bases. -/
theorem eq_of_val_eq {ε η : ℝ} (hη : η ∈ Ioo (0 : ℝ) 1)
    (hε : ∀ e, ¬ S.base e → ε < S.tips.foot e)
    (hstrips : ∀ e (n : ℤ), n ≠ 0 → ∀ s o o', S.tips.InStrip S.base H ε e s →
      S.tips.InStrip S.base H ε ((S.π ^ n) e) s → |o| ≤ ε → |o'| ≤ ε →
      S.tips.stemX H e + o * S.tips.stripWeight S.base H e s =
        S.tips.stemX H ((S.π ^ n) e) + 2 * n * s +
          o' * S.tips.stripWeight S.base H ((S.π ^ n) e) s →
      S.base e ∧ S.base ((S.π ^ n) e) ∧ S.tips.foot e = s ∧ S.tips.foot ((S.π ^ n) e) = s)
    (hoff : ∀ e, ∀ z ∈ Icc (-1 : ℝ) 1, |S.offset η e z| ≤ ε)
    {e e' : G.Dart} {z z' s s' : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) (hz' : z' ∈ Icc (-1 : ℝ) 1)
    (hs : S.tips.InStrip S.base H ε e s) (hs' : S.tips.InStrip S.base H ε e' s')
    (h : S.val η e z s = S.val η e' z' s') :
    (e = e' ∧ z = z' ∧ s = s') ∨
      (S.base e ∧ s = S.tips.foot e ∧ S.base e' ∧ s' = S.tips.foot e') := by
  have hpos := S.level_pos e
  obtain ⟨hsI, hsz⟩ := S.strip_subset (hε e) hs
  obtain ⟨hsI', hsz'⟩ := S.strip_subset (hε e') hs'
  obtain rfl : s = s' :=
    (div_left_inj' hpos.ne').1 (S.band_level (S.share_mem e hsI) (S.share_mem e hsI') h)
  rcases hsI.1.eq_or_lt with e0 | e0
  · obtain ⟨b, f⟩ := hsz e0.symm
    obtain ⟨b', f'⟩ := hsz' e0.symm
    exact .inr ⟨b, by rw [f, e0], b', by rw [f', e0]⟩
  rcases hsI.2.eq_or_lt with rfl | hlt
  · rw [S.val_top, S.val_top] at h
    have small : ∀ z ∈ Icc (-1 : ℝ) 1, |η * z| < 1 := fun z hz => by
      rw [abs_mul, abs_of_pos hη.1]
      exact (mul_le_of_le_one_right hη.1.le (abs_le.2 hz)).trans_lt hη.2
    obtain ⟨h1, h2⟩ := S.band_top_inj (small z hz) (small z' hz') h
    exact .inl ⟨h1, mul_left_cancel₀ hη.1.ne' h2, rfl⟩
  have hmem : s / H ∈ Ioo (0 : ℝ) 1 := ⟨div_pos e0 hpos, (div_lt_one hpos).2 hlt⟩
  obtain ⟨-, n, rfl, hθ⟩ := S.band_inj hmem hmem h
  have hshift : S.tips.profile ((S.π ^ n) e) = fun U => S.tips.profile e (U + 2 * n) :=
    funext (S.tips.profile_zpow e n)
  set x' := S.tips.stemX H ((S.π ^ n) e) +
    S.offset η ((S.π ^ n) e) z' * S.tips.stripWeight S.base H ((S.π ^ n) e) s with hx'
  have hray : Collar.rayAngle (S.tips.profile ((S.π ^ n) e)) H x' s =
      Collar.rayAngle (S.tips.profile e) H (x' + 2 * n * s) s - 2 * n := by
    rw [hshift, ← (S.isHeight e).rayAngle_translate (S.profile_lt e) _ _ e0, add_sub_cancel_right]
  rw [hray, sub_add_cancel] at hθ
  have heq := (S.isHeight e).rayAngle_inj (S.profile_lt e) e0.ne' hθ
  by_cases hn : n = 0
  · subst hn
    simp only [hx', zpow_zero, Equiv.Perm.one_apply, Int.cast_zero, mul_zero, zero_mul, add_zero,
      add_right_inj] at heq ⊢
    by_cases hw : S.tips.stripWeight S.base H e s = 0
    · unfold Contour.Tips.stripWeight at hw
      split_ifs at hw with hb
      · have hf : s = S.tips.foot e :=
          sub_eq_zero.1 ((div_eq_zero_iff.1 hw).resolve_right (sub_pos.2 (S.foot_lt e)).ne')
        exact .inr ⟨hb, hf, hb, hf⟩
      · exact absurd hw one_ne_zero
    · have ho := mul_right_cancel₀ hw heq
      simp only [offset, sub_left_inj] at ho
      exact .inl ⟨trivial, mul_left_cancel₀ hη.1.ne'
        (((S.isHeight e).strictMono_top (S.profile_lt e)).injective ho), trivial⟩
  · obtain ⟨b, b', f, f'⟩ := hstrips e n hn s _ _ hs hs' (hoff e z hz) (hoff _ z' hz')
      (by rw [heq, hx']; ring)
    exact .inr ⟨b, f.symm, b', f'.symm⟩

end BandSide

namespace FatMap

namespace Folding

open Rectangles

variable {g : FatMap G G} {R : g.Folding}

namespace Frame

variable (F : R.Frame)

/-- The side along the boundary cycles. -/
def cycleSide : BandSide G F.level where
  π := G.nextPerm
  ℓ := R.len
  contour := R.along
  tips := F.alongTips
  band := G.cycleBand
  base := R.CycleBase
  pos := R.len_pos
  top_lt := F.along_lt
  band_continuousOn := continuousOn_cycleBand
  band_zero _ _ _ := by
    rw [(cycleBand_eq_infty_iff le_rfl).2 rfl, (cycleBand_eq_infty_iff le_rfl).2 rfl]
  band_inj := eq_of_cycleBand_eq
  band_level := level_eq_of_cycleBand_eq
  band_top_inj := eq_of_cycleBand_one_eq
  sep _ _ hp hp' hb _ := absurd ⟨hp, hp'⟩ hb
  ne_zero _ hb hp := absurd hp hb

/-- The side round the vertices. -/
def vertexSide : BandSide G F.level where
  π := G.σ
  ℓ := R.wid
  contour := R.cross
  tips := F.crossTips
  band := G.vertexBand
  base := R.VertexBase
  pos := R.wid_pos
  top_lt := F.cross_lt
  band_continuousOn := continuousOn_vertexBand
  band_zero d θ θ' := by
    by_cases hd : d ∈ G.marked
    · rw [(vertexBand_eq_infty_iff le_rfl).2 ⟨rfl, hd⟩,
        (vertexBand_eq_infty_iff le_rfl).2 ⟨rfl, hd⟩]
    · rw [vertexBand_zero_eq hd, vertexBand_zero_eq hd]
  band_inj := eq_of_vertexBand_eq
  band_level := level_eq_of_vertexBand_eq
  band_top_inj := by
    intro d d' v v' hv hv' h
    rw [← cycleBand_one d (abs_le.1 hv.le), ← cycleBand_one d' (abs_le.1 hv'.le)] at h
    exact eq_of_cycleBand_one_eq hv hv' h
  sep e e' _ _ _ h := R.corner_unique e e' h
  ne_zero e hb hp := R.link_ne_zero e ⟨hp, hb⟩

/-- The two sides, that along the boundary cycles for `true`. -/
def side : Bool → BandSide G F.level
  | true => F.cycleSide
  | false => F.vertexSide

/-- The side on which a corner is a base. -/
def baseSide (R : g.Folding) (e : G.Dart) : Bool :=
  if R.VertexBase e then false else true

theorem side_base_iff (b : Bool) (e : G.Dart) : (F.side b).base e ↔ b = baseSide R e := by
  unfold baseSide
  cases b <;> split_ifs with h <;>
    simp [side, cycleSide, vertexSide, CycleBase, VertexBase] at h ⊢ <;>
    simp [h]

/-- At the top the strips of the two sides are one. -/
theorem val_top_eq {η : ℝ} (hη : η ∈ Ioo (0 : ℝ) 1) (b b' : Bool) (e : G.Dart) {z : ℝ}
    (hz : z ∈ Icc (-1 : ℝ) 1) :
    (F.side b).val η e z F.level = (F.side b').val η e z F.level := by
  have hv : η * z ∈ Icc (-1 : ℝ) 1 := abs_le.1 <| by
    rw [abs_mul, abs_of_pos hη.1]
    exact (mul_le_of_le_one_right hη.1.le (abs_le.2 hz)).trans hη.2.le
  simp only [BandSide.val_top]
  cases b <;> cases b'
  · rfl
  · exact (cycleBand_one e hv).symm
  · exact cycleBand_one e hv
  · rfl

/-- The width `ε` separates the strips, and the part `η` of the top line fits into it. -/
structure IsNarrow (ε η : ℝ) : Prop where
  pos : 0 < ε
  mem : η ∈ Ioo (0 : ℝ) 1
  below : ∀ b e, ¬ (F.side b).base e → ε < (F.side b).tips.foot e
  strips : ∀ b e (n : ℤ), n ≠ 0 → ∀ s o o', (F.side b).tips.InStrip (F.side b).base F.level ε e s →
    (F.side b).tips.InStrip (F.side b).base F.level ε (((F.side b).π ^ n) e) s →
    |o| ≤ ε → |o'| ≤ ε →
    (F.side b).tips.stemX F.level e +
        o * (F.side b).tips.stripWeight (F.side b).base F.level e s =
      (F.side b).tips.stemX F.level (((F.side b).π ^ n) e) + 2 * n * s +
        o' * (F.side b).tips.stripWeight (F.side b).base F.level (((F.side b).π ^ n) e) s →
    (F.side b).base e ∧ (F.side b).base (((F.side b).π ^ n) e) ∧
      (F.side b).tips.foot e = s ∧ (F.side b).tips.foot (((F.side b).π ^ n) e) = s
  offset : ∀ b e, ∀ z ∈ Icc (-1 : ℝ) 1, |(F.side b).offset η e z| ≤ ε

theorem exists_narrow : ∃ ε η, F.IsNarrow ε η := by
  have hall : ∀ b : Bool, ∀ᶠ ε in 𝓝[>] (0 : ℝ), _ := fun b =>
    Contour.Tips.eventually_strips (T := (F.side b).tips) (base := (F.side b).base)
      (F.side b).pos (F.side b).top_lt (F.side b).sep (F.side b).ne_zero
  obtain ⟨ε, h, hε⟩ := ((eventually_all.2 hall).and self_mem_nhdsWithin).exists
  have hε : 0 < ε := hε
  have hcont : ∀ᶠ u in 𝓝 (0 : ℝ), ∀ i : Bool × G.Dart,
      |Collar.coneX ((F.side i.1).tips.profile i.2) u F.level -
        (F.side i.1).tips.stemX F.level i.2| ≤ ε :=
    eventually_all.2 fun i =>
      ((((F.side i.1).isHeight i.2).continuous_coneX_left F.level).tendsto 0).eventually
        (Metric.closedBall_mem_nhds _ hε) |>.mono fun u hu => by
          simpa [Contour.Tips.stemX, Real.dist_eq] using hu
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hcont
  have hη : min (r / 2) (1 / 2) ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_min (half_pos hr) one_half_pos, (min_le_right _ _).trans_lt one_half_lt_one⟩
  refine ⟨ε, min (r / 2) (1 / 2), hε, hη, fun b => (h b).1, fun b => (h b).2,
    fun b e z hz => hball ?_ (b, e)⟩
  rw [dist_zero_right, Real.norm_eq_abs, abs_mul, abs_of_pos hη.1]
  exact ((mul_le_of_le_one_right hη.1.le (abs_le.2 hz)).trans (min_le_left _ _)).trans_lt
    (half_lt_self hr)

variable {F} {ε η : ℝ}

/-- Narrow strips meet only in the feet of bases and in the top. -/
theorem IsNarrow.eq_of_val_eq (h : F.IsNarrow ε η) {b b' : Bool} {e e' : G.Dart}
    {z z' s s' : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) (hz' : z' ∈ Icc (-1 : ℝ) 1)
    (hs : (F.side b).tips.InStrip (F.side b).base F.level ε e s)
    (hs' : (F.side b').tips.InStrip (F.side b').base F.level ε e' s')
    (heq : (F.side b).val η e z s = (F.side b').val η e' z' s') :
    (e = e' ∧ z = z' ∧ s = s' ∧ (b = b' ∨ s = F.level)) ∨
      ((F.side b).base e ∧ s = (F.side b).tips.foot e ∧
        (F.side b').base e' ∧ s' = (F.side b').tips.foot e') := by
  by_cases hb : b = b'
  · subst hb
    exact ((F.side b).eq_of_val_eq h.mem (h.below b) (h.strips b) (h.offset b) hz hz' hs hs'
      heq).imp_left fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3, .inl rfl⟩
  -- the cycle side against the vertex side
  have cross : ∀ {e e' : G.Dart} {z z' s s' : ℝ}, z ∈ Icc (-1 : ℝ) 1 → z' ∈ Icc (-1 : ℝ) 1 →
      (F.side true).tips.InStrip (F.side true).base F.level ε e s →
      (F.side false).tips.InStrip (F.side false).base F.level ε e' s' →
      (F.side true).val η e z s = (F.side false).val η e' z' s' →
      (e = e' ∧ z = z' ∧ s = F.level ∧ s' = F.level) ∨
        ((F.side true).base e ∧ s = (F.side true).tips.foot e ∧
          (F.side false).base e' ∧ s' = (F.side false).tips.foot e') := by
    intro e e' z z' s s' hz hz' hs hs' heq
    obtain ⟨hsI, hsz⟩ := (F.side true).strip_subset (h.below true e) hs
    obtain ⟨hsI', hsz'⟩ := (F.side false).strip_subset (h.below false e') hs'
    have hpos := (F.side true).level_pos e
    have hS := (F.side true).share_mem e hsI
    have hS' := (F.side false).share_mem e' hsI'
    rcases hsI.1.eq_or_lt with e0 | e0
    · obtain ⟨b0, f0⟩ := hsz e0.symm
      have hinf : (F.side true).val η e z s = OnePoint.infty :=
        (cycleBand_eq_infty_iff hS.1).2 (by rw [← e0, zero_div])
      have h0 : s' / F.level = 0 :=
        ((vertexBand_eq_infty_iff hS'.1).1 (heq.symm.trans hinf)).1
      have hs0 : s' = 0 := (div_eq_zero_iff.1 h0).resolve_right hpos.ne'
      obtain ⟨b1, f1⟩ := hsz' hs0
      exact .inr ⟨b0, by rw [f0, e0], b1, by rw [f1, hs0]⟩
    rcases hsI.2.eq_or_lt with e1 | e1
    · subst e1
      rw [val_top_eq F h.mem true false e hz] at heq
      have hT : ∀ b, (F.side b).tips.InStrip (F.side b).base F.level ε e F.level := fun b => by
        unfold Contour.Tips.InStrip
        split_ifs
        · exact ⟨((F.side b).foot_lt e).le, le_rfl⟩
        · exact ⟨by linarith [(F.side b).foot_lt e, h.pos], le_rfl⟩
      rcases (F.side false).eq_of_val_eq h.mem (h.below false) (h.strips false) (h.offset false)
        hz hz' (hT false) hs' heq with ⟨h1, h2, h3⟩ | ⟨-, h2, -, -⟩
      · exact .inl ⟨h1, h2, rfl, h3.symm⟩
      · exact absurd h2 ((F.side false).foot_lt e).ne'
    exact absurd heq (cycleBand_ne_vertexBand ⟨div_pos e0 hpos, (div_lt_one hpos).2 e1⟩ hS')
  cases b <;> cases b'
  · exact absurd rfl hb
  · exact (cross hz' hz hs' hs heq.symm).imp
      (fun ⟨h1, h2, h3, h4⟩ => ⟨h1.symm, h2.symm, h4.trans h3.symm, .inr h4⟩)
      fun ⟨h1, h2, h3, h4⟩ => ⟨h3, h4, h1, h2⟩
  · exact (cross hz hz' hs hs' heq).imp_left
      fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3.trans h4.symm, .inr h3⟩
  · exact absurd rfl hb

/-- The side of the height `τ` in a tube. -/
def tubeSide (R : g.Folding) (e : G.Dart) (τ : ℝ) : Bool :=
  if τ ≤ 1 / 2 then baseSide R e else !baseSide R e

/-- The level of the height `τ` in a tube. -/
def tubeLevel (F : R.Frame) (ε : ℝ) (e : G.Dart) (τ : ℝ) : ℝ :=
  let f := (F.side (baseSide R e)).tips.foot e
  let f' := (F.side (!baseSide R e)).tips.foot e
  if τ ≤ 1 / 2 then f + (F.level - f) * (2 * τ)
  else if τ ≤ 1 then F.level - (F.level - f') * (2 * τ - 1) else f' - ε * (τ - 1)

/-- The tube round the stem of a corner. -/
def tube (F : R.Frame) (ε η : ℝ) (e : G.Dart) (p : ℝ × ℝ) : OnePoint G.blowUp.Thickening :=
  (F.side (tubeSide R e p.2)).val η e p.1 (tubeLevel F ε e p.2)

theorem IsNarrow.tubeLevel_mem (h : F.IsNarrow ε η) (e : G.Dart) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 2) :
    (F.side (tubeSide R e τ)).tips.InStrip (F.side (tubeSide R e τ)).base F.level ε e
      (tubeLevel F ε e τ) := by
  have h1 := (F.side (baseSide R e)).foot_lt e
  have h2 := (F.side (!baseSide R e)).foot_lt e
  have hA : ¬ (F.side (!baseSide R e)).base e := fun hb =>
    Bool.not_ne_self _ ((F.side_base_iff _ e).1 hb)
  rcases le_or_gt τ (1 / 2) with ha | ha
  · rw [show tubeSide R e τ = baseSide R e from if_pos ha]
    simp only [tubeLevel, if_pos ha, Contour.Tips.InStrip, if_pos ((F.side_base_iff _ e).2 rfl)]
    exact ⟨by linarith [mul_nonneg (sub_pos.2 h1).le (by linarith [hτ.1] : (0 : ℝ) ≤ 2 * τ)],
      by linarith [mul_le_of_le_one_right (sub_pos.2 h1).le (by linarith : 2 * τ ≤ 1)]⟩
  rw [show tubeSide R e τ = !baseSide R e from if_neg (not_le.2 ha)]
  simp only [tubeLevel, if_neg (not_le.2 ha), Contour.Tips.InStrip, if_neg hA]
  split_ifs with hb
  · exact ⟨by linarith [mul_le_of_le_one_right (sub_pos.2 h2).le (by linarith : 2 * τ - 1 ≤ 1),
      h.pos], by linarith [mul_nonneg (sub_pos.2 h2).le (by linarith : (0 : ℝ) ≤ 2 * τ - 1)]⟩
  · exact ⟨by linarith [mul_le_of_le_one_right h.pos.le (by linarith [hτ.2] : τ - 1 ≤ 1)],
      by linarith [mul_nonneg h.pos.le (by linarith : (0 : ℝ) ≤ τ - 1)]⟩

theorem tubeLevel_injOn (hε : 0 < ε) (e : G.Dart) {τ τ' : ℝ}
    (hs : tubeSide R e τ = tubeSide R e τ') (hl : tubeLevel F ε e τ = tubeLevel F ε e τ') :
    τ = τ' := by
  have h1 := sub_pos.2 ((F.side (baseSide R e)).foot_lt e)
  have h2 := sub_pos.2 ((F.side (!baseSide R e)).foot_lt e)
  unfold tubeSide at hs
  unfold tubeLevel at hl
  dsimp only at hl
  split_ifs at hs hl with a a' b b' b'
  all_goals first
    | exact absurd hs.symm (Bool.not_ne_self _)
    | exact absurd hs (Bool.not_ne_self _)
    | skip
  · linarith [mul_left_cancel₀ h1.ne' (add_left_cancel hl)]
  · linarith [mul_left_cancel₀ h2.ne' (sub_right_inj.1 hl)]
  · nlinarith [mul_le_of_le_one_right h2.le (by linarith : 2 * τ - 1 ≤ 1)]
  · nlinarith [mul_le_of_le_one_right h2.le (by linarith : 2 * τ' - 1 ≤ 1)]
  · linarith [mul_left_cancel₀ hε.ne' (sub_right_inj.1 hl)]

theorem tubeLevel_eq_top (hε : 0 < ε) (e : G.Dart) {τ : ℝ} (h : tubeLevel F ε e τ = F.level) :
    τ = 1 / 2 := by
  have h1 := sub_pos.2 ((F.side (baseSide R e)).foot_lt e)
  have h2 := sub_pos.2 ((F.side (!baseSide R e)).foot_lt e)
  unfold tubeLevel at h
  dsimp only at h
  split_ifs at h with a b
  · nlinarith
  · nlinarith
  · nlinarith [mul_nonneg hε.le (by linarith : (0 : ℝ) ≤ τ - 1)]

theorem tubeLevel_eq_foot {e : G.Dart} {τ : ℝ}
    (hb : (F.side (tubeSide R e τ)).base e)
    (h : tubeLevel F ε e τ = (F.side (tubeSide R e τ)).tips.foot e) : τ = 0 := by
  have h1 := sub_pos.2 ((F.side (baseSide R e)).foot_lt e)
  have hs := (F.side_base_iff _ e).1 hb
  rw [hs] at h
  rcases le_or_gt τ (1 / 2) with ha | ha
  · simp only [tubeLevel, if_pos ha] at h
    nlinarith
  · rw [tubeSide, if_neg (not_le.2 ha)] at hs
    exact absurd hs (Bool.not_ne_self _)

theorem IsNarrow.continuousOn_tube (h : F.IsNarrow ε η) (e : G.Dart) :
    ContinuousOn (tube F ε η e) ArcCollapse.box := by
  set b := baseSide R e
  have hbox : ArcCollapse.box = Icc (-1 : ℝ) 1 ×ˢ Icc 0 (1 / 2) ∪
      Icc (-1 : ℝ) 1 ×ˢ Icc (1 / 2) 2 := by
    rw [← prod_union, Icc_union_Icc_eq_Icc (by norm_num) (by norm_num), ArcCollapse.box]
  have side_lo : ∀ {τ : ℝ}, τ ≤ 1 / 2 → tubeSide R e τ = b := fun h => if_pos h
  have side_hi : ∀ {τ : ℝ}, 1 / 2 < τ → tubeSide R e τ = !b := fun h => if_neg (not_le.2 h)
  set f := (F.side b).tips.foot e
  set f' := (F.side (!b)).tips.foot e
  let lo : ℝ → ℝ := fun τ => f + (F.level - f) * (2 * τ)
  let hi : ℝ → ℝ := fun τ =>
    if τ ≤ 1 then F.level - (F.level - f') * (2 * τ - 1) else f' - ε * (τ - 1)
  have hhi : Continuous hi :=
    Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const fun τ hτ => by
      subst hτ
      ring
  have lev_lo : ∀ {τ : ℝ}, τ ≤ 1 / 2 → tubeLevel F ε e τ = lo τ := fun h => if_pos h
  have lev_hi : ∀ {τ : ℝ}, 1 / 2 < τ → tubeLevel F ε e τ = hi τ := fun h => if_neg (not_le.2 h)
  rw [hbox]
  refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_Icc.prod isClosed_Icc)
    (isClosed_Icc.prod isClosed_Icc)
  · refine (((F.side b).continuousOn_val η (h.below b e)).comp
      (f := fun p : ℝ × ℝ => (p.1, lo p.2)) (by fun_prop) fun p hp => ⟨trivial, ?_⟩).congr
      fun p hp => ?_
    · have := h.tubeLevel_mem e (τ := p.2) ⟨hp.2.1, hp.2.2.trans (by norm_num)⟩
      rwa [side_lo hp.2.2, lev_lo hp.2.2] at this
    · simp only [tube, Function.comp_apply, side_lo hp.2.2, lev_lo hp.2.2]
  · have hmid : hi (1 / 2) = F.level := by norm_num [hi]
    have hlomid : lo (1 / 2) = F.level := by norm_num [lo]
    refine (((F.side (!b)).continuousOn_val η (h.below (!b) e)).comp
      (f := fun p : ℝ × ℝ => (p.1, hi p.2)) (continuous_fst.prodMk
        (hhi.comp continuous_snd)).continuousOn fun p hp => ⟨trivial, ?_⟩).congr fun p hp => ?_
    · rcases hp.2.1.eq_or_lt with e1 | e1
      · show (F.side (!b)).tips.InStrip (F.side (!b)).base F.level ε e (hi p.2)
        rw [← e1, hmid]
        unfold Contour.Tips.InStrip
        split_ifs
        · exact ⟨((F.side (!b)).foot_lt e).le, le_rfl⟩
        · exact ⟨by linarith [(F.side (!b)).foot_lt e, h.pos], le_rfl⟩
      · have := h.tubeLevel_mem e (τ := p.2) ⟨by linarith, hp.2.2⟩
        rwa [side_hi e1, lev_hi e1] at this
    · rcases hp.2.1.eq_or_lt with e1 | e1
      · simp only [tube, Function.comp_apply, ← e1, side_lo le_rfl, lev_lo le_rfl, hmid, hlomid]
        exact F.val_top_eq h.mem _ _ e hp.1
      · simp only [tube, Function.comp_apply, side_hi e1, lev_hi e1]

/-- A tube is at infinity on its bottom side only. -/
theorem IsNarrow.eq_zero_of_tube_eq_infty (h : F.IsNarrow ε η) (e : G.Dart) {p : ℝ × ℝ}
    (hp : p ∈ ArcCollapse.box) (hinf : tube F ε η e p = OnePoint.infty) : p.2 = 0 := by
  obtain ⟨hI, h0⟩ := (F.side _).strip_subset (h.below _ e) (h.tubeLevel_mem e hp.2)
  have hlev : tubeLevel F ε e p.2 / F.level = 0 := by
    have hS := (F.side (tubeSide R e p.2)).share_mem e hI
    revert hinf
    unfold tube BandSide.val
    cases tubeSide R e p.2
    · exact fun hinf => ((vertexBand_eq_infty_iff hS.1).1 hinf).1
    · exact fun hinf => (cycleBand_eq_infty_iff hS.1).1 hinf
  have hz := (div_eq_zero_iff.1 hlev).resolve_right ((F.side true).level_pos e).ne'
  obtain ⟨hb, hf⟩ := h0 hz
  exact tubeLevel_eq_foot hb (hz.trans hf.symm)

theorem IsNarrow.isTubes (h : F.IsNarrow ε η)
    (hchart : ∀ z : G.blowUp.Thickening,
      ∃ c : OpenPartialHomeomorph G.blowUp.Thickening ℂ, z ∈ c.source) :
    ArcCollapse.IsTubes (tube F ε η) := by
  have heq : ∀ i j, ∀ p ∈ ArcCollapse.box, ∀ q ∈ ArcCollapse.box,
      tube F ε η i p = tube F ε η j q → (i = j ∧ p = q) ∨ (p.2 = 0 ∧ q.2 = 0) := by
    intro i j p hp q hq hpq
    rcases h.eq_of_val_eq hp.1 hq.1 (h.tubeLevel_mem i hp.2) (h.tubeLevel_mem j hq.2) hpq with
      ⟨rfl, hz, hl, hs⟩ | ⟨b1, f1, b2, f2⟩
    · refine .inl ⟨rfl, Prod.ext hz ?_⟩
      rcases hs with hs | hs
      · exact tubeLevel_injOn h.pos i hs hl
      · exact (tubeLevel_eq_top h.pos i hs).trans (tubeLevel_eq_top h.pos i (hl.symm.trans hs)).symm
    · exact .inr ⟨tubeLevel_eq_foot b1 f1, tubeLevel_eq_foot b2 f2⟩
  refine ⟨h.continuousOn_tube, fun e z _ => ?_, heq, fun e => ?_⟩
  · have hs : tubeSide R e 0 = baseSide R e := if_pos (by norm_num)
    have hl : tubeLevel F ε e 0 = (F.side (baseSide R e)).tips.foot e := by simp [tubeLevel]
    simp only [tube, hs, hl]
    exact (F.side _).val_foot ((F.side_base_iff _ e).2 rfl) η z
  -- the interior misses infinity
  have hfin : ∀ p ∈ ArcCollapse.inner, ∃ x : G.blowUp.Thickening,
      (x : OnePoint G.blowUp.Thickening) = tube F ε η e p := fun p hp =>
    OnePoint.ne_infty_iff_exists.1 fun hinf =>
      hp.2.1.ne' (h.eq_zero_of_tube_eq_infty e (ArcCollapse.inner_subset_box hp) hinf)
  have : Nonempty G.blowUp.Thickening := ⟨(hfin (0, 1) (by norm_num [ArcCollapse.inner])).choose⟩
  choose! x hx using hfin
  have hin : IsOpen ArcCollapse.inner := isOpen_Ioo.prod isOpen_Ioo
  have hxc : ContinuousOn x ArcCollapse.inner := by
    rw [OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_iff]
    exact ((h.continuousOn_tube e).mono ArcCollapse.inner_subset_box).congr hx
  have hxi : InjOn x ArcCollapse.inner := fun p hp q hq hpq =>
    ((heq e e p (ArcCollapse.inner_subset_box hp) q (ArcCollapse.inner_subset_box hq)
      (by rw [← hx p hp, ← hx q hq, hpq])).resolve_right fun hh => hp.2.1.ne' hh.1).2
  rw [← image_congr hx, ← image_image]
  refine OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_iff_forall_mem_open.2 ?_)
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨c, hc⟩ := hchart (x p)
  have hU := hxc.isOpen_inter_preimage hin c.open_source
  have hopen := isOpen_image_of_continuousOn_of_injOn_of_finrank_eq_two (f := c ∘ x)
    (by simp) Complex.finrank_real_complex hU
    (c.continuousOn.comp (hxc.mono inter_subset_left) fun q hq => hq.2)
    (c.injOn.comp (hxi.mono inter_subset_left) fun q hq => hq.2)
  have himg : c.symm '' (c ∘ x '' (ArcCollapse.inner ∩ x ⁻¹' c.source)) =
      x '' (ArcCollapse.inner ∩ x ⁻¹' c.source) := by
    rw [image_image]
    exact image_congr fun q hq => c.left_inv hq.2
  refine ⟨_, image_mono inter_subset_left, himg ▸ c.isOpen_image_symm_of_subset_target hopen ?_,
    p, ⟨hp, hc⟩, rfl⟩
  rintro _ ⟨q, hq, rfl⟩
  exact c.map_source hq.2

variable (F)

/-- **Tubes round the stems**, meeting only in the bases and infinity only at their bottoms. -/
theorem exists_tubes (hchart : ∀ z : G.blowUp.Thickening,
      ∃ c : OpenPartialHomeomorph G.blowUp.Thickening ℂ, z ∈ c.source) :
    ∃ tube : G.Dart → ℝ × ℝ → OnePoint G.blowUp.Thickening, ArcCollapse.IsTubes tube ∧
      (∀ e, tube e (0, 0) = F.stemBase e ∧ tube e '' ({0} ×ˢ Icc 0 1) = F.stemSet e) ∧
      ∀ e, ∀ p ∈ ArcCollapse.box, tube e p = OnePoint.infty → p.2 = 0 := by
  obtain ⟨ε, η, h⟩ := F.exists_narrow
  refine ⟨tube F ε η, h.isTubes hchart, fun e => ?_, fun e _ => h.eq_zero_of_tube_eq_infty e⟩
  obtain ⟨b, hb⟩ : ∃ b, b = baseSide R e := ⟨_, rfl⟩
  have zero : ∀ b' s, s ∈ Icc ((F.side b').tips.foot e) F.level →
      (F.side b').val η e 0 s = if b' = true then F.cycleVal e 0 s else F.vertexVal e 0 s :=
    fun b' s hs => by
      rw [(F.side b').val_zero η e hs]
      cases b' <;> rfl
  have h1 := (F.side b).foot_lt e
  have h2 := (F.side (!b)).foot_lt e
  have lo : ∀ τ : ℝ, τ ≤ 1 / 2 → tube F ε η e (0, τ) = (F.side b).val η e 0
      ((F.side b).tips.foot e + (F.level - (F.side b).tips.foot e) * (2 * τ)) := fun τ hτ => by
    subst hb
    simp only [tube, tubeSide, tubeLevel, if_pos hτ]
  have hi : ∀ τ : ℝ, 1 / 2 < τ → τ ≤ 1 → tube F ε η e (0, τ) = (F.side (!b)).val η e 0
      (F.level - (F.level - (F.side (!b)).tips.foot e) * (2 * τ - 1)) := fun τ hτ hτ' => by
    subst hb
    simp only [tube, tubeSide, tubeLevel, if_neg (not_le.2 hτ), if_pos hτ']
  refine ⟨?_, ?_⟩
  · rw [lo 0 (by norm_num), mul_zero, mul_zero, add_zero, zero b _ ⟨le_rfl, h1.le⟩, stemBase]
    by_cases hv : R.VertexBase e
    · obtain rfl : b = false := hb.trans (if_pos hv)
      simp [hv, side, vertexSide]
    · obtain rfl : b = true := hb.trans (if_neg hv)
      simp [hv, side, cycleSide]
  have himg : tube F ε η e '' ({0} ×ˢ Icc 0 1) =
      (fun s => (F.side b).val η e 0 s) '' Icc ((F.side b).tips.foot e) F.level ∪
        (fun s => (F.side (!b)).val η e 0 s) '' Icc ((F.side (!b)).tips.foot e) F.level := by
    refine Subset.antisymm ?_ (union_subset ?_ ?_)
    · rintro _ ⟨⟨z, τ⟩, ⟨hz, hτ0, hτ1⟩, rfl⟩
      obtain rfl : z = 0 := hz
      rcases le_or_gt τ (1 / 2) with hτ | hτ
      · rw [lo τ hτ]
        refine .inl ⟨_, ⟨?_, ?_⟩, rfl⟩
        · linarith [mul_nonneg (sub_pos.2 h1).le (by linarith : (0 : ℝ) ≤ 2 * τ)]
        · linarith [mul_le_of_le_one_right (sub_pos.2 h1).le (by linarith : 2 * τ ≤ 1)]
      · rw [hi τ hτ hτ1]
        refine .inr ⟨_, ⟨?_, ?_⟩, rfl⟩
        · linarith [mul_le_of_le_one_right (sub_pos.2 h2).le (by linarith : 2 * τ - 1 ≤ 1)]
        · linarith [mul_nonneg (sub_pos.2 h2).le (by linarith : (0 : ℝ) ≤ 2 * τ - 1)]
    · rintro _ ⟨s, hs, rfl⟩
      set q := (s - (F.side b).tips.foot e) / (F.level - (F.side b).tips.foot e)
      have hq0 : 0 ≤ q := div_nonneg (sub_nonneg.2 hs.1) (sub_pos.2 h1).le
      have hq1 : q ≤ 1 := (div_le_one (sub_pos.2 h1)).2 (by linarith [hs.2])
      refine ⟨(0, q / 2), ⟨rfl, by linarith, by linarith⟩, ?_⟩
      rw [lo (q / 2) (by linarith)]
      congr 1
      rw [mul_div_cancel₀ _ two_ne_zero, mul_div_cancel₀ _ (sub_pos.2 h1).ne']
      ring
    · rintro _ ⟨s, hs, rfl⟩
      rcases hs.2.eq_or_lt with rfl | hlt
      · refine ⟨(0, 1 / 2), ⟨rfl, by norm_num, by norm_num⟩, ?_⟩
        rw [lo (1 / 2) le_rfl, show (2 : ℝ) * (1 / 2) = 1 by norm_num, mul_one, add_sub_cancel]
        exact F.val_top_eq h.mem _ _ e ⟨by norm_num, zero_le_one⟩
      set q := (F.level - s) / (F.level - (F.side (!b)).tips.foot e)
      have hq0 : 0 < q := div_pos (sub_pos.2 hlt) (sub_pos.2 h2)
      have hq1 : q ≤ 1 := (div_le_one (sub_pos.2 h2)).2 (by linarith [hs.1])
      refine ⟨(0, (q + 1) / 2), ⟨rfl, by linarith, by linarith⟩, ?_⟩
      rw [hi _ (by linarith) (by linarith)]
      congr 1
      rw [show 2 * ((q + 1) / 2) - 1 = q by ring, mul_div_cancel₀ _ (sub_pos.2 h2).ne']
      ring
  have ht : (fun s => (F.side true).val η e 0 s) '' Icc ((F.side true).tips.foot e) F.level =
      F.cycleVal e 0 '' Icc (F.alongTips.foot e) F.level :=
    image_congr fun s hs => by rw [zero true s hs]; rfl
  have hf : (fun s => (F.side false).val η e 0 s) '' Icc ((F.side false).tips.foot e) F.level =
      F.vertexVal e 0 '' Icc (F.crossTips.foot e) F.level :=
    image_congr fun s hs => by rw [zero false s hs]; rfl
  rw [himg, stemSet]
  cases b
  · exact (congrArg₂ (· ∪ ·) hf ht).trans (union_comm _ _)
  · exact congrArg₂ (· ∪ ·) ht hf

end Frame

end Folding

end FatMap

end FatGraph

end Surface

end
