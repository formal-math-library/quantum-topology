/-
Tiles of a surface given by chord systems, by the gaps of their corners.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.Stacks
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.Quads

/-!
# Kinds of tiles

A flag at an interior point is read as a corner of a tile.  Its *kind* records the level, the side,
the site of the point and those of the ends of the chord at the flag, of the chord across the slab,
and of the chord that follows the first one.  If no chord joins two points of one gap, the flags of
one kind are consecutive along their gap, and the changes of the end and of the side reverse their
heights, the places in the gap counted against the side.

## Main definitions

* `LowDimensionalTopology.Matching.Sheet.rank`, `height`: the place in a gap.
* `LowDimensionalTopology.Matching.Sheet.Aligned`, `tileKind`, `IsTile`.
* `LowDimensionalTopology.Matching.Sheet.IsExtreme`: the outermost chord of those between two gaps.

## Main results

* `LowDimensionalTopology.Matching.Sheet.tileKind_of_between`: kinds are intervals.
* `LowDimensionalTopology.Matching.Sheet.card_isExtreme_le`: at most `8 n ^ 2` extreme flags.
-/

namespace LowDimensionalTopology.Matching

open Finset

variable {n : ℕ}

/-- One level later the site is the same. -/
theorem site_next (p : Point n) : site (next p) = site p := by
  rcases p with x | x <;> rfl

/-- One level earlier the site is the same. -/
theorem site_next_symm (p : Point n) : site (next.symm p) = site p := by
  conv_rhs => rw [← next.apply_symm_apply p]
  exact (site_next _).symm

variable {R : Rim n}

namespace Sheet

variable (S : Sheet R)

/-- The number of interior points before one in its gap. -/
def rank (x : Fin n × ℤ) : ℕ :=
  (S.pts.filter fun q => q.1 = x.1 ∧ q.2 < x.2).card

/-- The place of a flag in its gap, counted up after the level and down before it. -/
def height (u : R.Flag S.pts) : ℤ :=
  cond u.1.2.2 1 (-1) * Sum.elim (fun x => (S.rank x : ℤ)) (fun _ => 0) u.1.2.1

/-- The flag is at an interior point. -/
def IsInner (u : R.Flag S.pts) : Prop := ∃ x, u.1.2.1 = Sum.inl x

/-- Two flags have the same level, side and site. -/
def Aligned (u v : R.Flag S.pts) : Prop :=
  v.1.1 = u.1.1 ∧ v.1.2.2 = u.1.2.2 ∧ site v.1.2.1 = site u.1.2.1

/-- The site at the other end of the chord of a flag. -/
def endSite (u : R.Flag S.pts) : Fin (2 * n) := site (S.changeEnd u).1.2.1

/-- The kind of a tile read from a corner: level, side and site of the flag, and three further
sites round the tile. -/
def tileKind (u : R.Flag S.pts) :
    (ZMod n × Bool × Fin (2 * n)) × Fin (2 * n) × Fin (2 * n) × Fin (2 * n) :=
  ((u.1.1, u.1.2.2, site u.1.2.1), S.endSite u, S.endSite (R.changeSide S.pts u),
    S.endSite (R.changeSide S.pts (S.changeEnd u)))

/-- The four corners that the kind reads are interior points. -/
def IsTile (u : R.Flag S.pts) : Prop :=
  S.IsInner u ∧ S.IsInner (S.changeEnd u) ∧ S.IsInner (S.changeEnd (R.changeSide S.pts u)) ∧
    S.IsInner (S.changeEnd (R.changeSide S.pts (S.changeEnd u)))

/-- The flag is extreme in direction `δ` among those of its level, side and gap whose chords lead to
the same gap. -/
def IsExtreme (δ : ℤ) (u : R.Flag S.pts) : Prop :=
  ∀ v, S.Aligned u v → S.endSite v = S.endSite u → δ * S.height v ≤ δ * S.height u

variable {S}

/-- Having a kind in common, unfolded. -/
theorem tileKind_eq_iff {u v : R.Flag S.pts} :
    S.tileKind v = S.tileKind u ↔ S.Aligned u v ∧ S.endSite v = S.endSite u ∧
      S.endSite (R.changeSide S.pts v) = S.endSite (R.changeSide S.pts u) ∧
      S.endSite (R.changeSide S.pts (S.changeEnd v)) =
        S.endSite (R.changeSide S.pts (S.changeEnd u)) := by
  simp only [tileKind, Aligned, Prod.mk.injEq]

/-- Being aligned is symmetric. -/
theorem Aligned.symm {u v : R.Flag S.pts} (h : S.Aligned u v) : S.Aligned v u :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

/-- Being aligned is transitive. -/
theorem Aligned.trans {u v w : R.Flag S.pts} (h : S.Aligned u v) (h' : S.Aligned v w) :
    S.Aligned u w :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.trans h.2.2⟩

/-- The far ends of parallel chords are aligned. -/
theorem Aligned.changeEnd {u v : R.Flag S.pts} (h : S.Aligned u v)
    (he : S.endSite v = S.endSite u) : S.Aligned (S.changeEnd u) (S.changeEnd v) :=
  ⟨h.1, h.2.1, he⟩

/-- Changing the side keeps aligned flags aligned. -/
theorem Aligned.changeSide {u v : R.Flag S.pts} (h : S.Aligned u v) :
    S.Aligned (R.changeSide S.pts u) (R.changeSide S.pts v) := by
  obtain ⟨⟨k, p, b⟩, hu⟩ := u
  obtain ⟨⟨k', p', b'⟩, hv⟩ := v
  obtain ⟨rfl, rfl, hs⟩ := h
  cases b' <;> simp only [Aligned, Rim.changeSide_val, Rim.stepFlag] <;>
    exact ⟨trivial, trivial, by simpa [site_next, site_next_symm] using hs⟩

/-- Changing the side keeps the site. -/
theorem site_changeSide (u : R.Flag S.pts) :
    site (R.changeSide S.pts u).1.2.1 = site u.1.2.1 := by
  obtain ⟨⟨k, p, b⟩, hu⟩ := u
  cases b <;> simp [Rim.changeSide_val, Rim.stepFlag, site_next, site_next_symm]

/-- A flag at the site of an interior one is interior. -/
theorem IsInner.of_site {u v : R.Flag S.pts} (h : S.IsInner u)
    (e : site v.1.2.1 = site u.1.2.1) : S.IsInner v := by
  obtain ⟨x, hx⟩ := h
  rw [hx] at e
  exact (site_eq_inl_iff.1 e).elim fun i hi => ⟨_, hi⟩

/-- Changing the side keeps interior points interior. -/
theorem IsInner.changeSide {u : R.Flag S.pts} (h : S.IsInner u) :
    S.IsInner (R.changeSide S.pts u) :=
  h.of_site (S.site_changeSide u)

/-- The kind tells whether the flag reads a tile. -/
theorem IsTile.of_tileKind {u v : R.Flag S.pts} (h : S.IsTile u)
    (e : S.tileKind v = S.tileKind u) : S.IsTile v := by
  obtain ⟨ha, he, he₂, he₃⟩ := tileKind_eq_iff.1 e
  exact ⟨h.1.of_site ha.2.2, h.2.1.of_site he, h.2.2.1.of_site he₂, h.2.2.2.of_site he₃⟩

/-- The point of an interior flag. -/
theorem mem_pts_of_eq {u : R.Flag S.pts} {x : Fin n × ℤ} (h : u.1.2.1 = Sum.inl x) :
    x ∈ S.pts :=
  (R.inl_mem_levelPts S.pts u.1.1).1 (h ▸ u.2.1)

/-- The rank grows along a gap. -/
theorem rank_lt_rank {x y : Fin n × ℤ} (hx : x ∈ S.pts) (h₁ : y.1 = x.1) (h : x.2 < y.2) :
    S.rank x < S.rank y := by
  refine card_lt_card ((ssubset_iff_of_subset fun q hq => ?_).2 ⟨x, ?_, ?_⟩)
  · simp only [mem_filter] at hq ⊢
    exact ⟨hq.1, hq.2.1.trans h₁.symm, hq.2.2.trans h⟩
  · simp [hx, h₁, h]
  · simp

/-- The next point of a gap has the next rank. -/
theorem IsSucc.rank_eq {x y : Fin n × ℤ} (h : S.IsSucc x y) (hx : x ∈ S.pts) :
    S.rank y = S.rank x + 1 := by
  obtain ⟨-, h₁, h₂, hmin⟩ := h
  have e : (S.pts.filter fun q => q.1 = y.1 ∧ q.2 < y.2) =
      insert x (S.pts.filter fun q => q.1 = x.1 ∧ q.2 < x.2) := by
    ext q
    simp only [mem_filter, mem_insert, h₁]
    constructor
    · rintro ⟨hq, hq₁, hq₂⟩
      rcases hmin q hq hq₁ with h' | h'
      · rcases h'.eq_or_lt with e | e
        · exact Or.inl (Prod.ext hq₁ e)
        · exact Or.inr ⟨hq, hq₁, e⟩
      · omega
    · rintro (rfl | ⟨hq, hq₁, hq₂⟩)
      · exact ⟨hx, rfl, h₂⟩
      · exact ⟨hq, hq₁, hq₂.trans h₂⟩
  rw [rank, e, card_insert_of_notMem (by simp)]
  rfl

/-- Ranks tell the points of a gap apart. -/
theorem eq_of_rank_eq {x y : Fin n × ℤ} (hx : x ∈ S.pts) (hy : y ∈ S.pts) (h₁ : y.1 = x.1)
    (h : S.rank y = S.rank x) : y = x := by
  rcases lt_trichotomy x.2 y.2 with h' | h' | h'
  · exact absurd h (rank_lt_rank hx h₁ h').ne'
  · exact Prod.ext h₁ h'.symm
  · exact absurd h (rank_lt_rank hy h₁.symm h').ne

/-- Every rank up to that of a point is taken in its gap. -/
theorem exists_rank_eq {x : Fin n × ℤ} (hx : x ∈ S.pts) {r : ℕ} (hr : r ≤ S.rank x) :
    ∃ y ∈ S.pts, y.1 = x.1 ∧ S.rank y = r := by
  classical
  set G := S.pts.filter fun q => q.1 = x.1
  have hmem : ∀ q ∈ G, q ∈ S.pts ∧ q.1 = x.1 := fun q hq => mem_filter.1 hq
  have hlt : ∀ q ∈ G, S.rank q < G.card := fun q hq =>
    card_lt_card ((ssubset_iff_of_subset fun w hw => by
      obtain ⟨hw, hw₁, -⟩ := mem_filter.1 hw
      exact mem_filter.2 ⟨hw, hw₁.trans (hmem q hq).2⟩).2 ⟨q, hq, by simp⟩)
  have himg : G.image S.rank = range G.card := by
    refine eq_of_subset_of_card_le (fun r hr => ?_) ?_
    · obtain ⟨q, hq, rfl⟩ := mem_image.1 hr
      exact mem_range.2 (hlt q hq)
    · rw [card_range, card_image_of_injOn fun q hq w hw e =>
        eq_of_rank_eq (hmem w hw).1 (hmem q hq).1 ((hmem q hq).2.trans (hmem w hw).2.symm) e]
  obtain ⟨y, hy, rfl⟩ := mem_image.1 (himg ▸ mem_range.2
    (hr.trans_lt (hlt x (mem_filter.2 ⟨hx, rfl⟩))) : r ∈ G.image S.rank)
  exact ⟨y, (hmem y hy).1, (hmem y hy).2, rfl⟩

/-- Changing the side turns the height round. -/
theorem height_changeSide {u : R.Flag S.pts} (h : S.IsInner u) :
    S.height (R.changeSide S.pts u) = -S.height u := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨⟨k, p, b⟩, hu⟩ := u
  dsimp only at hx
  subst hx
  cases b <;> simp [height, Rim.changeSide_val, Rim.stepFlag]

/-- The height tells aligned flags apart. -/
theorem eq_of_height_eq {u v : R.Flag S.pts} (h : S.IsInner u) (ha : S.Aligned u v)
    (e : S.height v = S.height u) : v = u := by
  obtain ⟨y, hy⟩ := h.of_site ha.2.2
  obtain ⟨x, hx⟩ := h
  have hxy : y.1 = x.1 := by
    have := ha.2.2
    rw [hx, hy] at this
    obtain ⟨i, hi⟩ := site_eq_inl_iff.1 this
    rw [Sum.inl_injective hi]
  simp only [height, hx, hy, Sum.elim_inl, ha.2.1] at e
  have hr : S.rank y = S.rank x := by
    revert e
    cases u.1.2.2 <;> simp
  obtain rfl := eq_of_rank_eq (mem_pts_of_eq hx) (mem_pts_of_eq hy) hxy hr
  exact Subtype.ext (Prod.ext ha.1 (Prod.ext (hy.trans hx.symm) ha.2.1))

/-- Every height between two aligned flags is taken. -/
theorem exists_height_eq {u v : R.Flag S.pts} (h : S.IsInner u) (ha : S.Aligned u v) {j : ℤ}
    (h₁ : min (S.height u) (S.height v) ≤ j) (h₂ : j ≤ max (S.height u) (S.height v)) :
    ∃ w, S.Aligned u w ∧ S.height w = j := by
  obtain ⟨y, hy⟩ := h.of_site ha.2.2
  obtain ⟨x, hx⟩ := h
  have hxy : y.1 = x.1 := by
    have := ha.2.2
    rw [hx, hy] at this
    obtain ⟨i, hi⟩ := site_eq_inl_iff.1 this
    rw [Sum.inl_injective hi]
  simp only [height, hx, hy, Sum.elim_inl, ha.2.1] at h₁ h₂
  obtain ⟨⟨k, p, b⟩, hu⟩ := u
  dsimp only at hx h₁ h₂
  subst hx
  have key : ∃ z ∈ S.pts, z.1 = x.1 ∧ cond b 1 (-1) * (S.rank z : ℤ) = j := by
    obtain ⟨r, hr⟩ : ∃ r : ℕ, cond b 1 (-1) * (r : ℤ) = j ∧
        (r ≤ S.rank x ∨ r ≤ S.rank y) := by
      cases b <;> simp only [cond_true, cond_false, one_mul, neg_one_mul] at h₁ h₂ ⊢
      · exact ⟨(-j).toNat, by omega⟩
      · exact ⟨j.toNat, by omega⟩
    rcases hr.2 with hle | hle
    · obtain ⟨z, hz, hz₁, rfl⟩ := exists_rank_eq (mem_pts_of_eq (u := ⟨(k, _, b), hu⟩) rfl) hle
      exact ⟨z, hz, hz₁, hr.1⟩
    · obtain ⟨z, hz, hz₁, rfl⟩ := exists_rank_eq (mem_pts_of_eq hy) hle
      exact ⟨z, hz, hz₁.trans hxy, hr.1⟩
  obtain ⟨z, hz, hz₁, hzj⟩ := key
  refine ⟨⟨(k, .inl z, b), (R.inl_mem_levelPts S.pts k).2 hz, R.meets_inl z b⟩,
    ⟨rfl, rfl, ?_⟩, by simpa [height] using hzj⟩
  exact site_eq_inl_iff.2 ⟨z.2, by rw [← hz₁]⟩

/-- Along parallel chords the differences of ranks are reversed. -/
theorem rank_add_rank (hS : S.NoGapChord) {k : ZMod n} {x x' : Fin n × ℤ} {y y' : Fin n × ℤ}
    (hx : x ∈ S.pts) (hx' : x' ∈ S.pts) (h₁ : x'.1 = x.1) (hle : x.2 ≤ x'.2)
    (hy : S.mate k (.inl x) = .inl y) (hy' : S.mate k (.inl x') = .inl y')
    (hpar : S.IsParallel k (.inl x) (.inl x')) :
    S.rank x + S.rank y = S.rank x' + S.rank y' := by
  induction hd : S.rank x' - S.rank x using Nat.strong_induction_on generalizing x y with
  | _ d ih =>
    rcases hle.eq_or_lt with e | hlt
    · obtain rfl : x = x' := Prod.ext h₁.symm e
      rw [Sum.inl_injective (hy.symm.trans hy')]
    · obtain ⟨z, hz, hzpar⟩ := exists_parallel_succ hS hx hx' h₁ hlt hpar
      obtain ⟨w, hw, hwmem, hws⟩ := hz.exists_isSucc_mate hS hx hzpar hy
      have hle' : z.2 ≤ x'.2 := by
        rcases hz.2.2.2 x' hx' h₁ with h | h <;> omega
      have hrz := hz.rank_eq hx
      have hrx : S.rank x < S.rank x' := rank_lt_rank hx h₁ hlt
      have := ih _ (by omega) hz.1 (h₁.trans hz.2.1.symm) hle' hw (hzpar.symm.trans hpar) rfl
      have hrw := hws.rank_eq hwmem
      omega

/-- **Along parallel chords the heights turn round.** -/
theorem height_changeEnd (hS : S.NoGapChord) {u v : R.Flag S.pts} (hu : S.IsInner u)
    (hu' : S.IsInner (S.changeEnd u)) (ha : S.Aligned u v) (he : S.endSite v = S.endSite u) :
    S.height (S.changeEnd v) + S.height v = S.height (S.changeEnd u) + S.height u := by
  obtain ⟨y, hy⟩ := hu.of_site ha.2.2
  obtain ⟨y', hy'⟩ := hu'.of_site he
  obtain ⟨x, hx⟩ := hu
  obtain ⟨x', hx'⟩ := hu'
  obtain ⟨⟨k, p, b⟩, hmem⟩ := u
  obtain ⟨⟨k', p', b'⟩, hmem'⟩ := v
  obtain ⟨rfl, rfl, hs⟩ := ha
  dsimp only at hx hy hs
  subst hx hy
  simp only [height, changeEnd_val] at hx' hy' ⊢
  rw [hx', hy']
  simp only [Sum.elim_inl]
  have hxy : y.1 = x.1 := (site_eq_inl_iff.1 hs).elim fun i hi => by rw [Sum.inl_injective hi]
  have hpar : S.IsParallel k' (.inl x) (.inl y) := by
    simpa [IsParallel, endSite, changeEnd_val] using he.symm
  have hxm := mem_pts_of_eq (S := S) (u := ⟨(k', Sum.inl x, b'), hmem⟩) rfl
  have hym := mem_pts_of_eq (S := S) (u := ⟨(k', Sum.inl y, b'), hmem'⟩) rfl
  rcases le_total x.2 y.2 with h | h
  · have := rank_add_rank hS hxm hym hxy h hx' hy' hpar
    rw [← mul_add, ← mul_add]
    congr 1
    omega
  · have := rank_add_rank hS hym hxm hxy.symm h hy' hx' hpar.symm
    rw [← mul_add, ← mul_add]
    congr 1
    omega

/-- **Chords to one gap are consecutive.** -/
theorem endSite_of_between (hS : S.NoGapChord) {u v w : R.Flag S.pts} (hu : S.IsInner u)
    (hv : S.Aligned u v) (hw : S.Aligned u w) (he : S.endSite v = S.endSite u)
    (h₁ : min (S.height u) (S.height v) ≤ S.height w)
    (h₂ : S.height w ≤ max (S.height u) (S.height v)) : S.endSite w = S.endSite u := by
  wlog hle : S.height u ≤ S.height v generalizing u v with H
  · rw [← he]
    exact H (hu.of_site hv.2.2) hv.symm (hv.symm.trans hw) he.symm (by rwa [min_comm])
      (by rwa [max_comm]) (not_le.1 hle).le
  rw [min_eq_left hle] at h₁
  rw [max_eq_right hle] at h₂
  rcases h₁.eq_or_lt with e | h₁
  · rw [eq_of_height_eq hu hw e.symm]
  rcases h₂.eq_or_lt with e | h₂
  · rw [eq_of_height_eq (hu.of_site hv.2.2) (hv.symm.trans hw) e, he]
  obtain ⟨y, hy⟩ := hu.of_site hv.2.2
  obtain ⟨z, hz⟩ := hu.of_site hw.2.2
  obtain ⟨x, hx⟩ := hu
  obtain ⟨⟨k, p, b⟩, hmu⟩ := u
  obtain ⟨⟨k', p', b'⟩, hmv⟩ := v
  obtain ⟨⟨k'', p'', b''⟩, hmw⟩ := w
  obtain ⟨rfl, rfl, hsv⟩ := hv
  obtain ⟨rfl, rfl, hsw⟩ := hw
  dsimp only at hx hy hz hsv hsw
  subst hx hy hz
  simp only [height, Sum.elim_inl] at h₁ h₂
  have hy₁ : y.1 = x.1 := (site_eq_inl_iff.1 hsv).elim fun i hi => by rw [Sum.inl_injective hi]
  have hz₁ : z.1 = x.1 := (site_eq_inl_iff.1 hsw).elim fun i hi => by rw [Sum.inl_injective hi]
  have hxm := mem_pts_of_eq (S := S) (u := ⟨(_, Sum.inl x, _), hmu⟩) rfl
  have hym := mem_pts_of_eq (S := S) (u := ⟨(_, Sum.inl y, _), hmv⟩) rfl
  have hzm := mem_pts_of_eq (S := S) (u := ⟨(_, Sum.inl z, _), hmw⟩) rfl
  simp only [endSite, changeEnd_val] at he ⊢
  have hlt : ∀ a c : Fin n × ℤ, c ∈ S.pts → c.1 = a.1 → S.rank a < S.rank c → a.2 < c.2 := by
    intro a c hc h h'
    by_contra hcon
    rcases (not_lt.1 hcon).eq_or_lt with e | e
    · rw [show c = a from Prod.ext h e] at h'
      omega
    · exact h'.not_ge (rank_lt_rank hc h.symm e).le
  cases b'' <;> simp only [cond_true, cond_false, one_mul, neg_one_mul] at h₁ h₂
  · have := isParallel_of_between hS hym hxm hzm hy₁.symm (hz₁.trans hy₁.symm)
      (hlt y z hzm (hz₁.trans hy₁.symm) (by omega)) (hlt z x hxm hz₁.symm (by omega)) he
    exact this.symm.trans he
  · exact (isParallel_of_between hS hxm hym hzm hy₁ hz₁ (hlt x z hzm hz₁ (by omega))
      (hlt z y hym (hy₁.trans hz₁.symm) (by omega)) he.symm).symm

/-- **Kinds are intervals.** -/
theorem tileKind_of_between (hS : S.NoGapChord) {u v w : R.Flag S.pts} (hu : S.IsTile u)
    (hv : S.tileKind v = S.tileKind u) (hw : S.Aligned u w)
    (h₁ : min (S.height u) (S.height v) ≤ S.height w)
    (h₂ : S.height w ≤ max (S.height u) (S.height v)) : S.tileKind w = S.tileKind u := by
  obtain ⟨ha, he, he₂, he₃⟩ := tileKind_eq_iff.1 hv
  have hwe : S.endSite w = S.endSite u := endSite_of_between hS hu.1 ha hw he h₁ h₂
  refine tileKind_eq_iff.2 ⟨hw, hwe, endSite_of_between hS hu.1.changeSide ha.changeSide
    hw.changeSide he₂ ?_ ?_, endSite_of_between hS hu.2.1.changeSide
    (ha.changeEnd he).changeSide (hw.changeEnd hwe).changeSide he₃ ?_ ?_⟩
  all_goals
    have e₁ := height_changeEnd hS hu.1 hu.2.1 ha he
    have e₂ := height_changeEnd hS hu.1 hu.2.1 hw hwe
  all_goals simp only [height_changeSide hu.1, height_changeSide (hu.1.of_site ha.2.2),
    height_changeSide (hu.1.of_site hw.2.2), height_changeSide hu.2.1,
    height_changeSide (hu.2.1.of_site he), height_changeSide (hu.2.1.of_site hwe)]
  all_goals omega

/-- Flags of one kind are at a bigon together. -/
theorem InBigon.of_tileKind (hS : S.NoGapChord) {u v : R.Flag S.pts} (hu : S.IsTile u)
    (h : S.InBigon u) (e : S.tileKind v = S.tileKind u) : S.InBigon v := by
  obtain ⟨ha, he, he₂, -⟩ := tileKind_eq_iff.1 e
  have hv := hu.of_tileKind e
  have h' : S.Aligned (S.changeEnd (R.changeSide S.pts u)) (S.changeEnd (R.changeSide S.pts v)) :=
    ha.changeSide.changeEnd he₂
  refine (eq_of_height_eq hv.2.1.changeSide ?_ ?_)
  · rw [h] at h'
    exact (ha.changeEnd he).changeSide.symm.trans h'
  · have e₁ := height_changeEnd hS hu.1.changeSide hu.2.2.1 ha.changeSide he₂
    have e₂ := height_changeEnd hS hu.1 hu.2.1 ha he
    rw [height_changeSide hu.1, height_changeSide hv.1, h, height_changeSide hu.2.1] at e₁
    rw [height_changeSide hv.2.1]
    omega

/-- Where the kind changes between two flags with parallel chords, one of the two chords round the
tile is extreme. -/
theorem isExtreme_of_tileKind_ne (hS : S.NoGapChord) {δ : ℤ} (hδ : δ = 1 ∨ δ = -1)
    {u w : R.Flag S.pts} (hu : S.IsTile u) (hw : S.Aligned u w)
    (he : S.endSite w = S.endSite u) (hh : S.height w = S.height u + δ)
    (hne : S.tileKind w ≠ S.tileKind u) :
    S.IsExtreme (-δ) (R.changeSide S.pts u) ∨
      S.IsExtreme δ (R.changeSide S.pts (S.changeEnd u)) := by
  by_contra hcon
  simp only [IsExtreme, not_or, not_forall, not_le] at hcon
  obtain ⟨⟨a, ha, hae, hah⟩, ⟨c, hc, hce, hch⟩⟩ := hcon
  have hw' := hu.1.of_site hw.2.2
  have e := height_changeEnd hS hu.1 hu.2.1 hw he
  refine hne (tileKind_eq_iff.2 ⟨hw, he, endSite_of_between hS hu.1.changeSide ha hw.changeSide
    hae ?_ ?_, endSite_of_between hS hu.2.1.changeSide hc (hw.changeEnd he).changeSide hce ?_ ?_⟩)
  all_goals simp only [height_changeSide hu.1, height_changeSide hw', height_changeSide hu.2.1,
    height_changeSide (hu.2.1.of_site he)] at hah hch ⊢
  all_goals rcases hδ with rfl | rfl <;> omega

/-- The pairs of gaps joined on a level are few. -/
theorem card_gapPairs_le (hS : S.NoGapChord) (k : ZMod n) :
    (((S.pts ×ˢ S.pts).filter fun xy => S.mate k (.inl xy.1) = .inl xy.2).image
      (fun xy => (xy.1.1, xy.2.1))).card ≤ 4 * n := by
  set E := ((S.pts ×ˢ S.pts).filter fun xy => S.mate k (.inl xy.1) = .inl xy.2).image
      (fun xy => (xy.1.1, xy.2.1)) with hE
  have hmem : ∀ e ∈ E, ∃ x y : Fin n × ℤ, x ∈ S.pts ∧ y ∈ S.pts ∧
      S.mate k (.inl x) = .inl y ∧ x.1 = e.1 ∧ y.1 = e.2 ∧ x.1 ≠ y.1 := by
    intro e he
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := mem_image.1 he
    obtain ⟨hm, hmate⟩ := mem_filter.1 hxy
    refine ⟨x, y, (mem_product.1 hm).1, (mem_product.1 hm).2, hmate, rfl, rfl, fun h => ?_⟩
    exact hS k x (mem_product.1 hm).1 (by rw [hmate]; exact site_eq_inl_iff.2 ⟨y.2, by rw [h]⟩)
  have hlt : ∀ x y : Fin n × ℤ, x.1 < y.1 → R.key (.inl x) < R.key (.inl y) := fun x y h =>
    R.key_lt_key_of_site (by
      simp only [site, Fin.mk_lt_mk]
      have : (x.1 : ℕ) < y.1 := h
      omega)
  have half : ∀ F : Finset (Fin n × Fin n), (∀ e ∈ F, e.1 < e.2) →
      (∀ e ∈ F, ∃ x y : Fin n × ℤ, x ∈ S.pts ∧ y ∈ S.pts ∧
        S.mate k (.inl x) = .inl y ∧ x.1 = e.1 ∧ y.1 = e.2) → F.card ≤ 2 * n := by
    intro F hF hF'
    refine card_le_two_mul_of_noncrossing hF fun e he f hf h₁ h₂ => ?_
    obtain ⟨x, y, hx, hy, hxy, hx₁, hy₁⟩ := hF' e he
    obtain ⟨z, t, hz, ht, hzt, hz₁, ht₁⟩ := hF' f hf
    have := (S.noncrossing k (.inl x) ((R.inl_mem_levelPts S.pts k).2 hx) (.inl z)
      ((R.inl_mem_levelPts S.pts k).2 hz) (hlt _ _ (by rw [hx₁, hz₁]; exact h₁))
      (by rw [hxy]; exact hlt _ _ (by rw [hy₁, hz₁]; exact h₂))).2
    rw [hxy, hzt] at this
    exact not_lt.1 fun h => this.not_gt (hlt _ _ (by rw [hy₁, ht₁]; exact h))
  have hA : (E.filter fun e => e.1 < e.2).card ≤ 2 * n :=
    half _ (fun e he => (mem_filter.1 he).2) fun e he => by
      obtain ⟨x, y, h₁, h₂, h₃, h₄, h₅, -⟩ := hmem e (mem_filter.1 he).1
      exact ⟨x, y, h₁, h₂, h₃, h₄, h₅⟩
  have hB : ((E.filter fun e => e.2 < e.1).image Prod.swap).card ≤ 2 * n := by
    refine half _ (fun e he => ?_) fun e he => ?_
    · obtain ⟨f, hf, rfl⟩ := mem_image.1 he
      exact (mem_filter.1 hf).2
    · obtain ⟨f, hf, rfl⟩ := mem_image.1 he
      obtain ⟨x, y, h₁, h₂, h₃, h₄, h₅, -⟩ := hmem f (mem_filter.1 hf).1
      refine ⟨y, x, h₂, h₁, ?_, h₅, h₄⟩
      rw [← h₃, S.mate_mate k _ ((R.inl_mem_levelPts S.pts k).2 h₁)]
  rw [card_image_of_injective _ Prod.swap_injective] at hB
  have hcover : E ⊆ (E.filter fun e => e.1 < e.2) ∪ E.filter fun e => e.2 < e.1 := fun e he => by
    obtain ⟨x, y, -, -, -, h₄, h₅, h₆⟩ := hmem e he
    rw [h₄, h₅] at h₆
    rcases h₆.lt_or_gt with h | h
    · exact mem_union_left _ (mem_filter.2 ⟨he, h⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨he, h⟩)
  have := (card_le_card hcover).trans (card_union_le _ _)
  omega

/-- **There are at most `8 n ^ 2` extreme flags with chords between gaps.** -/
theorem card_isExtreme_le [NeZero n] (hS : S.NoGapChord) {δ : ℤ} (hδ : δ ≠ 0) :
    Nat.card {u : R.Flag S.pts //
      S.IsExtreme δ u ∧ S.IsInner u ∧ S.IsInner (S.changeEnd u)} ≤ 8 * n ^ 2 := by
  classical
  have := Fintype.ofFinite (R.Flag S.pts)
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  let E := fun k : ZMod n => ((S.pts ×ˢ S.pts).filter fun xy =>
    S.mate k (.inl xy.1) = .inl xy.2).image (fun xy => (xy.1.1, xy.2.1))
  let f : R.Flag S.pts → (Σ _ : ZMod n, Fin (2 * n) × Fin (2 * n)) × Bool :=
    fun u => (⟨u.1.1, site u.1.2.1, S.endSite u⟩, u.1.2.2)
  let g : Fin n × Fin n → Fin (2 * n) × Fin (2 * n) :=
    fun e => (site (Sum.inl (e.1, (0 : ℤ))), site (Sum.inl (e.2, (0 : ℤ))))
  calc _ ≤ ((Finset.univ.sigma fun k => (E k).image g) ×ˢ (univ : Finset Bool)).card := by
        refine card_le_card_of_injOn f (fun u hu => ?_) fun u hu v hv e => ?_
        · obtain ⟨-, -, ⟨x, hx⟩, ⟨y, hy⟩⟩ := mem_filter.1 hu
          simp only [Finset.mem_coe, mem_product, mem_sigma, mem_univ, true_and, and_true,
            mem_image, f, E, endSite]
          refine ⟨(x.1, y.1), ⟨(x, y), mem_filter.2 ⟨mem_product.2 ⟨mem_pts_of_eq hx,
            mem_pts_of_eq hy⟩, ?_⟩, rfl⟩, ?_⟩
          · rw [← hx, ← hy]; rfl
          · rw [hx, hy]; rfl
        · obtain ⟨-, hue, hui, -⟩ := mem_filter.1 (Finset.mem_coe.1 hu)
          obtain ⟨-, hve, -⟩ := mem_filter.1 (Finset.mem_coe.1 hv)
          simp only [f, Prod.mk.injEq, Sigma.mk.injEq, heq_eq_eq] at e
          obtain ⟨⟨e₁, e₂, e₃⟩, e₄⟩ := e
          have ha : S.Aligned u v := ⟨e₁.symm, e₄.symm, e₂.symm⟩
          have h₁ := hue v ha e₃.symm
          have h₂ := hve u ha.symm e₃
          exact (eq_of_height_eq hui ha (mul_left_cancel₀ hδ (le_antisymm h₁ h₂))).symm
    _ ≤ (∑ _k : ZMod n, 4 * n) * 2 := by
        rw [card_product, card_sigma, card_univ (α := Bool), Fintype.card_bool]
        exact Nat.mul_le_mul_right _ (Finset.sum_le_sum fun k _ =>
          card_image_le.trans (card_gapPairs_le hS k))
    _ = 8 * n ^ 2 := by
        simp only [sum_const, card_univ, ZMod.card, smul_eq_mul]
        ring

end Sheet

end LowDimensionalTopology.Matching
