/-
The rectangles of a folding as panels: points, boundary points and their classes.
-/
import Canon.Lemmas.Surface.FatGraph.Gluing.Classes
import Canon.Lemmas.Surface.FatGraph.Gluing.ContourGerm
import Canon.Lemmas.Surface.FatGraph.Space
import Canon.Lemmas.Surface.Panels.Basic

/-!
# The rectangles of a folding as panels

The point `(d, x, y)` of a rectangle is the point `x - y i` of the panel of `d`.  A spot is named
by a point of a short side or by a point of a long side, and its two rays run along the sides of
the points.  The classes of glued points are finite and make a closed relation.

These are auxiliary definitions for the proof of the classification of mapping classes; none of
them is a notion of a source.

* `Surface.FatGraph.FatMap.Folding.shape`, `unzee`, `point`, `gluedSetoid`.
* `Surface.FatGraph.FatMap.Folding.shortSpot`, `longSpot`: the names of the spots.
* `Surface.FatGraph.FatMap.Folding.finite_related`, `isClosed_related`.
-/

noncomputable section

open Set Filter Topology Complex

namespace Surface

namespace FatGraph

namespace FatMap

variable {G : FatGraph} {g : FatMap G G}

namespace Folding

open Rectangles

variable (R : g.Folding)

/-- The sizes of the rectangles. -/
def shape : PanelShape G.Dart where
  τ := G.τ
  τ_τ := G.τ_τ
  τ_ne := G.τ_ne
  len := R.len
  wid := R.wid
  len_pos := R.len_pos
  wid_pos := R.wid_pos
  len_τ := R.isLength_len.2
  wid_τ := R.isLength_wid.2

/-- The point of a rectangle named by a point of a panel. -/
def unzee (p : G.Dart × ℂ) : RectPoint G :=
  (p.1, p.2.re, -p.2.im)

theorem inRect_unzee {p : G.Dart × ℂ} : R.InRect (unzee p) ↔ R.shape.InPanel p := by
  simp only [InRect, unzee, PanelShape.InPanel, shape, mem_Icc]
  constructor <;> rintro ⟨h, h1, h2⟩ <;> exact ⟨h, by linarith, by linarith⟩

theorem unzee_turnFun (p : G.Dart × ℂ) : unzee (R.shape.turnFun p) = R.turnPt (unzee p) := by
  simp [unzee, PanelShape.turnFun, PanelShape.corner, turnPt, shape]
  ring

theorem unzee_injective : Function.Injective (unzee : G.Dart × ℂ → RectPoint G) := fun p q h => by
  simp only [unzee, Prod.ext_iff, neg_inj] at h
  exact Prod.ext h.1 (Complex.ext h.2.1 h.2.2)

/-- The point of a panel named by a point of a rectangle. -/
def point (p : RectPoint G) (hp : R.InRect p) : R.shape.Point :=
  ⟨(p.1, ⟨p.2.1, -p.2.2⟩), R.inRect_unzee.1 (by simpa [unzee] using hp)⟩

theorem unzee_point (p : RectPoint G) (hp : R.InRect p) : unzee (R.point p hp).1 = p := by
  simp [unzee, point]

/-- The identifications of the glued surface on the points of the panels. -/
def gluedSetoid : Setoid R.shape.Point :=
  Setoid.comap (fun p => unzee p.1) (Relation.EqvGen.setoid R.Glued)

theorem gluedSetoid_iff {p q : R.shape.Point} :
    R.gluedSetoid p q ↔ R.Related (unzee p.1) (unzee q.1) :=
  Iff.rfl

theorem samePoint_unzee {p q : R.shape.Point} (h : R.SamePoint (unzee p.1) (unzee q.1)) :
    q = p ∨ q = R.shape.turn p :=
  h.imp (fun e => Subtype.ext (unzee_injective e))
    fun e => Subtype.ext (unzee_injective (e.trans (R.unzee_turnFun _).symm))

theorem turn_related (p : R.shape.Point) : R.gluedSetoid (R.shape.turn p) p := by
  rw [gluedSetoid_iff]
  exact (SamePoint.related (Or.inr (R.unzee_turnFun p.1)) (R.inRect_unzee.2 p.2)).symm

theorem inner_related {p q : R.shape.Point} (hp : R.shape.IsInner p.1) (h : R.gluedSetoid p q) :
    q = p ∨ q = R.shape.turn p := by
  obtain ⟨h1, h2, h3⟩ := hp
  refine R.samePoint_unzee (R.samePoint_of_interior h1 ⟨?_, ?_⟩ (R.gluedSetoid_iff.1 h))
  · simp only [unzee]
    linarith
  · simp only [unzee, shape] at h2 ⊢
    linarith

/-! ### Spots -/

/-- The spot with the given dart and distance, if there is one. -/
def spotOf (x : G.Dart × ℝ) : R.shape.Spot :=
  if h : x.2 ∈ Ico 0 (R.wid x.1 + R.len x.1) then ⟨x, h⟩
  else ⟨(x.1, 0), le_rfl, add_pos (R.wid_pos _) (R.len_pos _)⟩

/-- The spot of a point of a short side. -/
def shortSpot (a : G.Dart × ℝ) : R.shape.Spot :=
  R.spotOf a

/-- The spot of a point of a long side. -/
def longSpot (a : G.Dart × ℝ) : R.shape.Spot :=
  R.spotOf (if a.2 = 0 then a else (G.τ a.1, R.wid a.1 + R.len a.1 - a.2))

variable {R}

theorem shortSpot_val {a : G.Dart × ℝ} (ha : a.2 ∈ Icc 0 (R.wid a.1)) :
    (R.shortSpot a).1 = a := by
  rw [shortSpot, spotOf, dif_pos]
  exact ⟨ha.1, by linarith [ha.2, R.len_pos a.1]⟩

theorem longSpot_val {a : G.Dart × ℝ} (ha : a.2 ∈ Icc 0 (R.len a.1)) :
    (R.longSpot a).1 = if a.2 = 0 then a else (G.τ a.1, R.wid a.1 + R.len a.1 - a.2) := by
  rw [longSpot, spotOf, dif_pos]
  have := R.wid_pos a.1
  have := R.len_pos a.1
  split_ifs with h
  · exact ⟨h.ge, by linarith⟩
  · have h' := lt_of_le_of_ne ha.1 (Ne.symm h)
    refine ⟨by simp only; linarith [ha.2], ?_⟩
    simp only [R.isLength_len.2, R.isLength_wid.2]
    linarith

/-- The end of a long side and the end of a short side have one spot. -/
theorem longSpot_end (d : G.Dart) :
    R.longSpot (d, R.len d) = R.shortSpot (G.τ d, R.wid (G.τ d)) := by
  simp [longSpot, shortSpot, (R.len_pos d).ne', R.isLength_wid.2]

theorem longSpot_start (d : G.Dart) : R.longSpot (d, 0) = R.shortSpot (d, 0) := by
  simp [longSpot, shortSpot]

theorem unzee_edge_shortSpot {a : G.Dart × ℝ} (ha : a.2 ∈ Icc 0 (R.wid a.1)) :
    unzee (R.shape.dart (R.shortSpot a), R.shape.edge (R.shortSpot a)) = shortPt a := by
  simp [unzee, PanelShape.dart, PanelShape.edge, shortSpot_val ha, shape, ha.2, shortPt]

theorem samePoint_edge_longSpot {a : G.Dart × ℝ} (ha : a.2 ∈ Icc 0 (R.len a.1)) :
    R.SamePoint (longPt a) (unzee (R.shape.dart (R.longSpot a), R.shape.edge (R.longSpot a))) := by
  by_cases h : a.2 = 0
  · left
    simp [unzee, PanelShape.dart, PanelShape.edge, longSpot_val ha, h, shape, (R.wid_pos a.1).le,
      longPt]
  · right
    have hv := (longSpot_val ha).trans (if_neg h)
    rcases ha.2.eq_or_lt with e | e
    · simp [unzee, PanelShape.dart, PanelShape.edge, hv, shape, R.isLength_wid.2, longPt, turnPt, e]
    · have h1 : R.wid a.1 < R.wid a.1 + R.len a.1 - a.2 := by linarith
      simp [unzee, PanelShape.dart, PanelShape.edge, hv, shape, R.isLength_wid.2, longPt, turnPt,
        h1.not_ge]
      ring

variable (R)

/-- A forward ray runs up a short side or down a long one. -/
theorem forward_cases (u : R.shape.Spot) :
    (∃ a : G.Dart × ℝ, a.2 ∈ Ico 0 (R.wid a.1) ∧ R.shortSpot a = u) ∨
      ∃ a : G.Dart × ℝ, a.2 ∈ Ioc 0 (R.len a.1) ∧ R.longSpot a = u := by
  obtain ⟨⟨d, s⟩, h0, h1⟩ := u
  simp only [shape] at h0 h1
  rcases lt_or_ge s (R.wid d) with h | h
  · exact Or.inl ⟨(d, s), ⟨h0, h⟩, Subtype.ext (shortSpot_val ⟨h0, h.le⟩)⟩
  · refine Or.inr ⟨(G.τ d, R.wid d + R.len d - s), ?_, Subtype.ext ?_⟩
    · simp only [mem_Ioc, R.isLength_len.2]
      constructor <;> linarith
    · rw [longSpot_val, if_neg] <;>
        simp [G.τ_τ, R.isLength_len.2, R.isLength_wid.2, sub_eq_zero] <;>
        first | linarith | constructor <;> linarith

/-- A backward ray runs down a short side or up a long one. -/
theorem backward_cases (u : R.shape.Spot) :
    (∃ a : G.Dart × ℝ, a.2 ∈ Ioc 0 (R.wid a.1) ∧ R.shortSpot a = u) ∨
      ∃ a : G.Dart × ℝ, a.2 ∈ Ico 0 (R.len a.1) ∧ R.longSpot a = u := by
  obtain ⟨⟨d, s⟩, h0, h1⟩ := u
  simp only [shape] at h0 h1
  rcases h0.eq_or_lt with h | h
  · subst h
    refine Or.inr ⟨(d, 0), ⟨le_rfl, R.len_pos d⟩, Subtype.ext ?_⟩
    rw [longSpot_val ⟨le_rfl, (R.len_pos d).le⟩, if_pos rfl]
  rcases le_or_gt s (R.wid d) with h' | h'
  · exact Or.inl ⟨(d, s), ⟨h, h'⟩, Subtype.ext (shortSpot_val ⟨h.le, h'⟩)⟩
  · refine Or.inr ⟨(G.τ d, R.wid d + R.len d - s), ?_, Subtype.ext ?_⟩
    · simp only [mem_Ico, R.isLength_len.2]
      constructor <;> linarith
    · rw [longSpot_val, if_neg] <;>
        simp [G.τ_τ, R.isLength_len.2, R.isLength_wid.2, sub_eq_zero] <;>
        first | linarith | constructor <;> linarith

variable {R}

theorem unzee_ray_shortSpot {a : G.Dart × ℝ} (ha : a.2 ∈ Ico 0 (R.wid a.1)) (δ : ℝ) :
    unzee (R.shape.ray (R.shortSpot a) (R.shape.dir (R.shortSpot a)) δ) =
      shortPt (a.1, a.2 + δ) := by
  simp [unzee, PanelShape.ray, PanelShape.dart, PanelShape.edge, PanelShape.dir,
    shortSpot_val (Ico_subset_Icc_self ha), shape, ha.2, ha.2.le, shortPt]
  ring

theorem unzee_backRay_shortSpot {a : G.Dart × ℝ} (ha : a.2 ∈ Ioc 0 (R.wid a.1)) (δ : ℝ) :
    unzee (R.shape.ray (R.shortSpot a) (R.shape.backDir (R.shortSpot a)) δ) =
      shortPt (a.1, a.2 - δ) := by
  have hv := shortSpot_val (Ioc_subset_Icc_self ha)
  rcases ha.2.eq_or_lt with e | e
  · simp [unzee, PanelShape.ray, PanelShape.dart, PanelShape.edge, PanelShape.dir,
      PanelShape.backDir, PanelShape.quarters, hv, shape, e, shortPt]
    ring
  · simp [unzee, PanelShape.ray, PanelShape.dart, PanelShape.edge, PanelShape.dir,
      PanelShape.backDir, PanelShape.quarters, hv, shape, e, e.le, e.ne, ha.1.ne', shortPt]
    ring

theorem unzee_ray_longSpot {a : G.Dart × ℝ} (ha : a.2 ∈ Ioc 0 (R.len a.1)) (δ : ℝ) :
    unzee (R.shape.ray (R.longSpot a) (R.shape.dir (R.longSpot a)) δ) =
      R.turnPt (longPt (a.1, a.2 - δ)) := by
  have hv := (longSpot_val (Ioc_subset_Icc_self ha)).trans (if_neg ha.1.ne')
  rcases ha.2.eq_or_lt with e | e
  · simp [unzee, PanelShape.ray, PanelShape.dart, PanelShape.edge, PanelShape.dir, hv, shape,
      R.isLength_wid.2, longPt, turnPt, e]
  · have h1 : R.wid a.1 < R.wid a.1 + R.len a.1 - a.2 := by linarith
    simp [unzee, PanelShape.ray, PanelShape.dart, PanelShape.edge, PanelShape.dir, hv, shape,
      R.isLength_wid.2, longPt, turnPt, h1.not_ge, h1.not_gt]
    ring

theorem samePoint_backRay_longSpot {a : G.Dart × ℝ} (ha : a.2 ∈ Ico 0 (R.len a.1)) (δ : ℝ) :
    R.SamePoint (longPt (a.1, a.2 + δ))
      (unzee (R.shape.ray (R.longSpot a) (R.shape.backDir (R.longSpot a)) δ)) := by
  have := R.wid_pos a.1
  rcases ha.1.eq_or_lt with e | e
  · left
    simp [unzee, PanelShape.ray, PanelShape.dart, PanelShape.edge, PanelShape.dir,
      PanelShape.backDir, PanelShape.quarters, longSpot_val (Ico_subset_Icc_self ha), shape,
      ← e, this, this.le, longPt]
  · right
    have h1 : R.wid a.1 < R.wid a.1 + R.len a.1 - a.2 := by linarith [ha.2]
    have h2 : R.wid a.1 + R.len a.1 - a.2 ≠ 0 := by linarith [ha.2]
    simp [unzee, PanelShape.ray, PanelShape.dart, PanelShape.edge, PanelShape.dir,
      PanelShape.backDir, PanelShape.quarters, longSpot_val (Ico_subset_Icc_self ha), shape,
      e.ne', R.isLength_wid.2, longPt, turnPt, h1.not_ge, h1.not_gt, h1.ne', h2]
    ring

/-- An inner point of a short side is glued only to its partner. -/
theorem samePoint_of_short {a b : G.Dart × ℝ} (ha : a.2 ∈ Ioo 0 (R.wid a.1))
    (hb : b.2 ∈ Ioo 0 (R.wid b.1))
    (hex : ∀ e : G.Dart × ℝ, e.2 ∈ Icc 0 (R.wid e.1) → R.cross.Rel a e → e = a ∨ e = b)
    {x : RectPoint G} (h : R.Related (shortPt a) x) :
    R.SamePoint (shortPt a) x ∨ R.SamePoint (shortPt b) x := by
  have hl : ∀ q : G.Dart × ℝ, ¬ R.SamePoint (longPt q) (shortPt a) := by
    rintro q (e | e) <;> simp only [shortPt, longPt, turnPt, Prod.ext_iff, sub_zero] at e
    · linarith [ha.1, e.2.2]
    · rw [e.1, R.isLength_wid.2] at ha
      linarith [ha.2, e.2.2]
  rcases (R.related_iff (inRect_shortPt (Ioo_subset_Icc_self ha))).1 h with
    h | ⟨p, q, -, hq, hpq, hp, hx⟩ | ⟨p, q, -, -, -, hp, -⟩ | ⟨c, c', hc, -, -⟩
  · exact Or.inl h
  · obtain rfl := shortPt_unique hp (Or.inl rfl)
    rcases hex q hq hpq with rfl | rfl
    exacts [Or.inl hx, Or.inr hx]
  · exact absurd hp (hl p)
  · rcases hc with ⟨p, q, -, hq, hpq, hp, hx⟩ | ⟨p, q, -, -, -, hp, -⟩
    · obtain rfl := shortPt_unique hp (Or.inl rfl)
      obtain rfl := shortPt_unique hx (Or.inl rfl : R.SamePoint (shortPt (c, 0)) _)
      rcases hex _ hq hpq with e | e
      · exact absurd (congrArg Prod.snd e).symm ha.1.ne'
      · exact absurd (congrArg Prod.snd e).symm hb.1.ne'
    · exact absurd hp (hl p)

/-- An inner point of a long side is glued only to its partner. -/
theorem samePoint_of_long {a b : G.Dart × ℝ} (ha : a.2 ∈ Ioo 0 (R.len a.1))
    (hb : b.2 ∈ Ioo 0 (R.len b.1))
    (hex : ∀ e : G.Dart × ℝ, e.2 ∈ Icc 0 (R.len e.1) → R.along.Rel a e → e = a ∨ e = b)
    {x : RectPoint G} (h : R.Related (longPt a) x) :
    R.SamePoint (longPt a) x ∨ R.SamePoint (longPt b) x := by
  have hl : ∀ q : G.Dart × ℝ, ¬ R.SamePoint (shortPt q) (longPt a) := by
    rintro q (e | e) <;> simp only [shortPt, longPt, turnPt, Prod.ext_iff, sub_zero] at e
    · linarith [ha.1, e.2.1]
    · rw [e.1, R.isLength_len.2] at ha
      linarith [ha.2, e.2.1]
  rcases (R.related_iff (inRect_longPt (Ioo_subset_Icc_self ha))).1 h with
    h | ⟨p, q, -, -, -, hp, -⟩ | ⟨p, q, -, hq, hpq, hp, hx⟩ | ⟨c, c', hc, -, -⟩
  · exact Or.inl h
  · exact absurd hp (hl p)
  · obtain rfl := longPt_unique hp (Or.inl rfl)
    rcases hex q hq hpq with rfl | rfl
    exacts [Or.inl hx, Or.inr hx]
  · rcases hc with ⟨p, q, -, -, -, hp, -⟩ | ⟨p, q, -, hq, hpq, hp, hx⟩
    · exact absurd hp (hl p)
    · obtain rfl := longPt_unique hp (Or.inl rfl)
      obtain rfl := longPt_unique hx (Or.inl rfl : R.SamePoint (longPt (c, 0)) _)
      rcases hex _ hq hpq with e | e
      · exact absurd (congrArg Prod.snd e).symm ha.1.ne'
      · exact absurd (congrArg Prod.snd e).symm hb.1.ne'

/-! ### Classes -/

/-- One fold joins a point to finitely many. -/
theorem finite_foldJoined {π : Equiv.Perm G.Dart} {ℓ : G.Dart → ℝ} (c : Contour π ℓ)
    (hℓ : ∀ d, 0 < ℓ d) (s : G.Dart × ℝ → RectPoint G)
    (uniq : ∀ {p p' : G.Dart × ℝ} {a : RectPoint G},
      R.SamePoint (s p) a → R.SamePoint (s p') a → p = p') (a : RectPoint G) :
    {b | ∃ p q : G.Dart × ℝ, p.2 ∈ Icc 0 (ℓ p.1) ∧ q.2 ∈ Icc 0 (ℓ q.1) ∧ c.Rel p q ∧
      R.SamePoint (s p) a ∧ R.SamePoint (s q) b}.Finite := by
  by_cases h : ∃ p : G.Dart × ℝ, p.2 ∈ Icc 0 (ℓ p.1) ∧ R.SamePoint (s p) a
  · obtain ⟨p, hp, hpa⟩ := h
    refine (finite_iUnion fun d : G.Dart =>
      ((c.finite_setOfPred_rel hℓ hp d).image fun t => s (d, t)).union
        ((c.finite_setOfPred_rel hℓ hp d).image fun t => R.turnPt (s (d, t)))).subset ?_
    rintro b ⟨p', q, -, hq, hpq, hp'a, hqb⟩
    obtain rfl := uniq hp'a hpa
    refine mem_iUnion.2 ⟨q.1, ?_⟩
    rcases hqb with e | e
    · exact Or.inl ⟨q.2, ⟨hq, hpq⟩, e.symm⟩
    · exact Or.inr ⟨q.2, ⟨hq, hpq⟩, e.symm⟩
  · refine finite_empty.subset ?_
    rintro b ⟨p, q, hp, -, -, hpa, -⟩
    exact (h ⟨p, hp, hpa⟩).elim

theorem finite_shortJoined (a : RectPoint G) : {b | R.ShortJoined a b}.Finite :=
  finite_foldJoined R.cross R.wid_pos shortPt shortPt_unique a

theorem finite_longJoined (a : RectPoint G) : {b | R.LongJoined a b}.Finite :=
  finite_foldJoined R.along R.len_pos longPt longPt_unique a

theorem finite_atCorner (c : G.Dart) : {b | R.AtCorner b c}.Finite :=
  ((finite_shortJoined (shortPt (c, 0))).union (finite_longJoined (longPt (c, 0)))).subset
    fun _ h => h.imp ShortJoined.symm LongJoined.symm

variable (R)

/-- Classes are finite. -/
theorem finite_related {a : RectPoint G} (ha : R.InRect a) : {b | R.Related a b}.Finite := by
  refine (((finite_singleton a).insert (R.turnPt a)).union ((finite_shortJoined (R := R) a).union
    ((finite_longJoined (R := R) a).union
      (finite_iUnion fun c => finite_atCorner (R := R) c)))).subset ?_
  intro b hb
  rcases (R.related_iff ha).1 hb with (h | h) | h | h | ⟨c, c', -, h, -⟩
  · exact Or.inl (Or.inr h)
  · exact Or.inl (Or.inl h)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (mem_iUnion.2 ⟨c', h⟩)))

theorem continuous_turnPt : Continuous R.turnPt := by
  unfold turnPt
  exact ((continuous_of_discreteTopology (f := G.τ)).comp continuous_fst).prodMk
    ((((continuous_of_discreteTopology (f := R.len)).comp continuous_fst).sub
      (continuous_fst.comp continuous_snd)).prodMk
      (((continuous_of_discreteTopology (f := R.wid)).comp continuous_fst).sub
        (continuous_snd.comp continuous_snd)))

/-- The pairs joined by one fold form a closed set. -/
theorem isClosed_foldJoined {π : Equiv.Perm G.Dart} {ℓ : G.Dart → ℝ} (c : Contour π ℓ)
    (hℓ : ∀ d, 0 < ℓ d) (s : G.Dart × ℝ → RectPoint G) (hs : Continuous s) :
    IsClosed {ab : RectPoint G × RectPoint G | ∃ p q : G.Dart × ℝ, p.2 ∈ Icc 0 (ℓ p.1) ∧
      q.2 ∈ Icc 0 (ℓ q.1) ∧ c.Rel p q ∧ R.SamePoint (s p) ab.1 ∧ R.SamePoint (s q) ab.2} := by
  set K : G.Dart → G.Dart → Set (ℝ × ℝ) := fun d e =>
    {x | x.1 ∈ Icc 0 (ℓ d) ∧ x.2 ∈ Icc 0 (ℓ e) ∧ c.Rel (d, x.1) (e, x.2)}
  set F : Set (RectPoint G → RectPoint G) := {id, R.turnPt}
  have hF : ∀ f ∈ F, Continuous f := by
    rintro f (rfl | rfl)
    exacts [continuous_id, R.continuous_turnPt]
  have key : {ab : RectPoint G × RectPoint G | ∃ p q : G.Dart × ℝ, p.2 ∈ Icc 0 (ℓ p.1) ∧
      q.2 ∈ Icc 0 (ℓ q.1) ∧ c.Rel p q ∧ R.SamePoint (s p) ab.1 ∧ R.SamePoint (s q) ab.2} =
      ⋃ de : G.Dart × G.Dart, ⋃ f ∈ F, ⋃ h ∈ F,
        (fun x : ℝ × ℝ => (f (s (de.1, x.1)), h (s (de.2, x.2)))) '' K de.1 de.2 := by
    ext ⟨a, b⟩
    simp only [mem_iUnion, mem_image, mem_ofPred_eq, exists_prop]
    constructor
    · rintro ⟨⟨d, t⟩, ⟨e, u⟩, hp, hq, hpq, hpa, hqb⟩
      have pick : ∀ {z w : RectPoint G}, R.SamePoint z w → ∃ f ∈ F, f z = w := fun h =>
        h.elim (fun e => ⟨id, Or.inl rfl, e.symm⟩) fun e => ⟨R.turnPt, Or.inr rfl, e.symm⟩
      obtain ⟨f, hf, hfa⟩ := pick hpa
      obtain ⟨h, hh, hhb⟩ := pick hqb
      exact ⟨(d, e), f, hf, h, hh, (t, u), ⟨hp, hq, hpq⟩, Prod.ext hfa hhb⟩
    · rintro ⟨⟨d, e⟩, f, hf, h, hh, ⟨t, u⟩, ⟨hp, hq, hpq⟩, heq⟩
      obtain ⟨heq₁, heq₂⟩ := Prod.mk.inj heq
      have mk : ∀ {f : RectPoint G → RectPoint G}, f ∈ F → ∀ z, R.SamePoint z (f z) := by
        rintro f (rfl | rfl) z
        exacts [Or.inl rfl, Or.inr rfl]
      exact ⟨(d, t), (e, u), hp, hq, hpq, heq₁ ▸ mk hf _, heq₂ ▸ mk hh _⟩
  rw [key]
  have hFfin : F.Finite := (finite_singleton _).insert _
  refine isClosed_iUnion_of_finite fun de => hFfin.isClosed_biUnion fun f hf =>
    hFfin.isClosed_biUnion fun h hh => (IsCompact.image ?_ ?_).isClosed
  · exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
      (c.isClosed_setOfPred_rel hℓ _ _) fun x hx => ⟨hx.1, hx.2.1⟩
  · exact ((hF f hf).comp (hs.comp (Continuous.prodMk_right _ |>.comp continuous_fst))).prodMk
      ((hF h hh).comp (hs.comp (Continuous.prodMk_right _ |>.comp continuous_snd)))

/-- The identifications form a closed relation. -/
theorem isClosed_joined : IsClosed {ab : RectPoint G × RectPoint G | R.Joined ab.1 ab.2} := by
  have h1 : IsClosed {ab : RectPoint G × RectPoint G | R.SamePoint ab.1 ab.2} :=
    (isClosed_eq continuous_snd continuous_fst).union
      (isClosed_eq continuous_snd (R.continuous_turnPt.comp continuous_fst))
  have h2 : IsClosed {ab : RectPoint G × RectPoint G | R.ShortJoined ab.1 ab.2} :=
    R.isClosed_foldJoined R.cross R.wid_pos shortPt (by unfold shortPt; fun_prop)
  have h3 : IsClosed {ab : RectPoint G × RectPoint G | R.LongJoined ab.1 ab.2} :=
    R.isClosed_foldJoined R.along R.len_pos longPt (by unfold longPt; fun_prop)
  have h4 : {ab : RectPoint G × RectPoint G | R.Linked ab.1 ab.2}.Finite := by
    refine (finite_iUnion fun cd : G.Dart × G.Dart =>
      (finite_atCorner (R := R) cd.1).prod (finite_atCorner (R := R) cd.2)).subset ?_
    rintro ab ⟨c, c', hc, hc', -⟩
    exact mem_iUnion.2 ⟨(c, c'), hc, hc'⟩
  exact h1.union (h2.union (h3.union h4.isClosed))

theorem isClosed_related :
    IsClosed {pq : R.shape.Point × R.shape.Point | R.gluedSetoid pq.1 pq.2} := by
  have hc : Continuous fun p : R.shape.Point => unzee p.1 := by
    unfold unzee
    fun_prop
  have key : {pq : R.shape.Point × R.shape.Point | R.gluedSetoid pq.1 pq.2} =
      (fun pq => (unzee pq.1.1, unzee pq.2.1)) ⁻¹'
        {ab : RectPoint G × RectPoint G | R.Joined ab.1 ab.2} := by
    ext pq
    exact R.related_iff (R.inRect_unzee.2 pq.1.2)
  rw [key]
  exact R.isClosed_joined.preimage ((hc.comp continuous_fst).prodMk (hc.comp continuous_snd))

end Folding

end FatMap

end FatGraph

end Surface

end
