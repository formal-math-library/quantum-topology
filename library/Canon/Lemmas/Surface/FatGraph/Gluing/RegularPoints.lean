/-
Points of the rectangles away from the punctures, and the segments between them.
-/
import Canon.Lemmas.Surface.FatGraph.Gluing.ContourLone
import Canon.Lemmas.Surface.FatGraph.Gluing.GluedPunctures
import Canon.Lemmas.Surface.FatGraph.Gluing.Place
import Canon.Lemmas.Surface.FatGraph.WalkPath
import Canon.Lemmas.Topology.PathSameClass

/-!
# Regular points

An inner point of a short side is regular when its height is not `0` and no height of a corner.
It is no puncture of the glued surface, nor is an inner point of a rectangle, and inner points
with one regular point form a convex set, in which paths with equal ends are homotopic.

These are auxiliary definitions for the proof of the classification of mapping classes; none of
them is a notion of a source.

## Main definitions

* `Surface.FatGraph.FatMap.Folding.IsRegular`, `levels`: regular points.
* `Surface.FatGraph.FatMap.Folding.chamber`, `chamberMap`: a rectangle with two side points.

## Main results

* `Surface.FatGraph.FatMap.Folding.spot_shortPt_notMem`, `spot_inner_notMem`.
* `Surface.FatGraph.FatMap.Folding.exists_regular`: all but finitely many points are regular.
-/

noncomputable section

open Set Filter
open scoped Topology Classical

namespace Surface

namespace FatGraph

namespace FatMap

namespace Folding

open Rectangles

variable {G : FatGraph} {g : FatMap G G} (R : g.Folding)

/-- The heights which regular points avoid. -/
def levels : Set ℝ :=
  insert 0 (range fun d => R.cross.height d 0)

theorem finite_levels : R.levels.Finite :=
  (finite_range _).insert 0

/-- An inner point of a short side, at none of the heights of the corners and not at `0`. -/
def IsRegular (a : G.Dart × ℝ) : Prop :=
  a.2 ∈ Ioo 0 (R.wid a.1) ∧ R.cross.height a.1 a.2 ∉ R.levels

variable {R}

theorem IsRegular.mem_Icc {a : G.Dart × ℝ} (h : R.IsRegular a) : a.2 ∈ Icc 0 (R.wid a.1) :=
  Ioo_subset_Icc_self h.1

theorem IsRegular.inRect {a : G.Dart × ℝ} (h : R.IsRegular a) : R.InRect (shortPt a) :=
  Rectangles.inRect_shortPt h.mem_Icc

theorem IsRegular.height_ne_zero {a : G.Dart × ℝ} (h : R.IsRegular a) :
    R.cross.height a.1 a.2 ≠ 0 := fun e => h.2 (e ▸ mem_insert _ _)

variable (R)

/-- All but finitely many points of a short side are regular, also at given other heights. -/
theorem exists_regular (e : G.Dart) {B : Set ℝ} (hB : B.Finite) :
    ∃ y, R.IsRegular (e, y) ∧ y ∉ B := by
  have hfin : ((⋃ h ∈ R.levels, {y ∈ Icc (0 : ℝ) (R.wid e) | R.cross.height e y = h}) ∪ B).Finite :=
    (R.finite_levels.biUnion fun h _ => (R.cross.line R.wid_pos e).finite_level h 0 (R.wid e)).union
      hB
  obtain ⟨y, hy, hy'⟩ := (Ioo_infinite (R.wid_pos e)).exists_notMem_finite hfin
  exact ⟨y, ⟨hy, fun h => hy' (.inl (mem_iUnion₂.2 ⟨_, h, Ioo_subset_Icc_self hy, rfl⟩))⟩,
    fun h => hy' (.inr h)⟩

/-- A regular point is no puncture. -/
theorem spot_shortPt_notMem {a : G.Dart × ℝ} (ha : R.IsRegular a) :
    R.spot (shortPt a) ∉ R.punctures := by
  rintro ⟨p, hp, hpun⟩
  rw [R.spot_of_inRect ha.inRect] at hp
  have hrel := R.gluedSetoid_iff.1 (R.panels.pt_eq_pt.1 hp.symm)
  rw [R.unzee_point] at hrel
  -- its fold has none of the levels
  have hno : ∀ c : G.Dart, ∀ b : G.Dart × ℝ, b.2 ∈ Icc 0 (R.wid b.1) → R.cross.Rel a b →
      R.cross.Rel b (c, 0) → False := fun c b hb h1 h2 => ha.2 (mem_insert_of_mem _ ⟨c,
    (Contour.height_eq_of_rel (R.cross.rel_trans R.wid_pos ha.mem_Icc hb
      (show (0 : ℝ) ∈ Icc 0 (R.wid c) from ⟨le_rfl, (R.wid_pos c).le⟩) h1 h2))⟩)
  have hrefl := R.cross.rel_refl R.wid_pos ha.mem_Icc
  have hlong : ∀ b : G.Dart × ℝ, ¬ R.SamePoint (longPt b) (shortPt a) := fun b h => by
    obtain ⟨c, hc, -⟩ := exists_corner (R := R.toRectangles) (p := a) (Or.inl rfl) h
    exact hno c a ha.mem_Icc hrefl hc
  have hshort : ∀ b, R.ShortJoined (shortPt a) b → R.IsPuncture b → False := by
    rintro b ⟨p', q, -, hq, hpq, h1, h2⟩ hb
    obtain rfl := shortPt_unique h1 (Or.inl rfl : R.SamePoint (shortPt a) _)
    rcases hb with ⟨c, -, -, rfl⟩ | ⟨c, -, -, h0, rfl⟩
    · obtain ⟨k, hk, -⟩ := exists_corner h2 (Or.inl rfl : R.SamePoint (longPt c) _)
      exact hno k q hq hpq hk
    · obtain rfl := shortPt_unique h2 (Or.inl rfl : R.SamePoint (shortPt c) _)
      exact ha.height_ne_zero ((Contour.height_eq_of_rel hpq).symm.trans h0)
  rcases (R.related_iff ha.inRect).1 hrel with h | h | ⟨p', -, -, -, -, h1, -⟩ |
    ⟨c, -, hc, -, -⟩
  · exact hshort _ ((SamePoint.shortJoined ha.mem_Icc
      (Or.inl rfl : R.SamePoint (shortPt a) (shortPt a))).congr_right h) hpun
  · exact hshort _ h hpun
  · exact hlong p' h1
  · rcases hc with ⟨p', q, -, -, hpq, h1, h2⟩ | ⟨p', -, -, -, -, h1, -⟩
    · obtain rfl := shortPt_unique h1 (Or.inl rfl : R.SamePoint (shortPt a) _)
      obtain rfl := shortPt_unique h2 (Or.inl rfl : R.SamePoint (shortPt (c, 0)) _)
      exact hno c p' ha.mem_Icc hrefl hpq
    · exact hlong p' h1

/-- An inner point of a rectangle is no puncture. -/
theorem spot_inner_notMem {d : G.Dart} {x y : ℝ} (hx : x ∈ Ioo 0 (R.len d))
    (hy : y ∈ Ioo 0 (R.wid d)) : R.spot (d, x, y) ∉ R.punctures := by
  rintro ⟨p, hp, hpun⟩
  rw [R.spot_of_inRect (p := (d, x, y)) ⟨Ioo_subset_Icc_self hx, Ioo_subset_Icc_self hy⟩] at hp
  have hrel := R.gluedSetoid_iff.1 (R.panels.pt_eq_pt.1 hp.symm)
  erw [R.unzee_point] at hrel
  have hs := R.samePoint_of_interior (a := (d, x, y)) hx hy hrel
  rcases hpun with ⟨b, -, -, e⟩ | ⟨b, -, -, -, e⟩ <;> rw [e] at hs <;> rcases hs with h | h <;>
    simp only [longPt, shortPt, turnPt, Prod.ext_iff] at h
  · linarith [hy.1, h.2.2]
  · linarith [hy.2, h.2.2]
  · linarith [hx.1, h.2.1]
  · linarith [hx.2, h.2.1]

/-! ### Chambers -/

/-- The points of the rectangle of `e` inside and the two regular points named by `S`, one on
each short side at most. -/
def chamber (e : G.Dart) (S : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  Ioo 0 (R.len e) ×ˢ Ioo 0 (R.wid e) ∪
    {p ∈ S | p.1 = 0 ∧ R.IsRegular (e, p.2) ∨
      p.1 = R.len e ∧ R.IsRegular (G.τ e, R.wid e - p.2)}

variable {R}

theorem chamber_inRect {e : G.Dart} {S : Set (ℝ × ℝ)} {p : ℝ × ℝ} (hp : p ∈ R.chamber e S) :
    R.InRect (e, p.1, p.2) := by
  rcases hp with ⟨h1, h2⟩ | ⟨-, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · exact ⟨Ioo_subset_Icc_self h1, Ioo_subset_Icc_self h2⟩
  · exact ⟨by rw [h1]; exact ⟨le_rfl, (R.len_pos e).le⟩, h2.mem_Icc⟩
  · have h3 := h2.mem_Icc
    simp only [R.isLength_wid.2] at h3
    exact ⟨by rw [h1]; exact ⟨(R.len_pos e).le, le_rfl⟩, by linarith [h3.2], by linarith [h3.1]⟩

theorem chamber_notMem {e : G.Dart} {S : Set (ℝ × ℝ)} {p : ℝ × ℝ} (hp : p ∈ R.chamber e S) :
    R.spot (e, p.1, p.2) ∈ R.puncturesᶜ := by
  rcases hp with ⟨h1, h2⟩ | ⟨-, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · exact R.spot_inner_notMem h1 h2
  · rw [h1]
    exact R.spot_shortPt_notMem h2
  · have hin : R.InRect (e, p.1, p.2) := by
      have h3 := h2.mem_Icc
      simp only [R.isLength_wid.2] at h3
      exact ⟨by rw [h1]; exact ⟨(R.len_pos e).le, le_rfl⟩, by linarith [h3.2], by linarith [h3.1]⟩
    rw [← R.spot_turn hin]
    simp only [turnPt, h1, sub_self]
    exact R.spot_shortPt_notMem h2

/-- A chamber is convex. -/
theorem convex_chamber (e : G.Dart) {S : Set (ℝ × ℝ)} (hS : InjOn Prod.fst S) :
    Convex ℝ (R.chamber e S) := by
  have hpos := R.len_pos e
  intro p hp q hq a b ha hb hab
  rcases eq_or_ne p q with rfl | hne
  · rwa [Convex.combo_self hab]
  rcases ha.eq_or_lt with rfl | ha
  · rw [zero_add] at hab
    simpa [hab] using hq
  rcases hb.eq_or_lt with rfl | hb
  · rw [add_zero] at hab
    simpa [hab] using hp
  refine Or.inl ?_
  have box : ∀ {p : ℝ × ℝ}, p ∈ R.chamber e S →
      p.1 ∈ Icc 0 (R.len e) ∧ p.2 ∈ Ioo 0 (R.wid e) := fun {p} hp => by
    refine ⟨(chamber_inRect hp).1, ?_⟩
    rcases hp with ⟨-, h⟩ | ⟨-, ⟨-, h⟩ | ⟨-, h⟩⟩
    · exact h
    · exact h.1
    · have h1 := h.1
      simp only [R.isLength_wid.2, mem_Ioo] at h1
      exact ⟨by linarith [h1.2], by linarith [h1.1]⟩
  obtain ⟨hp1, hp2⟩ := box hp
  obtain ⟨hq1, hq2⟩ := box hq
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul, mem_prod]
  refine ⟨?_, convex_Ioo _ _ hp2 hq2 ha.le hb.le hab⟩
  have hsame : p.1 = q.1 → p.1 ∈ Ioo 0 (R.len e) := fun h => by
    rcases hp with ⟨h1, -⟩ | ⟨h1, h1'⟩
    · exact h1
    · rcases hq with ⟨h2, -⟩ | ⟨h2, -⟩
      · exact h ▸ h2
      · exact absurd (hS h1 h2 h) hne
  rcases eq_or_ne p.1 q.1 with h | h
  · rw [← h, show a * p.1 + b * p.1 = p.1 by rw [← add_mul, hab, one_mul]]
    exact hsame h
  · rcases h.lt_or_gt with h | h
    · constructor <;> nlinarith [hp1.1, hq1.2, mul_lt_mul_of_pos_left h ha,
        mul_lt_mul_of_pos_left h hb]
    · constructor <;> nlinarith [hq1.1, hp1.2, mul_lt_mul_of_pos_left h ha,
        mul_lt_mul_of_pos_left h hb]

variable (R)

/-- A chamber in the surface off the punctures. -/
def chamberMap (e : G.Dart) (S : Set (ℝ × ℝ)) : C(R.chamber e S, ↥(R.puncturesᶜ)) where
  toFun p := ⟨R.spot (e, p.1.1, p.1.2), chamber_notMem p.2⟩
  continuous_toFun := (R.continuousOn_spot.comp_continuous
    (continuous_const.prodMk continuous_subtype_val) fun p => chamber_inRect p.2).subtype_mk _

/-- The segment between two points of a chamber. -/
def chamberSegment {e : G.Dart} {S : Set (ℝ × ℝ)} (hS : InjOn Prod.fst S)
    (p q : R.chamber e S) : Path p q where
  toFun t := ⟨AffineMap.lineMap p.1 q.1 (t : ℝ),
    (convex_chamber e hS).lineMap_mem p.2 q.2 t.2⟩
  continuous_toFun := (AffineMap.lineMap_continuous.comp continuous_subtype_val).subtype_mk _
  source' := by simp
  target' := by simp

/-- Paths in a chamber with the same ends have the same class. -/
theorem sameClass_chamber (e : G.Dart) {S : Set (ℝ × ℝ)} (hS : InjOn Prod.fst S)
    {p q : R.chamber e S} (γ δ : Path p q) {x y x' y' : ↥(R.puncturesᶜ)} {γ' : Path x y}
    {δ' : Path x' y'} (hγ : ∀ t, γ' t = R.chamberMap e S (γ t))
    (hδ : ∀ t, δ' t = R.chamberMap e S (δ t)) : γ'.SameClass δ' := by
  have : ContractibleSpace (R.chamber e S) :=
    (convex_chamber e hS).contractibleSpace ⟨p.1, p.2⟩
  exact Path.sameClass_of_factor (R.chamberMap e S) γ δ hγ hδ

end Folding

end FatMap

end FatGraph

end Surface

end
