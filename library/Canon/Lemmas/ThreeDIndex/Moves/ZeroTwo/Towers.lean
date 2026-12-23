/-
The columns of the pillow of a 0–2 move continued into an old tetrahedron.
-/
import Canon.Lemmas.ThreeDIndex.Moves.ZeroTwo.Columns
import Canon.Lemmas.ThreeDIndex.Moves.ZeroTwo.Pillow

/-!
# Columns of the pillow continued into an old tetrahedron

Along each of the two faces that a 0–2 move opens, the first tetrahedron of the pillow is glued to
an old tetrahedron, and the columns of the pillow over this face are continued by segments of the
old tetrahedron.  These towers are disjoint inside, and their inner points form an open set,
whatever the other gluings.

## Main definitions

* `SpineCalculus.Pillow.tower`: the point at a height of the tower over a place.

## Main results

* `SpineCalculus.Pillow.continuous_tower`, `SpineCalculus.Pillow.tower_injective`,
  `SpineCalculus.Pillow.isOpen_image_tower`: the towers are a chart of the space.
-/

noncomputable section

open Set Topology TuraevViro TuraevViro.GluedTetrahedra
open scoped unitInterval

namespace SpineCalculus.Pillow

/-- The distance of `w` from `1 / 2` on the side of the face `i`. -/
def tilt (i : Fin 2) (w : ℝ) : ℝ :=
  if i = 0 then 1 / 2 - w else w - 1 / 2

/-- The lower end of a segment lies on the side at the edge `01` towards which it is tilted. -/
theorem colPoint_cavityApex {z w s : ℝ} (i : Fin 2) (hb : bot w ≤ s) (h1 : s ≤ 1) :
    colPoint z w s (cavityApex i) = 0 ↔ s = bot w ∧ 0 ≤ tilt i w := by
  fin_cases i
  · exact (colPoint_three hb h1).trans (and_congr_right fun _ => by simp [tilt])
  · exact (colPoint_two hb h1).trans (and_congr_right fun _ => by simp [tilt])

/-- A segment is not tilted to both sides. -/
theorem eq_of_tilt {i j : Fin 2} {w : ℝ} (hi : 0 < tilt i w) (hj : 0 ≤ tilt j w) : j = i := by
  fin_cases i <;> fin_cases j <;> simp_all [tilt] <;> linarith

theorem continuous_tilt (i : Fin 2) : Continuous (tilt i) := by
  unfold tilt
  split_ifs <;> fun_prop

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M'] {T : GluedTetrahedra M}
  {T' : GluedTetrahedra M'}

/-- A property of points that is kept across every side is shared by glued points. -/
theorem of_gluedPoint_eq (hI : ∀ t a, T.ideal t a) {P : T.Tet → IdealPiece → Prop}
    (hP : ∀ t x a, x.1 a = 0 → P t x →
      P (T.neighbourSide t a).1 (permPoint (T.gluingPerm t a) x)) {t u : T.Tet} {x y : IdealPiece}
    (h : gluedPoint T t x = gluedPoint T u y) (hx : P t x) : P u y := by
  let Q : (Σ t : T.Tet, TuraevViro.truncatedTetrahedron (T.ideal t)) → Prop := fun p =>
    P p.1 ⟨p.2.1, p.2.2.1, fun a _ => p.2.2.2 a (hI p.1 a)⟩
  have key : ∀ p q, Relation.EqvGen (GlueStep T.side T.perm T.ideal) p q → (Q p ↔ Q q) := by
    intro p q h
    induction h with
    | rel p q h =>
      obtain ⟨t, x⟩ := p
      obtain ⟨u, y⟩ := q
      obtain ⟨f, h1, h2, h3, h4⟩ := h
      dsimp only at h1 h2 h3 h4
      subst h1 h3
      have hy : (y.1 : Fin 4 → ℝ) (T.side (f, true)).2 = 0 := by
        rw [h4, ← T.perm_apex, Function.comp_apply, Equiv.symm_apply_apply, h2]
      constructor
      · intro hx
        have := hP _ _ _ h2 hx
        rw [neighbourSide_side_false, gluingPerm_side_false] at this
        convert this using 1
        exact Subtype.ext h4
      · intro hy'
        have := hP _ _ _ hy hy'
        rw [neighbourSide_side_true, gluingPerm_side_true] at this
        convert this using 1
        refine Subtype.ext (funext fun a => ?_)
        show x.1 a = y.1 ((T.perm f).symm.symm a)
        rw [h4]
        simp
    | refl => rfl
    | symm _ _ _ h => exact h.symm
    | trans _ _ _ _ _ h1 h2 => exact h1.trans h2
  exact (key _ _ (Quot.eqvGen_exact h)).1 hx

/-- The places and the height of a point of a segment. -/
theorem place_piece {z w s : ℝ} (hb : (z, w) ∈ base) (h0 : bot w ≤ s) (h1 : s ≤ top z) :
    placeZ (piece z w s).1 = z ∧ placeW (piece z w s).1 = w ∧ height (piece z w s).1 = s := by
  rw [piece_val hb.1 hb.2.1 h0 h1]
  exact place_colPoint ((bot_nonneg w).trans h0) (h1.trans (top_le_one z))

/-- The point of a segment depends continuously on its places and height. -/
theorem continuous_piece {X : Type*} [TopologicalSpace X] {z w s : X → ℝ} (hz : Continuous z)
    (hw : Continuous w) (hs : Continuous s) (h : ∀ x, z x ∈ Icc (0 : ℝ) 1 ∧ w x ∈ Icc (0 : ℝ) 1 ∧
      bot (w x) ≤ s x ∧ s x ≤ top (z x)) : Continuous fun x => piece (z x) (w x) (s x) := by
  refine continuous_induced_rng.2 (Continuous.congr (f := fun x => colPoint (z x) (w x) (s x)) ?_
    fun x => (piece_val (h x).1 (h x).2.1 (h x).2.2.1 (h x).2.2.2).symm)
  refine continuous_pi fun a => ?_
  fin_cases a <;>
    simp only [colPoint, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;> fun_prop

/-- Renaming the vertices is continuous. -/
theorem continuous_permPoint (g : Equiv.Perm (Fin 4)) : Continuous (permPoint g) :=
  continuous_induced_rng.2 (continuous_pi fun a =>
    (continuous_apply (g.symm a)).comp continuous_subtype_val)

variable (m : ZeroTwoMove T T')

/-- The point with given coordinates at the names of the old tetrahedron to which the first
tetrahedron of the pillow is glued along the face `i`. -/
def outerPoint (i : Fin 2) (x : IdealPiece) : GluedSpace T'.side T'.perm T'.ideal :=
  gluedPoint T' (m.keep (m.outerSide i).1).1 (permPoint (m.outerMap i) x)

/-- The places of the segments tilted towards the face `i`. -/
def half (i : Fin 2) : Set (ℝ × ℝ) :=
  {b | b ∈ base ∧ 0 ≤ tilt i b.2}

instance (i : Fin 2) : CompactSpace (half i) := by
  refine isCompact_iff_compactSpace.1 (((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))).of_isClosed_subset ?_ fun b hb => ⟨hb.1.1, hb.1.2.1⟩)
  refine ((isClosed_Icc.preimage continuous_fst).inter
    ((isClosed_Icc.preimage continuous_snd).inter ?_)).inter ?_
  · exact isClosed_le continuous_const
      ((continuous_top.comp continuous_fst).sub (continuous_bot.comp continuous_snd))
  · exact isClosed_le continuous_const ((continuous_tilt i).comp continuous_snd)

/-- The column of the pillow over a place, continued along the segment of the old tetrahedron at the
face `i`; the whole has the height `1`. -/
def tower (i : Fin 2) (p : half i × I) : GluedSpace T'.side T'.perm T'.ideal :=
  if 3 * (p.2 : ℝ) ≤ 2 then column m p.1.1.1 p.1.1.2 (3 * p.2 * len p.1.1.1 p.1.1.2) else
    outerPoint m i (piece p.1.1.1 p.1.1.2 (bot p.1.1.2 + (3 * p.2 - 2) * len p.1.1.1 p.1.1.2))

variable {m} {i : Fin 2}

/-- The lowest third of a tower lies in the second tetrahedron of the pillow. -/
theorem tower_of_le {b : half i} {h : I} (hh : 3 * (h : ℝ) ≤ 1) :
    tower m i (b, h) =
      pillowPoint m 1 (piece b.1.1 b.1.2 (bot b.1.2 + 3 * h * len b.1.1 b.1.2)) := by
  have hl : 0 ≤ len b.1.1 b.1.2 := b.2.1.2.2
  rw [tower, if_pos (by linarith), column, if_pos]
  exact mul_le_of_le_one_left hl hh

/-- The middle third of a tower lies in the first tetrahedron of the pillow. -/
theorem tower_of_mem {b : half i} {h : I} (h1 : 1 ≤ 3 * (h : ℝ)) (h2 : 3 * (h : ℝ) ≤ 2) :
    tower m i (b, h) =
      pillowPoint m 0 (piece b.1.1 b.1.2 (top b.1.1 - (3 * h - 1) * len b.1.1 b.1.2)) := by
  have hl : 0 ≤ len b.1.1 b.1.2 := b.2.1.2.2
  rw [tower, if_pos h2, column_of_ge m b.2.1 (le_mul_of_one_le_left hl h1)]
  congr 2
  unfold len
  ring

/-- The highest third of a tower lies in the old tetrahedron. -/
theorem tower_of_ge {b : half i} {h : I} (hh : 2 ≤ 3 * (h : ℝ)) :
    tower m i (b, h) =
      outerPoint m i (piece b.1.1 b.1.2 (bot b.1.2 + (3 * h - 2) * len b.1.1 b.1.2)) := by
  obtain hh | hh := hh.eq_or_lt
  · have hl : bot b.1.2 ≤ top b.1.1 := sub_nonneg.1 b.2.1.2.2
    rw [tower_of_mem (by linarith) hh.ge, ← hh, sub_self, zero_mul, add_zero,
      show top b.1.1 - (2 - 1) * len b.1.1 b.1.2 = bot b.1.2 by unfold len; ring]
    refine pillowPoint_first m i ?_
    rw [piece_val b.2.1.1 b.2.1.2.1 le_rfl hl]
    exact (colPoint_cavityApex i le_rfl (hl.trans (top_le_one _))).2 ⟨rfl, b.2.2⟩
  · rw [tower, if_neg (not_le.2 hh)]

/-- Heights between the ends of a segment. -/
theorem mem_segment {b : ℝ × ℝ} (hb : b ∈ base) {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    (bot b.2 ≤ bot b.2 + c * len b.1 b.2 ∧ bot b.2 + c * len b.1 b.2 ≤ top b.1) ∧
      bot b.2 ≤ top b.1 - c * len b.1 b.2 ∧ top b.1 - c * len b.1 b.2 ≤ top b.1 := by
  have hl : 0 ≤ len b.1 b.2 := hb.2.2
  have h2 := mul_nonneg h0 hl
  have h3 := mul_le_of_le_one_left hl h1
  have h4 : len b.1 b.2 = top b.1 - bot b.2 := rfl
  constructor <;> constructor <;> linarith

/-- The towers form a continuous map. -/
theorem continuous_tower : Continuous (tower m i) := by
  have e : tower m i = fun p : half i × I => if 3 * (p.2 : ℝ) ≤ 1 then
      pillowPoint m 1 (piece p.1.1.1 p.1.1.2
        (bot p.1.1.2 + min (3 * (p.2 : ℝ)) 1 * len p.1.1.1 p.1.1.2)) else
      if 3 * (p.2 : ℝ) ≤ 2 then pillowPoint m 0 (piece p.1.1.1 p.1.1.2
        (top p.1.1.1 - max 0 (min (3 * (p.2 : ℝ) - 1) 1) * len p.1.1.1 p.1.1.2)) else
      outerPoint m i (piece p.1.1.1 p.1.1.2
        (bot p.1.1.2 + max 0 (3 * (p.2 : ℝ) - 2) * len p.1.1.1 p.1.1.2)) := by
    funext ⟨b, h⟩
    dsimp only
    split_ifs with h1 h2
    · rw [tower_of_le h1, min_eq_left h1]
    · push Not at h1
      rw [tower_of_mem h1.le h2, min_eq_left (by linarith), max_eq_right (by linarith)]
    · push Not at h2
      rw [tower_of_ge h2.le, max_eq_right (by linarith)]
  have hz : Continuous fun p : half i × I => p.1.1.1 := by fun_prop
  have hw : Continuous fun p : half i × I => p.1.1.2 := by fun_prop
  have hb : Continuous fun p : half i × I => bot p.1.1.2 := continuous_bot.comp hw
  have ht : Continuous fun p : half i × I => top p.1.1.1 := continuous_top.comp hz
  have hl : Continuous fun p : half i × I => len p.1.1.1 p.1.1.2 := ht.sub hb
  have hh : Continuous fun p : half i × I => (p.2 : ℝ) := by fun_prop
  have hc : ∀ p : half i × I, 0 ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 1 := fun p => p.2.2
  have hp : ∀ j, Continuous (pillowPoint m j) := fun j =>
    (continuous_gluedPoint T' _).comp (continuous_permPoint _)
  have ho : Continuous (outerPoint m i) :=
    (continuous_gluedPoint T' _).comp (continuous_permPoint _)
  rw [e]
  refine Continuous.if_le ((hp 1).comp (continuous_piece hz hw (by fun_prop) fun p => ?_))
    (Continuous.if_le ((hp 0).comp (continuous_piece hz hw (by fun_prop) fun p => ?_))
      (ho.comp (continuous_piece hz hw (by fun_prop) fun p => ?_)) (by fun_prop) continuous_const
      fun p h => ?_) (by fun_prop) continuous_const fun p h => ?_
  · exact ⟨p.1.2.1.1, p.1.2.1.2.1, (mem_segment p.1.2.1 (le_min (by linarith [hc p]) zero_le_one)
      (min_le_right _ _)).1⟩
  · exact ⟨p.1.2.1.1, p.1.2.1.2.1, (mem_segment p.1.2.1 (le_max_left _ _)
      (max_le zero_le_one (min_le_right _ _))).2⟩
  · exact ⟨p.1.2.1.1, p.1.2.1.2.1, (mem_segment p.1.2.1 (le_max_left _ _)
      (max_le zero_le_one (by linarith [hc p]))).1⟩
  · have h1 := tower_of_mem (m := m) (b := p.1) (h := p.2) (by linarith) h.le
    have h2 := tower_of_ge (m := m) (b := p.1) (h := p.2) h.ge
    rw [min_eq_left (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
    exact h1.symm.trans h2
  · have h1 := tower_of_le (m := m) (b := p.1) (h := p.2) h.le
    have h2 := tower_of_mem (m := m) (b := p.1) (h := p.2) h.ge (by linarith)
    rw [if_pos (by linarith), min_eq_left h.le, min_eq_left (by linarith),
      max_eq_right (by linarith)]
    exact h1.symm.trans h2

/-- The places of the segments that are tilted towards the face `i` and are not single points. -/
def openHalf (i : Fin 2) : Set (half i) :=
  {b | 0 < tilt i b.1.2 ∧ 0 < len b.1.1 b.1.2}

variable (m) in
/-- The point of a tetrahedron is the point at the height `h` of the tower over `b`. -/
def IsTowerPoint (b : half i) (h : I) (t : T'.Tet) (x : IdealPiece) : Prop :=
  (t = m.pillow 1 ∧ 3 * (h : ℝ) ≤ 1 ∧
      x = permPoint (m.label 1) (piece b.1.1 b.1.2 (bot b.1.2 + 3 * h * len b.1.1 b.1.2))) ∨
    (t = m.pillow 0 ∧ (1 ≤ 3 * (h : ℝ) ∧ 3 * (h : ℝ) ≤ 2) ∧
      x = permPoint (m.label 0) (piece b.1.1 b.1.2 (top b.1.1 - (3 * h - 1) * len b.1.1 b.1.2))) ∨
    (t = (m.keep (m.outerSide i).1).1 ∧ 2 ≤ 3 * (h : ℝ) ∧
      x = permPoint (m.outerMap i)
        (piece b.1.1 b.1.2 (bot b.1.2 + (3 * h - 2) * len b.1.1 b.1.2)))

/-- The vanishing coordinates of a point of a segment that is tilted towards the face `i`. -/
theorem piece_eq_zero {b : half i} (hb : b ∈ openHalf i) {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1)
    {o : Fin 4} (ho : (piece b.1.1 b.1.2 (bot b.1.2 + c * len b.1.1 b.1.2)).1 o = 0) :
    ((o = 0 ∨ o = 1) ∧ c = 1) ∨ (o = cavityApex i ∧ c = 0) := by
  obtain ⟨h2, h3⟩ := (mem_segment b.2.1 h0 h1).1
  have hl : 0 < len b.1.1 b.1.2 := hb.2
  have e : top b.1.1 = bot b.1.2 + len b.1.1 b.1.2 := by unfold len; ring
  rw [piece_val b.2.1.1 b.2.1.2.1 h2 h3] at ho
  obtain h | ⟨j, rfl⟩ := ZeroTwoMove.apex_cases o
  · have h4 := (colPoint_upper (w := b.1.2) ((bot_nonneg _).trans h2) h3).1
      (by obtain rfl | rfl := h; exacts [.inl ho, .inr ho])
    refine .inl ⟨h, ?_⟩
    rw [e] at h4
    nlinarith
  · obtain ⟨h4, h5⟩ := (colPoint_cavityApex j h2 (h3.trans (top_le_one _))).1 ho
    obtain rfl := eq_of_tilt hb.1 h5
    refine .inr ⟨rfl, ?_⟩
    nlinarith

/-- The points of the tetrahedra at one place of a tower are glued only to each other. -/
theorem IsTowerPoint.cross {b : half i} (hb : b ∈ openHalf i) {h : I} (h0 : 0 < h) (h1 : h < 1)
    (t : T'.Tet) (x : IdealPiece) (a : Fin 4) (ha : x.1 a = 0) (hx : IsTowerPoint m b h t x) :
    IsTowerPoint m b h (T'.neighbourSide t a).1 (permPoint (T'.gluingPerm t a) x) := by
  have h0' : (0 : ℝ) < h := h0
  have h1' : (h : ℝ) < 1 := h1
  have e : ∀ c, top b.1.1 - c * len b.1.1 b.1.2 = bot b.1.2 + (1 - c) * len b.1.1 b.1.2 :=
    fun c => by unfold len; ring
  obtain ⟨rfl, h2, rfl⟩ | ⟨rfl, ⟨h2, h3⟩, rfl⟩ | ⟨rfl, h2, rfl⟩ := hx
  · obtain ⟨o, rfl⟩ := (m.label 1).surjective a
    rw [permPoint_apply_apply] at ha
    obtain ⟨ho, h4⟩ | ⟨-, h4⟩ := piece_eq_zero hb (by linarith) h2 ha
    · obtain ⟨h5, h6⟩ := m.glue_pillow_inner 1 o ho
      rw [h5, h6, permPoint_permPoint, inv_mul_cancel_right]
      refine .inr (.inl ⟨rfl, ⟨h4.ge, by linarith⟩, ?_⟩)
      rw [e, h4, sub_self, sub_zero]
      rfl
    · linarith
  · obtain ⟨o, rfl⟩ := (m.label 0).surjective a
    rw [permPoint_apply_apply, e] at ha
    obtain ⟨ho, h4⟩ | ⟨rfl, h4⟩ := piece_eq_zero hb (by linarith) (by linarith) ha
    · obtain ⟨h5, h6⟩ := m.glue_pillow_inner 0 o ho
      rw [h5, h6, permPoint_permPoint, inv_mul_cancel_right]
      refine .inl ⟨rfl, by linarith, ?_⟩
      rw [e, h4, show 3 * (h : ℝ) = 1 by linarith]
      rfl
    · obtain ⟨h5, h6⟩ := m.glue_pillow_outer 0 i
      rw [h5, h6, permPoint_permPoint, inv_mul_cancel_right]
      refine .inr (.inr ⟨rfl, by linarith, ?_⟩)
      rw [e, h4, show 3 * (h : ℝ) = 2 by linarith, sub_self]
      rfl
  · obtain ⟨o, rfl⟩ := (m.outerMap i).surjective a
    rw [permPoint_apply_apply] at ha
    obtain ⟨-, h4⟩ | ⟨rfl, h4⟩ := piece_eq_zero hb (by linarith) (by linarith) ha
    · linarith
    · obtain ⟨h5, h6⟩ := m.glue_first i
      rw [m.outerMap_apex, h5, h6, permPoint_permPoint, inv_mul_cancel_right]
      refine .inr (.inl ⟨rfl, ⟨by linarith, by linarith⟩, ?_⟩)
      rw [e, h4, show 3 * (h : ℝ) = 2 by linarith]
      norm_num

/-- Every place of a tower is a point of a tetrahedron. -/
theorem exists_isTowerPoint (b : half i) (h : I) :
    ∃ t x, tower m i (b, h) = gluedPoint T' t x ∧ IsTowerPoint m b h t x := by
  by_cases h1 : 3 * (h : ℝ) ≤ 1
  · exact ⟨_, _, tower_of_le h1, .inl ⟨rfl, h1, rfl⟩⟩
  by_cases h2 : 3 * (h : ℝ) ≤ 2
  · have h3 := (not_le.1 h1).le
    exact ⟨_, _, tower_of_mem h3 h2, .inr (.inl ⟨rfl, ⟨h3, h2⟩, rfl⟩)⟩
  · have h3 := (not_le.1 h2).le
    exact ⟨_, _, tower_of_ge h3, .inr (.inr ⟨rfl, h3, rfl⟩)⟩

/-- Renaming the vertices is injective. -/
theorem permPoint_injective (g : Equiv.Perm (Fin 4)) : Function.Injective (permPoint g) :=
  fun x y h => by
    have := congrArg (permPoint g⁻¹) h
    rwa [permPoint_permPoint, permPoint_permPoint, inv_mul_cancel, permPoint_one,
      permPoint_one] at this

/-- A point of a segment tells the segment and its place in it. -/
theorem eq_of_piece_eq {b c : half i} (hb : b ∈ openHalf i) {r s : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1)
    (k0 : 0 ≤ s) (k1 : s ≤ 1) (h : piece c.1.1 c.1.2 (bot c.1.2 + s * len c.1.1 c.1.2) =
      piece b.1.1 b.1.2 (bot b.1.2 + r * len b.1.1 b.1.2)) : c = b ∧ s = r := by
  obtain ⟨e1, e2, e3⟩ := place_piece b.2.1 (mem_segment b.2.1 h0 h1).1.1
    (mem_segment b.2.1 h0 h1).1.2
  obtain ⟨f1, f2, f3⟩ := place_piece c.2.1 (mem_segment c.2.1 k0 k1).1.1
    (mem_segment c.2.1 k0 k1).1.2
  rw [h] at f1 f2 f3
  obtain rfl : c = b := Subtype.ext (Prod.ext (f1.symm.trans e1) (f2.symm.trans e2))
  refine ⟨rfl, ?_⟩
  have hl : 0 < len c.1.1 c.1.2 := hb.2
  have := f3.symm.trans e3
  nlinarith

/-- A point of a tetrahedron lies at one place only. -/
theorem IsTowerPoint.unique {b c : half i} (hb : b ∈ openHalf i) {h k : I} {t : T'.Tet}
    {x : IdealPiece} (hx : IsTowerPoint m b h t x) (hy : IsTowerPoint m c k t x) :
    (c, k) = (b, h) := by
  have hh := h.2
  have hk := k.2
  have e : ∀ (b : half i) (c : ℝ),
      top b.1.1 - c * len b.1.1 b.1.2 = bot b.1.2 + (1 - c) * len b.1.1 b.1.2 :=
    fun b c => by unfold len; ring
  have hkeep : ∀ j, m.pillow j ≠ (m.keep (m.outerSide i).1).1 := fun j h =>
    (m.keep (m.outerSide i).1).2 ⟨j, h⟩
  have h10 : m.pillow 1 ≠ m.pillow 0 := m.pillow_injective.ne (by decide)
  obtain ⟨rfl, h1, rfl⟩ | ⟨rfl, ⟨h1, h2⟩, rfl⟩ | ⟨rfl, h1, rfl⟩ := hx <;>
    obtain ⟨ht, k1, hx⟩ | ⟨ht, ⟨k1, k2⟩, hx⟩ | ⟨ht, k1, hx⟩ := hy
  · obtain ⟨rfl, h3⟩ := eq_of_piece_eq hb (by linarith [hh.1]) h1 (by linarith [hk.1]) k1
      (permPoint_injective _ hx.symm)
    exact Prod.ext rfl (Subtype.ext (by linarith))
  · exact absurd ht h10
  · exact absurd ht (hkeep 1)
  · exact absurd ht.symm h10
  · rw [e, e] at hx
    obtain ⟨rfl, h3⟩ := eq_of_piece_eq hb (by linarith) (by linarith) (by linarith) (by linarith)
      (permPoint_injective _ hx.symm)
    exact Prod.ext rfl (Subtype.ext (by linarith))
  · exact absurd ht (hkeep 0)
  · exact absurd ht.symm (hkeep 1)
  · exact absurd ht.symm (hkeep 0)
  · obtain ⟨rfl, h3⟩ := eq_of_piece_eq hb (by linarith) (by linarith [hh.2]) (by linarith)
      (by linarith [hk.2]) (permPoint_injective _ hx.symm)
    exact Prod.ext rfl (Subtype.ext (by linarith))

/-- The points glued to an inner place of a tower are the points of the tetrahedra there. -/
theorem isTowerPoint_of_eq (hI : ∀ t a, T'.ideal t a) {b : half i} (hb : b ∈ openHalf i) {h : I}
    (h0 : 0 < h) (h1 : h < 1) {t : T'.Tet} {x : IdealPiece}
    (e : gluedPoint T' t x = tower m i (b, h)) : IsTowerPoint m b h t x := by
  obtain ⟨u, y, h2, h3⟩ := exists_isTowerPoint (m := m) b h
  exact of_gluedPoint_eq hI (fun t x a ha => IsTowerPoint.cross hb h0 h1 t x a ha)
    (h2.symm.trans e.symm) h3

/-- The towers are disjoint inside. -/
theorem tower_injective (hI : ∀ t a, T'.ideal t a) {b : half i} (hb : b ∈ openHalf i) {h : I}
    (h0 : 0 < h) (h1 : h < 1) {q : half i × I} (e : tower m i q = tower m i (b, h)) :
    q = (b, h) := by
  obtain ⟨u, y, h2, h3⟩ := exists_isTowerPoint (m := m) q.1 q.2
  exact (isTowerPoint_of_eq hI hb h0 h1 (h2.symm.trans e)).unique hb h3

/-- The first place depends continuously on the point. -/
theorem continuous_placeZ : Continuous fun x : IdealPiece => placeZ x.1 := by
  have h : ∀ a, Continuous fun x : IdealPiece => x.1 a := fun a =>
    (continuous_apply a).comp continuous_subtype_val
  refine Continuous.div (continuous_const.sub (h 0)) ((continuous_const.sub (h 0)).sub (h 1))
    fun x => ?_
  linarith [sum_four' x, x.2.1.1 2, x.2.1.1 3]

/-- The second place depends continuously on the point. -/
theorem continuous_placeW : Continuous fun x : IdealPiece => placeW x.1 := by
  have h : ∀ a, Continuous fun x : IdealPiece => x.1 a := fun a =>
    (continuous_apply a).comp continuous_subtype_val
  refine Continuous.div (continuous_const.sub (h 2)) ((continuous_const.sub (h 2)).sub (h 3))
    fun x => ?_
  linarith [sum_four' x, x.2.1.1 0, x.2.1.1 1]

/-- The height depends continuously on the point. -/
theorem continuous_height : Continuous fun x : IdealPiece => height x.1 :=
  ((continuous_apply 2).comp continuous_subtype_val).add
    ((continuous_apply 3).comp continuous_subtype_val)

variable (m i) in
/-- The points of the tetrahedra inside the towers. -/
def IsInner (t : T'.Tet) (x : IdealPiece) : Prop :=
  (t = m.pillow 1 ∧ ∃ y, permPoint (m.label 1) y = x ∧ 0 < tilt i (placeW y.1) ∧
      bot (placeW y.1) < height y.1) ∨
    (t = m.pillow 0 ∧ ∃ y, permPoint (m.label 0) y = x ∧ 0 < tilt i (placeW y.1) ∧
      0 < len (placeZ y.1) (placeW y.1)) ∨
    (t = (m.keep (m.outerSide i).1).1 ∧ ∃ y, permPoint (m.outerMap i) y = x ∧
      0 < tilt i (placeW y.1) ∧ height y.1 < top (placeZ y.1))

/-- The points inside the towers. -/
theorem gluedPoint_mem_image_iff (hI : ∀ t a, T'.ideal t a) {t : T'.Tet} {x : IdealPiece} :
    gluedPoint T' t x ∈ tower m i '' (openHalf i ×ˢ Ioo 0 1) ↔ IsInner m i t x := by
  have e : ∀ (b : ℝ × ℝ) (c : ℝ),
      top b.1 - c * len b.1 b.2 = bot b.2 + (1 - c) * len b.1 b.2 :=
    fun b c => by unfold len; ring
  have hplace : ∀ {b : half i} {c : ℝ}, 0 ≤ c → c ≤ 1 →
      placeZ (piece b.1.1 b.1.2 (bot b.1.2 + c * len b.1.1 b.1.2)).1 = b.1.1 ∧
        placeW (piece b.1.1 b.1.2 (bot b.1.2 + c * len b.1.1 b.1.2)).1 = b.1.2 ∧
          height (piece b.1.1 b.1.2 (bot b.1.2 + c * len b.1.1 b.1.2)).1 =
            bot b.1.2 + c * len b.1.1 b.1.2 := fun {b c} h0 h1 =>
    place_piece b.2.1 (mem_segment b.2.1 h0 h1).1.1 (mem_segment b.2.1 h0 h1).1.2
  constructor
  · rintro ⟨⟨b, h⟩, ⟨hb, h0, h1⟩, hx⟩
    have h0' : (0 : ℝ) < h := h0
    have h1' : (h : ℝ) < 1 := h1
    have hl : 0 < len b.1.1 b.1.2 := hb.2
    obtain ⟨ht, h2, rfl⟩ | ⟨ht, ⟨h2, h3⟩, rfl⟩ | ⟨ht, h2, rfl⟩ :=
      isTowerPoint_of_eq hI hb h0 h1 hx.symm
    · obtain ⟨e1, e2, e3⟩ := hplace (b := b) (by linarith : 0 ≤ 3 * (h : ℝ)) h2
      refine .inl ⟨ht, _, rfl, ?_⟩
      rw [e2, e3]
      exact ⟨hb.1, lt_add_of_pos_right _ (mul_pos (by linarith) hl)⟩
    · obtain ⟨e1, e2, e3⟩ := hplace (b := b) (by linarith : 0 ≤ 1 - (3 * (h : ℝ) - 1))
        (by linarith)
      refine .inr (.inl ⟨ht, _, rfl, ?_⟩)
      rw [e b.1, e1, e2]
      exact hb
    · obtain ⟨e1, e2, e3⟩ := hplace (b := b) (by linarith : 0 ≤ 3 * (h : ℝ) - 2) (by linarith)
      refine .inr (.inr ⟨ht, _, rfl, ?_⟩)
      rw [e1, e2, e3]
      refine ⟨hb.1, ?_⟩
      have : top b.1.1 = bot b.1.2 + len b.1.1 b.1.2 := by unfold len; ring
      nlinarith
  · have key : ∀ y : IdealPiece, 0 < tilt i (placeW y.1) →
        0 < len (placeZ y.1) (placeW y.1) → ∃ b ∈ openHalf i, b.1 = (placeZ y.1, placeW y.1) ∧
          ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧ height y.1 = bot b.1.2 + c * len b.1.1 b.1.2 ∧
            piece b.1.1 b.1.2 (bot b.1.2 + c * len b.1.1 b.1.2) = y := fun y h1 h2 => by
      obtain ⟨-, -, h3, h4⟩ := place_mem y
      have e : bot (placeW y.1) + (height y.1 - bot (placeW y.1)) /
          len (placeZ y.1) (placeW y.1) * len (placeZ y.1) (placeW y.1) = height y.1 := by
        rw [div_mul_cancel₀ _ h2.ne']
        ring
      refine ⟨⟨(placeZ y.1, placeW y.1), place_mem_base y, h1.le⟩, ⟨h1, h2⟩, rfl,
        (height y.1 - bot (placeW y.1)) / len (placeZ y.1) (placeW y.1),
        div_nonneg (sub_nonneg.2 h3) h2.le, (div_le_one h2).2 (sub_le_sub_right h4 _), e.symm, ?_⟩
      rw [e]
      exact piece_place y
    rintro (⟨rfl, y, rfl, h1, h2⟩ | ⟨rfl, y, rfl, h1, h2⟩ | ⟨rfl, y, rfl, h1, h2⟩)
    · obtain ⟨b, hb, hby, c, c0, c1, hc, hy⟩ := key y h1 (by
        have := (place_mem y).2.2.2
        unfold len
        linarith)
      have c0' : 0 < c := c0.lt_of_ne fun h => by
        rw [hc, hby, ← h, zero_mul, add_zero] at h2
        exact lt_irrefl _ h2
      refine ⟨(b, ⟨c / 3, by linarith, by linarith⟩), ⟨hb, ?_, ?_⟩, ?_⟩
      · exact show (0 : ℝ) < c / 3 by linarith
      · exact show c / 3 < (1 : ℝ) by linarith
      · rw [tower_of_le (by show 3 * (c / 3) ≤ 1; linarith)]
        show pillowPoint m 1 (piece _ _ (_ + 3 * (c / 3) * _)) = _
        rw [show 3 * (c / 3) = c by ring, hy]
        rfl
    · obtain ⟨b, hb, hby, c, c0, c1, hc, hy⟩ := key y h1 h2
      refine ⟨(b, ⟨(2 - c) / 3, by linarith, by linarith⟩), ⟨hb, ?_, ?_⟩, ?_⟩
      · exact show (0 : ℝ) < (2 - c) / 3 by linarith
      · exact show (2 - c) / 3 < (1 : ℝ) by linarith
      · rw [tower_of_mem (by show 1 ≤ 3 * ((2 - c) / 3); linarith)
          (by show 3 * ((2 - c) / 3) ≤ 2; linarith), e b.1]
        show pillowPoint m 0 (piece _ _ (_ + (1 - (3 * ((2 - c) / 3) - 1)) * _)) = _
        rw [show 1 - (3 * ((2 - c) / 3) - 1) = c by ring, hy]
        rfl
    · obtain ⟨b, hb, hby, c, c0, c1, hc, hy⟩ := key y h1 (by
        have := (place_mem y).2.2.1
        unfold len
        linarith)
      have c1' : c < 1 := c1.lt_of_ne fun h => by
        rw [hc, hby, h, one_mul, len, add_sub_cancel] at h2
        exact lt_irrefl _ h2
      refine ⟨(b, ⟨(c + 2) / 3, by linarith, by linarith⟩), ⟨hb, ?_, ?_⟩, ?_⟩
      · exact show (0 : ℝ) < (c + 2) / 3 by linarith
      · exact show (c + 2) / 3 < (1 : ℝ) by linarith
      · rw [tower_of_ge (by show 2 ≤ 3 * ((c + 2) / 3); linarith)]
        show outerPoint m i (piece _ _ (_ + (3 * ((c + 2) / 3) - 2) * _)) = _
        rw [show 3 * ((c + 2) / 3) - 2 = c by ring, hy]
        rfl

/-- Renaming the vertices keeps open sets open. -/
theorem isOpen_renamed {C : IdealPiece → Prop} (hC : IsOpen {y | C y}) (g : Equiv.Perm (Fin 4)) :
    IsOpen {x | ∃ y, permPoint g y = x ∧ C y} := by
  convert hC.preimage (continuous_permPoint g⁻¹) using 1
  ext x
  constructor
  · rintro ⟨y, rfl, hy⟩
    rwa [mem_preimage, permPoint_permPoint, inv_mul_cancel, permPoint_one]
  · exact fun h => ⟨_, by rw [permPoint_permPoint, mul_inv_cancel, permPoint_one], h⟩

/-- The points inside the towers form an open set. -/
theorem isOpen_image_tower (hI : ∀ t a, T'.ideal t a) :
    IsOpen (tower m i '' (openHalf i ×ˢ Ioo 0 1)) := by
  refine (isQuotientMap_quot_mk (r := GlueStep T'.side T'.perm T'.ideal)).isOpen_preimage.1
    (isOpen_sigma_iff.2 fun t => ?_)
  have hopen : IsOpen {x | IsInner m i t x} := by
    have ht : IsOpen {y : IdealPiece | 0 < tilt i (placeW y.1)} :=
      isOpen_lt continuous_const ((continuous_tilt i).comp continuous_placeW)
    refine (isOpen_const.inter (isOpen_renamed (ht.inter ?_) _)).union
      ((isOpen_const.inter (isOpen_renamed (ht.inter ?_) _)).union
        (isOpen_const.inter (isOpen_renamed (ht.inter ?_) _)))
    · exact isOpen_lt (continuous_bot.comp continuous_placeW) continuous_height
    · exact isOpen_lt continuous_const
        ((continuous_top.comp continuous_placeZ).sub (continuous_bot.comp continuous_placeW))
    · exact isOpen_lt continuous_height (continuous_top.comp continuous_placeZ)
  have hc : Continuous fun x : TuraevViro.truncatedTetrahedron (T'.ideal t) =>
      (⟨x.1, x.2.1, fun a _ => x.2.2 a (hI t a)⟩ : IdealPiece) :=
    continuous_subtype_val.subtype_mk _
  convert hopen.preimage hc using 1
  ext x
  exact gluedPoint_mem_image_iff hI (x := ⟨x.1, x.2.1, fun a _ => x.2.2 a (hI t a)⟩)

end SpineCalculus.Pillow

end
