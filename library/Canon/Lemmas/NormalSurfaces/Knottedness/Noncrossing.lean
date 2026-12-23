/-
Disjoint arcs without returns are determined by their numbers.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Rim

/-!
# Disjoint arcs in a region

Arcs of a region that are disjoint and join different darts are determined by their numbers for
every two darts: seen from one dart, the other ends move backwards along the rim.  Gluing reverses
the cyclic order of the places of a region, so arcs seen from the glued region are again such
arcs.  Both facts together make normal coordinates that match into one surface.

## Main definitions

* `PatternedComplex.dartDist`, `PatternedComplex.rimPos`: positions of darts and points on a rim.
* `PatternedComplex.IsArcSystem`: disjoint arcs that join different darts.
* `PatternedComplex.arcNumber`: the number of arcs from one dart to another.
* `PatternedComplex.reversePlace`: a place seen from the glued region.

## Main results

* `PatternedComplex.IsArcSystem.eq_of_arcNumber`: the uniqueness.
* `PatternedComplex.between_reversePoint`: the reversal of the cyclic order.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function

variable {C : PatternedComplex} {count : Fin C.size → ℕ}

open Classical in
/-- The number of steps along the rim from one dart to another of its region. -/
noncomputable def dartDist (d e : Fin C.size) : ℕ :=
  if h : ∃ k < minimalPeriod C.next d, C.next^[k] d = e then Nat.find h else 0

/-- The steps lead to the dart, and go less than once round. -/
theorem dartDist_spec {d e : Fin C.size} (h : C.SameRegion d e) :
    dartDist d e < minimalPeriod C.next d ∧ C.next^[dartDist d e] d = e := by
  classical
  rw [dartDist, dif_pos (exists_iterate_next_eq h)]
  exact Nat.find_spec (exists_iterate_next_eq h)

/-- A dart is at no distance from itself. -/
theorem dartDist_self (d : Fin C.size) : dartDist d d = 0 :=
  iterate_injOn_Iio_minimalPeriod (dartDist_spec (Perm.SameCycle.refl _ _)).1
    (minimalPeriod_next_pos d) (dartDist_spec (Perm.SameCycle.refl _ _)).2

/-- The position of a point along the rim from the tail of a dart. -/
noncomputable def rimPos (d : Fin C.size) (p : Point count) : ℕ :=
  rimOffset count d (dartDist d p.1) + (p.2.1 + 1)

/-- The position of a point is below the length of the rim. -/
theorem rimPos_lt {d : Fin C.size} {p : Point count} (h : C.SameRegion d p.1) :
    rimPos d p < rimLength count d :=
  rimOffset_add_lt (dartDist_spec h).1 (by rw [(dartDist_spec h).2]; exact p.2.2)

/-- The place at the position of a point is the point. -/
theorem rimPlace_rimPos {d : Fin C.size} {p : Point count} (h : C.SameRegion d p.1) :
    rimPlace count d (rimPos d p) = p.place :=
  rimPlace_eq_place p (dartDist_spec h).2

/-- A position is that of one point. -/
theorem eq_of_rimPos_eq {d : Fin C.size} {p q : Point count} (hp : C.SameRegion d p.1)
    (hq : C.SameRegion d q.1) (h : rimPos d p = rimPos d q) : p = q := by
  have e : p.place = q.place := by rw [← rimPlace_rimPos hp, h, rimPlace_rimPos hq]
  refine Point.ext_val (congrArg Sigma.fst e :) ?_
  simpa [Point.place] using congrArg (fun x : Place count => x.2.1) e

/-- A point of a nearer dart has the smaller position. -/
theorem rimPos_lt_rimPos_of_dartDist_lt {d : Fin C.size} {p q : Point count}
    (h : C.SameRegion d p.1) (hlt : dartDist d p.1 < dartDist d q.1) :
    rimPos d p < rimPos d q := by
  have h1 := rimOffset_add_lt (count := count) (i := p.2.1 + 1) hlt
    (by rw [(dartDist_spec h).2]; exact p.2.2)
  unfold rimPos
  omega

/-- The cyclic order of three points in positions. -/
theorem between_place_iff {d : Fin C.size} {p q r : Point count} (hp : C.SameRegion d p.1)
    (hq : C.SameRegion d q.1) (hr : C.SameRegion d r.1) :
    Between p.place q.place r.place ↔
      rimPos d p < rimPos d r ∧ rimPos d r < rimPos d q ∨
        rimPos d q < rimPos d p ∧ (rimPos d p < rimPos d r ∨ rimPos d r < rimPos d q) := by
  rw [← rimPlace_rimPos hp, ← rimPlace_rimPos hq, ← rimPlace_rimPos hr]
  exact between_rimPlace_iff d (rimPos_lt hp) (rimPos_lt hq) (rimPos_lt hr)

/-- Disjoint arcs between the points, none of which returns to its dart. -/
structure IsArcSystem (a : Perm (Point count)) : Prop where
  /-- An arc has two ends, seen from each other. -/
  arc_arc : ∀ p, a (a p) = p
  /-- An arc stays in its region. -/
  sameRegion : ∀ p, C.SameRegion p.1 (a p).1
  /-- The arcs of a region are disjoint. -/
  between : ∀ p q, Between p.place (a p).place q.place → Between p.place (a p).place (a q).place
  /-- An arc joins two different darts. -/
  dart_ne : ∀ p, (a p).1 ≠ p.1

/-- The number of arcs from one dart to another. -/
def arcNumber (a : Perm (Point count)) (d e : Fin C.size) : ℕ :=
  (Finset.univ.filter fun i : Fin (count d) => (a ⟨d, i⟩).1 = e).card

/-- An antitone function is determined by how often it reaches each number. -/
theorem eq_of_card_le_eq {n : ℕ} {g h : Fin n → ℕ} (hg : Antitone g) (hh : Antitone h)
    (hc : ∀ k, (Finset.univ.filter fun i => k ≤ g i).card =
      (Finset.univ.filter fun i => k ≤ h i).card) : g = h := by
  have key : ∀ {g : Fin n → ℕ}, Antitone g → ∀ (i : Fin n) (k : ℕ),
      k ≤ g i ↔ i.1 < (Finset.univ.filter fun j => k ≤ g j).card := by
    intro g hg i k
    constructor
    · intro hk
      have hsub : Finset.Iic i ⊆ Finset.univ.filter fun j => k ≤ g j := fun j hj => by
        simpa using hk.trans (hg (Finset.mem_Iic.1 hj))
      have := Finset.card_le_card hsub
      simp only [Fin.card_Iic] at this
      omega
    · intro hlt
      by_contra hk
      have hsub : (Finset.univ.filter fun j => k ≤ g j) ⊆ Finset.Iio i := fun j hj => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        refine Finset.mem_Iio.2 (lt_of_not_ge fun hij => hk (hj.trans (hg hij)))
      have := Finset.card_le_card hsub
      simp only [Fin.card_Iio] at this
      omega
  funext i
  apply le_antisymm
  · rw [key hh, ← hc, ← key hg]
  · rw [key hg, hc, ← key hh]

/-- A strictly antitone function on a finite set is determined by its image. -/
theorem eq_of_image_eq {n : ℕ} {F : Finset (Fin n)} {g h : Fin n → ℕ}
    (hg : ∀ i ∈ F, ∀ j ∈ F, i < j → g j < g i) (hh : ∀ i ∈ F, ∀ j ∈ F, i < j → h j < h i)
    (him : F.image g = F.image h) {i : Fin n} (hi : i ∈ F) : g i = h i := by
  have count_below : ∀ {g : Fin n → ℕ}, (∀ i ∈ F, ∀ j ∈ F, i < j → g j < g i) →
      ((F.image g).filter (· < g i)).card = (F.filter (i < ·)).card := by
    intro g hg
    have hset : (F.image g).filter (· < g i) = (F.filter (i < ·)).image g := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨j, hj, rfl⟩, hlt⟩
        refine ⟨j, ⟨hj, ?_⟩, rfl⟩
        rcases lt_trichotomy i j with h | rfl | h
        · exact h
        · omega
        · have := hg j hj i hi h
          omega
      · rintro ⟨j, ⟨hj, hij⟩, rfl⟩
        exact ⟨⟨j, hj, rfl⟩, hg i hi j hj hij⟩
    rw [hset, Finset.card_image_of_injOn]
    intro j hj l hl e
    rcases lt_trichotomy j l with h | h | h
    · have := hg j (Finset.mem_filter.1 hj).1 l (Finset.mem_filter.1 hl).1 h
      omega
    · exact h
    · have := hg l (Finset.mem_filter.1 hl).1 j (Finset.mem_filter.1 hj).1 h
      omega
  have below_lt : ∀ {x y : ℕ}, x ∈ F.image g → x < y →
      ((F.image g).filter (· < x)).card < ((F.image g).filter (· < y)).card := by
    intro x y hx hxy
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun z hz => ?_).2 ⟨x, ?_, ?_⟩)
    · simp only [Finset.mem_filter] at hz ⊢
      exact ⟨hz.1, hz.2.trans hxy⟩
    · simp [hx, hxy]
    · simp
  have e1 := count_below hg
  have e2 := count_below hh
  rw [← him] at e2
  rcases lt_trichotomy (g i) (h i) with hlt | heq | hlt
  · have := below_lt (Finset.mem_image_of_mem g hi) hlt
    omega
  · exact heq
  · have := below_lt (him ▸ Finset.mem_image_of_mem h hi) hlt
    omega

namespace IsArcSystem

variable {a b : Perm (Point count)}

/-- Seen from a dart, the other ends of later arcs come earlier along the rim. -/
theorem rimPos_arc_lt (h : IsArcSystem a) {d : Fin C.size} {i j : Fin (count d)} (hij : i < j) :
    rimPos d (a ⟨d, j⟩) < rimPos d (a ⟨d, i⟩) := by
  have hd : C.SameRegion d d := Perm.SameCycle.refl _ _
  have ha : C.SameRegion d (a ⟨d, i⟩).1 := h.sameRegion ⟨d, i⟩
  have hb : C.SameRegion d (a ⟨d, j⟩).1 := h.sameRegion ⟨d, j⟩
  have hfar : rimPos d (⟨d, j⟩ : Point count) < rimPos d (a ⟨d, i⟩) := by
    refine rimPos_lt_rimPos_of_dartDist_lt hd ?_
    rw [dartDist_self]
    refine Nat.pos_of_ne_zero fun e => h.dart_ne ⟨d, i⟩ ?_
    have := (dartDist_spec ha).2
    rw [e] at this
    simpa using this.symm
  have hpq : rimPos d (⟨d, i⟩ : Point count) < rimPos d (⟨d, j⟩ : Point count) := by
    simp only [rimPos]
    omega
  have := (between_place_iff hd ha hb).1
    (h.between ⟨d, i⟩ ⟨d, j⟩ ((between_place_iff hd ha hd).2 (Or.inl ⟨hpq, hfar⟩)))
  omega

/-- Seen from a dart, the other darts of later arcs come earlier along the rim. -/
theorem antitone_dartDist (h : IsArcSystem a) (d : Fin C.size) :
    Antitone fun i : Fin (count d) => dartDist d (a ⟨d, i⟩).1 := by
  intro i j hij
  rcases hij.lt_or_eq with hlt | rfl
  · by_contra hc
    have h1 : rimPos d (a ⟨d, i⟩) < rimPos d (a ⟨d, j⟩) :=
      rimPos_lt_rimPos_of_dartDist_lt (h.sameRegion ⟨d, i⟩) (not_le.1 hc)
    have h2 := h.rimPos_arc_lt hlt
    omega
  · exact le_rfl

/-- Among arcs to one dart, later starts have earlier ends. -/
theorem index_lt (h : IsArcSystem a) {d : Fin C.size} {i j : Fin (count d)} (hij : i < j)
    (he : (a ⟨d, i⟩).1 = (a ⟨d, j⟩).1) : (a ⟨d, j⟩).2.1 < (a ⟨d, i⟩).2.1 := by
  have := h.rimPos_arc_lt hij
  simp only [rimPos, he] at this
  omega

open Classical in
/-- The arcs from a dart reach every distance equally often if their numbers agree. -/
theorem card_le_dartDist (h : IsArcSystem a) (d : Fin C.size) (k : ℕ) :
    (Finset.univ.filter fun i : Fin (count d) => k ≤ dartDist d (a ⟨d, i⟩).1).card =
      ∑ e with C.SameRegion d e ∧ k ≤ dartDist d e, arcNumber a d e := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun i => (a ⟨d, i⟩).1)
    (t := Finset.univ.filter fun e => C.SameRegion d e ∧ k ≤ dartDist d e)
    (fun i hi => Finset.mem_filter.2
      ⟨Finset.mem_univ _, h.sameRegion ⟨d, i⟩, (Finset.mem_filter.1 hi).2⟩)]
  refine Finset.sum_congr rfl fun e he => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
  rw [arcNumber, Finset.filter_filter]
  refine congrArg Finset.card (Finset.filter_congr fun i _ => ⟨fun hh => hh.2, fun hh => ?_⟩)
  refine ⟨?_, hh⟩
  show k ≤ dartDist d (a ⟨d, i⟩).1
  rw [show (a ⟨d, i⟩).1 = e from hh]
  exact he.2

/-- The other darts of the arcs from a dart are given by the numbers. -/
theorem fst_eq_of_arcNumber (ha : IsArcSystem a) (hb : IsArcSystem b) {d : Fin C.size}
    (h : ∀ e, arcNumber a d e = arcNumber b d e) (i : Fin (count d)) :
    (a ⟨d, i⟩).1 = (b ⟨d, i⟩).1 := by
  have heq := congrFun (eq_of_card_le_eq (ha.antitone_dartDist d) (hb.antitone_dartDist d)
    fun k => by
      rw [ha.card_le_dartDist, hb.card_le_dartDist]
      exact Finset.sum_congr rfl fun e _ => h e) i
  rw [← (dartDist_spec (ha.sameRegion ⟨d, i⟩)).2, ← (dartDist_spec (hb.sameRegion ⟨d, i⟩)).2]
  exact congrArg (fun k => C.next^[k] d) heq

/-- **Disjoint arcs without returns are determined by their numbers** in every region. -/
theorem eq_of_arcNumber (ha : IsArcSystem a) (hb : IsArcSystem b) (p : Point count)
    (h : ∀ e, C.SameRegion p.1 e → ∀ f, arcNumber a e f = arcNumber b e f) : a p = b p := by
  classical
  obtain ⟨d, i⟩ := p
  have hd := fst_eq_of_arcNumber ha hb (h d (Perm.SameCycle.refl _ _))
  set e := (a ⟨d, i⟩).1 with hedef
  have he : C.SameRegion d e := ha.sameRegion ⟨d, i⟩
  have himg : ∀ {a : Perm (Point count)}, IsArcSystem a →
      (Finset.univ.filter fun j : Fin (count d) => (a ⟨d, j⟩).1 = e).image
          (fun j => (a ⟨d, j⟩).2.1) =
        (Finset.univ.filter fun m : Fin (count e) => (a ⟨e, m⟩).1 = d).image Fin.val := by
    intro a ha
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj, rfl⟩
      have hp : a ⟨d, j⟩ = ⟨e, ⟨(a ⟨d, j⟩).2.1, hj ▸ (a ⟨d, j⟩).2.2⟩⟩ :=
        Point.ext_val hj rfl
      exact ⟨_, by rw [← hp, ha.arc_arc], rfl⟩
    · rintro ⟨m, hm, rfl⟩
      have hp : a ⟨e, m⟩ = ⟨d, ⟨(a ⟨e, m⟩).2.1, hm ▸ (a ⟨e, m⟩).2.2⟩⟩ :=
        Point.ext_val hm rfl
      exact ⟨_, by rw [← hp, ha.arc_arc], by rw [← hp, ha.arc_arc]⟩
  have hi : i ∈ Finset.univ.filter fun j : Fin (count d) => (a ⟨d, j⟩).1 = e := by simp [e]
  refine Point.ext_val (hd i) (eq_of_image_eq
    (g := fun j => (a ⟨d, j⟩).2.1) (h := fun j => (b ⟨d, j⟩).2.1) ?_ ?_ ?_ hi)
  · intro j hj l hl hjl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj hl
    exact ha.index_lt hjl (hj.trans hl.symm)
  · intro j hj l hl hjl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj hl
    exact hb.index_lt hjl (by rw [← hd, ← hd, hj, hl])
  · have e1 : (Finset.univ.filter fun j : Fin (count d) => (a ⟨d, j⟩).1 = e) =
        Finset.univ.filter fun j : Fin (count d) => (b ⟨d, j⟩).1 = e :=
      Finset.filter_congr fun j _ => by rw [hd]
    have e2 : (Finset.univ.filter fun m : Fin (count e) => (a ⟨e, m⟩).1 = d) =
        Finset.univ.filter fun m : Fin (count e) => (b ⟨e, m⟩).1 = d :=
      Finset.filter_congr fun m _ => by
        rw [fst_eq_of_arcNumber ha hb (h e he) m]
    rw [himg ha, e2, ← himg hb, e1]

end IsArcSystem

/-- Every place of a region is reached from every other along the rim. -/
theorem exists_iterate_succPlace_eq {x y : Place count} (h : C.SameRegion x.1 y.1) :
    ∃ n, (succPlace count)^[n] x = y := by
  obtain ⟨a, ha, hax⟩ := exists_rimPlace_eq (d := x.1) (x := x) (Perm.SameCycle.refl _ _)
  obtain ⟨b, hb, hby⟩ := exists_rimPlace_eq (d := x.1) (x := y) h
  refine ⟨b + rimLength count x.1 - a, ?_⟩
  rw [show (succPlace count)^[b + rimLength count x.1 - a] x = (succPlace count)^[
    b + rimLength count x.1 - a] (rimPlace count x.1 a) by rw [hax], ← hby,
        iterate_succPlace_rimPlace, show a + (b + rimLength count x.1 - a) =
    b + rimLength count x.1 by omega, ← rimPlace_mod, Nat.add_mod_right, rimPlace_mod]

/-- A place of a glued region seen from the region glued to it. -/
def reversePlace (hc : ∀ d, count (C.glue d) = count d) (x : Place count) : Place count :=
  if _h : x.2.1 = 0 then ⟨C.next (C.glue x.1), 0⟩
  else ⟨C.glue x.1, ⟨count x.1 + 1 - x.2.1, by rw [hc]; omega⟩⟩

variable {hc : ∀ d, count (C.glue d) = count d}

/-- A corner seen from the glued region. -/
theorem reversePlace_of_eq_zero {x : Place count} (h : x.2.1 = 0) :
    reversePlace hc x = ⟨C.next (C.glue x.1), 0⟩ :=
  dif_pos h

/-- A place past a corner seen from the glued region. -/
theorem reversePlace_of_ne_zero {x : Place count} (h : x.2.1 ≠ 0) :
    reversePlace hc x = ⟨C.glue x.1, ⟨count x.1 + 1 - x.2.1, by rw [hc]; omega⟩⟩ :=
  dif_neg h

/-- Seeing a place of a glued region from both regions gives it back. -/
theorem reversePlace_reversePlace {x : Place count} (hx : C.kind x.1 = .glued) :
    reversePlace hc (reversePlace hc x) = x := by
  by_cases h0 : x.2.1 = 0
  · rw [reversePlace_of_eq_zero h0, reversePlace_of_eq_zero rfl]
    refine Place.ext_val ?_ h0.symm
    rw [next_apply, next_apply, C.next_glue_next _ (by rw [C.kind_glue, hx]), C.glue_glue]
  · have h1 : count x.1 + 1 - x.2.1 ≠ 0 := by omega
    rw [reversePlace_of_ne_zero h0, reversePlace_of_ne_zero h1]
    exact Place.ext_val (C.glue_glue _) (by simp only [hc]; omega)

/-- A step along the rim undoes a step seen from the glued region. -/
theorem succPlace_reversePlace_succPlace {x : Place count} (hx : C.kind x.1 = .glued) :
    succPlace count (reversePlace hc (succPlace count x)) = reversePlace hc x := by
  by_cases hlt : x.2.1 < count x.1
  · have h1 : succPlace count x = ⟨x.1, ⟨x.2.1 + 1, by omega⟩⟩ := by
      rw [succPlace, dif_pos hlt]
    rw [h1, reversePlace_of_ne_zero (Nat.add_one_ne_zero _)]
    by_cases h0 : x.2.1 = 0
    · rw [reversePlace_of_eq_zero h0, succPlace, dif_neg (by simp only [hc]; omega)]
    · rw [reversePlace_of_ne_zero h0, succPlace, dif_pos (by simp only [hc]; omega)]
      exact Place.ext_val rfl (by simp only; omega)
  · have h1 : succPlace count x = ⟨C.next x.1, 0⟩ := by rw [succPlace, dif_neg hlt]
    have h2 : C.next (C.glue (C.next x.1)) = C.glue x.1 := by
      rw [next_apply, next_apply, C.next_glue_next _ hx]
    rw [h1, reversePlace_of_eq_zero rfl]
    by_cases h0 : x.2.1 = 0
    · rw [reversePlace_of_eq_zero h0, succPlace, dif_neg (by simp only [h2, hc]; simp; omega)]
      exact Place.ext_val (by simp only [h2]) rfl
    · rw [reversePlace_of_ne_zero h0, succPlace, dif_pos (by simp only [h2, hc]; simp; omega)]
      exact Place.ext_val h2 (by simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod]; omega)

/-- Steps along the rim undo steps seen from the glued region. -/
theorem iterate_succPlace_reversePlace {x : Place count} (hx : C.kind x.1 = .glued) (n : ℕ) :
    (succPlace count)^[n] (reversePlace hc ((succPlace count)^[n] x)) = reversePlace hc x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply' (succPlace count) n x, iterate_succ_apply]
    rw [succPlace_reversePlace_succPlace
      (by rw [C.kind_eq_of_sameRegion (sameRegion_iterate_succPlace x n), hx]), ih]

/-- **Gluing reverses the cyclic order** of the places of a region. -/
theorem between_reversePlace {p q r : Place count} (hp : C.kind p.1 = .glued)
    (hq : C.SameRegion p.1 q.1) (h : Between p q r) :
    Between (reversePlace hc q) (reversePlace hc p) (reversePlace hc r) := by
  obtain ⟨k, hk, hkr, hkq⟩ := h
  have hr : C.SameRegion p.1 r.1 := hkr ▸ sameRegion_iterate_succPlace p k
  have hkind : C.kind r.1 = .glued := by rw [C.kind_eq_of_sameRegion hr, hp]
  classical
  have hex : ∃ m, (succPlace count)^[m] r = q := exists_iterate_succPlace_eq (hr.symm.trans hq)
  set m := Nat.find hex
  have hm : (succPlace count)^[m] r = q := Nat.find_spec hex
  have hmmin : ∀ j < m, (succPlace count)^[j] r ≠ q := fun j hj => Nat.find_min hex hj
  refine ⟨m, Nat.pos_of_ne_zero fun e => hkq k le_rfl ?_, ?_, fun j hj e => ?_⟩
  · rw [hkr, ← hm, e, iterate_zero, id]
  · rw [← hm, iterate_succPlace_reversePlace hkind]
  · have hsplit : (succPlace count)^[m] r =
        (succPlace count)^[j] ((succPlace count)^[m - j] r) := by
      rw [← iterate_add_apply, Nat.add_sub_cancel' hj]
    have hkj : C.kind ((succPlace count)^[m - j] r).1 = .glued := by
      rw [C.kind_eq_of_sameRegion (sameRegion_iterate_succPlace r (m - j)), hkind]
    rw [← hm, hsplit, iterate_succPlace_reversePlace hkj] at e
    have et : (succPlace count)^[m - j] r = p := by
      rw [← reversePlace_reversePlace (hc := hc) hkj, e, reversePlace_reversePlace hp]
    have hper : IsPeriodicPt (succPlace count) (m - j + k) p := by
      show (succPlace count)^[m - j + k] p = p
      rw [iterate_add_apply, hkr, et]
    have hreach : (succPlace count)^[m + k] p = q := by rw [iterate_add_apply, hkr, hm]
    rw [← hper.iterate_mod_apply] at hreach
    have hlt : (m + k) % (m - j + k) < m - j + k := Nat.mod_lt _ (by omega)
    by_cases hle : (m + k) % (m - j + k) ≤ k
    · exact hkq _ hle hreach
    · refine hmmin ((m + k) % (m - j + k) - k) (by omega) ?_
      rw [← hkr, ← iterate_add_apply, Nat.sub_add_cancel (by omega), hreach]

/-- A moved point carried along an involution of the darts. -/
theorem reversePoint_apply_of_ne {f : Perm (Fin C.size)} {hf : ∀ d, f (f d) = d}
    {hf' : ∀ d, count (f d) = count d} {p : Point count} (h : f p.1 ≠ p.1) :
    reversePoint f hf hf' p =
      ⟨f p.1, ⟨count p.1 - 1 - p.2.1, by have := p.2.2; rw [hf']; omega⟩⟩ :=
  if_neg h

/-- A point carried along an involution that fixes its dart. -/
theorem reversePoint_apply_of_eq {f : Perm (Fin C.size)} {hf : ∀ d, f (f d) = d}
    {hf' : ∀ d, count (f d) = count d} {p : Point count} (h : f p.1 = p.1) :
    reversePoint f hf hf' p = p :=
  if_pos h

/-- A point of a glued region seen from the glued region is the place seen from there. -/
theorem place_reversePoint {p : Point count} (hp : C.kind p.1 = .glued) :
    (reversePoint C.glue C.glue_glue hc p).place = reversePlace hc p.place := by
  have hne : C.glue p.1 ≠ p.1 := (C.glue_ne_iff _).2 hp
  have := p.2.2
  rw [reversePlace_of_ne_zero (by simp [Point.place]), reversePoint_apply_of_ne hne]
  refine Place.ext_val rfl ?_
  simp only [Point.place, Fin.val_succ]
  omega

/-- Gluing reverses the cyclic order of the points of a region. -/
theorem between_reversePoint {p q r : Point count} (hp : C.kind p.1 = .glued)
    (hq : C.SameRegion p.1 q.1) (h : Between p.place q.place r.place) :
    Between (reversePoint C.glue C.glue_glue hc q).place
      (reversePoint C.glue C.glue_glue hc p).place
      (reversePoint C.glue C.glue_glue hc r).place := by
  have hkq : C.kind q.1 = .glued := by rw [C.kind_eq_of_sameRegion hq, hp]
  have hkr : C.kind r.1 = .glued := by
    rw [← hp]
    exact C.kind_eq_of_sameRegion h.sameRegion
  rw [place_reversePoint hp, place_reversePoint hkq, place_reversePoint hkr]
  exact between_reversePlace (p := p.place) hp hq h

end NormalSurfaces.Knottedness.PatternedComplex
