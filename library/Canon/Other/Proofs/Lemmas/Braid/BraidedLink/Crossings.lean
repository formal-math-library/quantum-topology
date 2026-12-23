import Canon.Other.Proofs.Lemmas.Braid.BraidedLink.Sheets
import Mathlib.Analysis.Real.Cardinality

/-!
# The crossings of a braided link

The parameters of the crossings of a diagram of a braided link in general position give each
crossing an angle and a level, the number of sheets further out on its ray. Crossings at one angle
lie on levels two or more apart, and a strand that passes the angle of a crossing away from double
points has a rank different from both positions of that crossing.
-/

noncomputable section

open Set

namespace Canon

namespace Link

variable {L : Link}

lemma IsDoublePoint.of_eq_add_int {i : Fin L.numComponents} {s u : ℝ} {k : ℤ}
    (hd : L.IsDoublePoint (i, s)) (h : u = s + k) : L.IsDoublePoint (i, u) :=
  h ▸ (L.isDoublePoint_iff_of_eq_add_int i s k).2 hd

lemma IsDoublePoint.fract {i : Fin L.numComponents} {u : ℝ} (hd : L.IsDoublePoint (i, u)) :
    L.IsDoublePoint (i, Int.fract u) :=
  hd.of_eq_add_int (k := -⌊u⌋) (by push_cast; rw [← sub_eq_add_neg]; rfl)

end Link

namespace LinkDiagram

variable {D : LinkDiagram} {L : Link}

/-- The parameters at which a link visits the crossings of its diagram: they are exactly its
double points, the branch marked `true` is the higher one and the signs agree. -/
structure IsVisitPlacement (D : LinkDiagram) (L : Link)
    (strand : Fin D.numCrossings × Bool → Fin L.numComponents × ℝ) : Prop where
  injective : Function.Injective strand
  range_iff : ∀ p, p ∈ Set.range strand ↔ p.2 ∈ Ico (0 : ℝ) 1 ∧ L.IsDoublePoint p
  shadow_eq : ∀ c, L.shadow (strand (c, true)).1 (strand (c, true)).2 =
    L.shadow (strand (c, false)).1 (strand (c, false)).2
  isPositive_iff : ∀ c, D.isPositive c = true ↔
    0 < Link.planeCross (deriv (L.shadow (strand (c, true)).1) (strand (c, true)).2)
      (deriv (L.shadow (strand (c, false)).1) (strand (c, false)).2)

namespace IsVisitPlacement

variable {strand : Fin D.numCrossings × Bool → Fin L.numComponents × ℝ}
  (hV : D.IsVisitPlacement L strand)
include hV

lemma mem_Ico (x : Fin D.numCrossings × Bool) : (strand x).2 ∈ Ico (0 : ℝ) 1 :=
  ((hV.range_iff _).1 ⟨x, rfl⟩).1

lemma isDoublePoint (x : Fin D.numCrossings × Bool) : L.IsDoublePoint (strand x) :=
  ((hV.range_iff _).1 ⟨x, rfl⟩).2

lemma eq_of_sameParam {x y : Fin D.numCrossings × Bool} (h : SameParam (strand x) (strand y)) :
    x = y :=
  hV.injective (L.eq_of_sameParam_of_mem (hV.mem_Ico x) (hV.mem_Ico y) h)

lemma shadow_other (x : Fin D.numCrossings × Bool) :
    L.shadow (strand x).1 (strand x).2 =
      L.shadow (strand (x.1, !x.2)).1 (strand (x.1, !x.2)).2 := by
  obtain ⟨c, b⟩ := x
  cases b
  · exact (hV.shadow_eq c).symm
  · exact hV.shadow_eq c

lemma not_sameParam_other (x : Fin D.numCrossings × Bool) :
    ¬ SameParam (strand x) (strand (x.1, !x.2)) := fun h => by
  simpa using congrArg Prod.snd (hV.eq_of_sameParam h)

lemma exists_visit {i : Fin L.numComponents} {u : ℝ} (hd : L.IsDoublePoint (i, u)) :
    ∃ x, strand x = (i, Int.fract u) :=
  (hV.range_iff _).2 ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, hd.fract⟩

lemma not_isDoublePoint_of_forall_ne {i : Fin L.numComponents} (h : ∀ x, (strand x).1 ≠ i)
    (u : ℝ) : ¬ L.IsDoublePoint (i, u) := fun hd =>
  let ⟨x, hx⟩ := hV.exists_visit hd
  h x (congrArg Prod.fst hx)

/-- On a component with visits, after any parameter that is no double point there is a first
visit. -/
lemma exists_first_visit {i : Fin L.numComponents} {s : ℝ} {x₀ : Fin D.numCrossings × Bool}
    (hx₀ : (strand x₀).1 = i) (hs : ¬ L.IsDoublePoint (i, s)) :
    ∃ x, ∃ δ : ℝ, 0 < δ ∧ (strand x).1 = i ∧ (∃ k : ℤ, s + δ = (strand x).2 + k) ∧
      ∀ u ∈ Ico s (s + δ), ¬ L.IsDoublePoint (i, u) := by
  classical
  obtain ⟨x, hx, hmin⟩ := (Finset.univ.filter fun x => (strand x).1 = i).exists_min_image
    (fun x => Int.fract ((strand x).2 - s)) ⟨x₀, by simp [hx₀]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hmin
  have hk : s + Int.fract ((strand x).2 - s) =
      (strand x).2 + ((-⌊(strand x).2 - s⌋ : ℤ) : ℝ) := by
    have := Int.fract_add_floor ((strand x).2 - s)
    push_cast; linarith
  refine ⟨x, _, (Int.fract_nonneg _).lt_of_ne fun h => hs ?_, hx, ⟨_, hk⟩, fun u hu hd => ?_⟩
  · rw [← h, add_zero] at hk
    exact Link.IsDoublePoint.of_eq_add_int (hx ▸ hV.isDoublePoint x) hk
  · rcases eq_or_lt_of_le hu.1 with rfl | hlt
    · exact hs hd
    obtain ⟨y, hy⟩ := hV.exists_visit hd
    have h1 := hmin y (congrArg Prod.fst hy)
    have h2 : Int.fract ((strand y).2 - s) = u - s := by
      rw [Int.fract_eq_iff]
      refine ⟨by linarith, by linarith [hu.2, Int.fract_lt_one ((strand x).2 - s)], -⌊u⌋, ?_⟩
      rw [hy]; push_cast; simp only [Int.fract]; ring
    linarith [hu.2]

/-- A branch turns to the right of the one it meets when it is an upper branch at a negative
crossing or a lower one at a positive crossing. -/
lemma planeCross_neg_iff (hL : L.IsGeneric) (x : Fin D.numCrossings × Bool) :
    Link.planeCross (deriv (L.shadow (strand x).1) (strand x).2)
        (deriv (L.shadow (strand (x.1, !x.2)).1) (strand (x.1, !x.2)).2) < 0 ↔
      (D.isPositive x.1 != x.2) = true := by
  obtain ⟨c, b⟩ := x
  have h := hV.isPositive_iff c
  have hne := hL.transverse (strand (c, true)) (strand (c, false)) (hV.mem_Ico _) (hV.mem_Ico _)
    (hV.injective.ne fun e => by simpa using congrArg Prod.snd e) (hV.shadow_eq c)
  have hanti : ∀ u v : ℝ × ℝ, Link.planeCross v u = -Link.planeCross u v :=
    fun u v => by simp [Link.planeCross]; ring
  cases b
  · simp only [Bool.not_false, Bool.bne_false]
    rw [h, hanti, neg_neg_iff_pos]
  · simp only [Bool.not_true, Bool.bne_true, Bool.not_eq_true', ← Bool.not_eq_true, h, not_lt]
    exact ⟨le_of_lt, fun h => lt_of_le_of_ne h hne⟩

end IsVisitPlacement

end LinkDiagram

namespace Link

variable (L : Link) {D : LinkDiagram}
  (strand : Fin D.numCrossings × Bool → Fin L.numComponents × ℝ)

/-- The angle of a crossing, in turns from `0` to `1`. -/
def crossingAngle (c : Fin D.numCrossings) : ℝ :=
  Int.fract (L.turns (strand (c, true)).1 (strand (c, true)).2)

/-- The distance of a crossing from the origin. -/
def crossingRadius (c : Fin D.numCrossings) : ℝ :=
  L.radius (strand (c, true)).1 (strand (c, true)).2

end Link

namespace Link.IsBraided

variable {L : Link} (hb : L.IsBraided) {D : LinkDiagram}
  (strand : Fin D.numCrossings × Bool → Fin L.numComponents × ℝ)

/-- The number of sheets further out than a crossing on its ray. -/
def level (c : Fin D.numCrossings) : ℕ :=
  hb.numOuter (L.crossingRadius strand c) (L.crossingAngle strand c)

variable {strand} (hV : D.IsVisitPlacement L strand)
include hV

include hb in
lemma turns_visit (x : Fin D.numCrossings × Bool) :
    L.radius (strand x).1 (strand x).2 = L.crossingRadius strand x.1 ∧
      ∃ k : ℤ, L.turns (strand x).1 (strand x).2 = L.crossingAngle strand x.1 + k := by
  obtain ⟨c, b⟩ := x
  have h0 : L.turns (strand (c, true)).1 (strand (c, true)).2 = L.crossingAngle strand c +
      (⌊L.turns (strand (c, true)).1 (strand (c, true)).2⌋ : ℤ) :=
    (Int.fract_add_floor _).symm
  cases b
  · obtain ⟨hr, l, hl⟩ := (hb.shadow_eq_iff _ _ _ _).1 (hV.shadow_other (c, false))
    refine ⟨hr, ⌊L.turns (strand (c, true)).1 (strand (c, true)).2⌋ + l, ?_⟩
    simp only [Bool.not_false] at hl
    push_cast; linarith
  · exact ⟨rfl, _, h0⟩

lemma rank_visit (x : Fin D.numCrossings × Bool) :
    hb.rank (strand x).1 (strand x).2 = hb.level strand x.1 := by
  obtain ⟨hr, k, hk⟩ := hb.turns_visit hV x
  rw [← hb.numOuter_eq_of_turns hk, hr, level]

lemma exists_sheets_crossing (c : Fin D.numCrossings) : ∃ S : Finset hb.Sheet, S.card = 2 ∧
    ∀ a ∈ S, hb.sheetRadius a (L.crossingAngle strand c) = L.crossingRadius strand c := by
  obtain ⟨-, k, hk⟩ := hb.turns_visit hV (c, true)
  exact hb.exists_two_sheets (hV.shadow_other (c, true)) (hV.not_sameParam_other (c, true)) hk

lemma level_add_one_lt (c : Fin D.numCrossings) :
    hb.level strand c + 1 < Fintype.card hb.Sheet := by
  obtain ⟨S, hS, hS'⟩ := hb.exists_sheets_crossing hV c
  have := hb.numOuter_add_card_le_card S fun a ha => (hS' a ha).le
  simp only [level]; omega

/-- Two crossings at one angle lie in positions apart. -/
lemma level_apart (hL : L.IsGeneric) {c d : Fin D.numCrossings}
    (h : L.crossingAngle strand c = L.crossingAngle strand d) (hne : c ≠ d) :
    hb.level strand c + 2 ≤ hb.level strand d ∨ hb.level strand d + 2 ≤ hb.level strand c := by
  have hRne : L.crossingRadius strand c ≠ L.crossingRadius strand d := fun hR => by
    obtain ⟨-, k, hk⟩ := hb.turns_visit hV (c, true)
    obtain ⟨-, l, hl⟩ := hb.turns_visit hV (d, true)
    have hsh : L.shadow (strand (c, true)).1 (strand (c, true)).2 =
        L.shadow (strand (d, true)).1 (strand (d, true)).2 :=
      (hb.shadow_eq_iff _ _ _ _).2 ⟨hR, k - l, by push_cast; linarith⟩
    rcases hL.sameParam_or (hV.shadow_other (c, true)) hsh with e | e | e
    · exact hV.not_sameParam_other (c, true) e
    · exact hne (congrArg Prod.fst (hV.eq_of_sameParam e))
    · exact hne (congrArg Prod.fst (hV.eq_of_sameParam e))
  obtain ⟨S, hS, hS'⟩ := hb.exists_sheets_crossing hV c
  obtain ⟨S', hS₂, hS₂'⟩ := hb.exists_sheets_crossing hV d
  rw [← h] at hS₂'
  rcases hRne.lt_or_gt with hlt | hgt
  · have := hb.numOuter_add_card_le (φ := L.crossingAngle strand c) hlt.le S' fun a ha => by
      rw [hS₂' a ha]; exact ⟨hlt, le_rfl⟩
    rw [hS₂] at this
    exact Or.inr (by simpa [level, ← h] using this)
  · have := hb.numOuter_add_card_le (φ := L.crossingAngle strand c) hgt.le S fun a ha => by
      rw [hS' a ha]; exact ⟨hgt, le_rfl⟩
    rw [hS] at this
    exact Or.inl (by simpa [level, ← h] using this)

/-- A strand that passes the angle of a crossing away from double points stays out of its two
positions. -/
lemma rank_ne_level {d : Fin D.numCrossings} {i : Fin L.numComponents} {u : ℝ} {k : ℤ}
    (hnd : ¬ L.IsDoublePoint (i, u)) (hk : L.turns i u = L.crossingAngle strand d + k) :
    hb.rank i u ≠ hb.level strand d ∧ hb.rank i u ≠ hb.level strand d + 1 := by
  obtain ⟨hr, l, hl⟩ := hb.turns_visit hV (d, true)
  have hne : L.radius i u ≠ L.crossingRadius strand d := fun he => by
    have hsh : L.shadow (strand (d, true)).1 (strand (d, true)).2 = L.shadow i u :=
      (hb.shadow_eq_iff _ _ _ _).2 ⟨hr.trans he.symm, l - k, by push_cast; linarith⟩
    refine hnd (L.isDoublePoint_of_eq hsh fun hs => ?_)
    obtain ⟨h1, m, hm⟩ := hs
    refine hnd (Link.IsDoublePoint.of_eq_add_int ?_ hm)
    rw [← show strand (d, true) = (i, (strand (d, true)).2) from Prod.ext h1 rfl]
    exact hV.isDoublePoint _
  rw [← hb.numOuter_eq_of_turns hk]
  rcases hne.lt_or_gt with hlt | hgt
  · obtain ⟨S, hS, hS'⟩ := hb.exists_sheets_crossing hV d
    have := hb.numOuter_add_card_le (φ := L.crossingAngle strand d) hlt.le S fun a ha => by
      rw [hS' a ha]; exact ⟨hlt, le_rfl⟩
    rw [hS] at this
    simp only [level]; omega
  · obtain ⟨a, ha⟩ := hb.exists_sheet hk
    have := hb.numOuter_add_card_le (φ := L.crossingAngle strand d) hgt.le {a} (by
      simp [hb.sheetRadius_eq_of_sameParam ha, hgt])
    rw [Finset.card_singleton] at this
    simp only [level]; omega

omit hV in
/-- Where no double point lies on a ray, the ranks of its points are distinct. -/
lemma rank_pointAt_injective {φ : ℝ}
    (hφ : ∀ i u, (∃ l : ℤ, L.turns i u = φ + l) → ¬ L.IsDoublePoint (i, u)) {a a' : hb.Sheet}
    (h : hb.rank a.1 (hb.paramAt a.1 (φ + (a.2 : ℕ))) =
      hb.rank a'.1 (hb.paramAt a'.1 (φ + (a'.2 : ℕ)))) : a = a' := by
  have hturn : ∀ a : hb.Sheet,
      L.turns a.1 (hb.paramAt a.1 (φ + (a.2 : ℕ))) = φ + ((a.2 : ℕ) : ℤ) :=
    fun a => by simp [hb.turns_paramAt]
  rw [← hb.numOuter_eq_of_turns (hturn a), ← hb.numOuter_eq_of_turns (hturn a')] at h
  by_contra hne
  rcases lt_trichotomy (hb.sheetRadius a φ) (hb.sheetRadius a' φ) with hlt | heq | hgt
  · have := hb.numOuter_add_card_le (φ := φ) hlt.le {a'} (by simpa using hlt)
    simp only [sheetRadius, Finset.card_singleton] at this
    omega
  · refine hφ a.1 _ ⟨_, hturn a⟩ (L.isDoublePoint_of_eq
      (q := hb.pointAt a' φ) (p := hb.pointAt a φ) ?_
      fun e => hne (hb.eq_of_sameParam (φ := φ) e).symm)
    exact hb.shadow_pointAt (hturn a) heq.symm
  · have := hb.numOuter_add_card_le (φ := φ) hgt.le {a} (by simpa using hgt)
    simp only [sheetRadius, Finset.card_singleton] at this
    omega

include hb in
/-- Some ray passes no double point. -/
lemma exists_ray_without_doublePoint :
    ∃ φ : ℝ, ∀ i u, (∃ l : ℤ, L.turns i u = φ + l) → ¬ L.IsDoublePoint (i, u) := by
  have hc : (⋃ c, Set.range fun l : ℤ => L.crossingAngle strand c + l).Countable :=
    countable_iUnion fun c => countable_range _
  obtain ⟨φ, hφ⟩ := (Set.ne_univ_iff_exists_notMem _).1 fun h : (⋃ c, Set.range
    fun l : ℤ => L.crossingAngle strand c + l) = univ => Set.not_countable_univ (h ▸ hc)
  refine ⟨φ, fun i u ⟨l, hl⟩ hd => ?_⟩
  obtain ⟨x, hx⟩ := hV.exists_visit hd
  obtain ⟨-, m, hm⟩ := hb.turns_visit hV x
  rw [hx] at hm
  have hf := hb.turns_add_int i (Int.fract u) ⌊u⌋
  rw [Int.fract_add_floor] at hf
  refine hφ (mem_iUnion.2 ⟨x.1, m + ⌊u⌋ * hb.winding i - l, ?_⟩)
  simp only at hm ⊢
  push_cast; linarith

end Link.IsBraided

end Canon
