/-
What a split of a connected surface leaves out.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndPush.Cost
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndPush.Seams

/-!
# The complement of a split

A lake point has one other lake point at its point of the surface. A split has the nearest points
in lakes of its curves just across from the ends in lakes of what it leaves out, and evenly many of
them. What it leaves out of a connected surface is connected with the curves beside the lakes and
has a frontier, so its open Euler characteristic is at most one.

## Main definitions

* `PatternedComplex.Pattern.lakeMate`: the other lake point at a lake point.

## Main results

* `IsEndSplit.lakeEnds_compl`, `two_dvd_card_lakeVertical`.
* `IsEndSplit.connected_compl`, `openEuler_compl_le_one`, `endBound_add_le`.
* `IsEndSplit.two_mul_crossings_part`, `exists_lake_part`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles

variable {C : PatternedComplex} (P : C.Pattern)

/-- The other lake point at the point of the surface of a lake point. -/
def lakeMate (p : Point P.count) : Point P.count :=
  if C.kind (C.flip p.1) = .glued then P.flipPoint (P.gluePoint (P.flipPoint p))
  else P.flipPoint p

variable {P}

section Mate

variable (hS : C.HasSteadyBridges) (hcap : C.HasSeparateCaps) {p : Point P.count}
  (hk : C.kind p.1 = .lake)
include hS hcap hk

/-- The other lake point is one in a lake. -/
theorem kind_lakeMate : C.kind (P.lakeMate p).1 = .lake := by
  by_cases h : C.kind (C.flip p.1) = .glued
  · rw [lakeMate, if_pos h, fst_flipPoint, fst_gluePoint, fst_flipPoint, hS _ h, C.flip_flip, hk]
  · rw [lakeMate, if_neg h, fst_flipPoint]
    cases hf : C.kind (C.flip p.1) with
    | glued => exact absurd hf h
    | lake => rfl
    | cap => exact absurd hf (hcap.kind_flip_ne_cap_of_lake hk)

omit hcap in
/-- It is another point, the two of them undo each other, and with their flips they are all the
sides at the point of the surface. -/
theorem lakeMate_spec :
    P.lakeMate p ≠ p ∧ P.lakeMate (P.lakeMate p) = p ∧
      circleSetoid P.flipPoint P.gluePoint p (P.lakeMate p) ∧
      ∀ q, circleSetoid P.flipPoint P.gluePoint p q →
        q = p ∨ q = P.flipPoint p ∨ q = P.flipPoint (P.lakeMate p) ∨ q = P.lakeMate p := by
  obtain ⟨z, hne, hzk, hpz, hall, hz⟩ := class_of_lake hS (p := p) (by rw [hk]; decide)
  by_cases h : C.kind (C.flip p.1) = .glued
  · have e : P.lakeMate p = P.flipPoint (P.gluePoint (P.flipPoint p)) := if_pos h
    obtain rfl : z = P.lakeMate p := by
      rcases hz with rfl | ⟨-, rfl⟩
      · rw [fst_flipPoint] at hzk
        exact absurd h hzk
      · exact e.symm
    refine ⟨hne, ?_, hpz, fun q hq => by simpa [e, P.flipPoint_flipPoint] using hall q hq⟩
    rw [e, lakeMate, if_pos (by rw [fst_flipPoint, C.flip_flip, fst_gluePoint, C.kind_glue,
        fst_flipPoint, h]), P.flipPoint_flipPoint,
      P.gluePoint_gluePoint, P.flipPoint_flipPoint]
  · have e : P.lakeMate p = P.flipPoint p := if_neg h
    obtain rfl : z = P.lakeMate p := by
      rcases hz with rfl | ⟨hg, -⟩
      · exact e.symm
      · exact absurd hg h
    refine ⟨hne, ?_, hpz, fun q hq => ?_⟩
    · rw [e, lakeMate, if_neg (by rw [fst_flipPoint, C.flip_flip, hk]; decide),
          P.flipPoint_flipPoint]
    · have hg : P.gluePoint (P.flipPoint p) = P.flipPoint p :=
        P.gluePoint_eq_self (by simpa [fst_flipPoint] using h)
      have := hall q hq
      rw [hg, e] at this
      rw [e, P.flipPoint_flipPoint]
      tauto

omit hcap in
/-- The other lake point is a nearest one when the point is. -/
theorem isVerticalPoint_lakeMate {K : Finset (Fin C.size)} :
    P.IsVerticalPoint K (P.lakeMate p) ↔ P.IsVerticalPoint K p :=
  (IsEndLakes.isVerticalPoint_congr (lakeMate_spec hS hk).2.2.1).symm

end Mate

namespace IsEndSplit

variable {K : Finset (Fin C.size)} {s : Point P.count → Bool} {b : Bool}
  {W : Point P.count → Prop} (hW : P.IsEndSplit K W) (hK : P.IsEndLakes s b K)
  (hS : C.HasSteadyBridges) (hcap : C.HasSeparateCaps)
include hW hK hS

/-- **Across a nearest point of a split in a lake** is a glued region and, beyond, a point beside
the lakes. -/
theorem isEndPoint_lakeMate {p : Point P.count} (hp : W p) (hk : C.kind p.1 = .lake)
    (hv : P.IsVerticalPoint K p) :
    C.kind (C.flip p.1) = .glued ∧ P.IsEndPoint K (P.lakeMate p) := by
  obtain ⟨q, hq, hA⟩ := hK.exists_isEndPoint hv
  have hA' : P.IsEndPoint K (P.lakeMate p) := by
    rcases (lakeMate_spec hS hk).2.2.2 q hq with rfl | rfl | rfl | rfl
    · exact absurd hp (hW.not_isEndPoint _ hA)
    · exact absurd ((hW.flip p).2 hp) (hW.not_isEndPoint _ hA)
    · simpa [P.flipPoint_flipPoint] using IsEndLakes.isEndPoint_flipPoint hA
    · exact hA
  refine ⟨by_contra fun h => hW.not_isEndPoint _ hA' ?_, hA'⟩
  rw [lakeMate, if_neg h]
  exact (hW.flip p).2 hp

omit hK in
/-- Off the nearest points the other lake point is in the split with the point. -/
theorem lakeMate_iff {p : Point P.count} (hk : C.kind p.1 = .lake)
    (hv : ¬ P.IsVerticalPoint K p) : W (P.lakeMate p) ↔ W p :=
  (hW.iff_of_not_isVerticalPoint hv (lakeMate_spec hS hk).2.2.1).symm

omit hK in
/-- Outside a split the rim ends in lakes are those across its nearest points in lakes. -/
theorem isRim_compl_iff {p : Point P.count} (hk : C.kind p.1 = .lake) (hp : ¬ W p) :
    P.IsRim (fun q => ¬ W q) p ↔ W (P.lakeMate p) := by
  obtain ⟨-, -, hpm, hall⟩ := lakeMate_spec hS hk
  refine ⟨fun ⟨_, q, hq, hWq⟩ => ?_,
    fun h => ⟨⟨p, Setoid.refl' _ p, hp⟩, _, hpm, fun e => e h⟩⟩
  rcases hall q hq with rfl | rfl | rfl | rfl
  · exact absurd (not_not.1 hWq) hp
  · exact absurd ((hW.flip p).1 (not_not.1 hWq)) hp
  · exact (hW.flip _).1 (not_not.1 hWq)
  · exact not_not.1 hWq

include hcap

/-- **The ends in lakes of what is left out** are across the nearest points of the split. -/
theorem lakeEnds_compl :
    P.lakeEnds (fun q => ¬ W q) =
      Nat.card {p : Point P.count // W p ∧ C.kind p.1 = .lake ∧ P.IsVerticalPoint K p} := by
  refine Nat.card_congr
    { toFun := fun p => ⟨P.lakeMate p.1, (hW.isRim_compl_iff hS p.2.2.1 p.2.1).1 p.2.2.2,
        kind_lakeMate hS hcap p.2.2.1, ?_⟩
      invFun := fun p => ⟨P.lakeMate p.1,
        hW.not_isEndPoint _ (hW.isEndPoint_lakeMate hK hS p.2.1 p.2.2.1 p.2.2.2).2,
        kind_lakeMate hS hcap p.2.2.1, ?_⟩
      left_inv := fun p => Subtype.ext (lakeMate_spec hS p.2.2.1).2.1
      right_inv := fun p => Subtype.ext (lakeMate_spec hS p.2.2.1).2.1 }
  · obtain ⟨p, hp, hk, hr⟩ := p
    rw [isVerticalPoint_lakeMate hS hk]
    by_contra hv
    exact hp ((hW.lakeMate_iff hS hk hv).1 ((hW.isRim_compl_iff hS hk hp).1 hr))
  · obtain ⟨p, hp, hk, hv⟩ := p
    obtain ⟨-, hm₂, hpm, -⟩ := lakeMate_spec hS hk
    refine ⟨⟨_, Setoid.refl' _ _,
      hW.not_isEndPoint _ (hW.isEndPoint_lakeMate hK hS hp hk hv).2⟩,
      p, Setoid.symm' _ hpm, fun h => h hp⟩

omit hK in
/-- **A split has evenly many nearest points in lakes**: its lake points are paired along the arcs
and, off the nearest ones, across the edges. -/
theorem two_dvd_card_lakeVertical :
    2 ∣ Nat.card {p : Point P.count // W p ∧ C.kind p.1 = .lake ∧ P.IsVerticalPoint K p} := by
  classical
  have hall : 2 ∣ (Finset.univ.filter fun p : Point P.count => W p ∧ C.kind p.1 = .lake).card :=
    (Equiv.Perm.even_card_of_involutive (fun p _ => P.arc_arc p) (fun p _ => P.arc_ne p)
      fun p hp => by
      simpa [hW.arc, P.kind_arc] using hp).two_dvd
  have hoff : 2 ∣ ((Finset.univ.filter fun p : Point P.count => W p ∧ C.kind p.1 = .lake).filter
      fun p => ¬ P.IsVerticalPoint K p).card := by
    let f : Point P.count → Point P.count :=
      fun p => if C.kind p.1 = .lake then P.lakeMate p else p
    refine (Equiv.Perm.even_card_of_involutive (f := f) (fun p _ => ?_) (fun p hp => ?_)
      fun p hp => ?_).two_dvd
    · by_cases hk : C.kind p.1 = .lake
      · simp [f, hk, kind_lakeMate hS hcap hk, (lakeMate_spec hS hk).2.1]
      · simp [f, hk]
    rotate_left
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      obtain ⟨⟨hp, hk⟩, hv⟩ := hp
      simp only [f, if_pos hk, isVerticalPoint_lakeMate hS hk]
      exact ⟨⟨(hW.lakeMate_iff hS hk hv).2 hp, kind_lakeMate hS hcap hk⟩, hv⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simpa [f, hp.1.2] using (lakeMate_spec hS hp.1.2).1
  have hsum := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun p : Point P.count => W p ∧ C.kind p.1 = .lake)
    fun p => P.IsVerticalPoint K p
  rw [Finset.filter_filter] at hsum
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [and_assoc] at hsum
  omega

omit hS hcap

variable (hP : P.IsConnected)
include hP

/-- **What a split leaves out of a connected surface is connected**: it holds the curves beside
the lakes, and every other component beside the split ends at one of them. -/
theorem connected_compl (p q : Point P.count) (hp : ¬ W p) (hq : ¬ W q) :
    Relation.EqvGen (P.IsPieceStep fun x => ¬ W x) p q := by
  let R : Point P.count → Point P.count → Prop :=
    Relation.EqvGen (P.IsPieceStep fun x => ¬ W x)
  let a : ∀ e, e ∈ K → Point P.count := fun e he => ⟨C.rot e, ⟨0, hK.count_rot_pos he⟩⟩
  have hU : ∀ e he, ¬ W (a e he) ∧ ¬ W (P.flipPoint (a e he)) := fun e he =>
    ⟨hW.not_isEndPoint _ (hK.isEndPoint he),
      hW.not_isEndPoint _ (IsEndLakes.isEndPoint_flipPoint (hK.isEndPoint he))⟩
  have hflip : ∀ x, ¬ W x → R x (P.flipPoint x) := fun x hx =>
    .rel _ _ ⟨hx, mt (hW.flip x).1 hx, .inr (.inl rfl)⟩
  have hnext : ∀ e he, R (a e he) (a (C.next e) (hK.next_mem e he)) := fun e he => by
    refine .trans _ _ _ (.rel _ (P.arc (a e he)) ⟨(hU e he).1,
      fun h => (hU e he).1 ((hW.arc _).1 h), .inl rfl⟩) ?_
    rw [(hK.isEndLake e he).arc_eq e (Perm.SameCycle.refl _ _) _
      (hK.count_rot_pos (hK.next_mem e he))]
    exact .symm _ _ (hflip _ (hU _ (hK.next_mem e he)).1)
  have hA : ∀ e he e' he', R (a e he) (a e' he') := by
    intro e he e' he'
    suffices h : ∀ x y, Relation.EqvGen (fun x y => x ∈ K ∧ y ∈ K ∧ IsEndStep x y) x y →
        (x ∈ K ↔ y ∈ K) ∧ ∀ hx hy, R (a x hx) (a y hy) from
            (h e e' (hK.connected e he e' he')).2 he he'
    intro x y h
    induction h with
    | rel x y h =>
      obtain ⟨hx, hy, rfl | ⟨hg, rfl⟩⟩ := h
      · exact ⟨iff_of_true hx hy, fun _ _ => hnext x hx⟩
      refine ⟨iff_of_true hx hy, fun _ _ => .trans _ _ _ ?_ (.symm _ _ (hnext _ hy))⟩
      have hn := hK.next_mem _ hy
      have hkv : C.kind (C.rot x) = .glued := (kind_rot x).trans hg
      have hd : C.rot (C.next (C.flip (C.glue (C.flip x)))) = C.flip (C.glue (C.rot x)) := by
        have h := rot_flip_glue_of_glued hkv
        rw [C.rot_rot_rot] at h
        rw [next_flip, ← h, C.rot_rot_rot]
      have e : P.flipPoint (P.gluePoint (a x hx)) =
          a (C.next (C.flip (C.glue (C.flip x)))) hn := by
        rw [flipPoint_gluePoint_first hkv _ (hd ▸ hK.count_rot_pos hn)]
        exact Point.ext_val hd.symm rfl
      rw [← e]
      have hgW : ¬ W (P.gluePoint (a x hx)) := fun h => (hU _ hn).1 (e ▸ (hW.flip _).2 h)
      exact .trans _ _ _ (.rel _ _ ⟨(hU x hx).1, hgW, .inr (.inr rfl)⟩) (hflip _ hgW)
    | refl x => exact ⟨Iff.rfl, fun _ _ => .refl _⟩
    | symm x y _ ih => exact ⟨ih.1.symm, fun hy hx => .symm _ _ (ih.2 hx hy)⟩
    | trans x y z _ _ ih ih' =>
      exact ⟨ih.1.trans ih'.1, fun hx hz =>
        .trans _ _ _ (ih.2 hx (ih.1.1 hx)) (ih'.2 (ih.1.1 hx) hz)⟩
  obtain ⟨e₀, he₀⟩ := hK.nonempty
  let S : Point P.count → Prop := fun x => W x ∨ R (a e₀ he₀) x
  have hA' : ∀ x, P.IsEndPoint K x → R (a e₀ he₀) x := by
    rintro x ⟨e, he, -, rfl | rfl⟩
    · exact hA e₀ he₀ e he
    · exact .trans _ _ _ (hA e₀ he₀ e he) (hflip _ (hU e he).1)
  have step : ∀ x y, (y = P.arc x ∨ y = P.flipPoint x ∨ y = P.gluePoint x) → S x → S y := by
    intro x y hxy hx
    by_cases hy : W y
    · exact .inl hy
    by_cases hx' : W x
    · rcases hxy with rfl | rfl | rfl
      exacts [absurd ((hW.arc x).2 hx') hy, absurd ((hW.flip x).2 hx') hy,
        .inr (hA' _ (hW.glue x hx' hy))]
    · exact .inr (.trans _ _ _ (hx.resolve_left hx') (.rel _ _ ⟨hx', hy, hxy⟩))
  have hS : ∀ x y, Relation.EqvGen
      (fun x y => y = P.arc x ∨ y = P.flipPoint x ∨ y = P.gluePoint x) x y → (S x ↔ S y) := by
    intro x y h
    induction h with
    | rel x y h =>
      refine ⟨step x y h, step y x ?_⟩
      rcases h with rfl | rfl | rfl
      exacts [.inl (P.arc_arc x).symm, .inr (.inl (P.flipPoint_flipPoint x).symm),
        .inr (.inr (P.gluePoint_gluePoint x).symm)]
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  have to_root : ∀ x, ¬ W x → R (a e₀ he₀) x := fun x hx =>
    ((hS _ x (hP _ x)).1 (.inr (.refl _))).resolve_left hx
  exact .trans _ _ _ (.symm _ _ (to_root p hp)) (to_root q hq)

variable (hne : ∃ p, W p)
include hne

/-- The rest has a frontier. -/
theorem exists_frontier_compl : ∃ p, P.IsFrontier (fun q => ¬ W q) p := by
  by_contra! hno
  obtain ⟨p, hp⟩ := hne
  obtain ⟨e, he⟩ := hK.nonempty
  suffices h : ∀ x y, Relation.EqvGen
      (fun x y => y = P.arc x ∨ y = P.flipPoint x ∨ y = P.gluePoint x) x y → (W x ↔ W y) from
    hW.not_isEndPoint _ (hK.isEndPoint he) ((h p _ (hP p _)).1 hp)
  intro x y h
  induction h with
  | rel x y h =>
    rcases h with rfl | rfl | rfl
    · exact (hW.arc x).symm
    · exact (hW.flip x).symm
    · refine ⟨fun h => by_contra fun h' => hno (P.gluePoint x) ⟨h', ?_⟩,
        fun h => by_contra fun h' => hno x ⟨h', fun e => e h⟩⟩
      rw [P.gluePoint_gluePoint]
      exact fun e => e h
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- **The rest is at most a disc.** -/
theorem openEuler_compl_le_one : P.openEuler (fun q => ¬ W q) ≤ 1 :=
  openEuler_le_one (fun p => not_congr (hW.arc p)) (fun p => not_congr (hW.flip p))
    (hW.connected_compl hK hP) (hW.exists_frontier_compl hK hP hne)

omit hP hne

variable (hs : P.IsCoorientation s)
  (hm : ∀ d, C.mark d = true → C.kind d = .lake ∧ C.kind (C.flip d) = .lake)
include hS hcap hs hm

/-- **The bound beside the old surface**, told by the nearest points of the split in lakes. -/
theorem endBound_add_le :
    P.endBound K W +
        4 * (Nat.card {p : Point P.count // W p ∧ C.kind p.1 = .lake ∧ P.IsVerticalPoint K p} : ℤ) +
        Nat.card {p : Point P.count // ¬ W p ∧ C.kind p.1 = .lake ∧ C.mark p.1 = true} ≤
      2 * P.linearCost + 8 * P.openEuler (fun q => ¬ W q) +
        2 * (Nat.card {p : Point P.count // W p ∧ C.kind p.1 = .lake ∧ P.IsVerticalPoint K p ∧
          C.mark (P.seam K p) = true} : ℤ) := by
  classical
  have h := hW.endBound_le hK hS hcap hs hm
  rw [hW.lakeEnds_compl hK hS hcap, ← Nat.cast_sum, hW.sum_newCount hK hS hcap hs hm] at h
  push_cast at h
  exact h

/-- Twice the crossings of the pushed split. -/
theorem two_mul_crossings_part :
    2 * (part (hW.isPartition_endKeep hK hS hcap hs)).crossings =
      Nat.card {p : Point P.count // W p ∧ C.kind p.1 = .lake ∧ C.mark p.1 = true} +
        2 * Nat.card {p : Point P.count // W p ∧ C.kind p.1 = .lake ∧ P.IsVerticalPoint K p ∧
          C.mark (P.seam K p) = true} := by
  classical
  rw [Pattern.two_mul_crossings, ← hW.sum_partCount_inner_marked hm,
    ← hW.sum_newCount hK hS hcap hs hm, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun d _ => congrFun (hW.count_part_endKeep hK hS hcap hs) d

omit hm in
/-- A split with a nearest point in a lake reaches the lakes when pushed. -/
theorem exists_lake_part {p : Point P.count} (hp : W p) (hk : C.kind p.1 = .lake)
    (hv : P.IsVerticalPoint K p) :
    ∃ x : Point (part (hW.isPartition_endKeep hK hS hcap hs)).count, C.kind x.1 = .lake := by
  obtain ⟨hn, hl⟩ := hW.isNewIn_seam hK hS hcap hs hp hk hv
  have hc : 0 < (part (hW.isPartition_endKeep hK hS hcap hs)).count (P.seam K p) := by
    rw [hW.count_part_endKeep hK hS hcap hs]
    simp [newCount, hn]
  rcases hl with h | h
  · exact ⟨⟨_, ⟨0, hc⟩⟩, h⟩
  · exact ⟨⟨C.flip (P.seam K p), ⟨0, by rwa [Pattern.count_flip]⟩⟩, h⟩

end IsEndSplit

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
