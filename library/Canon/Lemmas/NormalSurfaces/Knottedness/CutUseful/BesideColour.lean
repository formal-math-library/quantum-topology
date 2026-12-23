/-
A colour of a surface with the arcs of a parallel surface in the lakes.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.Cut
import Canon.Lemmas.NormalSurfaces.Knottedness.LakeSide
import Canon.Lemmas.NormalSurfaces.Knottedness.PushoffBound

/-!
# Colours beside pushed regions

Let a surface have in the lakes the points and arcs of the surface parallel to pushable regions
`M`, and let a colouring of it be false on `M` and on the sides of the cuts. Then it is false on
the bands beside `M`, so only the gaps between the marks of the edges off `M` can be coloured,
those of one region are on one face, and a region with an edge beside `M` is either wholly beside
it or coloured.

## Main definitions

* `PatternedComplex.Pattern.IsUnionDart`: the darts of the side made up of `M` and the colour.
* `PatternedComplex.Pattern.IsBesideColour`: what is asked of the surface and its colour.
* `PatternedComplex.Pattern.middleGap`: the gap between the marks of an edge.

## Main results

* `PatternedComplex.Pattern.IsBesideColour.faceSetoid_middleGap`.
* `PatternedComplex.Pattern.IsBesideColour.isUnionDart_boundaryMate`: the side is one from both
  sides of an edge.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function

variable {C : PatternedComplex} {M : Finset (Fin C.size)}

/-- A lake off a pushable set lies beside it just if its mate is in it. -/
theorem IsPushable.flip_mem_iff_boundaryMate_mem (h : C.IsPushable M) (hs : C.HasSteadyBridges)
    {u : Fin C.size} (hu : C.kind u ≠ .glued) (hM : u ∉ M) :
    C.flip u ∈ M ↔ C.boundaryMate u ∈ M := by
  by_cases hf : C.kind (C.flip u) = .glued
  · rw [hs.boundaryMate_eq_flip_glue_flip hu hf, h.flip_glue_mem, C.flip_flip]
    exact iff_of_false (fun e => h.not_glued _ e hf) hM
  · rw [boundaryMate_eq_flip hu hf]

/-- A mark near the tail of the mate is one near the head. -/
theorem IsPushable.isTailMark_boundaryMate (h : C.IsPushable M) (hs : C.HasSteadyBridges)
    {u : Fin C.size} (hu : C.kind u ≠ .glued) :
    IsTailMark M (C.boundaryMate u) ↔ IsHeadMark M u := by
  by_cases hf : C.kind (C.flip u) = .glued
  · rw [hs.boundaryMate_eq_flip_glue_flip hu hf, h.isTailMark_flip, h.isHeadMark_glue hf,
      h.isTailMark_flip]
  · rw [boundaryMate_eq_flip hu hf, h.isTailMark_flip]

namespace Pattern

variable {D : C.Pattern} {M : Finset (Fin (C.cut D).size)} {T : (C.cut D).Pattern}
  {colR : Place T.count → Bool}

variable (M colR) in
/-- A dart of the side: in the pieces, in a region wholly beside them, or in a region with a gap
of the side of the parallel surface. -/
def IsUnionDart (u : Fin (C.cut D).size) : Prop :=
  u ∈ M ∨ IsBandRegion M u ∨ ∃ g, (C.cut D).SameRegion u g.1 ∧ colR g = true

/-- What is asked of a surface beside pieces and of its colour. -/
structure IsBesideColour (D : C.Pattern) (M : Finset (Fin (C.cut D).size))
    (T : (C.cut D).Pattern) (colR : Place T.count → Bool) : Prop where
  /-- In the lakes it has the points of the parallel surface. -/
  count : ∀ u, (C.cut D).kind u = .lake →
    T.count u = markCount (IsTailMark M) (IsHeadMark M) u
  /-- In the lakes it has the arcs of the parallel surface. -/
  arc : ∀ (h : (C.cut D).IsPushable M) (q : Point T.count), (C.cut D).kind q.1 = .lake →
    ∀ hq : q.2.1 < (pushoff h).count q.1,
      (T.arc q).1 = ((pushoff h).arc ⟨q.1, ⟨q.2.1, hq⟩⟩).1 ∧
      (T.arc q).2.1 = ((pushoff h).arc ⟨q.1, ⟨q.2.1, hq⟩⟩).2.1
  /-- The colour is one of the surface. -/
  colouring : T.IsColouring colR
  /-- It is false on the pieces. -/
  near : ∀ u ∈ M, ∀ i, colR ⟨u, i⟩ = false
  /-- It is false on the sides of the cuts. -/
  cut : ∀ p i, colR ⟨cutEquiv D (.along p), i⟩ = false
  /-- It is false in the copies. -/
  copy : ∀ p i, colR ⟨cutEquiv D (.beside p), i⟩ = false

open Classical in
variable (M T) in
/-- The gap between the points at the two ends of an edge. -/
noncomputable def middleGap (u : Fin (C.cut D).size) : Place T.count :=
  ⟨u, ⟨min (if IsTailMark M u then 1 else 0) (T.count u), Nat.lt_succ_of_le (min_le_right _ _)⟩⟩

namespace IsBesideColour

variable (hB : IsBesideColour D M T colR) {u : Fin (C.cut D).size}
  (hk : (C.cut D).kind u = .lake)
include hB hk

/-- The number of the middle gap. -/
theorem val_middleGap [Decidable (IsTailMark M u)] :
    (middleGap M T u).2.1 = if IsTailMark M u then 1 else 0 := by
  classical
  show min _ (T.count u) = _
  rw [hB.count u hk, markCount]
  split_ifs <;> simp

variable (h : (C.cut D).IsPushable M) (hs : C.HasSteadyBridges)
include h hs

/-- Beside the pieces the colour is false. -/
theorem apply_band (hM : u ∉ M) (hf : (C.cut D).flip u ∈ M) (i : Fin (T.count u + 1)) :
    colR ⟨u, i⟩ = false := by
  have h0 : T.count u = 0 := by
    rw [hB.count u hk]
    exact markCount_eq_zero (fun e => e.2.1 hf) fun e => e.2.1 hf
  rw [← hB.colouring.apply_mateGap (x := ⟨u, i⟩) hk]
  exact hB.near _ ((h.flip_mem_iff_boundaryMate_mem (hs.cut D) (by simp [hk]) hM).1 hf) _

/-- Only middle gaps away from the pieces can be coloured. -/
theorem eq_middleGap {i : Fin (T.count u + 1)} (hc : colR ⟨u, i⟩ = true) :
    u ∉ M ∧ (C.cut D).flip u ∉ M ∧ (⟨u, i⟩ : Place T.count) = middleGap M T u := by
  classical
  have hM : u ∉ M := fun e => by simp [hB.near u e i] at hc
  have hf : (C.cut D).flip u ∉ M := fun e => by simp [hB.apply_band hk h hs hM e i] at hc
  refine ⟨hM, hf, Place.ext_val rfl ?_⟩
  rw [hB.val_middleGap hk]
  have hi : i.1 ≤ markCount (IsTailMark M) (IsHeadMark M) u :=
    (Nat.lt_succ_iff.1 i.2).trans_eq (hB.count u hk)
  have ht : IsTailMark M u → i.1 ≠ 0 := fun ⟨_, _, ht⟩ hi0 => by
    set v := (C.cut D).next⁻¹ u with hv
    have hvu : (C.cut D).next v = u := (C.cut D).next.apply_symm_apply u
    have hvk : (C.cut D).kind v = .lake :=
      ((C.cut D).kind_next v).symm.trans ((congrArg (C.cut D).kind hvu).trans hk)
    have hvM : v ∉ M := h.next_inv_notMem hM
    have h0 : T.count v = 0 := by
      rw [hB.count v hvk]
      exact markCount_eq_zero (fun e => e.2.1 ht) fun e => e.2.1 ht
    have hn : T.nextGap ⟨v, 0⟩ = ⟨u, i⟩ := by
      rw [nextGap, dif_neg (by simp [h0])]
      exact Place.ext_val hvu hi0.symm
    rw [← hn, hB.colouring.apply_nextGap (x := ⟨v, 0⟩) hvk, hB.apply_band hvk h hs hvM ht] at hc
    cases hc
  have hh : IsHeadMark M u → i.1 ≠ T.count u := fun ⟨_, _, hh⟩ hi1 => by
    have hn : T.nextGap ⟨u, i⟩ = ⟨(C.cut D).next u, 0⟩ := by
      rw [nextGap, dif_neg (by simp [hi1])]
    have := hB.apply_band (u := (C.cut D).next u) (((C.cut D).kind_next u).trans hk) h hs
      (fun e => hM ((h.next_mem u).1 e)) hh 0
    rw [← hn, hB.colouring.apply_nextGap (x := ⟨u, i⟩) hk, hc] at this
    cases this
  show i.1 = _
  have hcnt := hB.count u hk
  simp only [markCount] at hcnt hi
  by_cases a : IsTailMark M u <;> by_cases b : IsHeadMark M u <;>
    simp only [a, b, if_true, if_false] at hcnt hi ⊢
  · have := ht a
    have := hh b
    omega
  · have := ht a
    omega
  · have := hh b
    omega
  · omega

/-- At an edge with a point the middle gap is coloured. -/
theorem middleGap_of_mark (hm : IsTailMark M u ∨ IsHeadMark M u) :
    colR (middleGap M T u) = true := by
  classical
  have hpos : 0 < T.count u := by
    rw [hB.count u hk, markCount]
    rcases hm with e | e <;> simp [e]
  let q : Point T.count := ⟨u, ⟨0, hpos⟩⟩
  have hflip := hB.colouring.point q hk
  have hor : colR q.place = true ∨ colR (T.gapBefore q) = true := by
    rw [hflip]
    cases colR (T.gapBefore q) <;> simp
  rcases hor with e | e
  · obtain ⟨-, -, he⟩ := hB.eq_middleGap hk h hs (i := q.place.2) e
    exact he ▸ e
  · obtain ⟨-, -, he⟩ := hB.eq_middleGap hk h hs (i := (T.gapBefore q).2) e
    exact he ▸ e

omit hs in
/-- The face of a middle gap goes on to the next edge off the pieces. -/
theorem nextGap_middleGap (hM : u ∉ M) (hf : (C.cut D).flip u ∉ M) :
    T.nextGap (middleGap M T u) = middleGap M T
      (firstReturn (C.cut D).next (fun e => (C.cut D).flip e ∉ M) ⟨u, hf⟩).1 := by
  classical
  set e := (firstReturn (C.cut D).next (fun e => (C.cut D).flip e ∉ M) ⟨u, hf⟩).1 with he
  have hek : (C.cut D).kind e = .lake :=
    ((C.cut D).kind_eq_of_sameRegion
      (Perm.sameCycle_pow_right.2 (Perm.SameCycle.refl _ _))).trans hk
  have hval := hB.val_middleGap hk
  by_cases hh : IsHeadMark M u
  · have het : IsTailMark M e := h.isTailMark_firstReturn hh
    have hlt : (middleGap M T u).2.1 < T.count u := by
      rw [hval, hB.count u hk, markCount, if_pos hh]
      split_ifs <;> omega
    rw [nextGap, dif_pos (show (middleGap M T u).2.1 < T.count (middleGap M T u).1 from hlt)]
    let q : Point T.count := ⟨u, ⟨(middleGap M T u).2.1, hlt⟩⟩
    have hq : q.2.1 < (pushoff h).count q.1 := by
      show _ < markCount (IsTailMark M) (IsHeadMark M) u
      rw [← hB.count u hk]
      exact hlt
    obtain ⟨h1, h2⟩ := hB.arc h q hk hq
    have hqh : (⟨q.1, ⟨q.2.1, hq⟩⟩ : Point (pushoff h).count) = headPoint hh := by
      refine Point.ext_val rfl ?_
      show (middleGap M T u).2.1 = markCount (IsTailMark M) (IsHeadMark M) u - 1
      rw [hval, markCount, if_pos hh]
      split_ifs <;> rfl
    have harc : (pushoff h).arc (headPoint hh) = tailPoint het :=
      h.isRunMarking.markArc_headPoint hh
    rw [hqh, harc] at h1 h2
    refine Place.ext_val h1 ?_
    show (T.arc q).2.1 + 1 = (middleGap M T e).2.1
    rw [h2, hB.val_middleGap hek, if_pos het]
    rfl
  · have hnlt : ¬ (middleGap M T u).2.1 < T.count u := by
      rw [hval, hB.count u hk, markCount, if_neg hh]
      omega
    rw [nextGap, dif_neg (show ¬ (middleGap M T u).2.1 < T.count (middleGap M T u).1 from hnlt)]
    have hfn : (C.cut D).flip ((C.cut D).next u) ∉ M := fun e => hh ⟨hM, hf, e⟩
    have heq : e = (C.cut D).next u := by
      have ht : returnTime (C.cut D).next (fun e => (C.cut D).flip e ∉ M) ⟨u, hf⟩ = 0 :=
        returnTime_eq (by rw [zero_add, pow_one]; exact hfn) fun j hj => absurd hj (by omega)
      rw [he]
      show ((C.cut D).next ^ (returnTime _ _ _ + 1)) u = _
      rw [ht, zero_add, pow_one]
    have hnt : ¬ IsTailMark M e := fun ⟨_, _, ht⟩ => hf (by
      rwa [heq, show ∀ x, (C.cut D).next⁻¹ ((C.cut D).next x) = x from
        (C.cut D).next.symm_apply_apply] at ht)
    exact Place.ext_val heq.symm (by rw [hB.val_middleGap hek, if_neg hnt]; rfl)

omit hs in
/-- The middle gaps of one region are on one face. -/
theorem faceSetoid_middleGap {v : Fin (C.cut D).size} (hM : u ∉ M)
    (hf : (C.cut D).flip u ∉ M) (hv : (C.cut D).flip v ∉ M)
    (hr : (C.cut D).SameRegion u v) :
    T.faceSetoid (middleGap M T u) (middleGap M T v) := by
  classical
  obtain ⟨k, rfl⟩ := hr.exists_nat_pow_eq
  clear hr
  induction k using Nat.strong_induction_on generalizing u with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · exact Setoid.refl' _ _
    set t := returnTime (C.cut D).next (fun e => (C.cut D).flip e ∉ M) ⟨u, hf⟩ with ht
    have hle : t < k := not_le.1 fun hle => not_mem_of_le_returnTime hpos hle hv
    set e := (firstReturn (C.cut D).next (fun e => (C.cut D).flip e ∉ M) ⟨u, hf⟩) with he
    have hsame : ((C.cut D).next ^ (k - (t + 1))) e.1 = ((C.cut D).next ^ k) u := by
      show _ = _
      rw [he]
      show ((C.cut D).next ^ (k - (t + 1))) (((C.cut D).next ^ (t + 1)) u) = _
      rw [← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hle]
    have hek : (C.cut D).kind e.1 = .lake :=
      ((C.cut D).kind_eq_of_sameRegion
        (Perm.sameCycle_pow_right.2 (Perm.SameCycle.refl _ _))).trans hk
    refine Setoid.trans' _ (Relation.EqvGen.rel _ _ (hB.nextGap_middleGap hk h hM hf).symm) ?_
    rw [← hsame]
    exact ih (k - (t + 1)) (by omega) hek (h.pow_next_notMem hM _) e.2 (by rwa [hsame])

omit hs in
/-- The middle gaps of one region have one colour. -/
theorem middleGap_eq_of_sameRegion {v : Fin (C.cut D).size} (hM : u ∉ M)
    (hf : (C.cut D).flip u ∉ M) (hv : (C.cut D).flip v ∉ M)
    (hr : (C.cut D).SameRegion u v) :
    colR (middleGap M T v) = colR (middleGap M T u) := by
  have key : ∀ x y, T.faceSetoid x y →
      ((C.cut D).kind y.1 = (C.cut D).kind x.1) ∧
        ((C.cut D).kind x.1 = .lake → colR y = colR x) := by
    intro x y hxy
    induction hxy with
    | rel x y hxy =>
      subst hxy
      exact ⟨T.kind_nextGap x, fun hx => hB.colouring.apply_nextGap hx⟩
    | refl x => exact ⟨rfl, fun _ => rfl⟩
    | symm x y _ ih => exact ⟨ih.1.symm, fun hy => (ih.2 (ih.1.symm.trans hy)).symm⟩
    | trans x y z _ _ ih ih' =>
      exact ⟨ih'.1.trans ih.1, fun hx => (ih'.2 (ih.1.trans hx)).trans (ih.2 hx)⟩
  exact (key _ _ (hB.faceSetoid_middleGap hk h hM hf hv hr)).2 hk

/-- A region beside the pieces is in the side. -/
theorem isUnionDart_of_flip_mem (hM : u ∉ M) (hf : (C.cut D).flip u ∈ M) :
    IsUnionDart M colR u := by
  by_cases hr : IsBandRegion M u
  · exact Or.inr (Or.inl hr)
  · have hhead := h.isHeadMark_runStart hM hr hf
    have hreg : (C.cut D).SameRegion u (runStart M u) := by
      classical
      rw [runStart, dif_pos (IsPushable.exists_off hM hr)]
      exact Perm.sameCycle_inv.1 (Perm.sameCycle_pow_right.2 (Perm.SameCycle.refl _ _))
    exact Or.inr (Or.inr ⟨_, hreg, hB.middleGap_of_mark
      (((C.cut D).kind_eq_of_sameRegion hreg).trans hk) h hs (Or.inr hhead)⟩)

/-- Away from the pieces the side is that of the middle gap. -/
theorem isUnionDart_iff (hM : u ∉ M) (hf : (C.cut D).flip u ∉ M) :
    IsUnionDart M colR u ↔ colR (middleGap M T u) = true := by
  refine ⟨?_, fun e => Or.inr (Or.inr ⟨middleGap M T u, Perm.SameCycle.refl _ _, e⟩)⟩
  rintro (e | e | ⟨g, hg, hc⟩)
  · exact absurd e hM
  · exact absurd e.flip_mem hf
  · obtain ⟨-, hgf, he⟩ := hB.eq_middleGap (((C.cut D).kind_eq_of_sameRegion hg).trans hk) h hs
      (i := g.2) hc
    rw [← hB.middleGap_eq_of_sameRegion hk h hM hf hgf hg, ← he]
    exact hc

/-- The side is one from both sides of an edge. -/
theorem isUnionDart_boundaryMate (hsep : (C.cut D).HasSeparateCaps)
    (hU : IsUnionDart M colR u) : IsUnionDart M colR ((C.cut D).boundaryMate u) := by
  classical
  have hne : (C.cut D).kind u ≠ .glued := by simp [hk]
  have hmk := hsep u hk
  have hmne : (C.cut D).kind ((C.cut D).boundaryMate u) ≠ .glued := by simp [hmk]
  by_cases hmM : (C.cut D).boundaryMate u ∈ M
  · exact Or.inl hmM
  have hiff := h.flip_mem_iff_boundaryMate_mem (hs.cut D) hmne hmM
  rw [boundaryMate_boundaryMate] at hiff
  by_cases huM : u ∈ M
  · exact hB.isUnionDart_of_flip_mem hmk h hs hmM (hiff.2 huM)
  have huf : (C.cut D).flip u ∉ M := fun e =>
    hmM ((h.flip_mem_iff_boundaryMate_mem (hs.cut D) hne huM).1 e)
  have hmf : (C.cut D).flip ((C.cut D).boundaryMate u) ∉ M := fun e => huM (hiff.1 e)
  refine (hB.isUnionDart_iff hmk h hs hmM hmf).2 ?_
  have e : middleGap M T ((C.cut D).boundaryMate u) = T.mateGap (middleGap M T u) := by
    refine Place.ext_val rfl ?_
    rw [hB.val_middleGap hmk, val_mateGap, hB.val_middleGap hk,
      show (middleGap M T u).1 = u from rfl, hB.count u hk, markCount,
      h.isTailMark_boundaryMate (hs.cut D) hne]
    split_ifs <;> rfl
  rw [e, hB.colouring.apply_mateGap (x := middleGap M T u) hk]
  exact (hB.isUnionDart_iff hk h hs huM huf).1 hU

end IsBesideColour

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex
