/-
Colours for the boundary of a surface from values mod two at the vertices.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.LakeSide
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.CharP.Two

/-!
# Colourings from potentials

The numbers of points on the edges of the lakes, taken mod two, sum to zero round every lake, as
the arcs pair the points. When they are the changes of values at the vertices, the arcs part the
lakes into two colours.

## Main results

* `PatternedComplex.Pattern.apply_arc_of_steps`: across an arc.
* `PatternedComplex.Pattern.exists_isColouring_of_potential`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv Function

variable {C : PatternedComplex} (P : C.Pattern)

/-- The places of points up to a number of steps from a place. -/
def pointSteps (x : Place P.count) (k : ℕ) : Finset ℕ :=
  (Finset.Ioc 0 k).filter fun j => ((succPlace P.count)^[j] x).2.1 ≠ 0

/-- Strictly between the ends of an arc lies an even number of points. -/
theorem card_pointSteps_eq_zero (p : Point P.count) {K : ℕ}
    (hK : (succPlace P.count)^[K] p.place = (P.arc p).place)
    (hmin : ∀ j < K, (succPlace P.count)^[j] p.place ≠ (P.arc p).place) :
    ((P.pointSteps p.place (K - 1)).card : ZMod 2) = 0 := by
  classical
  have hinj : ∀ i j, i ≤ K → j ≤ K →
      (succPlace P.count)^[i] p.place = (succPlace P.count)^[j] p.place → i = j := by
    have : ∀ i j, i < j → j ≤ K →
        (succPlace P.count)^[i] p.place ≠ (succPlace P.count)^[j] p.place := fun i j hij hj e => by
      refine hmin (K - j + i) (by omega) ?_
      rw [iterate_add_apply, e, ← iterate_add_apply, Nat.sub_add_cancel hj, hK]
    intro i j hi hj e
    rcases lt_trichotomy i j with h | h | h
    · exact absurd e (this i j h hj)
    · exact h
    · exact absurd e.symm (this j i h hi)
  have hpair : ∀ j ∈ P.pointSteps p.place (K - 1), ∃ k, k ∈ P.pointSteps p.place (K - 1) ∧
      P.chordPerm ((succPlace P.count)^[j] p.place) = (succPlace P.count)^[k] p.place := by
    intro j hj
    simp only [pointSteps, Finset.mem_filter, Finset.mem_Ioc] at hj
    obtain ⟨⟨hj0, hjK⟩, hne⟩ := hj
    let q : Point P.count := ⟨((succPlace P.count)^[j] p.place).1,
      ⟨((succPlace P.count)^[j] p.place).2.1 - 1, by omega⟩⟩
    have hq : q.place = (succPlace P.count)^[j] p.place :=
      Place.ext_val rfl (Nat.succ_pred_eq_of_ne_zero hne)
    obtain ⟨k, hk, hke, hkK⟩ := P.between_arc p q
      ⟨j, hj0, hq.symm, fun i hi => hmin i (by omega)⟩
    have hlt : k < K := by
      by_contra h
      exact hkK K (not_lt.1 h) hK
    refine ⟨k, ?_, by rw [← hq, chordPerm_place, hke]⟩
    simp only [pointSteps, Finset.mem_filter, Finset.mem_Ioc]
    refine ⟨⟨hk, by omega⟩, ?_⟩
    rw [hke]
    exact Nat.succ_ne_zero _
  choose g hg hgc using hpair
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_involution g (fun j hj => by rw [Nat.cast_one]; decide) (fun j hj _ e => ?_)
    hg fun j hj => ?_
  · have h := hgc j hj
    rw [e] at h
    simp only [pointSteps, Finset.mem_filter] at hj
    obtain ⟨q, hq⟩ : ∃ q : Point P.count, q.place = (succPlace P.count)^[j] p.place :=
      let x := (succPlace P.count)^[j] p.place
      ⟨⟨x.1, ⟨x.2.1 - 1, by have := x.2.2; have : x.2.1 ≠ 0 := hj.2; omega⟩⟩,
        Place.ext_val rfl (Nat.succ_pred_eq_of_ne_zero hj.2)⟩
    rw [← hq, chordPerm_place] at h
    exact P.arc_ne q (Point.ext_val (congrArg (fun x : Place P.count => x.1) h)
      (Nat.succ_injective (congrArg (fun x : Place P.count => x.2.1) h)))
  · have hb : ∀ i, i ∈ P.pointSteps p.place (K - 1) → i ≤ K := fun i hi => by
      simp only [pointSteps, Finset.mem_filter, Finset.mem_Ioc] at hi
      omega
    refine hinj _ _ (hb _ (hg _ _)) (hb _ hj) ?_
    rw [← hgc _ (hg j hj), ← hgc j hj]
    exact P.chordPerm.symm_apply_apply _

/-- A value that changes by one at the points of a rim is one more before the other end of an arc
than after it. -/
theorem apply_arc_of_steps (p : Point P.count) {val : Place P.count → ZMod 2}
    (hstep : ∀ x, C.SameRegion p.1 x.1 →
      val (succPlace P.count x) = val x + if (succPlace P.count x).2.1 = 0 then 0 else 1) :
    val (P.arc p).place = val (P.gapBefore p) := by
  classical
  have hex : ∃ k, (succPlace P.count)^[k] p.place = (P.arc p).place :=
    exists_iterate_succPlace_eq (P.sameRegion_arc p)
  set K := Nat.find hex
  have hK : (succPlace P.count)^[K] p.place = (P.arc p).place := Nat.find_spec hex
  have hK0 : 0 < K := Nat.pos_of_ne_zero fun e => P.arc_ne p <| by
    rw [e] at hK
    exact (Point.ext_val (congrArg (fun x : Place P.count => x.1) hK.symm)
      (Nat.succ_injective (congrArg (fun x : Place P.count => x.2.1) hK.symm)))
  have hreg : ∀ k, C.SameRegion p.1 ((succPlace P.count)^[k] p.place).1 :=
    sameRegion_iterate_succPlace p.place
  have hwalk : ∀ k, val ((succPlace P.count)^[k] p.place) =
      val p.place + ((P.pointSteps p.place k).card : ZMod 2) := by
    intro k
    induction k with
    | zero => simp [pointSteps]
    | succ k ih =>
      have e : (succPlace P.count)^[k + 1] p.place =
          succPlace P.count ((succPlace P.count)^[k] p.place) := iterate_succ_apply' _ _ _
      rw [e, hstep _ (hreg k), ih, add_assoc]
      congr 1
      have hIoc : Finset.Ioc 0 (k + 1) = insert (k + 1) (Finset.Ioc 0 k) := by
        ext i
        simp only [Finset.mem_insert, Finset.mem_Ioc]
        omega
      simp only [pointSteps, hIoc, Finset.filter_insert]
      by_cases h1 : (succPlace P.count ((succPlace P.count)^[k] p.place)).2.1 = 0
      · rw [if_pos h1, if_neg (fun h : ((succPlace P.count)^[k + 1] p.place).2.1 ≠ 0 =>
          h (by rw [e]; exact h1)), add_zero]
      · rw [if_neg h1, if_pos (show ((succPlace P.count)^[k + 1] p.place).2.1 ≠ 0 by
          rw [e]; exact h1), Finset.card_insert_of_notMem (by simp), Nat.cast_succ]
  have hlast := hwalk (K - 1)
  rw [P.card_pointSteps_eq_zero p hK fun j hj => Nat.find_min hex hj, add_zero] at hlast
  have hfin := hstep _ (hreg (K - 1))
  rw [← iterate_succ_apply' (succPlace P.count), show (K - 1).succ = K by omega, hK, hlast,
    if_neg (show (P.arc p).place.2.1 ≠ 0 from Nat.succ_ne_zero _)] at hfin
  have hp' := hstep (P.gapBefore p) (Perm.SameCycle.refl _ _)
  rw [show succPlace P.count (P.gapBefore p) = p.place from dif_pos p.2.2,
    if_neg (show p.place.2.1 ≠ 0 from Nat.succ_ne_zero _)] at hp'
  rw [hfin, hp', add_assoc, CharTwo.add_self_eq_zero, add_zero]

open Classical in
/-- **Colours from a potential.** When the numbers mod two on the lakes are the changes of values
at the vertices, there is a colouring. -/
theorem exists_isColouring_of_potential (hsep : C.HasSeparateCaps) {c : Fin C.size → ZMod 2}
    (hc : ∀ d, C.kind d = .lake → c (C.turn d) = c d)
    (hn : ∀ d, C.kind d = .lake → c d + c (C.boundaryMate d) = P.count d) :
    ∃ col, P.IsColouring col := by
  let val : Place P.count → ZMod 2 := fun x => c x.1 + (x.2.1 : ZMod 2)
  have hmate : ∀ x : Place P.count, C.kind x.1 = .lake → val (P.mateGap x) = val x := fun x hx => by
    have h := hn x.1 hx
    have hle : x.2.1 ≤ P.count x.1 := Nat.lt_succ_iff.1 x.2.2
    simp only [val, val_mateGap, fst_mateGap, Nat.cast_sub hle, ← h]
    ring_nf
    simp [CharTwo.two_eq_zero, CharTwo.sub_eq_add, add_comm]
  have hsucc : ∀ x : Place P.count, C.kind x.1 = .lake →
      val (succPlace P.count x) = val x + if (succPlace P.count x).2.1 = 0 then 0 else 1 := by
    intro x hx
    by_cases h : x.2.1 < P.count x.1
    · have e : succPlace P.count x = ⟨x.1, ⟨x.2.1 + 1, by omega⟩⟩ := dif_pos h
      rw [e, if_neg (by simp)]
      simp [val, add_assoc]
    · have e : succPlace P.count x = ⟨C.next x.1, 0⟩ := dif_neg h
      have he : x.2.1 = P.count x.1 := by have := x.2.2; omega
      have hm : C.kind (C.boundaryMate x.1) = .lake := hsep _ hx
      have h1 := hc _ hm
      rw [turn_apply, boundaryMate_boundaryMate] at h1
      rw [e, if_pos (show (0 : Fin (P.count (C.next x.1) + 1)).1 = 0 from rfl)]
      simp only [val, h1, he, ← hn x.1 hx]
      rw [← add_assoc, CharTwo.add_self_eq_zero]
      simp
  let col : Place P.count → Bool := fun x =>
    if h : ∃ y, P.gapSetoid x y ∧ C.kind y.1 = .lake then decide (val h.choose = 1) else false
  have hcol : ∀ x, C.kind x.1 = .lake → col x = decide (val x = 1) := fun x hx => by
    have h : ∃ y, P.gapSetoid x y ∧ C.kind y.1 = .lake := ⟨x, Setoid.refl' _ x, hx⟩
    simp only [col, dif_pos h]
    rcases (P.gapSetoid_iff_mateGap (by rw [hx]; decide) (by rw [h.choose_spec.2]; decide)).1
      h.choose_spec.1 with e | e <;> rw [e]
    rw [hmate x hx]
  refine ⟨col, fun x y hxy => ?_, fun d hd => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · by_cases h : ∃ z, P.gapSetoid x z ∧ C.kind z.1 = .lake
    · obtain ⟨z, hz, hzk⟩ := id h
      have h' : ∃ z, P.gapSetoid y z ∧ C.kind z.1 = .lake :=
        ⟨z, Setoid.trans' _ (Setoid.symm' _ hxy) hz, hzk⟩
      simp only [col, dif_pos h, dif_pos h']
      have hg : ∀ {u : Place P.count}, C.kind u.1 = .lake → C.kind u.1 ≠ .glued := fun hu => by
        rw [hu]; decide
      rcases (P.gapSetoid_iff_mateGap (hg h.choose_spec.2) (hg h'.choose_spec.2)).1
        (Setoid.trans' _ (Setoid.symm' _ h.choose_spec.1) (Setoid.trans' _ hxy h'.choose_spec.1))
        with e | e <;> rw [e]
      rw [hmate _ h.choose_spec.2]
    · have h' : ¬ ∃ z, P.gapSetoid y z ∧ C.kind z.1 = .lake := fun ⟨z, hz, hzk⟩ =>
        h ⟨z, Setoid.trans' _ hxy hz, hzk⟩
      simp only [col, dif_neg h, dif_neg h']
  · have hd' : C.kind (C.next d) = .lake := by rw [next_apply, C.kind_next, hd]
    have h := hsucc ⟨d, Fin.last _⟩ hd
    have e : succPlace P.count ⟨d, Fin.last _⟩ = ⟨C.next d, 0⟩ := dif_neg (lt_irrefl _)
    rw [e, if_pos (show (0 : Fin (P.count (C.next d) + 1)).1 = 0 from rfl), add_zero] at h
    rw [hcol ⟨C.next d, 0⟩ hd', hcol ⟨d, Fin.last _⟩ hd, h]
  · have h := hsucc (P.gapBefore p) hp
    have e : succPlace P.count (P.gapBefore p) = p.place := dif_pos p.2.2
    rw [e, if_neg (show p.place.2.1 ≠ 0 from Nat.succ_ne_zero _)] at h
    rw [hcol p.place hp, hcol (P.gapBefore p) hp, h]
    generalize val (P.gapBefore p) = a
    revert a
    decide
  · rw [hcol (P.arc p).place ((P.kind_arc p).trans hp), hcol (P.gapBefore p) hp,
      P.apply_arc_of_steps p fun x hx => hsucc x ((C.kind_eq_of_sameRegion hx).trans hp)]

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
