/-
The faces of the parallel of a band disc in one lake.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.RimCap.Runs

/-!
# The faces of the parallel of a band disc in one lake

The parallel of a band disc runs along bands, and these lie on the side of the upper copy. So the
face of a gap of the colour `true` follows its region from one such gap to the next: a lake has at
most one face of the parallel of this colour.

## Main results

* `IsBallRim.faceSetoid_of_sameRegion`: the gaps of the colour `true` in a lake bound one face.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles

variable {C : PatternedComplex} {P : C.Pattern} {s : Point P.count → Bool}
  {A : Point P.count → Prop}

namespace IsBallRim

variable (h : P.IsBallRim s A) {col : Place h.parallel.count → Bool}
  (hcol : h.parallel.IsColouring col)
  (hfalse : ∀ u, P.cutKind u = .lake → P.IsRimSideDart s A u → col ⟨cutEquiv P u, 0⟩ = false)

include hcol hfalse

/-- **The face of a true gap goes on to the next true gap of its region.** -/
theorem exists_nextGap_eq {d : Fin (C.cut P).size} (hk : (C.cut P).kind d = .lake)
    {i : Fin (h.parallel.count d + 1)} (hi : col ⟨d, i⟩ = true) :
    ∃ m j, col ⟨((C.cut P).next ^ (m + 1)) d, j⟩ = true ∧
      h.parallel.nextGap ⟨d, i⟩ = ⟨((C.cut P).next ^ (m + 1)) d, j⟩ ∧
      ∀ k < m, ¬ IsTrueDart col (((C.cut P).next ^ (k + 1)) d) := by
  classical
  by_cases hlt : i.1 < h.parallel.count d
  swap
  · refine ⟨0, 0, ?_, ?_, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
    · show col ⟨(C.cut P).next d, 0⟩ = true
      rw [hcol.corner d hk,
        ← show i = Fin.last _ from Fin.ext (by have := i.2; simp only [Fin.val_last]; omega), hi]
    · exact dif_neg hlt
  let p : Point h.parallel.count := ⟨d, ⟨i.1, hlt⟩⟩
  have hpi : h.parallel.gapBefore p = ⟨d, i⟩ := Place.ext_val rfl rfl
  let hrun := h.disc.isCutBandDisc.isRunMarking (I := fun q => A q ∧ A (P.gluePoint q)) h.coorient
  obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d
  have huk : P.cutKind u = .lake := (cut_kind P u).symm.trans hk
  obtain ⟨e, ht, hp⟩ | ⟨e, hh, hp⟩ := eq_tailPoint_or_headPoint p
  · obtain rfl : cutEquiv P u = e := congrArg Sigma.fst hp
    have hz : i.1 = 0 := congrArg (fun q : Point h.parallel.count => q.2.1) hp
    rw [show i = 0 from Fin.ext hz, hfalse u huk
      (Or.inr (Or.inl (by simpa [discTailMark] using ht)))] at hi
    cases hi
  obtain rfl : cutEquiv P u = e := congrArg Sigma.fst hp
  have harc : h.parallel.arc p = tailPoint (hrun.tail_firstReturn hh) := by
    rw [hp]
    exact hrun.markArc_headPoint hh
  have hnext : h.parallel.nextGap ⟨cutEquiv P u, i⟩ =
      (tailPoint (hrun.tail_firstReturn hh) : Point h.parallel.count).place := by
    rw [← harc]
    exact dif_pos hlt
  refine ⟨returnTime (C.cut P).next (fun e => ¬ P.discBandMark s A _ e)
    ⟨cutEquiv P u, hrun.not_band_of_head hh⟩, _, ?_, hnext, fun k hkm => ?_⟩
  · refine Eq.trans ?_ hi
    rw [← hpi, ← hcol.arc p hk, harc]
    rfl
  · -- between two points the rim is band
    have hb := not_not.1 (not_mem_of_le_returnTime (π := (C.cut P).next)
      (P := fun e => ¬ P.discBandMark s A (fun q => A q ∧ A (P.gluePoint q)) e)
      (a := ⟨cutEquiv P u, hrun.not_band_of_head hh⟩) (Nat.succ_pos k) hkm)
    have hkind : ∀ n, (C.cut P).kind (((C.cut P).next ^ n) (cutEquiv P u)) = .lake := fun n => by
      induction n with
      | zero => exact hk
      | succ n ih => rw [pow_succ', Perm.mul_apply]; exact ((C.cut P).kind_next _).trans ih
    obtain ⟨w, hw⟩ := (cutEquiv P).surjective (((C.cut P).next ^ (k + 1)) (cutEquiv P u))
    have hwk : P.cutKind w = .lake := by
      rw [← cut_kind, hw]
      exact hkind _
    rw [← hw] at hb ⊢
    have hwb : P.discBand s A (fun q => A q ∧ A (P.gluePoint q)) w := by
      simpa [discBandMark] using hb
    rintro ⟨j, hj⟩
    rw [show j = 0 from Fin.ext (by
        have h₀ := h.count_parallel_of_band hwb
        have := j.2
        simp only [Fin.val_zero]
        omega), hfalse w hwk (Or.inl hwb)] at hj
    cases hj

/-- **The gaps of the colour `true` in a lake bound one face.** -/
theorem faceSetoid_of_sameRegion {d e : Fin (C.cut P).size} (hk : (C.cut P).kind d = .lake)
    (hde : (C.cut P).SameRegion d e) {i : Fin (h.parallel.count d + 1)}
    {j : Fin (h.parallel.count e + 1)} (hi : col ⟨d, i⟩ = true) (hj : col ⟨e, j⟩ = true) :
    h.parallel.faceSetoid ⟨d, i⟩ ⟨e, j⟩ := by
  obtain ⟨n, rfl⟩ := (show (C.cut P).next.SameCycle d e from hde).exists_nat_pow_eq
  clear hde
  induction n using Nat.strong_induction_on generalizing d with
  | _ n ih =>
    cases n with
    | zero =>
      exact (h.eq_of_col_eq_true hcol hfalse hk hi hj) ▸ Setoid.refl' _ _
    | succ n =>
      obtain ⟨m, l, hl, hnext, hskip⟩ := h.exists_nextGap_eq hcol hfalse hk hi
      refine Setoid.trans' _ (Relation.EqvGen.rel _ _ hnext.symm) ?_
      have hmn : m ≤ n := le_of_not_gt fun hnm => hskip n hnm ⟨j, hj⟩
      have hkind : (C.cut P).kind (((C.cut P).next ^ (m + 1)) d) = .lake :=
        ((C.cut P).kind_eq_of_sameRegion (show (C.cut P).SameRegion d _ from
          Perm.sameCycle_pow_right.2 (Perm.SameCycle.refl _ _))).trans hk
      have e' : ((C.cut P).next ^ (n + 1)) d =
          ((C.cut P).next ^ (n - m)) (((C.cut P).next ^ (m + 1)) d) := by
        rw [← Perm.mul_apply, ← pow_add]
        congr 2
        omega
      revert j
      rw [e']
      intro j hj
      exact ih (n - m) (by omega) hkind hl hj

end IsBallRim

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
