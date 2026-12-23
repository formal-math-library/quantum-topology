/-
Towers of symmetrizers and the official families of symmetrizers.
-/
import Canon.Lemmas.FoamCategories.KRSS.SymmetrizerFamily

/-!
# Towers of symmetrizers

A tower of symmetrizers, the form used in the proofs, and an official family of symmetrizers differ
in the normalisation: the complex on `l` strands of the family is that of the tower moved by
`l (l - 1) / 2` in both degrees.

## Main results

* `exists_kTower_iff`: a sequence of complexes is a tower if and only if its shifts form an official
  family, the complex on no strands is the regular bimodule and all are free on the right.
* `htpyEquiv_kTower`: up to homotopy every official family comes from any given tower.
-/

namespace Published3.Links

open Soergel Soergel.BimoduleComplex Soergel.Symmetrizer KnotsQuivers

variable {k : Type} [CommRing k]

/-- The mapping cones that a symmetrizer grows by, after a shift. -/
theorem isCone_shift {l : ℕ} {L : BimoduleComplex k l} {C : BimoduleComplex k (l + 1)}
    (h : IsCone C (((rouquierEH k (l + 1) (rising (l + 1) 0 l false)).tensor L.extend).shift 2 0)
      ((rouquierEH k (l + 1) (rising (l + 1) 0 l true)).tensor L.extend)) (a b : ℤ) :
    IsCone (C.shift a b)
      (((rouquierEH k (l + 1) (rising (l + 1) 0 l false)).tensor (L.shift a b).extend).shift 2 0)
      ((rouquierEH k (l + 1) (rising (l + 1) 0 l true)).tensor (L.shift a b).extend) := by
  have hmove : ∀ e : Bool, HtpyEquiv
      (((rouquierEH k (l + 1) (rising (l + 1) 0 l e)).tensor L.extend).shift a b)
      ((rouquierEH k (l + 1) (rising (l + 1) 0 l e)).tensor (L.shift a b).extend) := fun e =>
    (((HtpyEquiv.refl _).tensor (HtpyEquiv.extend_shift _ _ _)).trans
      (HtpyEquiv.tensorShift _ _ _ _)).symm
  exact (h.shift a b).congr
    ((HtpyEquiv.shift_comm _ _ _ _ _).trans ((hmove false).shift 2 0)) (hmove true)

/-- Shifting back and forth. -/
theorem htpyEquiv_shift_shift_neg {n : ℕ} (M : BimoduleComplex k n) (c : ℤ) :
    HtpyEquiv ((M.shift (-c) c).shift c (-c)) M :=
  (HtpyEquiv.shift_shift M _ _ _ _ (neg_add_cancel c) (add_neg_cancel c)).trans
    (HtpyEquiv.shift_zero M)

/-- A sequence of complexes is a tower of symmetrizers if and only if its shifts by
`l (l - 1) / 2` form an official family of symmetrizers, the complex on no strands is the regular
bimodule and all the complexes are free on the right. -/
theorem exists_kTower_iff (K : (l : ℕ) → BimoduleComplex k l) :
    (∃ T : KTower k, T.K = K) ↔
      IsSymmetrizerFamily (fun l => (K l).shift (-(l.choose 2 : ℤ)) (l.choose 2 : ℤ)) ∧
        HtpyEquiv (K 0) (regular k 0) ∧ ∀ l, (K l).RightFree := by
  have hchoose : ∀ l : ℕ, ((l + 1).choose 2 : ℤ) = (l.choose 2 : ℤ) + l := fun l => by
    rw [Nat.choose_succ_succ', Nat.choose_one_right]
    push_cast
    ring
  have hstep : ∀ l : ℕ, HtpyEquiv
      (((K (l + 1)).shift (-((l + 1).choose 2 : ℤ)) ((l + 1).choose 2 : ℤ)).shift l (-l))
      ((K (l + 1)).shift (-(l.choose 2 : ℤ)) (l.choose 2 : ℤ)) := fun l =>
    HtpyEquiv.shift_shift _ _ _ _ _ (by rw [hchoose]; ring) (by rw [hchoose]; ring)
  have hone : HtpyEquiv ((K 1).shift (-((1 : ℕ).choose 2 : ℤ)) ((1 : ℕ).choose 2 : ℤ)) (K 1) := by
    simpa using HtpyEquiv.shift_zero (K 1)
  constructor
  · rintro ⟨T, rfl⟩
    refine ⟨⟨hone.trans T.one, fun l i => ⟨?_, ?_⟩, fun l hl => ?_⟩, T.zero, T.rightFree⟩
    · exact FoamCat.contractible_soergel_tensor_shift (T.kill l i) _ _
    · exact Contractible.of_htpyEquiv (HtpyEquiv.symm ⟨HtpyData.shiftTensor _ _ _ _⟩)
        ((T.contractible_tensor_soergel l i).shift _ _)
    · exact (isCone_shift (T.grow l hl) _ _).of_htpyEquiv (hstep l)
  · rintro ⟨h, h0, hfree⟩
    refine ⟨⟨K, h0, hone.symm.trans h.1, fun l i => ?_, fun l hl => ?_, hfree,
      fun l hl a b hb => ?_⟩, rfl⟩
    · exact Contractible.of_htpyEquiv
        ((HtpyEquiv.refl _).tensor (htpyEquiv_shift_shift_neg (K l) (l.choose 2)))
        (FoamCat.contractible_soergel_tensor_shift (h.2.1 l i).1 _ _)
    · have e := fun b : Bool => (HtpyEquiv.refl
        (rouquierEH k (l + 1) (rising (l + 1) 0 l b))).tensor
          (htpyEquiv_shift_shift_neg (K l) (l.choose 2 : ℤ)).extend
      exact ((isCone_shift (h.2.2 l hl) _ _).congr ((e false).shift 2 0) (e true)).of_htpyEquiv
        ((htpyEquiv_shift_shift_neg _ _).symm.trans ((hstep l).symm.shift _ _))
    · obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
      have h' := NullHom.shift_right_iff.1 (NullHom.shift_left_iff.1
        (FoamCat.nullHom_self_of_isSymmetrizerFamily h m a b hb))
      exact h'.congr_deg (by ring) (by ring)

/-- Every official family of symmetrizers is, on every positive number of strands and up to
homotopy equivalence, the shifted family of any tower. -/
theorem htpyEquiv_kTower {K : (l : ℕ) → BimoduleComplex k l} (hK : IsSymmetrizerFamily K)
    (T : KTower k) {l : ℕ} (hl : 1 ≤ l) :
    HtpyEquiv (K l) ((T.K l).shift (-(l.choose 2 : ℤ)) (l.choose 2 : ℤ)) :=
  FoamCat.htpyEquiv_of_isSymmetrizerFamily hK ((exists_kTower_iff T.K).1 ⟨T, rfl⟩).1 l hl

end Published3.Links
