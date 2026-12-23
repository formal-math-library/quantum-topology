import Canon.Other.Proofs.Lemmas.Braid.Labelled.Closure
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SignedPermutationTrace

/-!
# The framing of one component of a closed braid modulo two

Each crossing of a component with itself exchanges two of its strands, so the framing number of a
component that has `m` strands has the parity of `m - 1`, that of its cycle.
-/

noncomputable section

namespace Canon

namespace BraidWord

open Equiv BraidGroup

variable {n : ℕ} (w : BraidWord n)

/-- The sign of the first `k` letters on the strands from the set `A` of top ends: `-1` to the
number of letters at which two such strands cross. -/
lemma koszulSign_take (A : Finset (Fin n)) :
    ∀ k ≤ w.length, koszulSign (Finset.univ.filter fun p => topOf w k p ∈ A)
        (toPerm (ofWord (w.take k))) =
      ∏ c ∈ Finset.range k, if h : c < w.length then
        (if topOf w c (left (w.get ⟨c, h⟩).1) ∈ A ∧ topOf w c (right (w.get ⟨c, h⟩).1) ∈ A
          then -1 else 1) else 1
  | 0, _ => by simp [koszulSign_one]
  | k + 1, hk => by
    set l := left (w.get ⟨k, hk⟩).1
    set r := right (w.get ⟨k, hk⟩).1
    have hs : ∀ p, topOf w (k + 1) p = topOf w k (swap l r p) := topOf_succ ⟨k, hk⟩
    have hmul : toPerm (ofWord (w.take (k + 1))) = toPerm (ofWord (w.take k)) * swap l r :=
      Equiv.ext hs
    have hmap : (Finset.univ.filter fun p => topOf w (k + 1) p ∈ A).map (swap l r).toEmbedding =
        Finset.univ.filter fun p => topOf w k p ∈ A := by
      ext p
      simp [Finset.mem_map_equiv, hs]
    rw [hmul, koszulSign_mul, hmap, koszulSign_take A k (Nat.le_of_succ_le hk),
      Finset.prod_range_succ, dif_pos (Nat.lt_of_succ_le hk),
      koszulSign_swap (show l < r by simp [l, r, left, right, Fin.lt_def])
        fun p _ hp => by simp [l, r, left, right, Fin.lt_def] at hp; omega]
    refine congrArg _ (if_congr ?_ rfl rfl)
    simp [hs, and_comm, l, r]

end BraidWord

namespace BraidGroup

variable {n : ℕ} {β : BraidGroup n} {F : SpatialFramedLink} {f : Fin n → Fin F.numComponents}

open BraidWord in
/-- The framing number of a component of `m` strands is odd exactly when `m` is even. -/
theorem IsLabelledClosure.neg_one_zpow_framingNumber (h : IsLabelledClosure β F f)
    (i : Fin F.numComponents) :
    (-1 : ℤˣ) ^ F.framingNumber i = (-1) ^ ((Finset.univ.filter fun p => f p = i).card - 1) := by
  have hcomp : ∀ p, f (toPerm β p) = f p := fun p =>
    (h.apply_eq_iff _ p).2 (Equiv.Perm.SameCycle.refl _ _).apply_left
  have hcycle : ∀ p q, f p = f q → (toPerm β).SameCycle p q := fun p q => (h.apply_eq_iff p q).1
  obtain ⟨w, rfl, L, hg, strand, e, hs, hf, ψ, g, H, K⟩ := h
  set π := toPerm (ofWord w) with hπ
  set A := Finset.univ.filter fun p => f p = i with hA
  have hlevel : (Finset.univ.filter fun p => topOf w w.length p ∈ A) = A := by
    ext p
    simp [hA, topOf_length, ← hπ, hcomp]
  have h1 : koszulSign A π = (-1) ^ (A.card - 1) := by
    rw [koszulSign_eq_sign (fun p => by simp [hA, hcomp]),
      ← Equiv.Perm.sign_eq_sign_of_equiv
        (π.subtypePerm (fun p => by rw [hcomp]) : Equiv.Perm {p // f p ∈ ({i} : Finset _)}) _
        (Equiv.subtypeEquivRight fun p => by simp [hA]) (fun p => rfl),
      sign_subtypePerm_cycles hcomp hcycle]
    simp [hA]
  have h2 := koszulSign_take w A w.length le_rfl
  rw [List.take_length, hlevel, h1] at h2
  let V : w.closureDiagram.Visits L := ⟨hg, strand, hs.1, hs.2.1, fun c => (hs.2.2.1 c).1,
    fun c => (hs.2.2.1 c).2.1, fun c => (hs.2.2.1 c).2.2, hs.2.2.2.1, hs.2.2.2.2⟩
  have hiso := SpatialFramedLink.framingNumber_eq_of_isotopy e ψ g H K (e.symm i)
  have hself := V.framingNumber_blackboard (e.symm i)
  have hF := (congrArg F.framingNumber (e.apply_symm_apply i)).symm.trans (hiso.trans hself)
  have hsum : ∀ (S : Finset (Fin w.length)) (a : Fin w.length → ℤ),
      (-1 : ℤˣ) ^ ∑ c ∈ S, a c = ∏ c ∈ S, (-1 : ℤˣ) ^ a c := fun S a => by
    induction S using Finset.induction_on with
    | empty => simp
    | insert c S hc ih => rw [Finset.sum_insert hc, Finset.prod_insert hc, zpow_add, ih]
  rw [hF, h2, Finset.prod_range]
  refine (hsum _ _).trans ?_
  refine Finset.prod_congr rfl fun c _ => ?_
  rw [dif_pos c.isLt]
  have hstrand : ∀ b, (strand (c, b)).1 = e.symm i ↔
      topOf w c (w.slotPos (c, w.closureDiagram.inSlot c b)) ∈ A := fun b => by
    have e' : (strand (c, b)).1 = e.symm
        (f (topOf w c (w.slotPos (c, w.closureDiagram.inSlot c b)))) :=
      ((component_inSlot c b).symm.trans
        (hf.component_eq_slotTop hs (c, w.closureDiagram.inSlot c b))).trans
          (congrArg (fun p => e.symm (f p)) (slotTop_inSlot c b))
    simp [e', hA, e.symm.injective.eq_iff]
  obtain ⟨b₁, hb₁⟩ := exists_inSlot c (show w.Touches c (left (w.get c).1) from .inl rfl)
  obtain ⟨b₂, hb₂⟩ := exists_inSlot c (show w.Touches c (right (w.get c).1) from .inr rfl)
  have hb : b₁ ≠ b₂ := fun hb => left_ne_right (w.get c).1 (hb₁.symm.trans (hb ▸ hb₂))
  have hboth : ((strand (c, true)).1 = e.symm i ∧ (strand (c, false)).1 = e.symm i) ↔
      topOf w c (left (w.get c).1) ∈ A ∧ topOf w c (right (w.get c).1) ∈ A := by
    rw [← hb₁, ← hb₂, ← hstrand, ← hstrand]
    cases b₁ <;> cases b₂ <;> first | exact absurd rfl hb | exact Iff.rfl | exact and_comm
  rw [if_congr hboth rfl rfl]
  split_ifs
  · rcases Bool.eq_false_or_eq_true (w.closureDiagram.isPositive c) with hp | hp <;>
      simp [LinkDiagram.sign, hp]
  · simp

end BraidGroup

end Canon
