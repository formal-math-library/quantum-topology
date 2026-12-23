import Canon.Other.Proofs.LinkHomology.Spectrum.CupProduct
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The combinatorics of cup-`i` products modulo two

The identity below is the Leibniz rule of the sums `CupI.pairSum` of products over the two parts
of the sets of vertices.
-/

namespace Canon.CupI

open Finset

variable {m : ℕ}

theorem part_subset (U : Finset (Fin m)) (b : Bool) : part U b ⊆ U :=
  filter_subset _ _

theorem mem_part_false_or_true {U : Finset (Fin m)} {u : Fin m} (hu : u ∈ U) :
    u ∈ part U false ∨ u ∈ part U true := by
  cases h : ((u : ℕ) + (Finset.card {v ∈ U | v < u})).bodd
  · exact .inr (mem_filter.2 ⟨hu, h⟩)
  · exact .inl (mem_filter.2 ⟨hu, h⟩)

theorem notMem_part_not {U : Finset (Fin m)} {u : Fin m} {b : Bool} (hu : u ∈ part U b) :
    u ∉ part U !b := by
  cases b <;> simp_all [part]

theorem insert_map_part (j : Fin (m + 1)) (U : Finset (Fin m)) (b : Bool) :
    insert j ((part U b).map j.succAboveEmb) =
      insert j (part (insert j (U.map j.succAboveEmb)) b) := by
  ext w
  rcases eq_or_ne w j with rfl | hw
  · simp
  obtain ⟨u, rfl⟩ := Fin.exists_succAbove_eq hw
  have hrank : (Finset.card {v ∈ insert j (U.map j.succAboveEmb) | v < j.succAbove u}) =
      (Finset.card {v ∈ U | v < u}) + if j ≤ u.castSucc then 1 else 0 := by
    have hmap : {v ∈ U.map j.succAboveEmb | v < j.succAbove u} =
        {v ∈ U | v < u}.map j.succAboveEmb := by
      ext x
      simp only [mem_filter, mem_map, Fin.succAboveEmb_apply]
      constructor
      · rintro ⟨⟨v, hv, rfl⟩, hlt⟩
        exact ⟨v, ⟨hv, Fin.succAbove_lt_succAbove_iff.1 hlt⟩, rfl⟩
      · rintro ⟨v, ⟨hv, hlt⟩, rfl⟩
        exact ⟨⟨v, hv, rfl⟩, Fin.succAbove_lt_succAbove_iff.2 hlt⟩
    have hj : j ∉ U.map j.succAboveEmb := by simp [Fin.succAbove_ne]
    rw [filter_insert]
    by_cases h : j ≤ u.castSucc
    · rw [if_pos ((Fin.lt_succAbove_iff_le_castSucc _ _).2 h), if_pos h,
        card_insert_of_notMem (fun h' => hj (mem_of_mem_filter _ h')), hmap, card_map]
    · rw [if_neg (fun h' => h ((Fin.lt_succAbove_iff_le_castSucc _ _).1 h')), if_neg h, hmap,
        card_map, add_zero]
  have hval : (j.succAbove u : ℕ) = u + if j ≤ u.castSucc then 1 else 0 := by
    rcases le_or_gt j u.castSucc with h | h
    · rw [if_pos h, Fin.succAbove_of_le_castSucc _ _ h, Fin.val_succ]
    · rw [if_neg h.not_ge, Fin.succAbove_of_castSucc_lt _ _ h, Fin.val_castSucc, add_zero]
  simp only [mem_insert, hw, false_or, part, mem_filter, mem_map, Fin.succAboveEmb_apply,
    Fin.succAbove_right_inj]
  rw [hrank, hval, show (u : ℕ) + (if j ≤ u.castSucc then 1 else 0) +
    ((Finset.card {v ∈ U | v < u}) + if j ≤ u.castSucc then 1 else 0) =
    (u : ℕ) + (Finset.card {v ∈ U | v < u}) + 2 * (if j ≤ u.castSucc then 1 else 0) by ring]
  have h2 : ∀ x c : ℕ, (x + 2 * c).bodd = x.bodd := fun x c => by
    rw [Nat.bodd_add, Nat.bodd_mul, Nat.bodd_two, Bool.false_and, Bool.xor_false]
  rw [h2]
  simp

/-- The sum over the faces of the products on the two parts is the sum over the sets containing
the omitted vertex. -/
theorem sum_pairSum_insert (k : ℕ) (F G : Finset (Fin (m + 1)) → ZMod 2) :
    ∑ j, pairSum k (fun A => F (insert j (A.map j.succAboveEmb)))
        (fun A => G (insert j (A.map j.succAboveEmb))) =
      ∑ W ∈ powersetCard (k + 1) univ, ∑ j ∈ W,
        F (insert j (part W false)) * G (insert j (part W true)) := by
  rw [sum_comm' (t' := univ) (s' := fun j => {W ∈ powersetCard (k + 1) univ | j ∈ W})
    (by simp [and_comm])]
  refine sum_congr rfl fun j _ => ?_
  refine sum_bij (fun U _ => insert j (U.map j.succAboveEmb)) ?_ ?_ ?_ ?_
  · intro U hU
    simp [mem_powersetCard_univ.1 hU, Fin.succAbove_ne]
  · intro U _ U' _ h
    refine map_injective j.succAboveEmb ?_
    have := congrArg (fun s => erase s j) h
    simpa [erase_insert, Fin.succAbove_ne] using this
  · intro W hW
    simp only [mem_filter, mem_powersetCard_univ] at hW
    refine ⟨univ.filter fun u => j.succAbove u ∈ W, ?_, ?_⟩
    · have h : ({u | j.succAbove u ∈ W} : Finset (Fin m)).map j.succAboveEmb = W.erase j := by
        ext w
        rcases eq_or_ne w j with rfl | hw
        · simp [Fin.succAbove_ne]
        · obtain ⟨u, rfl⟩ := Fin.exists_succAbove_eq hw
          simp [hw]
      rw [mem_powersetCard_univ, ← card_map j.succAboveEmb, h, card_erase_of_mem hW.2, hW.1]
      simp
    · ext w
      rcases eq_or_ne w j with rfl | hw
      · simp [hW.2]
      · obtain ⟨u, rfl⟩ := Fin.exists_succAbove_eq hw
        simp [hw]
  · intro U _
    simp only [insert_map_part]

theorem rank_erase (V : Finset (Fin m)) {j : Fin m} (hj : j ∈ V) (u : Fin m) :
    (Finset.card {v ∈ V.erase j | v < u}) + (if j < u then 1 else 0) =
    (Finset.card {v ∈ V | v < u}) := by
  rw [filter_erase]
  by_cases h : j < u

  · rw [if_pos h, card_erase_add_one (mem_filter.2 ⟨hj, h⟩)]
  · rw [if_neg h, erase_eq_of_notMem fun h' => h (by simpa using (mem_filter.1 h').2), add_zero]

/-- Below a removed vertex the parts stay, above it they are exchanged. -/
theorem part_erase (V : Finset (Fin m)) {j : Fin m} (hj : j ∈ V) (b : Bool) :
    part (V.erase j) b =
      {u ∈ part V b | u < j} ∪ {u ∈ part V !b | j < u} := by
  ext u
  have h := rank_erase V hj u
  simp only [part, mem_filter, mem_erase, mem_union]
  rcases lt_trichotomy u j with hlt | rfl | hgt
  · rw [if_neg hlt.not_gt, add_zero] at h
    simp [hlt, hlt.ne, hlt.not_gt, h]
  · simp
  · rw [if_pos hgt] at h
    rw [← h]
    cases b <;> simp [hgt, hgt.ne', hgt.not_gt, ← add_assoc, Nat.bodd_add]

/-- Twice summed along a chain of initial segments, only the two ends remain. -/
theorem sum_consecutive {ι : Type*} [LinearOrder ι] (H : Finset ι → ZMod 2) (V : Finset ι) :
    ∑ j ∈ V, (H {u ∈ V | u < j} + H {u ∈ V | u ≤ j}) = H ∅ + H V := by
  induction V using Finset.induction_on_max with
  | empty => simp [CharTwo.add_self_eq_zero]
  | insert a s ha ih =>
    have has : a ∉ s := fun h => lt_irrefl a (ha a h)
    rw [sum_insert has]
    have h1 : {u ∈ insert a s | u < a} = s := by
      ext u; simp only [mem_filter, mem_insert]
      exact ⟨fun ⟨h, h'⟩ => h.resolve_left h'.ne, fun h => ⟨.inr h, ha u h⟩⟩
    have h2 : {u ∈ insert a s | u ≤ a} = insert a s := by
      ext u; simp only [mem_filter, mem_insert]
      exact ⟨And.left, fun h => ⟨h, h.elim le_of_eq fun h => (ha u h).le⟩⟩
    rw [h1, h2, sum_congr rfl fun j hj => ?_, ih]
    · linear_combination CharTwo.add_self_eq_zero (H s)
    · have hne : ∀ u, u ≤ j → u ≠ a := fun u h => (h.trans_lt (ha j hj)).ne
      congr 2 <;> ext u <;> simp only [mem_filter, mem_insert] <;>
        exact ⟨fun ⟨h, h'⟩ => ⟨h.resolve_left (hne u (by first | exact h' | exact h'.le)), h'⟩,
          fun ⟨h, h'⟩ => ⟨.inr h, h'⟩⟩

/-- The part of type `b` of a set of vertices cut after its initial segment `S`: on `S` the part
of type `b`, beyond it the opposite one. -/
def cutPart (V S : Finset (Fin m)) (b : Bool) : Finset (Fin m) :=
  (S ∩ part V b) ∪ ((V \ S) ∩ part V !b)

/-- The terms with a vertex outside both parts leave only the two uncut ones. -/
theorem sum_cut (V : Finset (Fin m)) (F G : Finset (Fin m) → ZMod 2) :
    ∑ j ∈ V, (F (insert j (part (V.erase j) false)) * G (part (V.erase j) true) +
        F (part (V.erase j) false) * G (insert j (part (V.erase j) true))) =
      F (part V false) * G (part V true) + F (part V true) * G (part V false) := by
  let H : Finset (Fin m) → ZMod 2 := fun S => F (cutPart V S false) * G (cutPart V S true)
  have key : ∀ j ∈ V, ∀ b, (j ∈ part V b →
      cutPart V {u ∈ V | u ≤ j} b = insert j (part (V.erase j) b) ∧
        cutPart V {u ∈ V | u < j} b = part (V.erase j) b) ∧
      (j ∈ part V (!b) →
      cutPart V {u ∈ V | u ≤ j} b = part (V.erase j) b ∧
        cutPart V {u ∈ V | u < j} b = insert j (part (V.erase j) b)) := by
    intro j hj b
    constructor <;> intro hb <;> have hb' := notMem_part_not hb <;> constructor <;> ext u <;>
      simp only [cutPart, part_erase V hj, mem_union, mem_inter, mem_filter, mem_sdiff,
        mem_insert, Bool.not_not] at hb' ⊢ <;>
      have h1 := @part_subset _ V b u <;> have h2 := @part_subset _ V (!b) u <;>
      rcases lt_trichotomy u j with hlt | rfl | hgt <;>
      first
        | simp [hlt, hlt.ne, hlt.le, hlt.not_gt]; tauto
        | simp [hgt, hgt.ne', hgt.not_gt, hgt.not_ge]; tauto
        | simp [hb, hb', hj]
  have hterm : ∀ j ∈ V,
      F (insert j (part (V.erase j) false)) * G (part (V.erase j) true) +
        F (part (V.erase j) false) * G (insert j (part (V.erase j) true)) =
      H {u ∈ V | u < j} + H {u ∈ V | u ≤ j} := by
    intro j hj
    obtain ⟨kf, kf'⟩ := key j hj false
    obtain ⟨kt, kt'⟩ := key j hj true
    rcases mem_part_false_or_true hj with hb | hb
    · obtain ⟨a, b⟩ := kf hb
      obtain ⟨c, d⟩ := kt' hb
      simp only [H, a, b, c, d]
      ring
    · obtain ⟨a, b⟩ := kf' hb
      obtain ⟨c, d⟩ := kt hb
      simp only [H, a, b, c, d]
  rw [sum_congr rfl hterm, sum_consecutive H V, add_comm]
  have hv : ∀ b, cutPart V V b = part V b ∧ cutPart V ∅ b = part V !b := fun b => by
    constructor <;> simp [cutPart, inter_eq_right.2 (part_subset V _)]
  simp [H, (hv false).1, (hv false).2, (hv true).1, (hv true).2]

/-- The Leibniz rule of cup-`i` products in terms of functions of sets of vertices. -/
theorem leibniz (k : ℕ) (F G : Finset (Fin (m + 1)) → ZMod 2) :
    ∑ j, pairSum k (fun A => F (insert j (A.map j.succAboveEmb)))
        (fun A => G (insert j (A.map j.succAboveEmb))) =
      pairSum (k + 1) (fun A => ∑ j ∈ Aᶜ, F (insert j A)) G +
        pairSum (k + 1) F (fun A => ∑ j ∈ Aᶜ, G (insert j A)) +
        pairSum (k + 2) F G + pairSum (k + 2) G F := by
  let X : Finset (Fin (m + 1)) → ZMod 2 := fun W =>
    ∑ j ∈ W, F (insert j (part W false)) * G (insert j (part W true))
  let Y : Finset (Fin (m + 1)) → Fin (m + 1) → ZMod 2 := fun W j =>
    F (insert j (part W false)) * G (part W true) + F (part W false) * G (insert j (part W true))
  have h1 : ∀ W : Finset (Fin (m + 1)),
      (∑ j ∈ (part W false)ᶜ, F (insert j (part W false))) * G (part W true) +
        F (part W false) * ∑ j ∈ (part W true)ᶜ, G (insert j (part W true)) =
      X W + ∑ j ∈ Wᶜ, Y W j := by
    intro W
    have hW : ∀ b, (part W b)ᶜ = Wᶜ ∪ part W !b := fun b => by
      ext u
      simp only [mem_compl, mem_union]
      refine ⟨fun h => ?_, fun h h' => h.elim (fun h => h (part_subset W b h'))
        (fun h => notMem_part_not h' h)⟩
      by_cases hu : u ∈ W
      · rcases mem_part_false_or_true hu with hb | hb <;> cases b <;> simp_all
      · exact .inl hu
    have hd : ∀ b, Disjoint Wᶜ (part W b) := fun b =>
      disjoint_compl_left.mono_right (part_subset W b)
    rw [hW, hW, sum_union (hd _), sum_union (hd _)]
    simp only [Bool.not_false, Bool.not_true, add_mul, mul_add, sum_mul, mul_sum]
    have hsplit : X W = ∑ j ∈ part W true, F (insert j (part W false)) * G (part W true) +
        ∑ j ∈ part W false, F (part W false) * G (insert j (part W true)) := by
      have hu : W = part W true ∪ part W false := by
        ext u
        simp only [mem_union]
        exact ⟨fun h => (mem_part_false_or_true h).symm,
          fun h => h.elim (part_subset _ _ ·) (part_subset _ _ ·)⟩
      have hdis : Disjoint (part W true) (part W false) :=
        disjoint_left.2 fun u h => notMem_part_not h
      show ∑ j ∈ W, _ = _
      conv_lhs => arg 1; rw [hu]
      rw [sum_union hdis]
      congr 1 <;> refine sum_congr rfl fun j hj => ?_ <;> rw [insert_eq_of_mem hj]
    simp only [Y, sum_add_distrib]
    rw [hsplit]
    ring
  have h2 : ∑ W ∈ powersetCard (k + 1) univ, ∑ j ∈ Wᶜ, Y W j =
      pairSum (k + 2) F G + pairSum (k + 2) G F := by
    have : ∑ W ∈ powersetCard (k + 1) univ, ∑ j ∈ Wᶜ, Y W j =
        ∑ V ∈ powersetCard (k + 2) univ, ∑ j ∈ V, Y (V.erase j) j := by
      rw [sum_sigma', sum_sigma']
      refine sum_nbij' (fun p => ⟨insert p.2 p.1, p.2⟩) (fun p => ⟨p.1.erase p.2, p.2⟩) ?_ ?_ ?_ ?_
        ?_
      · rintro ⟨W, j⟩ h
        simp only [mem_sigma, mem_powersetCard_univ, mem_compl] at h ⊢
        exact ⟨by rw [card_insert_of_notMem h.2, h.1], mem_insert_self _ _⟩
      · rintro ⟨V, j⟩ h
        simp only [mem_sigma, mem_powersetCard_univ, mem_compl] at h ⊢
        exact ⟨by rw [card_erase_of_mem h.2, h.1]; rfl, notMem_erase _ _⟩
      · rintro ⟨W, j⟩ h
        simp only [mem_sigma, mem_compl] at h
        simp [erase_insert h.2]
      · rintro ⟨V, j⟩ h
        simp only [mem_sigma] at h
        simp [insert_erase h.2]
      · rintro ⟨W, j⟩ h
        simp only [mem_sigma, mem_compl] at h
        simp [erase_insert h.2]
    rw [this, sum_congr rfl fun V _ => sum_cut V F G, sum_add_distrib]
    simp [pairSum, mul_comm]
  have h3 : pairSum (k + 1) (fun A => ∑ j ∈ Aᶜ, F (insert j A)) G +
      pairSum (k + 1) F (fun A => ∑ j ∈ Aᶜ, G (insert j A)) =
      ∑ W ∈ powersetCard (k + 1) univ, X W +
        (pairSum (k + 2) F G + pairSum (k + 2) G F) := by
    rw [← h2, pairSum, pairSum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun W _ => h1 W
  rw [sum_pairSum_insert, h3]
  linear_combination -CharTwo.add_self_eq_zero (pairSum (k + 2) F G + pairSum (k + 2) G F)

end Canon.CupI
