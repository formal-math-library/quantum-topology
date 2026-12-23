import Canon.Other.Proofs.DiagramAlgebra.KLR.Reflection
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.EvalPairExchange

/-!
# Flipping a diagram from left to right

Reading the strands from the right, with a sign `-1` at a crossing of two strands of one colour,
is an involutive automorphism of `R(ν)`.

## Main definitions

* `Canon.KLR.flip`: the automorphism.

## Main statements

* `Canon.KLR.flip_flip`: it is an involution.
-/

noncomputable section

namespace Canon.KLR

universe u v

open FreeAlgebra (ι)
open scoped Classical

variable {I : Type u} {D : CartanDatum I} {k : Type v} [CommRing k] (P : KLRParameters D k)
  {ν : I →₀ ℕ}

/-- The colours from the right. -/
def Seq.rev (s : Seq ν) : Seq ν :=
  ⟨s.1.reverse, (Multiset.coe_eq_coe.2 (List.reverse_perm _)).trans s.2⟩

@[simp] lemma Seq.rev_rev (s : Seq ν) : s.rev.rev = s := Seq.ext (List.reverse_reverse _)

lemma Seq.rev_val_append {s : Seq ν} {l₁ l₂ : List I} {i j : I}
    (hs : s.1 = l₁ ++ i :: j :: l₂) : s.rev.1 = l₂.reverse ++ j :: i :: l₁.reverse := by
  simp [Seq.rev, hs]

/-- Two neighbouring positions split a list. -/
lemma exists_eq_append_of_lt {l : List I} {a : ℕ} (h : a + 1 < l.length) :
    ∃ (l₁ l₂ : List I) (i j : I), l = l₁ ++ i :: j :: l₂ ∧ l₁.length = a :=
  ⟨l.take a, l.drop (a + 2), l[a], l[a + 1], by
    rw [← List.drop_eq_getElem_cons h, ← List.drop_eq_getElem_cons (show a < l.length by omega),
      List.take_append_drop],
    List.length_take_of_le (by omega)⟩

lemma Seq.rev_swap (s : Seq ν) {a : ℕ} (h : a + 1 < size ν) :
    (s.swap a).rev = s.rev.swap (size ν - 2 - a) := by
  obtain ⟨l₁, l₂, i, j, hs, ha⟩ := exists_eq_append_of_lt (l := s.1) (a := a) (by simpa)
  have hn := congrArg List.length hs
  simp at hn
  refine Seq.ext ?_
  rw [Seq.rev_val_append (Seq.swap_val_append hs ha.symm),
    Seq.swap_val_append (Seq.rev_val_append hs) (by simp; omega)]

/-- The sign of a crossing in position `b`. -/
def crossingSign (l : List I) (b : ℕ) : k := if l[b]? = l[b + 1]? then -1 else 1

lemma crossingSign_mul_self (l : List I) (b : ℕ) :
    crossingSign (k := k) l b * crossingSign l b = 1 := by
  rw [crossingSign]
  split_ifs <;> simp

lemma crossingSign_append {l l₁ l₂ : List I} {i j : I} {b : ℕ} (hl : l = l₁ ++ i :: j :: l₂)
    (hb : b = l₁.length) : crossingSign (k := k) l b = if i = j then -1 else 1 := by
  subst hl hb
  simp [crossingSign]

lemma crossingSign_swapAt_of_lt (l : List I) {a b : ℕ} (h : a + 1 < b ∨ b + 1 < a) :
    crossingSign (k := k) (swapAt l a) b = crossingSign l b := by
  rw [crossingSign, crossingSign, swapAt_getElem? _ (by omega) (by omega),
    swapAt_getElem? _ (by omega) (by omega)]

lemma crossingSign_swapAt_self (l : List I) (b : ℕ) :
    crossingSign (k := k) (swapAt l b) b = crossingSign l b := by
  rcases swapAt_getElem?_self l b with ⟨h, h'⟩ | ⟨h, -⟩
  · simp only [crossingSign, h, h', eq_comm]
  · rw [h]

variable (ν) in
/-- The image of the crossing in position `b`. -/
def flipTau (b : ℕ) : KLRAlgebra P ν :=
  ∑ s : Seq ν, (crossingSign s.1 b : k) • (tau P ν b * e P s)

lemma flipTau_mul_e (b : ℕ) (s : Seq ν) :
    flipTau P ν b * e P s = (crossingSign s.1 b : k) • (tau P ν b * e P s) := by
  rw [flipTau, Finset.sum_mul, Finset.sum_eq_single s]
  · rw [smul_mul_assoc, mul_assoc, e_mul_self]
  · intro t _ h
    rw [smul_mul_assoc, mul_assoc, e_mul_of_ne P h, mul_zero, smul_zero]
  · simp

lemma flipTau_mul_e_mul (b : ℕ) (s : Seq ν) (w : KLRAlgebra P ν) :
    flipTau P ν b * (e P s * w) = (crossingSign s.1 b : k) • (tau P ν b * (e P s * w)) := by
  rw [← mul_assoc, flipTau_mul_e, smul_mul_assoc, mul_assoc]

lemma flipTau_mul_flipTau (b c : ℕ) (s : Seq ν) :
    flipTau P ν b * flipTau P ν c * e P s =
      ((crossingSign s.1 c : k) * crossingSign (s.swap c).1 b) •
        (tau P ν b * tau P ν c * e P s) := by
  rw [mul_assoc, flipTau_mul_e, mul_smul_comm, tau_mul_e, flipTau_mul_e_mul, ← tau_mul_e,
    smul_smul, mul_assoc]

lemma eq_of_forall_mul_e {r r' : KLRAlgebra P ν} (h : ∀ s, r * e P s = r' * e P s) : r = r' := by
  rw [← mul_one r, ← mul_one r', ← sum_e, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => h s

variable (ν) in
/-- The values of `KLR.flip` on the generators. -/
def flipGen : Gen ν → KLRAlgebra P ν
  | .e s => e P s.rev
  | .x a => if a < size ν then x P ν (size ν - 1 - a) else 0
  | .tau a => if a + 1 < size ν then flipTau P ν (size ν - 2 - a) else 0

lemma flipGen_rel {p q : FreeAlgebra k (Gen ν)} (h : Rel P ν p q) :
    FreeAlgebra.lift k (flipGen P ν) p = FreeAlgebra.lift k (flipGen P ν) q := by
  have ge (s : Seq ν) : flipGen P ν (.e s) = e P s.rev := rfl
  have gx {a : ℕ} (ha : a < size ν) : flipGen P ν (.x a) = x P ν (size ν - 1 - a) := if_pos ha
  have gx' {a : ℕ} (ha : ¬a < size ν) : flipGen P ν (.x a) = 0 := if_neg ha
  have gt {a : ℕ} (ha : a + 1 < size ν) :
      flipGen P ν (.tau a) = flipTau P ν (size ν - 2 - a) := if_pos ha
  have gt' {a : ℕ} (ha : ¬a + 1 < size ν) : flipGen P ν (.tau a) = 0 := if_neg ha
  cases h with
  | e_mul_e s t =>
    simp only [map_mul, apply_ite, map_zero, FreeAlgebra.lift_ι_apply, ge]
    rw [e_mul_e]
    rcases eq_or_ne s t with rfl | h
    · simp
    · rw [if_neg h, if_neg fun h' => h (by simpa using congrArg Seq.rev h')]
  | sum_e =>
    simp only [map_sum, map_one, FreeAlgebra.lift_ι_apply, ge]
    exact (Equiv.sum_comp ⟨Seq.rev, Seq.rev, Seq.rev_rev, Seq.rev_rev⟩ (e P)).trans (sum_e P)
  | x_out a h => simp [gx' (show ¬a < size ν by omega)]
  | tau_out a h => simp [gt' (show ¬a + 1 < size ν by omega)]
  | x_mul_e a s =>
    by_cases ha : a < size ν
    · simp [gx ha, ge, x_mul_e]
    · simp [gx' ha]
  | tau_mul_e a s =>
    by_cases ha : a + 1 < size ν
    · simp only [map_mul, FreeAlgebra.lift_ι_apply, gt ha, ge, flipTau_mul_e,
        s.rev_swap ha]
      rw [flipTau, Finset.mul_sum, Finset.sum_eq_single s.rev]
      · rw [mul_smul_comm, ← mul_assoc, ← tau_mul_e, mul_assoc, e_mul_self]
      · intro t _ h
        rw [mul_smul_comm, ← mul_assoc, ← tau_mul_e, mul_assoc, e_mul_of_ne P h.symm, mul_zero,
          smul_zero]
      · simp
    · simp [gt' ha]
  | x_mul_x a b =>
    by_cases ha : a < size ν
    · by_cases hb : b < size ν
      · simp [gx ha, gx hb, x_mul_x]
      · simp [gx' hb]
    · simp [gx' ha]
  | tau_mul_tau a b h =>
    by_cases hb : b + 1 < size ν
    · simp only [map_mul, FreeAlgebra.lift_ι_apply, gt hb, gt (show a + 1 < size ν by omega)]
      set A := size ν - 2 - a with hA
      set B := size ν - 2 - b with hB
      have hBA : B + 1 < A := by omega
      refine eq_of_forall_mul_e P fun t => ?_
      rw [flipTau_mul_flipTau, flipTau_mul_flipTau, tau_mul_tau P hBA,
        Seq.swap, Seq.swap, crossingSign_swapAt_of_lt _ (Or.inl hBA),
        crossingSign_swapAt_of_lt _ (Or.inr hBA), mul_comm]
    · simp [gt' hb]
  | tau_mul_x a b h h' =>
    by_cases ha : a + 1 < size ν
    · by_cases hb : b < size ν
      · simp only [map_mul, FreeAlgebra.lift_ι_apply, gt ha, gx hb]
        rw [flipTau, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [smul_mul_assoc, mul_assoc, ← x_mul_e, ← mul_assoc, tau_mul_x P (by omega) (by omega),
          mul_assoc, mul_smul_comm]
      · simp [gx' hb]
    · simp [gt' ha]
  | tau_mul_x_left s l₁ l₂ i j hs =>
    have hn := congrArg List.length hs
    simp at hn
    have hr := Seq.rev_val_append hs
    simp only [map_mul, map_sub, apply_ite, map_zero, FreeAlgebra.lift_ι_apply, ge,
      gt (show l₁.length + 1 < size ν by omega), gx (show l₁.length < size ν by omega),
      gx (show l₁.length + 1 < size ν by omega)]
    rw [show size ν - 2 - l₁.length = l₂.length by omega,
      show size ν - 1 - l₁.length = l₂.length + 1 by omega,
      show size ν - 1 - (l₁.length + 1) = l₂.length by omega, sub_mul, mul_assoc, x_mul_e,
      flipTau_mul_e_mul, ← x_mul_e, mul_assoc, flipTau_mul_e, mul_smul_comm,
      crossingSign_append (k := k) hr (by simp), ← mul_assoc, ← mul_assoc, ← smul_sub, ← sub_mul]
    have h := x_mul_tau_left P (a := l₂.length) hr (by simp)
    rw [← neg_sub (x P ν _ * tau P ν _), neg_mul, h]
    rcases eq_or_ne i j with rfl | hij
    · simp
    · simp [hij, hij.symm]
  | x_mul_tau_left s l₁ l₂ i j hs =>
    have hn := congrArg List.length hs
    simp at hn
    have hr := Seq.rev_val_append hs
    simp only [map_mul, map_sub, apply_ite, map_zero, FreeAlgebra.lift_ι_apply, ge,
      gt (show l₁.length + 1 < size ν by omega), gx (show l₁.length < size ν by omega),
      gx (show l₁.length + 1 < size ν by omega)]
    rw [show size ν - 2 - l₁.length = l₂.length by omega,
      show size ν - 1 - l₁.length = l₂.length + 1 by omega,
      show size ν - 1 - (l₁.length + 1) = l₂.length by omega, sub_mul, mul_assoc, flipTau_mul_e,
      mul_smul_comm, mul_assoc, x_mul_e P _ s.rev, flipTau_mul_e_mul, ← x_mul_e,
      crossingSign_append (k := k) hr (by simp), ← mul_assoc, ← mul_assoc, ← smul_sub, ← sub_mul]
    have h := tau_mul_x_left P (a := l₂.length) hr (by simp)
    rw [← neg_sub (tau P ν _ * x P ν _), neg_mul, h]
    rcases eq_or_ne i j with rfl | hij
    · simp
    · simp [hij, hij.symm]
  | tau_sq s l₁ l₂ i j hs =>
    have hn := congrArg List.length hs
    simp at hn
    have hr := Seq.rev_val_append hs
    simp only [map_mul, map_evalPair, FreeAlgebra.lift_ι_apply, ge,
      gt (show l₁.length + 1 < size ν by omega), gx (show l₁.length < size ν by omega),
      gx (show l₁.length + 1 < size ν by omega)]
    rw [show size ν - 2 - l₁.length = l₂.length by omega,
      show size ν - 1 - l₁.length = l₂.length + 1 by omega,
      show size ν - 1 - (l₁.length + 1) = l₂.length by omega, flipTau_mul_flipTau, Seq.swap,
      crossingSign_swapAt_self, crossingSign_mul_self, one_smul,
      tau_sq P (a := l₂.length) hr (by simp), ← P.Q_swap i j,
      evalPair_rename_swap _ (commute_x P _ _)]
  | braid s l₁ l₂ i j l hs =>
    have hn := congrArg List.length hs
    simp at hn
    set b := l₂.length with hb
    have hr : s.rev.1 = l₂.reverse ++ l :: j :: i :: l₁.reverse := by simp [Seq.rev, hs]
    have hr₁ : s.rev.1 = (l₂.reverse ++ [l]) ++ j :: i :: l₁.reverse := by simp [hr]
    have w₁ := Seq.swap_val_append hr₁ (a := b + 1) (by simp [hb])
    have w₁' : (s.rev.swap (b + 1)).1 = l₂.reverse ++ l :: i :: j :: l₁.reverse := by simp [w₁]
    have w₁₂ := Seq.swap_val_append w₁' (a := b) (by simp [hb])
    have w₁₂' : ((s.rev.swap (b + 1)).swap b).1 =
        (l₂.reverse ++ [i]) ++ l :: j :: l₁.reverse := by
      simp [w₁₂]
    have w₂ := Seq.swap_val_append hr (a := b) (by simp [hb])
    have w₂' : (s.rev.swap b).1 = (l₂.reverse ++ [j]) ++ l :: i :: l₁.reverse := by simp [w₂]
    have w₂₁ := Seq.swap_val_append w₂' (a := b + 1) (by simp [hb])
    have w₂₁' : ((s.rev.swap b).swap (b + 1)).1 =
        l₂.reverse ++ j :: i :: l :: l₁.reverse := by
      simp [w₂₁]
    simp only [map_mul, map_sub, apply_ite, map_zero, map_dividedDiff, FreeAlgebra.lift_ι_apply,
      ge, gt (show l₁.length + 1 < size ν by omega), gt (show l₁.length + 1 + 1 < size ν by omega),
      gx (show l₁.length < size ν by omega), gx (show l₁.length + 1 < size ν by omega),
      gx (show l₁.length + 2 < size ν by omega)]
    rw [show size ν - 2 - l₁.length = b + 1 by omega,
      show size ν - 2 - (l₁.length + 1) = b by omega,
      show size ν - 1 - l₁.length = b + 2 by omega,
      show size ν - 1 - (l₁.length + 1) = b + 1 by omega,
      show size ν - 1 - (l₁.length + 2) = b by omega]
    have key : (flipTau P ν (b + 1) * flipTau P ν b * flipTau P ν (b + 1) -
        flipTau P ν b * flipTau P ν (b + 1) * flipTau P ν b) * e P s.rev =
      -(((if j = i then -1 else 1) * (if l = i then -1 else 1) * (if l = j then -1 else 1) : k) •
        ((tau P ν b * tau P ν (b + 1) * tau P ν b -
          tau P ν (b + 1) * tau P ν b * tau P ν (b + 1)) * e P s.rev)) := by
      simp only [sub_mul, mul_assoc]
      simp only [flipTau_mul_e, mul_smul_comm, tau_mul_e P _ s.rev, flipTau_mul_e_mul]
      simp only [← mul_assoc (tau P ν _) (e P _), tau_mul_e P _ (s.rev.swap _)]
      simp only [mul_assoc, flipTau_mul_e_mul]
      rw [crossingSign_append (k := k) hr₁ (by simp [hb]),
        crossingSign_append (k := k) w₁' (by simp [hb]),
        crossingSign_append (k := k) w₁₂' (by simp [hb]),
        crossingSign_append (k := k) hr (by simp [hb]),
        crossingSign_append (k := k) w₂' (by simp [hb]),
        crossingSign_append (k := k) w₂₁' (by simp [hb]), smul_smul, smul_smul, smul_smul,
        smul_smul, smul_sub, neg_sub]
      congr 2 <;> ring
    rw [key, braid P hr (by simp [hb])]
    rcases eq_or_ne l i with rfl | hil
    · rw [if_pos rfl, if_pos rfl]
      rcases eq_or_ne j l with rfl | hjl
      · simp [P.Q_self]
      · simp only [↓reduceIte, hjl, hjl.symm, one_mul, mul_one, neg_one_smul, neg_neg]
        rw [dividedDiff_comm _ (commute_x P _ _)]
    · simp [hil, hil.symm]

/-- The flip of `R(ν)`. -/
def flip (ν : I →₀ ℕ) : KLRAlgebra P ν →ₐ[k] KLRAlgebra P ν :=
  lift (flipGen P ν) fun _ _ => flipGen_rel P

@[simp] lemma flip_e (s : Seq ν) : flip P ν (e P s) = e P s.rev := lift_mk _ _ _

lemma flip_x {a : ℕ} (h : a < size ν) : flip P ν (x P ν a) = x P ν (size ν - 1 - a) :=
  (lift_mk _ _ _).trans (if_pos h)

lemma flip_tau {a : ℕ} (h : a + 1 < size ν) :
    flip P ν (tau P ν a) = flipTau P ν (size ν - 2 - a) :=
  (lift_mk _ _ _).trans (if_pos h)

/-- The flip is an involution. -/
theorem flip_flip (r : KLRAlgebra P ν) : flip P ν (flip P ν r) = r := by
  suffices h : (flip P ν).comp (flip P ν) = AlgHom.id k _ from AlgHom.congr_fun h r
  refine algHom_ext (fun s => by simp) (fun a => ?_) fun a => ?_
  · rcases lt_or_ge a (size ν) with h | h
    · simp only [AlgHom.comp_apply, flip_x P h, flip_x P (show size ν - 1 - a < size ν by omega),
        AlgHom.id_apply]
      congr 1
      omega
    · simp [x_out P h]
  · rcases Nat.lt_or_ge (a + 1) (size ν) with h | h
    · refine eq_of_forall_mul_e P fun s => ?_
      show flip P ν (flip P ν (tau P ν a)) * _ = tau P ν a * _
      conv_lhs => rw [← s.rev_rev, ← flip_e, ← map_mul, flip_tau P h, flipTau_mul_e, map_smul,
        map_mul, flip_tau P (show size ν - 2 - a + 1 < size ν by omega), flip_e, s.rev_rev,
        flipTau_mul_e, smul_smul, show size ν - 2 - (size ν - 2 - a) = a by omega]
      have : crossingSign (k := k) s.rev.1 (size ν - 2 - a) = crossingSign s.1 a := by
        obtain ⟨l₁, l₂, i, j, hs, ha⟩ := exists_eq_append_of_lt (l := s.1) (a := a) (by simpa)
        have hn := congrArg List.length hs
        simp at hn
        rw [crossingSign_append (k := k) (Seq.rev_val_append hs) (by simp; omega),
          crossingSign_append (k := k) hs ha.symm]
        simp only [eq_comm]
      rw [this, crossingSign_mul_self, one_smul]
    · simp [tau_out P h]

lemma flip_injective : Function.Injective (flip P ν) :=
  Function.LeftInverse.injective (flip_flip P)

end Canon.KLR

end
