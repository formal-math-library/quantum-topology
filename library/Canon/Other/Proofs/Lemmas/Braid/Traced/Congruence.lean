import Canon.Other.Proofs.Lemmas.Braid.Traced.Evaluation
import Canon.Other.Proofs.Lemmas.Braid.Traced.Relations

/-!
# The operations respect the equivalence of traced braids

A braid on the open strands may be multiplied on either side, open strands may be closed, and a
new pair of ends may be made. With no open strand the equivalence is that of Markov moves.
-/

namespace Canon.TracedBraid

open BraidGroup

variable {n p q i j : ℕ} {x y z : Σ n, BraidGroup n}

theorem Equiv.refl (x : Σ n, BraidGroup n) : Equiv p x x := Relation.EqvGen.refl x

theorem Equiv.symm (h : Equiv p x y) : Equiv p y x := Relation.EqvGen.symm _ _ h

theorem Equiv.trans (h : Equiv p x y) (h' : Equiv p y z) : Equiv p x z :=
  Relation.EqvGen.trans _ _ _ h h'

instance (p : ℕ) : Trans (Equiv p) (Equiv p) (Equiv p) := ⟨Equiv.trans⟩

theorem Equiv.of_eq (h : x = y) : Equiv p x y := h ▸ Equiv.refl x

theorem Equiv.mk_congr {β γ : BraidGroup n} (h : β = γ) : Equiv p ⟨n, β⟩ ⟨n, γ⟩ := h ▸ Equiv.refl _

/-- A statement that is preserved by the elementary changes is preserved by equivalence. -/
theorem Equiv.map {F : (Σ n, BraidGroup n) → Σ n, BraidGroup n} (h : Equiv p x y)
    (hF : ∀ x y, Step p x y → Equiv q (F x) (F y)) : Equiv q (F x) (F y) := by
  induction h with
  | rel x y h => exact hF x y h
  | refl x => exact .refl _
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih ih' => exact ih.trans ih'

theorem Equiv.mono (hqp : q ≤ p) (h : Equiv p x y) : Equiv q x y :=
  h.map (F := fun x => x) fun x y h => by
    cases h with
    | conj l hl β => exact .rel _ _ (.conj l (hqp.trans hl) β)
    | stab hp hn α β o => exact .rel _ _ (.stab (hqp.trans hp) hn α β o)

theorem Equiv.le_iff (h : Equiv p x y) : p ≤ x.1 ↔ p ≤ y.1 := by
  induction h with
  | rel x y h =>
    cases h with
    | conj => rfl
    | stab hp hn => exact iff_of_true hp (hp.trans (Nat.le_succ _))
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

theorem equiv_conj (l : ℕ) (hl : p ≤ l) (β : BraidGroup n) :
    Equiv p ⟨n, gen n l * β * (gen n l)⁻¹⟩ ⟨n, β⟩ := by
  refine .trans (.rel _ _ (.conj l hl _)) (.mk_congr ?_)
  group

theorem equiv_conj' (l : ℕ) (hl : p ≤ l) (β : BraidGroup n) :
    Equiv p ⟨n, (gen n l)⁻¹ * β * gen n l⟩ ⟨n, β⟩ :=
  (Relation.EqvGen.rel _ _ (Step.conj l hl β)).symm _ _

theorem equiv_comm (l : ℕ) (hl : p ≤ l) (β : BraidGroup n) :
    Equiv p ⟨n, gen n l * β⟩ ⟨n, β * gen n l⟩ :=
  (Equiv.mk_congr (by group)).trans (equiv_conj l hl (β * gen n l))

theorem equiv_comm_inv (l : ℕ) (hl : p ≤ l) (β : BraidGroup n) :
    Equiv p ⟨n, (gen n l)⁻¹ * β⟩ ⟨n, β * (gen n l)⁻¹⟩ :=
  (Equiv.mk_congr (by group)).trans (equiv_conj' l hl (β * (gen n l)⁻¹))

/-- A path in the closed strands slides round them. -/
theorem equiv_path_conj {a : ℕ} (ha : p ≤ a) (b : ℕ) (β : BraidGroup n) :
    Equiv p ⟨n, path n a b * β * (path n a b)⁻¹⟩ ⟨n, β⟩ := by
  induction b generalizing β with
  | zero => exact .mk_congr (by simp [path])
  | succ b ih =>
    rcases Nat.lt_or_ge b a with h | h
    · exact .mk_congr (by simp [path_of_le (show b + 1 ≤ a by omega)])
    · refine .trans (.mk_congr ?_) ((equiv_conj b (ha.trans h) _).trans (ih β))
      rw [path_succ h]
      group

theorem equiv_stab (hp : p ≤ n) (hn : 0 < n) (α β : BraidGroup n) (o : Bool) :
    Equiv p ⟨n + 1, widen α * letter (n + 1) (n - 1) o * widen β⟩ ⟨n, α * β⟩ :=
  (Relation.EqvGen.rel _ _ (Step.stab hp hn α β o)).symm _ _

theorem equiv_stab_pos (hp : p ≤ n) (hn : 0 < n) (α β : BraidGroup n) :
    Equiv p ⟨n + 1, widen α * gen (n + 1) (n - 1) * widen β⟩ ⟨n, α * β⟩ :=
  equiv_stab hp hn α β true

theorem equiv_stab_neg (hp : p ≤ n) (hn : 0 < n) (α β : BraidGroup n) :
    Equiv p ⟨n + 1, widen α * (gen (n + 1) (n - 1))⁻¹ * widen β⟩ ⟨n, α * β⟩ :=
  equiv_stab hp hn α β false

/-- A braid on the first `p` of the strands, given for every number of strands. -/
structure IsOpen (p : ℕ) (L : ∀ n, BraidGroup n) : Prop where
  widen_eq : ∀ n, p ≤ n → widen (L n) = L (n + 1)
  commute : ∀ n l, p ≤ l → Commute (gen n l) (L n)

theorem isOpen_one : IsOpen p fun _ => 1 :=
  ⟨fun _ _ => map_one _, fun _ _ _ => Commute.one_right _⟩

theorem isOpen_letter (h : i + 1 < p) (o : Bool) : IsOpen p fun n => letter n i o :=
  ⟨fun _ hn => widen_letter (by omega) o, fun _ _ hl => commute_gen_letter (Or.inr (by omega)) o⟩

theorem isOpen_path {a b : ℕ} (h : b < p) : IsOpen p fun n => path n a b :=
  ⟨fun _ hn => widen_path (by omega), fun _ _ hl => commute_gen_path (by omega)⟩

theorem IsOpen.inv {L : ∀ n, BraidGroup n} (hL : IsOpen p L) : IsOpen p fun n => (L n)⁻¹ :=
  ⟨fun n hn => by rw [map_inv, hL.widen_eq n hn],
    fun n l hl => Commute.inv_right (hL.commute n l hl)⟩

theorem IsOpen.mul {L L' : ∀ n, BraidGroup n} (hL : IsOpen p L) (hL' : IsOpen p L') :
    IsOpen p fun n => L n * L' n :=
  ⟨fun n hn => by rw [map_mul, hL.widen_eq n hn, hL'.widen_eq n hn],
    fun n l hl => (hL.commute n l hl).mul_right (hL'.commute n l hl)⟩

theorem Equiv.mul {L R : ∀ n, BraidGroup n} (h : Equiv p x y) (hL : IsOpen p L) (hR : IsOpen p R) :
    Equiv p ⟨x.1, L x.1 * x.2 * R x.1⟩ ⟨y.1, L y.1 * y.2 * R y.1⟩ :=
  h.map (F := fun x => ⟨x.1, L x.1 * x.2 * R x.1⟩) fun x y h => by
    cases h with
    | @conj n l hl β =>
      refine .trans (.rel _ _ (.conj l hl _)) (.mk_congr ?_)
      have h₁ := (Commute.inv_left (hL.commute n l hl)).eq
      have h₂ := (hR.commute n l hl).eq
      simp only [mul_assoc]
      rw [← mul_assoc, h₁, ← h₂]
      simp only [mul_assoc]
    | @stab n hp hn α β o =>
      refine .trans (.mk_congr (mul_assoc _ _ _ |>.trans ?_))
        (.trans (.rel _ _ (.stab hp hn (L n * α) (β * R n) o)) (.mk_congr ?_))
      · simp only [mul_assoc]
      · simp only [map_mul, hL.widen_eq n hp, hR.widen_eq n hp, mul_assoc]

theorem Equiv.mul_left {L : ∀ n, BraidGroup n} (h : Equiv p x y) (hL : IsOpen p L) :
    Equiv p ⟨x.1, L x.1 * x.2⟩ ⟨y.1, L y.1 * y.2⟩ := by
  simpa using h.mul hL isOpen_one

theorem Equiv.mul_right {R : ∀ n, BraidGroup n} (h : Equiv p x y) (hR : IsOpen p R) :
    Equiv p ⟨x.1, x.2 * R x.1⟩ ⟨y.1, y.2 * R y.1⟩ := by
  simpa using h.mul isOpen_one hR

theorem Equiv.cap (hp : 0 < p) (h : Equiv p x y) :
    Equiv (p - 1) (cap p i j x) (cap p i j y) :=
  (h.mul (L := fun n => path n i (p - 1)) (R := fun n => (path n j (p - 1))⁻¹)
    (isOpen_path (by omega)) (isOpen_path (by omega)).inv).mono (by omega)

theorem Equiv.above (hi : i + 1 < p) (o : Bool) (h : Equiv p x y) :
    Equiv p (above i o x) (above i o y) := h.mul_left (isOpen_letter hi o)

theorem Equiv.below (hj : j + 1 < p) (o : Bool) (h : Equiv p x y) :
    Equiv p (below j o x) (below j o y) := h.mul_right (isOpen_letter hj o)

theorem cup_eq (hi : i ≤ n) (hj : j ≤ n) (β : BraidGroup n) :
    cup i j ⟨n, β⟩ =
      ⟨n + 1, (path (n + 1) i n)⁻¹ * widen β * path (n + 1) j n⟩ := by
  simp only [cup, Sigma.mk.injEq, heq_eq_eq, true_and, shift_eq_conj]
  nth_rewrite 1 [← path_mul_path_of_le (n := n + 1) (Nat.zero_le i) hi]
  rw [← path_mul_path_of_le (n := n + 1) (Nat.zero_le j) hj]
  group

theorem shift_one_widen {m : ℕ} {h : 1 + (m + 1) ≤ m + 1 + 1} {h' : 1 + m ≤ m + 1}
    (β : BraidGroup m) : shift 1 h (widen β) = widen (shift 1 h' β) := by
  induction β using induction_gen with
  | one => simp
  | gen_mul i β hi ih =>
    simp [ih, hi, shift_gen _ (show i + 1 < m + 1 by omega), shift_gen _ hi,
      show 1 + i + 1 < m + 1 by omega]
  | inv_gen_mul i β hi ih =>
    simp [ih, hi, shift_gen _ (show i + 1 < m + 1 by omega), shift_gen _ hi,
      show 1 + i + 1 < m + 1 by omega]

theorem Equiv.cup (hi : i ≤ p) (hj : j ≤ p) (h : Equiv p x y) :
    Equiv (p + 1) (cup i j x) (cup i j y) :=
  h.map fun x y h => by
    cases h with
    | @conj n l hl β =>
      rcases Nat.lt_or_ge (l + 1) n with hn | hn
      · refine .trans (.rel _ _ (.conj (l + 1) (by omega) _)) (.mk_congr ?_)
        have h₁ : Commute (gen (n + 1) (l + 1)) (path (n + 1) 0 i) :=
          commute_gen_path (Or.inr (by omega))
        have h₂ : Commute (gen (n + 1) (l + 1)) (path (n + 1) 0 j) :=
          commute_gen_path (Or.inr (by omega))
        simp only [map_mul, map_inv, shift_gen _ hn, add_comm 1 l]
        simp only [mul_assoc]
        rw [← mul_assoc, (Commute.inv_left h₁).eq, ← (Commute.inv_right h₂).eq]
        simp only [mul_assoc]
      · exact .mk_congr (by simp [gen_eq_one hn])
    | @stab n hp hn α β o =>
      refine .trans ?_ (.trans (.rel _ _ (.stab (p := p + 1) (Nat.add_le_add_right hp 1)
        (Nat.succ_pos n) (path _ 0 i * shift 1 (by omega) α)
        (shift 1 (by omega) β * (path _ 0 j)⁻¹) o)) (.mk_congr ?_))
      · exact .mk_congr (by simp only [mul_assoc, map_mul])
      · have hl : shift 1 (by omega : 1 + (n + 1) ≤ n + 1 + 1) (letter (n + 1) (n - 1) o) =
            letter (n + 1 + 1) n o := by
          cases o <;> simp [letter, shift_gen _ (show n - 1 + 1 < n + 1 by omega),
            show 1 + (n - 1) = n by omega]
        simp only [map_mul, map_inv, hl, widen_path (show i < n + 1 ∨ i ≤ 0 by omega),
          widen_path (show j < n + 1 ∨ j ≤ 0 by omega), Nat.add_sub_cancel,
          shift_one_widen (h' := le_of_eq (add_comm 1 n)), mul_assoc]

/-- With no open strand equivalence gives Markov equivalence. -/
theorem Equiv.markov (h : Equiv 0 x y) : Relation.EqvGen MarkovMove x y := by
  induction h with
  | refl x => exact .refl _
  | symm x y _ ih => exact ih.symm _ _
  | trans x y z _ _ ih ih' => exact ih.trans _ _ _ ih'
  | rel x y h =>
    cases h with
    | conj l hl β => exact .rel _ _ (.conjugation _ β)
    | @stab n hp hn α β o =>
      refine .trans _ ⟨_, β * α⟩ _ (.rel _ _ ?_) (.trans _ ⟨_, stabilization hn (β * α) o⟩ _
        (.rel _ _ (.stabilization hn _ o)) (.symm _ _ (.rel _ _ ?_)))
      · simpa [mul_assoc] using MarkovMove.conjugation α (α * β)
      · simpa [stabilization, letter, widen, gen_of_lt (show n - 1 + 1 < n + 1 by omega),
          mul_assoc] using MarkovMove.conjugation (widen α * letter (n + 1) (n - 1) o)
            (widen α * letter (n + 1) (n - 1) o * widen β)

end Canon.TracedBraid
