import Canon.Other.Proofs.Lemmas.Complexity.Program.CodedList

/-!
# Sums and running offsets on coded lists

The sum of a list of numbers, and the pairing of each entry of a list with the
offset that the entries before it add up to, are polynomial-time.

## Main definitions

* `Canon.Complexity.withOffsets`: each entry with its offset.

## Main results

* `Canon.Complexity.IsPolyTimeFun.listSum`, `withOffsets`.
-/

namespace Canon.Complexity

/-- Each entry of a list, paired with `p` plus the weights of the entries before it. -/
def withOffsets {β : Type*} (c : β → ℕ) : ℕ → List β → List (ℕ × β)
  | _, [] => []
  | p, b :: l => (p, b) :: withOffsets c (p + c b) l

namespace IsPolyTimeFun

variable {α β : Type} [BitCoded α] [BitCoded β]

/-- The sum of a list of numbers. -/
theorem listSum {l : α → List ℕ} (hl : IsPolyTimeFun l) : IsPolyTimeFun fun a => (l a).sum := by
  obtain ⟨B, hB⟩ := hl.exists_length_le
  have key : ∀ (m : List ℕ) (s : ℕ), m.foldl (fun s b => s + b) s = s + m.sum := by
    intro m
    induction m with
    | nil => simp
    | cons b m ih => intro s; simp [ih, Nat.add_assoc]
  have hle : ∀ m : List ℕ, m.sum ≤ (code m).length := by
    intro m
    induction m with
    | nil => simp
    | cons b m ih => rw [code_cons, length_pairCode, List.sum_cons, length_code_nat]; omega
  refine (ProgramComputableOn.foldl (eb := code) (es := code) (init := fun _ => (0 : ℕ))
    (step := fun _ s b => s + b) hl (const 0)
    (IsPolyTimeFun.id.snd.fst.add IsPolyTimeFun.id.snd.snd) B fun a i => ?_).congr
      fun a => by simp [key]
  rw [key, Nat.zero_add, length_code_nat]
  refine (hle _).trans (le_trans ?_ (hB a))
  conv_rhs => rw [← List.take_append_drop i (l a)]
  change (listCode code _).length ≤ (listCode code _).length
  rw [length_listCode_append]
  omega

/-- The pairing of the entries of a list with their offsets. -/
theorem withOffsets {c : β → ℕ} {l : α → List β} {p : α → ℕ} (hc : IsPolyTimeFun c)
    (hl : IsPolyTimeFun l) (hp : IsPolyTimeFun p) :
    IsPolyTimeFun fun a => withOffsets c (p a) (l a) := by
  obtain ⟨Bl, hBl⟩ := hl.exists_length_le
  obtain ⟨Bp, hBp⟩ := hp.exists_length_le
  obtain ⟨Bc, hBc⟩ := hc.exists_length_le
  have key : ∀ (m : List β) (q : ℕ) (acc : List (ℕ × β)),
      m.foldl (fun s b => (s.1 + c b, s.2 ++ [(s.1, b)])) (q, acc) =
        (q + (m.map c).sum, acc ++ Complexity.withOffsets c q m) := by
    intro m
    induction m with
    | nil => simp [Complexity.withOffsets]
    | cons b m ih => intro q acc; simp [ih, Complexity.withOffsets, Nat.add_assoc]
  -- offsets stay below `Q` when every weight is below `C`
  have hlen : ∀ (m : List β) (q Q C : ℕ), (∀ b ∈ m, c b ≤ C) → q + m.length * C ≤ Q →
      q + (m.map c).sum ≤ Q ∧
        (code (Complexity.withOffsets c q m)).length ≤
          m.length * (4 * Q + 3) + 2 * (code m).length := by
    intro m
    induction m with
    | nil => intro q Q C _ h; simp [Complexity.withOffsets, code_nil]; simpa using h
    | cons b m ih =>
      intro q Q C hC h
      simp only [List.length_cons, Nat.add_mul, one_mul] at h ⊢
      have hb := hC b List.mem_cons_self
      obtain ⟨h₁, h₂⟩ := ih (q + c b) Q C (fun b' hb' => hC b' (List.mem_cons_of_mem _ hb'))
        (by omega)
      refine ⟨by simp only [List.map_cons, List.sum_cons]; omega, ?_⟩
      rw [Complexity.withOffsets, code_cons, code_cons, length_pairCode, length_pairCode,
        length_code_prod, length_code_nat]
      omega
  have hs : IsPolyTimeFun fun x : α × (ℕ × List (ℕ × β)) × β => x.2.1.1 :=
    IsPolyTimeFun.id.snd.fst.fst
  refine (comp (g := Prod.snd) (IsPolyTimeFun.id (α := ℕ × List (ℕ × β))).snd
    (ProgramComputableOn.foldl (eb := code) (es := code) (init := fun a => (p a, []))
      (step := fun _ s b => (s.1 + c b, s.2 ++ [(s.1, b)])) hl (hp.pair (const []))
      ((hs.add (hc.comp IsPolyTimeFun.id.snd.snd)).pair
        (ProgramComputableOn.append IsPolyTimeFun.id.snd.fst.snd
          (ProgramComputableOn.singleton (hs.pair IsPolyTimeFun.id.snd.snd))))
      (2 * (Bp + Bl * Bc.comp Bl) + 1 + Bl * (4 * (Bp + Bl * Bc.comp Bl) + 3) + 2 * Bl)
      fun a i => ?_)).congr fun a => by simp [key]
  have hm : ∀ b ∈ (l a).take i, c b ≤ Bc.eval (Bl.eval (code a).length) := fun b hb => by
    rw [← length_code_nat (c b)]
    exact (hBc b).trans
      (monotone_eval_nat Bc ((length_code_le_of_mem (List.mem_of_mem_take hb)).trans (hBl a)))
  have htake : (code ((l a).take i)).length ≤ Bl.eval (code a).length := by
    refine le_trans ?_ (hBl a)
    change (listCode code _).length ≤ (listCode code _).length
    conv_rhs => rw [← List.take_append_drop i (l a)]
    rw [length_listCode_append]
    omega
  have hcount : ((l a).take i).length ≤ Bl.eval (code a).length :=
    (length_le_length_listCode code _).trans htake
  obtain ⟨h₁, h₂⟩ := hlen ((l a).take i) (p a) (Bp.eval (code a).length +
      Bl.eval (code a).length * Bc.eval (Bl.eval (code a).length)) _ hm
    (Nat.add_le_add (by simpa [length_code_nat] using hBp a) (Nat.mul_le_mul_right _ hcount))
  rw [key, List.nil_append, length_code_prod, length_code_nat]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_one, Polynomial.eval_comp]
  have := Nat.mul_le_mul_right (4 * (Bp.eval (code a).length +
    Bl.eval (code a).length * Bc.eval (Bl.eval (code a).length)) + 3) hcount
  omega

end IsPolyTimeFun

end Canon.Complexity
