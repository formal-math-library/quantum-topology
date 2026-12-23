import Canon.Other.Proofs.Lemmas.Braid.Word.NatGenerator
import Canon.Other.Proofs.Lemmas.Knot.Tangle.StrandCable
import Mathlib.Tactic.Group

/-!
# Replacing one strand of a braid by parallel strands

The braid relations survive the replacement of a strand by parallel strands, so the replacement is
defined on braids. Replacing a strand by two and then the right one of the two by `c` is replacing
it by `c + 1`.

## Main results

* `Canon.SlicedTangle.ofWord_cableWord_congr`: equal braids have equal cablings.
* `Canon.SlicedTangle.cableWord_cableWord`: cabling twice.
-/

noncomputable section

namespace Canon

namespace BraidGroup

variable {M : ℕ}

/-- The product `σ a ⋯ σ (a + c - 1)`. -/
def ascending (M a : ℕ) : ℕ → BraidGroup M
  | 0 => 1
  | c + 1 => ascending M a c * natGen M (a + c)

/-- The product `σ (a + c - 1) ⋯ σ a`. -/
def descending (M a : ℕ) : ℕ → BraidGroup M
  | 0 => 1
  | c + 1 => natGen M (a + c) * descending M a c

theorem commute_ascending {a j : ℕ} : ∀ {c : ℕ}, j + 2 ≤ a ∨ a + c + 1 ≤ j →
    Commute (natGen M j) (ascending M a c)
  | 0, _ => Commute.one_right _
  | c + 1, h => (commute_ascending (c := c) (by omega)).mul_right (commute_natGen (by omega))

theorem commute_descending {a j : ℕ} : ∀ {c : ℕ}, j + 2 ≤ a ∨ a + c + 1 ≤ j →
    Commute (natGen M j) (descending M a c)
  | 0, _ => Commute.one_right _
  | c + 1, h => (commute_natGen (by omega)).mul_right (commute_descending (c := c) (by omega))

theorem ascending_ascending {i : ℕ} : ∀ {c : ℕ}, i + c + 2 ≤ M → 1 ≤ c →
    natGen M i * ascending M (i + 1) c * ascending M i c =
      ascending M (i + 1) c * ascending M i c * natGen M (i + c)
  | 1, h, _ => by simpa [ascending] using natGen_braid (show i + 2 < M by omega)
  | c + 2, h, _ => by
    set U := ascending M (i + 1) (c + 1)
    set V := ascending M i (c + 1)
    set a := natGen M (i + (c + 1))
    set b := natGen M (i + 1 + (c + 1))
    have hc : Commute b V := commute_ascending (Or.inr (by omega))
    have hb : a * b * a = b * a * b := by
      rw [show b = natGen M (i + (c + 1) + 1) from congrArg (natGen M) (by omega)]
      exact natGen_braid (by omega)
    have ih : natGen M i * U * V = U * V * a := ascending_ascending (by omega) (by omega)
    show natGen M i * (U * b) * (V * a) = U * b * (V * a) * natGen M (i + (c + 1 + 1))
    rw [show natGen M (i + (c + 1 + 1)) = b from congrArg (natGen M) (by omega)]
    calc natGen M i * (U * b) * (V * a) = natGen M i * U * (b * V) * a := by group
      _ = natGen M i * U * V * (b * a) := by rw [hc.eq]; group
      _ = U * V * (a * b * a) := by rw [ih]; group
      _ = U * (V * b) * a * b := by rw [hb]; group
      _ = _ := by rw [← hc.eq]; group

theorem descending_descending {i : ℕ} : ∀ {c : ℕ}, i + c + 2 ≤ M → 1 ≤ c →
    descending M i c * descending M (i + 1) c * natGen M i =
      natGen M (i + c) * descending M i c * descending M (i + 1) c
  | 1, h, _ => by simpa [descending] using natGen_braid (show i + 2 < M by omega)
  | c + 2, h, _ => by
    set U := descending M i (c + 1)
    set V := descending M (i + 1) (c + 1)
    set a := natGen M (i + (c + 1))
    set b := natGen M (i + 1 + (c + 1))
    have hc : Commute b U := commute_descending (Or.inr (by omega))
    have hb : a * b * a = b * a * b := by
      rw [show b = natGen M (i + (c + 1) + 1) from congrArg (natGen M) (by omega)]
      exact natGen_braid (by omega)
    have ih : U * V * natGen M i = a * U * V := descending_descending (by omega) (by omega)
    show a * U * (b * V) * natGen M i = natGen M (i + (c + 1 + 1)) * (a * U) * (b * V)
    rw [show natGen M (i + (c + 1 + 1)) = b from congrArg (natGen M) (by omega)]
    calc a * U * (b * V) * natGen M i = a * (U * b) * V * natGen M i := by group
      _ = a * b * (U * V * natGen M i) := by rw [← hc.eq]; group
      _ = a * b * a * U * V := by rw [ih]; group
      _ = b * a * (b * U) * V := by rw [hb]; group
      _ = _ := by rw [hc.eq]; group

theorem ascending_descending {i : ℕ} : ∀ {c : ℕ}, i + c + 2 ≤ M → 1 ≤ c →
    ascending M i c * natGen M (i + c) * descending M i c =
      descending M (i + 1) c * natGen M i * ascending M (i + 1) c
  | 1, h, _ => by simpa [ascending, descending] using natGen_braid (show i + 2 < M by omega)
  | c + 2, h, _ => by
    set U := ascending M i (c + 1)
    set D := descending M i (c + 1)
    set a := natGen M (i + (c + 1))
    set b := natGen M (i + 1 + (c + 1))
    have hu : Commute b U := commute_ascending (Or.inr (by omega))
    have hd : Commute b D := commute_descending (Or.inr (by omega))
    have hb : a * b * a = b * a * b := by
      rw [show b = natGen M (i + (c + 1) + 1) from congrArg (natGen M) (by omega)]
      exact natGen_braid (by omega)
    have ih : U * a * D = descending M (i + 1) (c + 1) * natGen M i *
        ascending M (i + 1) (c + 1) := ascending_descending (by omega) (by omega)
    show U * a * natGen M (i + (c + 1 + 1)) * (a * D) = b * descending M (i + 1) (c + 1) *
      natGen M i * (ascending M (i + 1) (c + 1) * b)
    rw [show natGen M (i + (c + 1 + 1)) = b from congrArg (natGen M) (by omega)]
    calc U * a * b * (a * D) = U * (a * b * a) * D := by group
      _ = (U * b) * a * (b * D) := by rw [hb]; group
      _ = b * (U * a * D) * b := by rw [← hu.eq, hd.eq]; group
      _ = _ := by rw [ih]; group

end BraidGroup

namespace SlicedTangle

open BraidGroup (ofWord toPerm natGen ascending descending left right)

variable {N M c : ℕ}

theorem ofWord_blockWord (i : ℕ) : ∀ (c : ℕ) (h : i + c ≤ M - 1),
    ofWord (blockWord (M := M) i c h true) = ascending M i c ∧
      ofWord (blockWord (M := M) i c h true).reverse = descending M i c
  | 0, h => by simp [blockWord, ascending, descending]
  | c + 1, h => by
    obtain ⟨h₁, h₂⟩ := ofWord_blockWord i c (by omega)
    have e : blockWord (M := M) i (c + 1) h true =
        blockWord i c (by omega) true ++ [(⟨i + c, by omega⟩, true)] := by
      rw [blockWord, blockWord, List.ofFn_succ', List.concat_eq_append]
      rfl
    rw [e, List.reverse_append]
    simp [h₁, h₂, ascending, descending, BraidGroup.natGen_of_lt (show i + c < M - 1 by omega)]

/-- The braid of a positive letter with a strand replaced by `c` parallel strands. -/
def cableGen (M c p i : ℕ) : BraidGroup M :=
  if p = i then ascending M i c else if p = i + 1 then descending M i c
  else if p < i then natGen M (i + c - 1) else natGen M i

theorem ofWord_cableLetter_true (h : M + 1 = N + c) (p : Fin N) (i : Fin (N - 1)) :
    ofWord (cableLetter h p (i, true)) = cableGen M c p i := by
  unfold cableLetter cableGen
  dsimp only
  split_ifs
  · exact (ofWord_blockWord _ c _).1
  · exact (ofWord_blockWord _ c _).2
  · simp [BraidGroup.natGen_of_lt (show (i : ℕ) + c - 1 < M - 1 by omega)]
  · simp [BraidGroup.natGen_of_lt (show (i : ℕ) < M - 1 by omega)]

theorem commute_cableGen (hc : 1 ≤ c) {i j p q r : ℕ} (hij : i + 2 ≤ j)
    (hq : q = if p = j then j + 1 else if p = j + 1 then j else p)
    (hr : r = if p = i then i + 1 else if p = i + 1 then i else p) :
    cableGen M c q i * cableGen M c p j = cableGen M c r j * cableGen M c p i := by
  have key : ∀ a : ℕ, a + 2 ≤ i ∨ i + c + 1 ≤ a → Commute (natGen M a) (ascending M i c) ∧
      Commute (natGen M a) (descending M i c) := fun a h =>
    ⟨BraidGroup.commute_ascending h, BraidGroup.commute_descending h⟩
  subst hq hr
  unfold cableGen
  split_ifs <;> try omega
  all_goals first
    | exact (key _ (by omega)).1.eq.symm
    | exact (key _ (by omega)).2.eq.symm
    | exact (BraidGroup.commute_ascending (by omega)).eq
    | exact (BraidGroup.commute_descending (by omega)).eq
    | exact (BraidGroup.commute_natGen (by omega)).eq

theorem braid_cableGen (hc : 1 ≤ c) {i : ℕ} (hi : i + c + 2 ≤ M) (p : ℕ)
    {s t : ℕ → ℕ} (hs : ∀ x, s x = if x = i then i + 1 else if x = i + 1 then i else x)
    (ht : ∀ x, t x = if x = i + 1 then i + 2 else if x = i + 2 then i + 1 else x) :
    cableGen M c (t (s p)) i * cableGen M c (s p) (i + 1) * cableGen M c p i =
      cableGen M c (s (t p)) (i + 1) * cableGen M c (t p) i * cableGen M c p (i + 1) := by
  rcases lt_or_ge p i with h | h
  · simp (disch := omega) only [hs, ht, cableGen, if_neg, if_pos]
    rw [show i + 1 + c - 1 = i + c - 1 + 1 by omega]
    exact BraidGroup.natGen_braid (by omega)
  obtain rfl | rfl | rfl | h : p = i ∨ p = i + 1 ∨ p = i + 2 ∨ i + 2 < p := by omega
  · simp (disch := omega) only [hs, ht, cableGen, if_neg, if_pos, if_true]
    rw [show p + 1 + c - 1 = p + c by omega]
    exact BraidGroup.ascending_ascending (by omega) hc
  · simp (disch := omega) only [hs, ht, cableGen, if_neg, if_pos, if_true]
    rw [show i + 1 + c - 1 = i + c by omega]
    exact BraidGroup.ascending_descending (by omega) hc
  · simp (disch := omega) only [hs, ht, cableGen, if_neg, if_pos, if_true]
    rw [show i + 1 + c - 1 = i + c by omega]
    exact BraidGroup.descending_descending (by omega) hc
  · simp (disch := omega) only [hs, ht, cableGen, if_neg]
    exact BraidGroup.natGen_braid (by omega)

theorem val_swap (i : Fin (N - 1)) (p : Fin N) : (Equiv.swap (left i) (right i) p : ℕ) =
    if (p : ℕ) = i then (i : ℕ) + 1 else if (p : ℕ) = (i : ℕ) + 1 then (i : ℕ) else p := by
  simp only [Equiv.swap_apply_def, left, right, Fin.ext_iff]
  split_ifs <;> rfl

/-- A positive crossing with a strand replaced by parallel strands, acting on the place of the
strand and the braid below. -/
def cableStep (M c : ℕ) (i : Fin (N - 1)) : Equiv.Perm (Fin N × BraidGroup M) where
  toFun x := (Equiv.swap (left i) (right i) x.1, cableGen M c x.1 i * x.2)
  invFun x := (Equiv.swap (left i) (right i) x.1,
    (cableGen M c (Equiv.swap (left i) (right i) x.1) i)⁻¹ * x.2)
  left_inv x := by simp
  right_inv x := by simp

@[simp]
theorem cableStep_apply (i : Fin (N - 1)) (p : Fin N) (g : BraidGroup M) :
    cableStep M c i (p, g) = (Equiv.swap (left i) (right i) p, cableGen M c p i * g) :=
  rfl

/-- A strand replaced by parallel strands, as an action on its place and the braid below. -/
def cableAction (h : M + 1 = N + c) (hc : 1 ≤ c) :
    BraidGroup N →* Equiv.Perm (Fin N × BraidGroup M) :=
  BraidGroup.lift (cableStep M c)
    (fun i j hij => Equiv.ext fun ⟨p, g⟩ => by
      have e := DFunLike.congr_fun (congrArg toPerm (BraidGroup.σ_comm hij)) p
      simp only [map_mul, BraidGroup.toPerm_σ, Equiv.Perm.mul_apply] at e
      simp only [Equiv.Perm.mul_apply, cableStep_apply, e, Prod.mk.injEq, true_and, ← mul_assoc]
      rw [commute_cableGen hc hij (val_swap j p) (val_swap i p)])
    (fun i j hij => Equiv.ext fun ⟨p, g⟩ => by
      have e := DFunLike.congr_fun (congrArg toPerm (BraidGroup.σ_braid hij)) p
      simp only [map_mul, BraidGroup.toPerm_σ, Equiv.Perm.mul_apply] at e
      have hj : (j : ℕ) = (i : ℕ) + 1 := hij.symm
      have b := braid_cableGen (M := M) hc (i := i) (by omega) p (fun x => rfl) fun x => rfl
      simp only [Equiv.Perm.mul_apply, cableStep_apply, e, Prod.mk.injEq, true_and, ← mul_assoc]
      simp only [val_swap, hj] at *
      rw [b])

theorem cableAction_ofWord (h : M + 1 = N + c) (hc : 1 ≤ c) (p : Fin N) (g : BraidGroup M) :
    ∀ w : BraidWord N,
      cableAction h hc (ofWord w) (p, g) = (toPerm (ofWord w) p, ofWord (cableWord h p w) * g)
  | [] => by simp [cableWord]
  | (i, o) :: w => by
    rw [BraidGroup.ofWord_cons, map_mul, Equiv.Perm.mul_apply, cableAction_ofWord h hc p g w,
      cableWord, BraidGroup.ofWord_append]
    cases o
    · have e := ofWord_cableLetter_inv h
        (Equiv.swap (left i) (right i) (toPerm (ofWord w) p)) i true
      simp only [Equiv.swap_apply_self, Bool.not_true] at e
      rw [e, ofWord_cableLetter_true]
      simp only [cond_false, map_inv, cableAction, BraidGroup.lift_σ, Equiv.Perm.inv_def,
        Equiv.symm_apply_eq]
      simp [mul_assoc]
    · rw [ofWord_cableLetter_true]
      simp [cableAction, mul_assoc]

/-- Equal braids have equal cablings. -/
theorem ofWord_cableWord_congr (h : M + 1 = N + c) (hc : 1 ≤ c) (p : Fin N) {v w : BraidWord N}
    (e : ofWord v = ofWord w) : ofWord (cableWord h p v) = ofWord (cableWord h p w) := by
  have hv := cableAction_ofWord h hc p 1 v
  rw [e, cableAction_ofWord h hc p 1 w, Prod.mk.injEq, mul_one, mul_one] at hv
  exact hv.2.symm

theorem toPerm_ofWord_letter (i : Fin (N - 1)) (o : Bool) :
    toPerm (ofWord [(i, o)]) = Equiv.swap (left i) (right i) := by
  cases o <;> simp

theorem cableWord_cableLetter {L : ℕ} (h : M + 1 = N + 2) (h' : L + 1 = M + c) (hc : 1 ≤ c)
    {a : Fin N} {b : Fin M} (hb : (b : ℕ) = a + 1) (i : Fin (N - 1)) (o : Bool) :
    cableWord h' b (cableLetter h a (i, o)) =
        cableLetter (show L + 1 = N + (c + 1) by omega) a (i, o) ∧
      (toPerm (ofWord (cableLetter h a (i, o))) b : ℕ) =
        (Equiv.swap (left i) (right i) a : ℕ) + 1 := by
  have hi := i.isLt
  have hM := b.isLt
  have one : ∀ (k : Fin (M - 1)), cableWord h' b [(k, o)] = cableLetter h' b (k, o) := fun k => by
    simp [cableWord]
  have two : ∀ k k' : Fin (M - 1), cableWord h' b [(k, o), (k', o)] =
      cableLetter h' (Equiv.swap (left k') (right k') b) (k, o) ++ cableLetter h' b (k', o) :=
    fun k k' => by cases o <;> simp [cableWord]
  by_cases h₁ : (a : ℕ) = i
  · have e : cableLetter h a (i, o) =
        [(⟨i, by omega⟩, o), (⟨(i : ℕ) + 1, by omega⟩, o)] := by
      simp [cableLetter, h₁, blockWord, List.ofFn_succ]
    rw [e, two]
    refine ⟨?_, ?_⟩
    · have hs : (Equiv.swap (left (⟨(i : ℕ) + 1, by omega⟩ : Fin (M - 1)))
          (right ⟨(i : ℕ) + 1, by omega⟩) b : ℕ) = (i : ℕ) + 2 := by
        rw [val_swap, if_pos (by dsimp only; omega)]
      generalize Equiv.swap (left (⟨(i : ℕ) + 1, _⟩ : Fin (M - 1))) _ b = x at hs
      have e₁ : cableLetter h' x (⟨i, by omega⟩, o) = [(⟨i, by omega⟩, o)] := by
        unfold cableLetter
        rw [dif_neg (by dsimp only; omega), dif_neg (by dsimp only; omega),
          dif_neg (by dsimp only; omega)]
      have e₂ : cableLetter h' b (⟨(i : ℕ) + 1, by omega⟩, o) =
          blockWord ((i : ℕ) + 1) c (by omega) o := by
        unfold cableLetter
        rw [dif_pos (by dsimp only; omega)]
      rw [e₁, e₂, cableLetter, dif_pos h₁]
      simp [blockWord, List.ofFn_succ, Nat.add_comm, Nat.add_left_comm]
    · rw [show [(⟨(i : ℕ), _⟩, o), (⟨(i : ℕ) + 1, _⟩, o)] =
          ([(⟨i, by omega⟩, o)] : BraidWord M) ++ [(⟨(i : ℕ) + 1, by omega⟩, o)] from rfl,
        BraidGroup.ofWord_append, map_mul, toPerm_ofWord_letter, toPerm_ofWord_letter,
        Equiv.Perm.mul_apply, val_swap, val_swap, val_swap]
      dsimp only
      split_ifs <;> omega
  by_cases h₂ : (a : ℕ) = (i : ℕ) + 1
  · have e : cableLetter h a (i, o) =
        [(⟨(i : ℕ) + 1, by omega⟩, o), (⟨i, by omega⟩, o)] := by
      simp [cableLetter, h₂, blockWord, List.ofFn_succ]
    rw [e, two]
    refine ⟨?_, ?_⟩
    · have hs : (Equiv.swap (left (⟨(i : ℕ), by omega⟩ : Fin (M - 1)))
          (right ⟨(i : ℕ), by omega⟩) b : ℕ) = (i : ℕ) + 2 := by
        rw [val_swap, if_neg (by dsimp only; omega), if_neg (by dsimp only; omega)]
        omega
      generalize Equiv.swap (left (⟨(i : ℕ), _⟩ : Fin (M - 1))) _ b = x at hs
      have e₁ : cableLetter h' x (⟨(i : ℕ) + 1, by omega⟩, o) =
          (blockWord ((i : ℕ) + 1) c (by omega) o).reverse := by
        unfold cableLetter
        rw [dif_neg (by dsimp only; omega), dif_pos (by dsimp only; omega)]
      have e₂ : cableLetter h' b (⟨i, by omega⟩, o) = [(⟨i, by omega⟩, o)] := by
        unfold cableLetter
        rw [dif_neg (by dsimp only; omega), dif_neg (by dsimp only; omega),
          dif_neg (by dsimp only; omega)]
      rw [e₁, e₂, cableLetter, dif_neg h₁, dif_pos h₂]
      simp [blockWord, List.ofFn_succ, Nat.add_comm, Nat.add_left_comm]
    · rw [show [(⟨(i : ℕ) + 1, _⟩, o), (⟨(i : ℕ), _⟩, o)] =
          ([(⟨(i : ℕ) + 1, by omega⟩, o)] : BraidWord M) ++ [(⟨i, by omega⟩, o)] from rfl,
        BraidGroup.ofWord_append, map_mul, toPerm_ofWord_letter, toPerm_ofWord_letter,
        Equiv.Perm.mul_apply, val_swap, val_swap, val_swap]
      dsimp only
      split_ifs <;> omega
  by_cases h₃ : (a : ℕ) < i
  · have e : cableLetter h a (i, o) = [(⟨(i : ℕ) + 1, by omega⟩, o)] := by
      simp [cableLetter, h₁, h₂, h₃]
    rw [e, one, toPerm_ofWord_letter, val_swap, val_swap]
    refine ⟨?_, by dsimp only; split_ifs <;> omega⟩
    unfold cableLetter
    rw [dif_neg (by dsimp only; omega), dif_neg (by dsimp only; omega),
      dif_pos (by dsimp only; omega), dif_neg h₁, dif_neg h₂, dif_pos h₃]
    simp only [List.cons.injEq, Prod.mk.injEq, Fin.mk.injEq, and_true]
    omega
  · have e : cableLetter h a (i, o) = [(⟨i, by omega⟩, o)] := by
      simp [cableLetter, h₁, h₂, h₃]
    rw [e, one, toPerm_ofWord_letter, val_swap, val_swap]
    refine ⟨?_, by dsimp only; split_ifs <;> omega⟩
    unfold cableLetter
    rw [dif_neg (by dsimp only; omega), dif_neg (by dsimp only; omega),
      dif_neg (by dsimp only; omega), dif_neg h₁, dif_neg h₂, dif_neg h₃]

/-- A strand replaced by two, and the right one of the two by `c`, is replaced by `c + 1`. -/
theorem cableWord_cableWord {L : ℕ} (h : M + 1 = N + 2) (h' : L + 1 = M + c) (hc : 1 ≤ c)
    {p : Fin N} {q : Fin M} (hpq : (q : ℕ) = p + 1) (w : BraidWord N) :
    cableWord h' q (cableWord h p w) = cableWord (show L + 1 = N + (c + 1) by omega) p w ∧
      (toPerm (ofWord (cableWord h p w)) q : ℕ) = (toPerm (ofWord w) p : ℕ) + 1 := by
  induction w with
  | nil => simp [cableWord, hpq]
  | cons l w ih =>
    obtain ⟨i, o⟩ := l
    obtain ⟨hw, hq⟩ := ih
    obtain ⟨e₁, e₂⟩ := cableWord_cableLetter h h' hc hq i o
    rw [cableWord, cableWord, cableWord_append, hw, BraidGroup.ofWord_append, map_mul,
      Equiv.Perm.mul_apply, e₁, e₂]
    refine ⟨rfl, ?_⟩
    rw [← List.singleton_append, BraidGroup.ofWord_append, map_mul, toPerm_ofWord_letter,
      Equiv.Perm.mul_apply]

end SlicedTangle

end Canon
