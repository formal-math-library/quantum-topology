import Canon.Other.Proofs.Lemmas.Braid.Garside.Group
import Canon.Other.Proofs.Lemmas.Braid.Garside.Presented
import Canon.Other.Proofs.Braid.GarsideElement
import Canon.Other.Proofs.Braid.PositiveMonoid
import Mathlib.Algebra.Group.Opposite
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# The classical Garside structure of the braid group

Garside's theorems for the positive braid monoid: it is cancellative, common multiples of two
generators factor through their complements, the half twist is a Garside element, and the monoid
embeds in the braid group.
-/

namespace Canon.PositiveBraidMonoid

variable {n : ℕ}

/-- Two generators that commute because their indices are at least two apart. -/
def Far (a b : Fin (n - 1)) : Prop := (a : ℕ) + 2 ≤ b ∨ (b : ℕ) + 2 ≤ a

/-- Two generators with neighbouring indices. -/
def Adj (a b : Fin (n - 1)) : Prop := (a : ℕ) + 1 = b ∨ (b : ℕ) + 1 = a

/-- Two generators are equal, commuting or neighbouring. -/
theorem eq_or_far_or_adj (a b : Fin (n - 1)) : a = b ∨ Far a b ∨ Adj a b := by
  simp only [Far, Adj, Fin.ext_iff]
  omega

/-- Being far apart is symmetric. -/
theorem Far.symm {a b : Fin (n - 1)} (h : Far a b) : Far b a := Or.symm h

/-- Being neighbours is symmetric. -/
theorem Adj.symm {a b : Fin (n - 1)} (h : Adj a b) : Adj b a := Or.symm h

/-- The word that completes the first generator to the least common multiple with the second. -/
def complement (a b : Fin (n - 1)) : FreeMonoid (Fin (n - 1)) :=
  if a = b then 1
  else if (a : ℕ) + 1 = b ∨ (b : ℕ) + 1 = a then .of b * .of a else .of b

/-- The complement word of a generator to itself is empty. -/
theorem complement_self (a : Fin (n - 1)) : complement a a = 1 := if_pos rfl

/-- The complement word for commuting generators is the other generator. -/
theorem complement_far {a b : Fin (n - 1)} (h : Far a b) : complement a b = .of b := by
  rw [complement, if_neg (by rintro rfl; simp [Far] at h; omega),
    if_neg (by simp only [Far] at h; omega)]

/-- The complement word for neighbours has two letters. -/
theorem complement_adj {a b : Fin (n - 1)} (h : Adj a b) : complement a b = .of b * .of a := by
  rw [complement, if_neg (by rintro rfl; simp [Adj] at h)]
  exact if_pos h

/-- The complement of one generator with respect to another, as a positive braid. -/
def compl (a b : Fin (n - 1)) : PositiveBraidMonoid n :=
  PresentedMonoid.mk (PositiveBraidRel n) (complement a b)

/-- A generator needs no complement to itself. -/
theorem compl_self (a : Fin (n - 1)) : compl a a = 1 := by
  rw [compl, complement_self]
  rfl

/-- The complement for commuting generators. -/
theorem compl_far {a b : Fin (n - 1)} (h : Far a b) : compl a b = σ b := by
  rw [compl, complement_far h]
  rfl

/-- The complement for neighbouring generators. -/
theorem compl_adj {a b : Fin (n - 1)} (h : Adj a b) : compl a b = σ b * σ a := by
  rw [compl, complement_adj h]
  rfl

/-- Commutation of distant generators, before any braid. -/
theorem σ_far {a b : Fin (n - 1)} (h : Far a b) (x : PositiveBraidMonoid n) :
    σ a * (σ b * x) = σ b * (σ a * x) := by
  have key : σ a * σ b = σ b * σ a := by
    rcases h with h | h
    · exact PresentedMonoid.mk_eq_mk_of_rel (.comm h)
    · exact (PresentedMonoid.mk_eq_mk_of_rel (.comm h)).symm
  rw [← mul_assoc, key, mul_assoc]

/-- The braid relation of neighbouring generators, before any braid. -/
theorem σ_adj {a b : Fin (n - 1)} (h : Adj a b) (x : PositiveBraidMonoid n) :
    σ a * (σ b * (σ a * x)) = σ b * (σ a * (σ b * x)) := by
  have key : σ a * σ b * σ a = σ b * σ a * σ b := by
    rcases h with h | h
    · exact PresentedMonoid.mk_eq_mk_of_rel (.braid h)
    · exact (PresentedMonoid.mk_eq_mk_of_rel (.braid h)).symm
  simpa [mul_assoc] using congrArg (· * x) key

/-- The generators generate the positive braid monoid. -/
theorem closure_range_σ : Submonoid.closure (Set.range (σ (n := n))) = ⊤ :=
  PresentedMonoid.closure_range_of _

/-- The word length of a positive braid. -/
def length : PositiveBraidMonoid n →* Multiplicative ℕ :=
  PresentedMonoid.lift (fun _ => Multiplicative.ofAdd 1) <| by
    rintro u v (⟨h⟩ | ⟨h⟩) <;> rfl

/-- A generator has length one. -/
@[simp]
theorem length_σ (a : Fin (n - 1)) : (length (σ a)).toAdd = 1 := rfl

/-- Lengths add. -/
theorem length_mul (x y : PositiveBraidMonoid n) :
    (length (x * y)).toAdd = (length x).toAdd + (length y).toAdd := by
  rw [map_mul, toAdd_mul]

/-- The braid of a word has the length of the word. -/
theorem length_mk (w : FreeMonoid (Fin (n - 1))) :
    (length (n := n) (PresentedMonoid.mk _ w)).toAdd = w.length := by
  induction w using FreeMonoid.inductionOn' with
  | one => rfl
  | of_mul a w ih =>
    rw [map_mul]
    refine (length_mul _ _).trans ?_
    rw [ih, FreeMonoid.length_mul, FreeMonoid.length_of]
    rfl

/-- Common multiples of length at most `m` of two generators factor through their complements. -/
def CancelBelow (n m : ℕ) : Prop :=
  Garside.AtomCancel (PositiveBraidRel n) compl
    (fun x => (length (n := n) x).toAdd) m

namespace CancelBelow

variable {m : ℕ} (H : CancelBelow n m) {a b : Fin (n - 1)} {X Y : PositiveBraidMonoid n}
include H

/-- Below the bound, a common multiple of commuting generators factors through their product. -/
theorem far (h : Far a b) (hm : (length X).toAdd < m) (e : σ a * X = σ b * Y) :
    ∃ W, X = σ b * W ∧ Y = σ a * W := by
  obtain ⟨W, hW, hW'⟩ := H a b X Y hm e
  rw [compl_far h] at hW
  rw [compl_far h.symm] at hW'
  exact ⟨W, hW, hW'⟩

/-- Below the bound, a common multiple of neighbours factors through the braid relation. -/
theorem adj (h : Adj a b) (hm : (length X).toAdd < m) (e : σ a * X = σ b * Y) :
    ∃ W, X = σ b * (σ a * W) ∧ Y = σ a * (σ b * W) := by
  obtain ⟨W, hW, hW'⟩ := H a b X Y hm e
  rw [compl_adj h] at hW
  rw [compl_adj h.symm] at hW'
  refine ⟨W, hW.trans ?_, hW'.trans ?_⟩ <;> exact mul_assoc _ _ _

/-- Below the bound, a generator cancels on the left. -/
theorem cancel (hm : (length X).toAdd < m) (e : σ a * X = σ a * Y) : X = Y :=
  Garside.AtomCancel.cancel H hm e

end CancelBelow

/-- The conclusion of the cube condition at three generators. -/
def Cube (m : ℕ) (s t u : Fin (n - 1)) : Prop :=
  ∀ V Z : PositiveBraidMonoid n, (length (compl u s * V)).toAdd ≤ m →
    compl u s * V = compl u t * Z →
    ∃ W, compl s u * V = compl s t * W ∧ compl t u * Z = compl t s * W

/-- The cube condition is symmetric in its first two generators. -/
theorem Cube.symm {m : ℕ} {s t u : Fin (n - 1)} (h : Cube m s t u) : Cube m t s u := by
  intro V Z hl e
  obtain ⟨W, h₁, h₂⟩ := h Z V (e ▸ hl) e.symm
  exact ⟨W, h₂, h₁⟩

/-- The cube condition when the first two generators agree. -/
theorem cube_eq {m : ℕ} (H : CancelBelow n m) (s u : Fin (n - 1)) : Cube m s s u := by
  intro V Z hl e
  have hVZ : V = Z := by
    rcases eq_or_far_or_adj u s with rfl | h | h
    · simpa [compl_self] using e
    · simp only [compl_far h] at e hl
      simp only [length_mul, length_σ] at hl
      exact H.cancel (by omega) e
    · simp only [compl_adj h] at e hl
      simp only [length_mul, length_σ] at hl
      rw [mul_assoc, mul_assoc] at e
      exact H.cancel (by omega) (H.cancel (by rw [length_mul, length_σ]; omega) e)
  subst hVZ
  exact ⟨compl s u * V, by simp [compl_self],
    by simp [compl_self]⟩

/-- The cube condition when the third generator is the first. -/
theorem cube_left (m : ℕ) (s t : Fin (n - 1)) : Cube m s t s := by
  intro V Z _ e
  refine ⟨Z, ?_, ?_⟩
  · simpa [compl_self] using e
  · simp

/-- The cube condition for three commuting generators. -/
theorem cube_fff {m : ℕ} (H : CancelBelow n m) {s t u : Fin (n - 1)}
    (hsu : Far s u) (htu : Far t u) (hst : Far s t) : Cube m s t u := by
  intro V Z hl e
  simp only [compl_far hsu, compl_far hsu.symm, compl_far htu,
    compl_far htu.symm, compl_far hst, compl_far hst.symm] at *
  change σ s * V = σ t * Z at e
  change (length (σ s * V)).toAdd ≤ m at hl
  simp only [length_mul, length_σ] at hl
  obtain ⟨W, rfl, rfl⟩ := H.far hst (by omega) e
  exact ⟨σ u * W, σ_far htu.symm W, σ_far hsu.symm W⟩

/-- The cube condition when only the first two generators are neighbours. -/
theorem cube_ffa {m : ℕ} (H : CancelBelow n m) {s t u : Fin (n - 1)}
    (hsu : Far s u) (htu : Far t u) (hst : Adj s t) : Cube m s t u := by
  intro V Z hl e
  simp only [compl_far hsu, compl_far hsu.symm, compl_far htu,
    compl_far htu.symm, compl_adj hst, compl_adj hst.symm] at *
  change σ s * V = σ t * Z at e
  change (length (σ s * V)).toAdd ≤ m at hl
  simp only [length_mul, length_σ] at hl
  obtain ⟨W, rfl, rfl⟩ := H.adj hst (by omega) e
  refine ⟨σ u * W, ?_, ?_⟩
  · rw [σ_far htu.symm, σ_far hsu.symm, mul_assoc]
  · rw [σ_far hsu.symm, σ_far htu.symm, mul_assoc]

/-- The cube condition when only the last two generators are neighbours. -/
theorem cube_faf {m : ℕ} (H : CancelBelow n m) {s t u : Fin (n - 1)}
    (hsu : Far s u) (htu : Adj t u) (hst : Far s t) : Cube m s t u := by
  intro V Z hl e
  simp only [compl_far hsu, compl_far hsu.symm, compl_adj htu,
    compl_adj htu.symm, compl_far hst, compl_far hst.symm] at *
  change σ s * V = σ t * σ u * Z at e
  change (length (σ s * V)).toAdd ≤ m at hl
  rw [mul_assoc] at e
  have hlen := congrArg (fun x => (length x).toAdd) e
  simp only [length_mul, length_σ] at hl hlen
  obtain ⟨X, rfl, hX⟩ := H.far hst (by omega) e
  obtain ⟨W, rfl, rfl⟩ := H.far hsu.symm (by omega) hX
  refine ⟨σ u * (σ t * W), σ_adj htu.symm W, ?_⟩
  rw [mul_assoc, σ_far hst.symm, σ_far hsu.symm]

/-- The cube condition along a chain with the second generator in the middle. -/
theorem cube_faa {m : ℕ} (H : CancelBelow n m) {s t u : Fin (n - 1)}
    (hsu : Far s u) (htu : Adj t u) (hst : Adj s t) : Cube m s t u := by
  intro V Z hl e
  simp only [compl_far hsu, compl_far hsu.symm, compl_adj htu,
    compl_adj htu.symm, compl_adj hst, compl_adj hst.symm] at *
  change σ s * V = σ t * σ u * Z at e
  change (length (σ s * V)).toAdd ≤ m at hl
  rw [mul_assoc] at e
  have hlen := congrArg (fun x => (length x).toAdd) e
  simp only [length_mul, length_σ] at hl hlen
  obtain ⟨X₁, rfl, hX₁⟩ := H.adj hst (by omega) e
  obtain ⟨X₂, rfl, hX₂⟩ := H.far hsu.symm (by omega) hX₁
  simp only [length_mul, length_σ] at hlen hl
  obtain ⟨W, rfl, rfl⟩ := H.adj htu (by omega) hX₂
  refine ⟨σ u * (σ t * (σ s * W)), ?_, ?_⟩
  · rw [σ_far hsu, σ_adj htu.symm, σ_adj hst.symm, σ_far hsu.symm, mul_assoc]
  · rw [mul_assoc, σ_adj hst.symm, σ_far hsu.symm, σ_far hsu W, σ_adj htu.symm, mul_assoc]

/-- The cube condition along a chain with the third generator in the middle. -/
theorem cube_aaf {m : ℕ} (H : CancelBelow n m) {s t u : Fin (n - 1)}
    (hsu : Adj s u) (htu : Adj t u) (hst : Far s t) : Cube m s t u := by
  intro V Z hl e
  simp only [compl_adj hsu, compl_adj hsu.symm, compl_adj htu,
    compl_adj htu.symm, compl_far hst, compl_far hst.symm] at *
  change σ s * σ u * V = σ t * σ u * Z at e
  change (length (σ s * σ u * V)).toAdd ≤ m at hl
  rw [mul_assoc, mul_assoc] at e
  have hlen := congrArg (fun x => (length x).toAdd) e
  simp only [length_mul, length_σ] at hl hlen
  obtain ⟨X₁, hX, hY⟩ := H.far hst (by rw [length_mul, length_σ]; omega) e
  obtain ⟨X₂, rfl, rfl⟩ := H.adj htu.symm (by omega) hX
  obtain ⟨X₃, rfl, hX₃⟩ := H.adj hsu.symm (by omega) hY
  simp only [length_mul, length_σ] at hlen hl
  have hX₄ := H.cancel (X := σ t * X₂) (Y := σ s * X₃) (a := u)
    (by rw [length_mul, length_σ]; omega) hX₃
  obtain ⟨W, rfl, rfl⟩ := H.far hst.symm (by omega) hX₄
  refine ⟨σ u * (σ t * (σ s * (σ u * W))), ?_, ?_⟩
  · rw [mul_assoc, σ_far hst, ← σ_adj hsu.symm, σ_adj htu.symm]
  · rw [mul_assoc, σ_far hst.symm, ← σ_adj htu.symm, σ_adj hsu.symm, σ_far hst]

/-- The cube condition for every three generators (Garside's Theorem H). -/
theorem cube {m : ℕ} (H : CancelBelow n m) (s t u : Fin (n - 1)) : Cube m s t u := by
  rcases eq_or_far_or_adj s t with hst | hst | hst
  · exact hst ▸ cube_eq H s u
  · rcases eq_or_far_or_adj s u with hsu | hsu | hsu
    · exact hsu ▸ cube_left m s t
    · rcases eq_or_far_or_adj t u with htu | htu | htu
      · exact htu ▸ (cube_left m t s).symm
      · exact cube_fff H hsu htu hst
      · exact cube_faf H hsu htu hst
    · rcases eq_or_far_or_adj t u with htu | htu | htu
      · exact htu ▸ (cube_left m t s).symm
      · exact (cube_faf H htu hsu hst.symm).symm
      · exact cube_aaf H hsu htu hst
  · rcases eq_or_far_or_adj s u with hsu | hsu | hsu
    · exact hsu ▸ cube_left m s t
    · rcases eq_or_far_or_adj t u with htu | htu | htu
      · exact htu ▸ (cube_left m t s).symm
      · exact cube_ffa H hsu htu hst
      · exact cube_faa H hsu htu hst
    · rcases eq_or_far_or_adj t u with htu | htu | htu
      · exact htu ▸ (cube_left m t s).symm
      · exact (cube_faa H htu hsu hst.symm).symm
      · exfalso
        simp only [Adj] at *
        omega

/-- Common multiples of two generators factor through complements at every length. -/
theorem cancelBelow (m : ℕ) : CancelBelow n m := by
  refine Garside.atom_cancel complement complement_self ?_ _ length_mk
    (fun m H s t u V Z hl e => cube H s t u V Z hl e) m
  rintro _ _ (⟨h⟩ | ⟨h⟩)
  · rename_i i j
    exact ⟨i, j, by rw [complement_far (.inl h)], by rw [complement_far (Or.inr h)]⟩
  · rename_i i j
    exact ⟨i, j, by rw [complement_adj (.inl h), mul_assoc],
      by rw [complement_adj (Or.inr h), mul_assoc]⟩

/-- A common multiple of two generators factors through their complements. -/
theorem exists_compl {a b : Fin (n - 1)} {X Y : PositiveBraidMonoid n}
    (e : σ a * X = σ b * Y) :
    ∃ W : PositiveBraidMonoid n, X = compl a b * W ∧ Y = compl b a * W :=
  cancelBelow ((length X).toAdd + 1) a b X Y (Nat.lt_succ_self _) e

/-- Word reversal, as a map of the positive braid monoid. -/
def rev (x : PositiveBraidMonoid n) : PositiveBraidMonoid n :=
  MulOpposite.unop <| PresentedMonoid.lift (rels := PositiveBraidRel n)
    (fun a => MulOpposite.op (σ a)) (by
      rintro _ _ (⟨h⟩ | ⟨h⟩) <;> apply MulOpposite.unop_injective
      · simpa using (σ_far (Or.inr h) 1)
      · simpa [mul_assoc] using σ_adj (.inl h) 1) x

/-- Word reversal is an anti-homomorphism. -/
theorem rev_mul (x y : PositiveBraidMonoid n) : rev (x * y) = rev y * rev x :=
  congrArg MulOpposite.unop (map_mul _ x y)

/-- Word reversal fixes the generators. -/
theorem rev_σ (a : Fin (n - 1)) : rev (σ a) = σ a := rfl

/-- Word reversal is an involution. -/
theorem rev_rev (x : PositiveBraidMonoid n) : rev (rev x) = x := by
  induction x using Submonoid.induction_of_closure_eq_top_left closure_range_σ with
  | one => rfl
  | mul_left x hx y ih =>
    obtain ⟨a, rfl⟩ := hx
    rw [rev_mul, rev_mul, ih, rev_σ, rev_σ]

/-- The generator with a given index, and the identity outside the range of indices. -/
def gen (n i : ℕ) : PositiveBraidMonoid n := if h : i < n - 1 then σ ⟨i, h⟩ else 1

/-- Within range `gen` is the generator. -/
theorem gen_of_lt {i : ℕ} (h : i < n - 1) : gen n i = σ ⟨i, h⟩ := dif_pos h

/-- The product of the first `k` generators in increasing order. -/
def row (n : ℕ) : ℕ → PositiveBraidMonoid n
  | 0 => 1
  | k + 1 => row n k * gen n k

/-- The half twist on the first `k + 1` strands. -/
def twist (n : ℕ) : ℕ → PositiveBraidMonoid n
  | 0 => 1
  | k + 1 => row n (k + 1) * twist n k

/-- Generators with distant indices commute. -/
theorem gen_comm {i j : ℕ} (h : i + 2 ≤ j) (hj : j < n - 1) :
    Commute (gen n i) (gen n j) := by
  rw [gen_of_lt (by omega), gen_of_lt hj]
  have := σ_far (n := n) (a := ⟨i, by omega⟩) (b := ⟨j, hj⟩) (.inl h) 1
  simpa [Commute, SemiconjBy] using this

/-- A generator above a row commutes with it. -/
theorem commute_gen_row {i k : ℕ} (h : k ≤ i) (hi : i + 1 < n - 1) :
    Commute (gen n (i + 1)) (row n k) := by
  induction k with
  | zero => exact Commute.one_right _
  | succ k ih => exact (ih (by omega)).mul_right (gen_comm (by omega) hi).symm

/-- A row carries a generator inside it to the next higher one. -/
theorem row_mul_gen {i k : ℕ} (h : i + 1 < k) (hk : k ≤ n - 1) :
    row n k * gen n i = gen n (i + 1) * row n k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_or_ge (i + 1) k with hlt | hge
    · rw [row, mul_assoc, ← (gen_comm (by omega) (by omega)).eq, ← mul_assoc,
        ih hlt (by omega), mul_assoc]
    · obtain rfl : i + 1 = k := by omega
      have hb : gen n i * gen n (i + 1) * gen n i =
          gen n (i + 1) * gen n i * gen n (i + 1) := by
        rw [gen_of_lt (by omega : i < n - 1), gen_of_lt (by omega : i + 1 < n - 1)]
        simpa [mul_assoc] using
          σ_adj (n := n) (a := ⟨i, by omega⟩) (b := ⟨i + 1, by omega⟩) (.inl rfl) 1
      simp only [row, mul_assoc] at *
      rw [hb, ← mul_assoc, ← (commute_gen_row le_rfl (by omega)).eq, mul_assoc]

/-- The first generator before two rows gives the same rows in the other order, one lengthened. -/
theorem gen_zero_mul_row_mul_row {j k : ℕ} (h : j ≤ k) (hk : k < n - 1) :
    gen n 0 * (row n (k + 1) * row n j) = row n (j + 1) * row n (k + 1) := by
  induction j with
  | zero => simp [row]
  | succ j ih =>
    rw [show row n (j + 1) = row n j * gen n j from rfl, ← mul_assoc (row n (k + 1)), ← mul_assoc,
      ih (by omega), mul_assoc, row_mul_gen (by omega) (by omega), ← mul_assoc]
    rfl

/-- A generator above a partial half twist commutes with it. -/
theorem commute_gen_twist {i k : ℕ} (h : k ≤ i) (hi : i + 1 < n - 1) :
    Commute (gen n (i + 1)) (twist n k) := by
  induction k with
  | zero => exact Commute.one_right _
  | succ k ih => exact (commute_gen_row h hi).mul_right (ih (by omega))

/-- The half twist reverses the indices of the generators it contains. -/
theorem twist_mul_gen {i k : ℕ} (h : i < k) (hk : k ≤ n - 1) :
    twist n k * gen n i = gen n (k - 1 - i) * twist n k := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_or_ge i k with hlt | hge
    · rw [twist, mul_assoc, ih hlt (by omega), ← mul_assoc, row_mul_gen (by omega) hk, mul_assoc,
        show k - 1 - i + 1 = k + 1 - 1 - i by omega]
    · obtain rfl : i = k := by omega
      rw [show i + 1 - 1 - i = 0 by omega]
      cases i with
      | zero => simp [twist, row]
      | succ i =>
        simp only [twist, mul_assoc]
        rw [← (commute_gen_twist le_rfl (by omega)).eq, ← mul_assoc (row n (i + 1)),
          show row n (i + 1) * gen n (i + 1) = row n (i + 2) from rfl, ← mul_assoc,
          ← gen_zero_mul_row_mul_row le_rfl (by omega)]
        simp only [mul_assoc]

/-- A non-empty row begins with the first generator. -/
theorem gen_zero_dvd_row (k : ℕ) : gen n 0 ∣ row n (k + 1) := by
  induction k with
  | zero => simp [row]
  | succ k ih => exact ih.mul_right _

/-- Every generator in range left-divides the half twist. -/
theorem gen_dvd_twist {i k : ℕ} (h : i < k) (hk : k ≤ n - 1) : gen n i ∣ twist n k := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero => exact (gen_zero_dvd_row k).mul_right _
    | succ i =>
      obtain ⟨z, hz⟩ := ih (i := i) (by omega) (by omega)
      exact ⟨row n (k + 1) * z,
        by rw [twist, hz, ← mul_assoc, row_mul_gen (by omega) hk, mul_assoc]⟩

/-- The positive braid monoid with the half twist is a Garside monoid. -/
theorem isGarsideMonoid : Garside.IsGarsideMonoid (twist n (n - 1)) := by
  refine Garside.IsGarsideMonoid.of_atoms (e := σ (n := n))
    (θ := compl)
    (ℓ := fun x => (length x).toAdd) closure_range_σ length_mul length_σ ?_ ?_
    rev rev_mul rev_rev ?_ Fin.rev Fin.rev_surjective ?_
  · intro a b
    rcases eq_or_far_or_adj a b with rfl | h | h
    · rfl
    · rw [compl_far h, compl_far h.symm]
      simpa using σ_far h 1
    · rw [compl_adj h, compl_adj h.symm]
      simpa using σ_adj h 1
  · intro a b X Y e
    exact exists_compl e
  · intro a
    rw [← gen_of_lt a.isLt]
    exact gen_dvd_twist a.isLt le_rfl
  · intro a
    have := twist_mul_gen (n := n) (i := (Fin.rev a : ℕ)) (Fin.rev a).isLt le_rfl
    rw [Fin.val_rev, show n - 1 - 1 - (n - 1 - ((a : ℕ) + 1)) = a by omega,
      gen_of_lt a.isLt, gen_of_lt (by omega)] at this
    rw [this.symm]
    congr 1

/-- A row in the braid group. -/
theorem toBraidGroup_row (k : ℕ) (h : k ≤ n - 1) :
    toBraidGroup (row n k) =
      (List.ofFn fun i : Fin k => BraidGroup.σ (n := n) ⟨i, by omega⟩).prod := by
  induction k with
  | zero => simp [row]
  | succ k ih =>
    rw [row, map_mul, ih (by omega), gen_of_lt (by omega : k < n - 1), toBraidGroup_σ,
      List.ofFn_succ', List.prod_concat]
    rfl

/-- A partial half twist in the braid group. -/
theorem toBraidGroup_twist (k : ℕ) (h : k ≤ n - 1) :
    toBraidGroup (twist n k) = (List.ofFn fun j : Fin k =>
      (List.ofFn fun i : Fin (k - j) => BraidGroup.σ (n := n) ⟨i, by omega⟩).prod).prod := by
  induction k with
  | zero => simp [twist]
  | succ k ih =>
    rw [twist, map_mul, ih (by omega), toBraidGroup_row (k + 1) h,
      List.ofFn_succ (f := fun j : Fin (k + 1) =>
        (List.ofFn fun i : Fin (k + 1 - j) => BraidGroup.σ (n := n) ⟨i, by omega⟩).prod),
      List.prod_cons]
    congr 1
    refine congrArg List.prod (congrArg List.ofFn (funext fun j => congrArg List.prod ?_))
    refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
    simp

/-- The half twist of the monoid maps to that of the group. -/
theorem toBraidGroup_twist_eq (n : ℕ) :
    toBraidGroup (twist n (n - 1)) = BraidGroup.halfTwist n :=
  toBraidGroup_twist (n - 1) le_rfl

/-- The positive braid monoid embeds in the braid group. -/
theorem toBraidGroup_injective : Function.Injective (toBraidGroup (n := n)) := by
  refine isGarsideMonoid.injective_of_factors _ fun H _ f => ?_
  obtain ⟨φ, hφ⟩ : ∃ φ : BraidGroup n →* H, ∀ i, φ (BraidGroup.σ i) = f (σ i) := by
    refine ⟨BraidGroup.lift (fun i => f (σ i)) (fun i j h => ?_) (fun i j h => ?_),
      BraidGroup.lift_σ _ _ _⟩
    · rw [← map_mul, ← map_mul]
      exact congrArg f (PresentedMonoid.mk_eq_mk_of_rel (.comm h))
    · rw [← map_mul, ← map_mul, ← map_mul, ← map_mul]
      exact congrArg f (PresentedMonoid.mk_eq_mk_of_rel (.braid h))
  exact ⟨φ, PresentedMonoid.ext _ hφ⟩

/-- The image of the monoid consists of the positive braids. -/
theorem mrange_toBraidGroup :
    MonoidHom.mrange (toBraidGroup (n := n)) = BraidGroup.positiveSubmonoid n := by
  rw [MonoidHom.mrange_eq_map, ← closure_range_σ, MonoidHom.map_mclosure, ← Set.range_comp,
    BraidGroup.positiveSubmonoid]
  congr 1

end Canon.PositiveBraidMonoid

namespace Canon.BraidGroup

/-- The positive braids are the positive cone of a Garside structure with the half twist. -/
theorem isGarsideSubmonoid (n : ℕ) :
    Garside.IsGarsideSubmonoid (positiveSubmonoid n) (halfTwist n) := by
  rw [← PositiveBraidMonoid.mrange_toBraidGroup, ← PositiveBraidMonoid.toBraidGroup_twist_eq]
  refine PositiveBraidMonoid.isGarsideMonoid.toSubmonoid _
    PositiveBraidMonoid.toBraidGroup_injective (eq_top_iff.2 fun g _ => ?_)
  clear * - g
  induction g using induction_on with
  | one => exact one_mem _
  | σ_mul i g ih =>
      exact mul_mem (Subgroup.subset_closure ⟨_, PositiveBraidMonoid.toBraidGroup_σ i⟩) ih
  | inv_σ_mul i g ih =>
    exact mul_mem (inv_mem (Subgroup.subset_closure ⟨_, PositiveBraidMonoid.toBraidGroup_σ i⟩)) ih

section CommonMultiples

variable {n : ℕ} {i j : Fin (n - 1)} {u : BraidGroup n}

/-- A positive braid comes from the monoid. -/
theorem exists_eq_toBraidGroup_of_mem (h : u ∈ positiveSubmonoid n) :
    ∃ x, PositiveBraidMonoid.toBraidGroup x = u :=
  (SetLike.ext_iff.1 (PositiveBraidMonoid.mrange_toBraidGroup (n := n)) u).2 h

/-- The image of a monoid element is a positive braid. -/
theorem toBraidGroup_mem (x : PositiveBraidMonoid n) :
    PositiveBraidMonoid.toBraidGroup x ∈ positiveSubmonoid n :=
  (SetLike.ext_iff.1 (PositiveBraidMonoid.mrange_toBraidGroup (n := n)) _).1 ⟨x, rfl⟩

/-- Two generators below a braid factor it through their complements. -/
theorem exists_complement_of_le (hi : (σ i)⁻¹ * u ∈ positiveSubmonoid n)
    (hj : (σ j)⁻¹ * u ∈ positiveSubmonoid n) :
    ∃ W, u = PositiveBraidMonoid.toBraidGroup
      (PositiveBraidMonoid.σ i * (PositiveBraidMonoid.compl i j * W)) := by
  obtain ⟨x, hx⟩ := exists_eq_toBraidGroup_of_mem hi
  obtain ⟨y, hy⟩ := exists_eq_toBraidGroup_of_mem hj
  have e : PositiveBraidMonoid.σ i * x = PositiveBraidMonoid.σ j * y :=
    PositiveBraidMonoid.toBraidGroup_injective (by simp [map_mul, hx, hy])
  obtain ⟨W, hW, -⟩ := PositiveBraidMonoid.exists_compl e
  refine ⟨W, ?_⟩
  rw [map_mul, ← hW, PositiveBraidMonoid.toBraidGroup_σ, hx, mul_inv_cancel_left]

/-- Two generators that commute have their product as least common right multiple. -/
theorem σ_mul_σ_le (h : PositiveBraidMonoid.Far i j) (hi : (σ i)⁻¹ * u ∈ positiveSubmonoid n)
    (hj : (σ j)⁻¹ * u ∈ positiveSubmonoid n) : (σ i * σ j)⁻¹ * u ∈ positiveSubmonoid n := by
  obtain ⟨W, rfl⟩ := exists_complement_of_le hi hj
  rw [PositiveBraidMonoid.compl_far h, map_mul, map_mul, PositiveBraidMonoid.toBraidGroup_σ,
    PositiveBraidMonoid.toBraidGroup_σ, ← mul_assoc (σ i), inv_mul_cancel_left]
  exact toBraidGroup_mem W

/-- Two neighbouring generators have the braid-relation word as least common right multiple. -/
theorem σ_mul_σ_mul_σ_le (h : PositiveBraidMonoid.Adj i j)
    (hi : (σ i)⁻¹ * u ∈ positiveSubmonoid n) (hj : (σ j)⁻¹ * u ∈ positiveSubmonoid n) :
    (σ i * σ j * σ i)⁻¹ * u ∈ positiveSubmonoid n := by
  obtain ⟨W, rfl⟩ := exists_complement_of_le hi hj
  rw [PositiveBraidMonoid.compl_adj h, map_mul, map_mul, map_mul,
    PositiveBraidMonoid.toBraidGroup_σ, PositiveBraidMonoid.toBraidGroup_σ,
    ← mul_assoc (σ i), ← mul_assoc (σ i), inv_mul_cancel_left]
  exact toBraidGroup_mem W

/-- Two generators above a braid on the right factor it through their complements. -/
theorem exists_complement_of_right (hi : u * (σ i)⁻¹ ∈ positiveSubmonoid n)
    (hj : u * (σ j)⁻¹ ∈ positiveSubmonoid n) :
    ∃ W, u = PositiveBraidMonoid.toBraidGroup
      (W * PositiveBraidMonoid.rev (PositiveBraidMonoid.compl i j) * PositiveBraidMonoid.σ i) := by
  obtain ⟨x, hx⟩ := exists_eq_toBraidGroup_of_mem hi
  obtain ⟨y, hy⟩ := exists_eq_toBraidGroup_of_mem hj
  have e : x * PositiveBraidMonoid.σ i = y * PositiveBraidMonoid.σ j :=
    PositiveBraidMonoid.toBraidGroup_injective (by simp [map_mul, hx, hy])
  have e' := congrArg PositiveBraidMonoid.rev e
  simp only [PositiveBraidMonoid.rev_mul, PositiveBraidMonoid.rev_σ] at e'
  obtain ⟨W, hW, -⟩ := PositiveBraidMonoid.exists_compl e'
  refine ⟨PositiveBraidMonoid.rev W, ?_⟩
  rw [← PositiveBraidMonoid.rev_mul, ← hW, PositiveBraidMonoid.rev_rev, map_mul,
    PositiveBraidMonoid.toBraidGroup_σ, hx, inv_mul_cancel_right]

/-- Two generators that commute and end a positive braid end it together. -/
theorem right_σ_mul_σ (h : PositiveBraidMonoid.Far i j)
    (hi : u * (σ i)⁻¹ ∈ positiveSubmonoid n) (hj : u * (σ j)⁻¹ ∈ positiveSubmonoid n) :
    u * (σ i * σ j)⁻¹ ∈ positiveSubmonoid n := by
  obtain ⟨W, rfl⟩ := exists_complement_of_right hi hj
  rw [PositiveBraidMonoid.compl_far h, PositiveBraidMonoid.rev_σ, map_mul, map_mul,
    PositiveBraidMonoid.toBraidGroup_σ, PositiveBraidMonoid.toBraidGroup_σ,
    (commute_σ h).eq, mul_assoc _ (σ j), mul_inv_cancel_right]
  exact toBraidGroup_mem W

/-- Two neighbouring generators that end a positive braid end it with the braid-relation word. -/
theorem right_σ_mul_σ_mul_σ (h : PositiveBraidMonoid.Adj i j)
    (hi : u * (σ i)⁻¹ ∈ positiveSubmonoid n) (hj : u * (σ j)⁻¹ ∈ positiveSubmonoid n) :
    u * (σ i * σ j * σ i)⁻¹ ∈ positiveSubmonoid n := by
  obtain ⟨W, rfl⟩ := exists_complement_of_right hi hj
  rw [PositiveBraidMonoid.compl_adj h, PositiveBraidMonoid.rev_mul, PositiveBraidMonoid.rev_σ,
    PositiveBraidMonoid.rev_σ, map_mul, map_mul, map_mul, PositiveBraidMonoid.toBraidGroup_σ,
    PositiveBraidMonoid.toBraidGroup_σ, mul_assoc _ (σ i * σ j), mul_inv_cancel_right]
  exact toBraidGroup_mem W

end CommonMultiples

end Canon.BraidGroup
