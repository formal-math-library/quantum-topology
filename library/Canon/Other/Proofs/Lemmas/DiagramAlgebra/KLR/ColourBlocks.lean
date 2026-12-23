import Canon.Other.Proofs.Lemmas.Algebra.NilHeckeExtremal
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.Associativity

/-!
# Blocks of strands of one colour

Where a colour sequence has a block of `m` neighbouring strands of one colour, the crossings and
dots of the block satisfy the nilHecke relations on the idempotent of the sequence: every identity
between nilHecke words transfers to the block, after multiplication by this idempotent.

## Main statements

* `Canon.KLR.exists_blockMap`: `R(m i)` acts on a block of `m` strands of colour `i`.
-/

noncomputable section

namespace Canon.KLR

open scoped TensorProduct

universe u v

variable {I : Type u} {D : CartanDatum I} {k : Type v} [CommRing k] (P : KLRParameters D k)
  (ν : I →₀ ℕ)

/-- The longest word in the crossings of the `m` strands starting in position `c`. -/
def blockLongest (c m : ℕ) : KLRAlgebra P ν := longestWord (fun p => tau P ν (c + p)) m

/-- The staircase monomial in the dots of the `m` strands starting in position `c`. -/
def blockStaircase (c m : ℕ) : KLRAlgebra P ν := staircase (fun p => x P ν (c + p)) m

/-- The word that carries the last of the `m + 1` strands starting in position `c` to the front. -/
def blockDescending (c m : ℕ) : KLRAlgebra P ν := descendingWord (fun p => tau P ν (c + p)) m

/-- The word that carries the first of the `m + 1` strands starting in position `c` to the back. -/
def blockAscending (c m : ℕ) : KLRAlgebra P ν := ascendingWord (fun p => tau P ν (c + p)) m

/-- The nilHecke idempotent of the `m` strands starting in position `c`, before it is multiplied
by the idempotent of a colour sequence. -/
def blockIdempotent (c m : ℕ) : KLRAlgebra P ν := blockLongest P ν c m * blockStaircase P ν c m

variable {ν}

/-- The strands in positions `c, …, c + m - 1` of `s` have colour `i`. -/
def Seq.IsBlock (s : Seq ν) (i : I) (c m : ℕ) : Prop :=
  ∃ l₁ l₂ : List I, l₁.length = c ∧ s.1 = l₁ ++ (List.replicate m i ++ l₂)

lemma Seq.IsBlock.sub {s : Seq ν} {i : I} {c m c' m' : ℕ} (hs : s.IsBlock i c m) (hc : c ≤ c')
    (hm : c' + m' ≤ c + m) : s.IsBlock i c' m' := by
  obtain ⟨l₁, l₂, hl, h⟩ := hs
  refine ⟨l₁ ++ List.replicate (c' - c) i, List.replicate (c + m - (c' + m')) i ++ l₂,
    by simp [hl]; omega, ?_⟩
  rw [h, show m = c' - c + (m' + (c + m - (c' + m'))) by omega, List.replicate_add,
    List.replicate_add, show c + (c' - c + (m' + (c + m - (c' + m')))) - (c' + m') =
      c + m - (c' + m') by omega]
  simp only [List.append_assoc]

variable {s : Seq ν} {i : I} {c m : ℕ}

lemma Seq.IsBlock.swap_eq (hs : s.IsBlock i c m) {a : ℕ} (ha : c ≤ a) (ha' : a + 1 < c + m) :
    s.swap a = s := by
  obtain ⟨l₁, l₂, hl, h⟩ := hs.sub (c' := a) (m' := 2) ha (by omega)
  exact Seq.ext ((Seq.swap_val_append (i := i) (j := i) (l₂ := l₂) h hl.symm).trans h.symm)

lemma commute_blockLongest {z : KLRAlgebra P ν}
    (h : ∀ p, p + 1 < m → Commute z (tau P ν (c + p))) : Commute z (blockLongest P ν c m) :=
  semiconjBy_longestWord h

lemma commute_blockDescending {z : KLRAlgebra P ν}
    (h : ∀ p < m, Commute z (tau P ν (c + p))) : Commute z (blockDescending P ν c m) :=
  semiconjBy_descendingWord h

lemma commute_blockStaircase {z : KLRAlgebra P ν}
    (h : ∀ p, p + 1 < m → Commute z (x P ν (c + p))) : Commute z (blockStaircase P ν c m) :=
  semiconjBy_staircase h

lemma Seq.IsBlock.commute_blockLongest (hs : s.IsBlock i c m) :
    Commute (e P s) (blockLongest P ν c m) :=
  KLR.commute_blockLongest P fun p hp => by
    show e P s * _ = _
    rw [tau_mul_e, hs.swap_eq (by omega) (by omega)]

lemma commute_e_blockStaircase (s : Seq ν) (c m : ℕ) :
    Commute (e P s) (blockStaircase P ν c m) :=
  commute_blockStaircase P fun _ _ => (x_mul_e P _ _).symm

lemma Seq.IsBlock.commute_blockDescending (hs : s.IsBlock i c (m + 1)) :
    Commute (e P s) (blockDescending P ν c m) :=
  KLR.commute_blockDescending P fun p hp => by
    show e P s * _ = _
    rw [tau_mul_e, hs.swap_eq (by omega) (by omega)]

lemma Seq.IsBlock.commute_blockIdempotent (hs : s.IsBlock i c m) :
    Commute (e P s) (blockIdempotent P ν c m) :=
  (hs.commute_blockLongest P).mul_right (commute_e_blockStaircase P s c m)

/-- `R(m i)` acts on a block of `m` strands of colour `i`: an additive map to `R(ν)` that sends
`1` to the idempotent of the sequence, intertwines the generators and preserves degrees. -/
theorem exists_blockMap (hs : s.IsBlock i c m) :
    ∃ f : KLRAlgebra P (Finsupp.single i m) →+ KLRAlgebra P ν, f 1 = e P s ∧
      (∀ p, p + 1 < m → ∀ z, f (tau P _ p * z) = tau P ν (c + p) * f z) ∧
      (∀ p, p < m → ∀ z, f (x P _ p * z) = x P ν (c + p) * f z) ∧
      ∀ N : ℤ, ∀ z ∈ degreePiece P _ N, f z ∈ degreePiece P ν N := by
  classical
  obtain ⟨l₁, l₂, hl, h⟩ := hs
  let μ₁ : I →₀ ℕ := Multiset.toFinsupp (l₁ : Multiset I)
  let μ₂ : I →₀ ℕ := Multiset.toFinsupp (l₂ : Multiset I)
  let t₁ : Seq μ₁ := ⟨l₁, (Multiset.toFinsupp_toMultiset _).symm⟩
  let t₂ : Seq μ₂ := ⟨l₂, (Multiset.toFinsupp_toMultiset _).symm⟩
  let t := t₁.append ((Seq.const i m).append t₂)
  have hν : μ₁ + (Finsupp.single i m + μ₂) = ν := by
    rw [← Finsupp.toMultiset_toFinsupp (μ₁ + _), ← t.2, ← Finsupp.toMultiset_toFinsupp ν, ← s.2, h]
    rfl
  let g (z : KLRAlgebra P (Finsupp.single i m)) : KLRAlgebra P ν :=
    weightCast P hν (juxtapose P μ₁ _ (e P t₁ ⊗ₜ juxtapose P _ μ₂ (z ⊗ₜ e P t₂)))
  refine ⟨AddMonoidHom.mk' g fun a b => by
    simp only [g, TensorProduct.add_tmul, TensorProduct.tmul_add, map_add], ?_, ?_, ?_, ?_⟩
  · show g 1 = _
    simp only [g, ← e_const P (i := i) (m := m), juxtapose_e, weightCast_e]
    exact congrArg (e P) (Seq.ext h.symm)
  · intro p hp z
    show g _ = _ * g z
    simp only [g]
    rw [juxtapose_tau_mul P (by simpa using hp), juxtapose_mul_tau, map_mul, weightCast_tau,
      ← Seq.length_eq t₁, ← hl]
  · intro p hp z
    show g _ = _ * g z
    simp only [g]
    rw [juxtapose_x_mul P (by simpa using hp), juxtapose_mul_x, map_mul, weightCast_x,
      ← Seq.length_eq t₁, ← hl]
  · intro N z hz
    show g z ∈ _
    have h' := juxtapose_mem_degreePiece P _ _ (e_mem_degreePiece P t₁)
      (juxtapose_mem_degreePiece P _ _ hz (e_mem_degreePiece P t₂))
    rw [zero_add, add_zero] at h'
    subst hν
    exact h'

lemma comp_add_succ {α : Type*} (F : ℕ → α) (c : ℕ) :
    (fun p => F (c + 1 + p)) = fun p => F (c + (p + 1)) :=
  funext fun p => by rw [Nat.add_assoc, Nat.add_comm 1 p]

namespace Seq.IsBlock

lemma longest_staircase_longest (hs : s.IsBlock i c m) :
    blockLongest P ν c m * blockStaircase P ν c m * blockLongest P ν c m * e P s =
      blockLongest P ν c m * e P s := by
  obtain ⟨f, h1, ht, hx, -⟩ := exists_blockMap P hs
  have h0 := congrArg (fun r => f (r * 1))
    (nilHeckeRelations P (i := i) (m := m)).longestWord_staircase_longestWord
  simpa only [mul_assoc, map_longestWord_mul f ht, map_staircase_mul f hx, h1, blockLongest,
    blockStaircase] using h0

lemma blockLongest_mem_degreePiece (hs : s.IsBlock i c m) {N : ℤ}
    (hN : N = -D.dot i i * ∑ a ∈ Finset.range m, (a : ℤ)) :
    blockLongest P ν c m * e P s ∈ degreePiece P ν N := by
  obtain ⟨f, h1, ht, -, hf⟩ := exists_blockMap P hs
  have h0 := hf _ _ (longestWord_mem_degreePiece P (i := i) (m := m) m)
  rw [← mul_one (longestWord _ _), map_longestWord_mul f ht, h1] at h0
  exact hN ▸ h0

lemma blockStaircase_mem_degreePiece (hs : s.IsBlock i c m) {N : ℤ}
    (hN : N = D.dot i i * ∑ a ∈ Finset.range m, (a : ℤ)) :
    blockStaircase P ν c m * e P s ∈ degreePiece P ν N := by
  obtain ⟨f, h1, -, hx, hf⟩ := exists_blockMap P hs
  have h0 := hf _ _ (staircase_mem_degreePiece P (i := i) (m := m) m)
  rw [← mul_one (staircase _ _), map_staircase_mul f hx, h1] at h0
  exact hN ▸ h0

end Seq.IsBlock

end Canon.KLR
