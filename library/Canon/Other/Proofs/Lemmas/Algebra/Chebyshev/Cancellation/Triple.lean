import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Tactic.Module

/-!
# Cyclically skew-commuting triples

Three elements `a`, `b`, `c` of a complex algebra form a skew-commuting triple at the unit `A` when
the `A`-commutator of each cyclically consecutive pair is `A² - A⁻²` times the third element. The
skeins of the three simplest curves on a one-holed torus are the motivating example. At roots of
unity the Chebyshev polynomial of one element commutes with the others up to a sign, and ordered
monomials in the three elements span the subalgebra they generate.
-/

namespace Canon

open Polynomial

variable {R : Type*} [CommRing R] {B : Type*} [Ring B] [Algebra R B]

/-- The cyclic `A`-commutator relations between three elements of an algebra. -/
structure IsSkewCommTriple (A : Rˣ) (a b c : B) : Prop where
  ab_rel : (A : R) • (a * b) - ((A⁻¹ : Rˣ) : R) • (b * a) =
    ((A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) • c
  bc_rel : (A : R) • (b * c) - ((A⁻¹ : Rˣ) : R) • (c * b) =
    ((A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) • a
  ca_rel : (A : R) • (c * a) - ((A⁻¹ : Rˣ) : R) • (a * c) =
    ((A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) • b

namespace IsSkewCommTriple

variable {A : Rˣ} {a b c : B}

/-- The relations are invariant under cyclic permutation. -/
theorem rotate (h : IsSkewCommTriple A a b c) : IsSkewCommTriple A b c a :=
  ⟨h.bc_rel, h.ca_rel, h.ab_rel⟩

/-- A triple in a product of algebras is a triple in every coordinate and conversely. -/
theorem prod {B' : Type*} [Ring B'] [Algebra R B'] {a' b' c' : B'}
    (h : IsSkewCommTriple A a b c) (h' : IsSkewCommTriple A a' b' c') :
    IsSkewCommTriple A (a, a') (b, b') (c, c') :=
  ⟨Prod.ext h.ab_rel h'.ab_rel, Prod.ext h.bc_rel h'.bc_rel, Prod.ext h.ca_rel h'.ca_rel⟩

/-- The relations hold in a product of algebras when they hold in each factor. -/
theorem pi {ι : Type*} {G : ι → Type*} [∀ i, Ring (G i)] [∀ i, Algebra R (G i)] {a b c : ∀ i, G i}
    (h : ∀ i, IsSkewCommTriple A (a i) (b i) (c i)) : IsSkewCommTriple A a b c :=
  ⟨funext fun i => (h i).ab_rel, funext fun i => (h i).bc_rel, funext fun i => (h i).ca_rel⟩

/-- Exchanging the first two elements replaces the third by `A ab - A² c`. -/
theorem flip (h : IsSkewCommTriple A a b c) :
    IsSkewCommTriple A b a ((A : R) • (a * b) - (A : R) ^ 2 • c) := by
  have hA : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := A.mul_inv
  have hab := h.ab_rel
  refine ⟨?_, ?_, ?_⟩
  · rw [smul_sub, smul_smul, smul_smul]
    linear_combination (norm := (match_scalars <;> grind)) -(A : R) ^ 2 • hab
  · have h1 := congrArg (a * ·) hab
    have h2 := h.ca_rel
    simp only [mul_sub, mul_smul_comm] at h1
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_assoc] at h1 h2 ⊢
    linear_combination (norm := (match_scalars <;> grind)) (A : R) • h1 + h2
  · have h1 := congrArg (· * b) hab
    have h2 := h.bc_rel
    simp only [sub_mul, smul_mul_assoc, mul_assoc] at h1
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_assoc] at h2 ⊢
    linear_combination (norm := (match_scalars <;> grind)) (A : R) • h1 + h2

/-- The product `ab` is a combination of the two third elements. -/
theorem mul_eq (A : Rˣ) (a b c : B) :
    a * b = (A : R) • c + ((A⁻¹ : Rˣ) : R) • ((A : R) • (a * b) - (A : R) ^ 2 • c) := by
  have hA : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := A.mul_inv
  match_scalars <;> grind

/-- The product `ba` is the mirror combination. -/
theorem mul_swap_eq (h : IsSkewCommTriple A a b c) :
    b * a = ((A⁻¹ : Rˣ) : R) • c + (A : R) • ((A : R) • (a * b) - (A : R) ^ 2 • c) := by
  have hA : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := A.mul_inv
  linear_combination (norm := (match_scalars <;> grind)) -(A : R) • h.ab_rel

/-- The twisted sequence above a pair: repeatedly `(b, c) ↦ (c, A ca - A² b)`. -/
def upPair (A : Rˣ) (a b c : B) : ℕ → B × B
  | 0 => (b, c)
  | k + 1 => ((upPair A a b c k).2,
      (A : R) • ((upPair A a b c k).2 * a) - (A : R) ^ 2 • (upPair A a b c k).1)

/-- The twisted sequence below a pair: repeatedly `(b, c) ↦ (A ab - A² c, b)`. -/
def downPair (A : Rˣ) (a b c : B) : ℕ → B × B
  | 0 => (b, c)
  | k + 1 => ((A : R) • (a * (downPair A a b c k).1) - (A : R) ^ 2 • (downPair A a b c k).2,
      (downPair A a b c k).1)

/-- Each pair of the sequence above extends `a` to a triple. -/
theorem upPair_triple (h : IsSkewCommTriple A a b c) :
    ∀ k, IsSkewCommTriple A a (upPair A a b c k).1 (upPair A a b c k).2
  | 0 => h
  | k + 1 => (h.upPair_triple k).rotate.rotate.flip

/-- Each pair of the sequence below extends `a` to a triple. -/
theorem downPair_triple (h : IsSkewCommTriple A a b c) :
    ∀ k, IsSkewCommTriple A a (downPair A a b c k).1 (downPair A a b c k).2
  | 0 => h
  | k + 1 => (h.downPair_triple k).flip.rotate

/-- The recursion `a bₖ₊₁ = A bₖ₊₂ + A⁻¹ bₖ` and its mirror, going up. -/
theorem mul_upPair (h : IsSkewCommTriple A a b c) (k : ℕ) :
    a * (upPair A a b c k).2 = (A : R) • (upPair A a b c (k + 1)).2 +
        ((A⁻¹ : Rˣ) : R) • (upPair A a b c k).1 ∧
      (upPair A a b c k).2 * a = ((A⁻¹ : Rˣ) : R) • (upPair A a b c (k + 1)).2 +
        (A : R) • (upPair A a b c k).1 := by
  have hA : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := A.mul_inv
  have h' := (h.upPair_triple k).ca_rel
  simp only [upPair]
  constructor
  · linear_combination (norm := (match_scalars <;> grind)) -(A : R) • h'
  · match_scalars <;> grind

/-- The recursion `a bₖ = A bₖ₊₁ + A⁻¹ bₖ₋₁` and its mirror, going down. -/
theorem mul_downPair (h : IsSkewCommTriple A a b c) (k : ℕ) :
    a * (downPair A a b c k).1 = (A : R) • (downPair A a b c k).2 +
        ((A⁻¹ : Rˣ) : R) • (downPair A a b c (k + 1)).1 ∧
      (downPair A a b c k).1 * a = ((A⁻¹ : Rˣ) : R) • (downPair A a b c k).2 +
        (A : R) • (downPair A a b c (k + 1)).1 :=
  ⟨mul_eq A _ _ _, (h.downPair_triple k).mul_swap_eq⟩

/-- The Chebyshev recursion, multiplied on the right. -/
lemma aeval_C_add_two_mul (a x : B) (k : ℕ) :
    aeval a (Chebyshev.C R ((k + 2 : ℕ) : ℤ)) * x =
      a * (aeval a (Chebyshev.C R ((k + 1 : ℕ) : ℤ)) * x) -
        aeval a (Chebyshev.C R (k : ℤ)) * x := by
  push_cast
  rw [Chebyshev.C_add_two, map_sub, map_mul, aeval_X, sub_mul, mul_assoc]

/-- The Chebyshev recursion, multiplied on the left. -/
lemma mul_aeval_C_add_two (a x : B) (k : ℕ) :
    x * aeval a (Chebyshev.C R ((k + 2 : ℕ) : ℤ)) =
      x * aeval a (Chebyshev.C R ((k + 1 : ℕ) : ℤ)) * a - x * aeval a (Chebyshev.C R (k : ℤ)) := by
  push_cast
  rw [Chebyshev.C_add_two, mul_comm X, map_sub, map_mul, aeval_X, mul_sub, mul_assoc]

/-- `T_k(a) b` and `b T_k(a)` in terms of the twisted sequences. -/
theorem aeval_chebyshev_mul_eq (h : IsSkewCommTriple A a b c) (k : ℕ) :
    aeval a (Chebyshev.C R (k : ℤ)) * b = (A : R) ^ k • (upPair A a b c k).1 +
        ((A⁻¹ : Rˣ) : R) ^ k • (downPair A a b c k).1 ∧
      b * aeval a (Chebyshev.C R (k : ℤ)) = ((A⁻¹ : Rˣ) : R) ^ k • (upPair A a b c k).1 +
        (A : R) ^ k • (downPair A a b c k).1 := by
  induction k using Nat.twoStepInduction with
  | zero => simp [upPair, downPair, Chebyshev.C_zero, map_ofNat, two_mul, mul_two]
  | one =>
    simp only [Nat.cast_one, Chebyshev.C_one, aeval_X, pow_one]
    exact h.mul_downPair 0
  | more k h0 h1 =>
    have hA : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := A.mul_inv
    obtain ⟨hu, hu'⟩ := h.mul_upPair k
    obtain ⟨hd, hd'⟩ := h.mul_downPair (k + 1)
    have e1 : (upPair A a b c (k + 1)).1 = (upPair A a b c k).2 := rfl
    have e2 : (upPair A a b c (k + 2)).1 = (upPair A a b c (k + 1)).2 := rfl
    have e3 : (downPair A a b c (k + 1)).2 = (downPair A a b c k).1 := rfl
    constructor
    · rw [aeval_C_add_two_mul, h0.1, h1.1, mul_add, mul_smul_comm, mul_smul_comm, e1, hu, hd, e2,
        e3]
      match_scalars <;> grind
    · rw [mul_aeval_C_add_two, h0.2, h1.2, add_mul, smul_mul_assoc, smul_mul_assoc, e1, hu', hd',
        e2, e3]
      match_scalars <;> grind

/-- At `A ^ (4 N) = 1` the Chebyshev polynomial `T_N` of one element commutes with the next up to
the sign `A ^ (2 N)`. -/
theorem aeval_chebyshev_mul_comm (h : IsSkewCommTriple A a b c) {N : ℕ}
    (hA : (A : R) ^ (4 * N) = 1) :
    aeval a (Chebyshev.C R (N : ℤ)) * b =
      (A : R) ^ (2 * N) • (b * aeval a (Chebyshev.C R (N : ℤ))) := by
  obtain ⟨h1, h2⟩ := h.aeval_chebyshev_mul_eq N
  rw [h1, h2]
  have hu : (A : R) ^ N * ((A⁻¹ : Rˣ) : R) ^ N = 1 := by rw [← mul_pow, A.mul_inv, one_pow]
  rw [pow_mul'] at hA
  rw [pow_mul' _ 2]
  match_scalars <;> grind

/-- At `A ^ (4 N) = 1` the Chebyshev polynomial `T_N` of the second element commutes with the first
up to the sign `A ^ (2 N)`. -/
theorem aeval_chebyshev_mul_comm' (h : IsSkewCommTriple A a b c) {N : ℕ}
    (hA : (A : R) ^ (4 * N) = 1) :
    aeval b (Chebyshev.C R (N : ℤ)) * a =
      (A : R) ^ (2 * N) • (a * aeval b (Chebyshev.C R (N : ℤ))) :=
  h.flip.aeval_chebyshev_mul_comm hA

variable (R) in
/-- The span of the ordered monomials of total degree at most `D`. -/
def orderedSpan (a b c : B) (D : ℕ) : Submodule R B :=
  Submodule.span R ((fun e : ℕ × ℕ × ℕ => a ^ e.1 * b ^ e.2.1 * c ^ e.2.2) ''
    {e | e.1 + e.2.1 + e.2.2 ≤ D})

/-- An ordered monomial of degree at most `D` lies in the degree-`D` span. -/
lemma mem_orderedSpan {i j k D : ℕ} (hD : i + j + k ≤ D) :
    a ^ i * b ^ j * c ^ k ∈ orderedSpan R a b c D :=
  Submodule.subset_span ⟨(i, j, k), hD, rfl⟩

/-- The degree spans increase with the degree. -/
lemma orderedSpan_mono {D D' : ℕ} (hD : D ≤ D') : orderedSpan R a b c D ≤ orderedSpan R a b c D' :=
  Submodule.span_mono (Set.image_mono fun _ he => le_trans he hD)

/-- Right multiplication of a degree span is checked on monomials. -/
lemma orderedSpan_mul_mem {x : B} {D D' : ℕ}
    (hx : ∀ i j k, i + j + k ≤ D → a ^ i * b ^ j * c ^ k * x ∈ orderedSpan R a b c D') {w : B}
    (hw : w ∈ orderedSpan R a b c D) : w * x ∈ orderedSpan R a b c D' := by
  induction hw using Submodule.span_induction with
  | mem w hw => obtain ⟨⟨i, j, k⟩, he, rfl⟩ := hw; exact hx i j k he
  | zero => simp
  | add u v _ _ hu hv => rw [add_mul]; exact add_mem hu hv
  | smul r u _ hu => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hu

/-- Right multiplication by the last element raises the degree by one. -/
lemma orderedSpan_mul_c {D : ℕ} {w : B} (hw : w ∈ orderedSpan R a b c D) :
    w * c ∈ orderedSpan R a b c (D + 1) :=
  orderedSpan_mul_mem (fun i j k he => by
    rw [mul_assoc, ← pow_succ]; exact mem_orderedSpan (by omega)) hw

/-- Ordered monomials are stable under right multiplication by the three elements. -/
theorem orderedSpan_mul (h : IsSkewCommTriple A a b c) (D : ℕ) :
    ∀ w ∈ orderedSpan R a b c D,
      w * a ∈ orderedSpan R a b c (D + 1) ∧ w * b ∈ orderedSpan R a b c (D + 1) := by
  have hA : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := A.mul_inv
  have hcb : c * b = (A : R) ^ 2 • (b * c) - ((A : R) ^ 3 - ((A⁻¹ : Rˣ) : R)) • a := by
    linear_combination (norm := (match_scalars <;> grind)) -(A : R) • h.bc_rel
  have hba : b * a = (A : R) ^ 2 • (a * b) - ((A : R) ^ 3 - ((A⁻¹ : Rˣ) : R)) • c := by
    linear_combination (norm := (match_scalars <;> grind)) -(A : R) • h.ab_rel
  have hca : c * a = ((A⁻¹ : Rˣ) : R) ^ 2 • (a * c) +
      ((A : R) - ((A⁻¹ : Rˣ) : R) ^ 3) • b := by
    linear_combination (norm := (match_scalars <;> grind))
      ((A⁻¹ : Rˣ) : R) • h.ca_rel
  induction D using Nat.strong_induction_on with
  | _ D ih =>
  have hb : ∀ i j k, i + j + k ≤ D →
      a ^ i * b ^ j * c ^ k * b ∈ orderedSpan R a b c (D + 1) := by
    intro i j k he
    rcases k with - | k
    · rw [pow_zero, mul_one, mul_assoc, ← pow_succ]
      simpa using mem_orderedSpan (R := R) (a := a) (b := b) (c := c) (i := i) (j := j + 1) (k := 0)
        (D := D + 1) (by omega)
    · obtain ⟨ma, mb⟩ := ih (D - 1) (by omega) _
        (mem_orderedSpan (R := R) (a := a) (b := b) (c := c) (i := i) (j := j) (k := k) (by omega))
      rw [Nat.sub_add_cancel (by omega)] at ma mb
      rw [pow_succ, ← mul_assoc, mul_assoc _ c b, hcb, mul_sub, mul_smul_comm, mul_smul_comm,
        ← mul_assoc]
      exact sub_mem (Submodule.smul_mem _ _ (orderedSpan_mul_c mb))
        (Submodule.smul_mem _ _ (orderedSpan_mono (Nat.le_succ D) ma))
  refine fun w hw => ⟨orderedSpan_mul_mem ?_ hw, orderedSpan_mul_mem hb hw⟩
  intro i j k he
  rcases k with - | k
  · rcases j with - | j
    · simpa [← pow_succ] using mem_orderedSpan (R := R) (a := a) (b := b) (c := c)
        (i := i + 1) (j := 0)
        (k := 0) (D := D + 1) (by omega)
    · have m0 := mem_orderedSpan (R := R) (a := a) (b := b) (c := c) (i := i) (j := j) (k := 0)
        (D := D - 1) (by omega)
      simp only [pow_zero, mul_one] at m0
      have ma := (ih (D - 1) (by omega) _ m0).1
      rw [Nat.sub_add_cancel (by omega)] at ma
      have mc := orderedSpan_mul_c m0
      rw [Nat.sub_add_cancel (by omega)] at mc
      rw [pow_zero, mul_one, pow_succ, ← mul_assoc, mul_assoc _ b a, hba, mul_sub, mul_smul_comm,
        mul_smul_comm, ← mul_assoc]
      exact sub_mem (Submodule.smul_mem _ _ (orderedSpan_mul_mem hb ma))
        (Submodule.smul_mem _ _ (orderedSpan_mono (Nat.le_succ D) mc))
  · obtain ⟨ma, mb⟩ := ih (D - 1) (by omega) _
      (mem_orderedSpan (R := R) (a := a) (b := b) (c := c) (i := i) (j := j) (k := k) (by omega))
    rw [Nat.sub_add_cancel (by omega)] at ma mb
    rw [pow_succ, ← mul_assoc, mul_assoc _ c a, hca, mul_add, mul_smul_comm, mul_smul_comm,
      ← mul_assoc]
    exact add_mem (Submodule.smul_mem _ _ (orderedSpan_mul_c ma))
      (Submodule.smul_mem _ _ (orderedSpan_mono (Nat.le_succ D) mb))

/-- Every element of the subalgebra generated by a triple is a combination of ordered monomials. -/
theorem adjoin_subset_span_monomials (h : IsSkewCommTriple A a b c) {x : B}
    (hx : x ∈ Algebra.adjoin R ({a, b, c} : Set B)) :
    x ∈ Submodule.span R (Set.range fun e : ℕ × ℕ × ℕ => a ^ e.1 * b ^ e.2.1 * c ^ e.2.2) := by
  set W := Submodule.span R (Set.range fun e : ℕ × ℕ × ℕ => a ^ e.1 * b ^ e.2.1 * c ^ e.2.2)
    with hW
  have hle : ∀ D, orderedSpan R a b c D ≤ W := fun D =>
    Submodule.span_mono (Set.image_subset_range _ _)
  have hgen : ∀ y ∈ ({a, b, c} : Set B), ∀ w ∈ W, w * y ∈ W := by
    intro y hy w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨⟨i, j, k⟩, rfl⟩ := hw
      have hm : a ^ i * b ^ j * c ^ k ∈ orderedSpan R a b c (i + j + k) := mem_orderedSpan le_rfl
      rcases hy with rfl | rfl | rfl
      · exact hle _ (h.orderedSpan_mul _ _ hm).1
      · exact hle _ (h.orderedSpan_mul _ _ hm).2
      · exact hle _ (orderedSpan_mul_c hm)
    | zero => simp
    | add u v _ _ hu hv => rw [add_mul]; exact add_mem hu hv
    | smul r u _ hu => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hu
  have key : ∀ w ∈ W, w * x ∈ W := by
    induction hx using Algebra.adjoin_induction with
    | mem y hy => exact hgen y hy
    | algebraMap r =>
      intro w hw
      rw [← Algebra.commutes, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ hw
    | add u v _ _ hu hv => intro w hw; rw [mul_add]; exact add_mem (hu w hw) (hv w hw)
    | mul u v _ _ hu hv => intro w hw; rw [← mul_assoc]; exact hv _ (hu w hw)
  simpa using key 1 (Submodule.subset_span ⟨(0, 0, 0), by simp⟩)

end IsSkewCommTriple

end Canon
