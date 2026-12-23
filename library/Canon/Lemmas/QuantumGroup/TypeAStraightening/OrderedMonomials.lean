/-
Spans of ordered monomials in a list of elements of an algebra.
-/
import Mathlib.Algebra.Algebra.Operations
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Spans of ordered monomials

For a list `x₁, …, xₙ` of elements of an algebra, the span of the monomials
`x₁ ^ a₁ * ⋯ * xₙ ^ aₙ` is the product of the spans of the powers.  It is closed under left
multiplication by the `xᵢ` when they q-commute pairwise, and a submodule containing `S` that is
closed under left multiplication by the `xᵢ` contains the product of this span with `S`.
-/

namespace QuantumGroup.TypeAStraightening

variable {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k A]

/-- The span of the ordered monomials in a list of elements. -/
def monomialSpan (k : Type*) [CommRing k] {A : Type*} [Ring A] [Algebra k A] :
    List A → Submodule k A
  | [] => 1
  | x :: L => Submodule.span k (Set.range fun a : ℕ => x ^ a) * monomialSpan k L

/-- The span of the monomials in a concatenation is the product of the two spans. -/
theorem monomialSpan_append (L L' : List A) :
    monomialSpan k (L ++ L') = monomialSpan k L * monomialSpan k L' := by
  induction L with
  | nil => simp [monomialSpan]
  | cons x L ih => simp [monomialSpan, ih, mul_assoc]

/-- A power of an element is in the span of its powers. -/
theorem pow_mem_span (x : A) (a : ℕ) :
    x ^ a ∈ Submodule.span k (Set.range fun b : ℕ => x ^ b) :=
  Submodule.subset_span ⟨a, rfl⟩

/-- The empty monomial is in the span. -/
theorem one_mem_monomialSpan (L : List A) : (1 : A) ∈ monomialSpan k L := by
  induction L with
  | nil => exact Submodule.one_le.1 le_rfl
  | cons x L ih =>
    simpa [monomialSpan] using
      Submodule.mul_mem_mul (pow_mem_span (k := k) x 0) ih

/-- A submodule containing `S` and closed under left multiplication by the elements of the list
contains the product of their monomials with `S`. -/
theorem monomialSpan_mul_le {L : List A} {S P : Submodule k A} (hS : S ≤ P)
    (hL : ∀ x ∈ L, ∀ p ∈ P, x * p ∈ P) : monomialSpan k L * S ≤ P := by
  induction L with
  | nil => simpa [monomialSpan] using hS
  | cons x L ih =>
    have ih' := ih fun y hy => hL y (List.mem_cons_of_mem _ hy)
    rw [monomialSpan, mul_assoc, Submodule.mul_le]
    intro m hm p hp
    induction hm using Submodule.span_induction with
    | mem m hm =>
      obtain ⟨a, rfl⟩ := hm
      induction a with
      | zero => simpa using ih' hp
      | succ a iha =>
        simp only at iha ⊢
        rw [pow_succ', mul_assoc]
        exact hL x (List.mem_cons_self ..) _ iha
    | zero => simp
    | add a b _ _ ha hb => simpa [add_mul] using P.add_mem ha hb
    | smul c a _ ha => simpa using P.smul_mem c ha

/-- The monomials of a list all lie in a submodule that contains `1` and is closed under left
multiplication by the elements of the list. -/
theorem monomialSpan_le {L : List A} {P : Submodule k A} (h1 : (1 : A) ∈ P)
    (hL : ∀ x ∈ L, ∀ p ∈ P, x * p ∈ P) : monomialSpan k L ≤ P := by
  simpa using monomialSpan_mul_le (S := 1) (Submodule.one_le.2 h1) hL

/-- An element that q-commutes with all elements of a list moves through their monomials. -/
theorem mul_monomialSpan_le {L : List A} {x : A} {S M : Submodule k A}
    (hL : ∀ y ∈ L, ∃ c : k, x * y = c • (y * x))
    (hS : ∀ s ∈ S, x * s ∈ M) {m : A} (hm : m ∈ monomialSpan k L * S) :
    x * m ∈ monomialSpan k L * M := by
  induction L generalizing m with
  | nil => simpa [monomialSpan] using hS m (by simpa [monomialSpan] using hm)
  | cons y L ih =>
    rw [monomialSpan, mul_assoc] at hm
    rw [monomialSpan, mul_assoc]
    induction hm using Submodule.mul_induction_on' with
    | mem_mul_mem a ha b hb =>
      obtain ⟨c, hc⟩ := hL y (List.mem_cons_self ..)
      induction ha using Submodule.span_induction with
      | mem a ha =>
        obtain ⟨a, rfl⟩ := ha
        have hpow : x * y ^ a = c ^ a • (y ^ a * x) := by
          induction a with
          | zero => simp
          | succ a iha =>
            rw [pow_succ y, ← mul_assoc, iha, smul_mul_assoc, mul_assoc, hc, mul_smul_comm,
              smul_smul, ← mul_assoc, pow_succ c]
        simp only
        rw [← mul_assoc x, hpow, smul_mul_assoc, mul_assoc _ x b]
        exact Submodule.smul_mem _ _ (Submodule.mul_mem_mul (pow_mem_span y a)
          (ih (fun z hz => hL z (List.mem_cons_of_mem _ hz)) hb))
      | zero => simp
      | add p r _ _ hp hr => simpa [add_mul, mul_add] using Submodule.add_mem _ hp hr
      | smul d p _ hp => simpa using Submodule.smul_mem _ d hp
    | add a _ b _ ha hb => simpa [mul_add] using Submodule.add_mem _ ha hb

/-- The span of the monomials of pairwise q-commuting elements is closed under left
multiplication by each of them. -/
theorem mul_mem_monomialSpan {L : List A}
    (hL : L.Pairwise fun a b => ∃ c : k, b * a = c • (a * b)) {x : A} (hx : x ∈ L)
    {m : A} (hm : m ∈ monomialSpan k L) : x * m ∈ monomialSpan k L := by
  induction L generalizing m with
  | nil => simp at hx
  | cons y L ih =>
    rw [List.pairwise_cons] at hL
    rw [monomialSpan] at hm ⊢
    rcases List.mem_cons.1 hx with rfl | hx'
    · induction hm using Submodule.mul_induction_on' with
      | mem_mul_mem a ha b hb =>
        rw [← mul_assoc x]
        refine Submodule.mul_mem_mul ?_ hb
        induction ha using Submodule.span_induction with
        | mem a ha =>
          obtain ⟨a, rfl⟩ := ha
          exact Submodule.subset_span ⟨a + 1, pow_succ' x a⟩
        | zero => simp
        | add p r _ _ hp hr => simpa [mul_add] using Submodule.add_mem _ hp hr
        | smul d p _ hp => simpa using Submodule.smul_mem _ d hp
      | add a _ b _ ha hb => simpa [mul_add] using Submodule.add_mem _ ha hb
    · have h1 : monomialSpan k [y] = Submodule.span k (Set.range fun a : ℕ => y ^ a) := by
        simp [monomialSpan]
      rw [← h1] at hm ⊢
      exact mul_monomialSpan_le (L := [y])
        (fun z hz => by
          obtain rfl := List.mem_singleton.1 hz
          exact hL.1 x hx')
        (fun s hs => ih hL.2 hx' hs) hm

end QuantumGroup.TypeAStraightening
