import Canon.Lemmas.RingTheory.ChebyshevQuotient
import Canon.RingTheory.Sl2VerlindeRing

/-!
# The Verlinde ring of `sl₂` as a quotient of `ℤ[X]`

Let `Q k` be the quotient of `ℤ[X]` by the Chebyshev polynomial `S_{k+1}`, and `cls k i` the class
of `S_i` in it.  This file shows that the classes of `S_0, …, S_k` are a basis of the quotient
which multiplies by the truncated Clebsch–Gordan rule, so that the quotient with this basis is the
Verlinde ring of level `k` in the sense of `IsSl2VerlindeRing`.  The polynomial identities come
from `Canon.Lemmas.RingTheory.ChebyshevQuotient`.

## Main results

* `QuantumSl2.VerlindeRingModel.cls_mul_cls_truncated`: the truncated Clebsch–Gordan rule for the
  classes.
* `QuantumSl2.VerlindeRingModel.exists_basis_cls`: the classes are a basis over `ℤ`.
* `QuantumSl2.VerlindeRingModel.exists_basis_isSl2VerlindeRing`: with this basis and the identity
  as duality, the quotient is the Verlinde ring of level `k`.
-/

namespace QuantumSl2.VerlindeRingModel

open Polynomial Polynomial.Chebyshev

/-- A sum of values of a sequence at indices placed symmetrically about `r` vanishes when the
sequence is odd under the reflection about `r`. -/
theorem sum_range_reflect_eq_zero {A : Type*} [AddCommGroup A] (s : ℤ → A) (r : ℤ) (h0 : s r = 0)
    (hr : ∀ m : ℕ, s (r + m) = -s (r - m)) :
    ∀ m : ℕ, ∑ l ∈ Finset.range (m + 1), s (r + m - 2 * l) = 0 := by
  have hodd : ∀ t : ℤ, s (r + t) + s (r - t) = 0 := by
    intro t
    obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg t
    · rw [hr n, neg_add_cancel]
    · rw [sub_neg_eq_add, ← sub_eq_add_neg, hr n, add_neg_cancel]
  intro m
  refine Finset.sum_involution (fun l _ => m - l) (fun l hl => ?_) (fun l hl hne heq => hne ?_)
    (fun l hl => ?_) (fun l hl => ?_)
  · have hl' := Finset.mem_range.1 hl
    have e₁ : r + (m : ℤ) - 2 * (l : ℤ) = r + ((m : ℤ) - 2 * (l : ℤ)) := by ring
    have e₂ : r + (m : ℤ) - 2 * ((m - l : ℕ) : ℤ) = r - ((m : ℤ) - 2 * (l : ℤ)) := by omega
    rw [e₁, e₂, hodd]
  · have hl' := Finset.mem_range.1 hl
    have e : r + (m : ℤ) - 2 * (l : ℤ) = r := by omega
    rw [e, h0]
  · have hl' := Finset.mem_range.1 hl
    exact Finset.mem_range.2 (by omega)
  · have hl' := Finset.mem_range.1 hl
    omega

/-- The Clebsch–Gordan rule for the polynomials `S`: `S_a S_n = ∑ l ≤ n, S_{a+n-2l}`. -/
theorem S_mul_S (a : ℤ) (n : ℕ) :
    S ℤ a * S ℤ n = ∑ l ∈ Finset.range (n + 1), S ℤ (a + n - 2 * l) := by
  rw [mul_comm]
  exact ClebschGordanRing.S_mul_S n a

/-- The class of the polynomial `S_n` in the quotient of `ℤ[X]` by `S_{k+1}`, for an integer
`n`. -/
noncomputable def cls (k : ℕ) (n : ℤ) : AdjoinRoot (S ℤ ((k : ℤ) + 1)) := AdjoinRoot.mk _ (S ℤ n)

/-- The class of `S_{k+1}` is zero. -/
theorem cls_level (k : ℕ) : cls k ((k : ℤ) + 1) = 0 := AdjoinRoot.mk_self

/-- The class of `S_{-1}` is zero. -/
theorem cls_neg_one (k : ℕ) : cls k (-1) = 0 := by
  rw [cls, S_neg_one, map_zero]

/-- The classes are odd under the reflection of the index about `-1`. -/
theorem cls_reflect_neg_one (k m : ℕ) : cls k (-1 + m) = -cls k (-1 - m) := by
  have h := S_neg_sub_one ℤ (m : ℤ)
  have e₁ : (-1 : ℤ) + m = (m : ℤ) - 1 := by ring
  have e₂ : (-1 : ℤ) - m = -(m : ℤ) - 1 := by ring
  rw [cls, cls, e₁, e₂, h, map_neg, neg_neg]

/-- The classes are odd under the reflection of the index about `k + 1`. -/
theorem cls_reflect_level (k m : ℕ) :
    cls k ((k : ℤ) + 1 + m) = -cls k ((k : ℤ) + 1 - m) :=
  mk_S_add_eq_neg k m

/-- The Clebsch–Gordan rule for the classes, before it is cut off. -/
theorem cls_mul_cls (k : ℕ) (a : ℤ) (n : ℕ) :
    cls k a * cls k n = ∑ l ∈ Finset.range (n + 1), cls k (a + n - 2 * l) := by
  unfold cls
  rw [← map_mul, S_mul_S, map_sum]

/-- The truncated Clebsch–Gordan rule in the quotient of level `k`, for the classes `V_i` of
`S_i`: `V_i V_j = ∑ l, V_{i+j-2l}` for `max (i + j - k) 0 ≤ l ≤ min i j`. -/
theorem cls_mul_cls_truncated (k : ℕ) (i j : Fin (k + 1)) :
    cls k ((i : ℕ) : ℤ) * cls k ((j : ℕ) : ℤ) =
      ∑ l ∈ Finset.Icc (max ((i : ℕ) + j - k) 0) (min (i : ℕ) j),
        if (i : ℕ) + j - 2 * l < k + 1 then cls k (((i : ℕ) + j - 2 * l : ℕ) : ℤ) else 0 := by
  have hi := i.2
  have hj := j.2
  rw [Nat.max_zero]
  refine (mk_S_mul_mk_S k (by omega) (by omega)).trans (Finset.sum_congr rfl fun l hl => ?_)
  have := Finset.mem_Icc.1 hl
  rw [if_pos (by omega)]
  rfl

/-- The polynomial `S_n` is monic of degree `n`. -/
theorem monic_natDegree_S (n : ℕ) : (S ℤ (n : ℤ)).Monic ∧ (S ℤ (n : ℤ)).natDegree = n :=
  ⟨ClebschGordanRing.monic_S n, ClebschGordanRing.natDegree_S n⟩

/-- The polynomial `S_{k+1}` is monic. -/
theorem monic_level (k : ℕ) : (S ℤ ((k : ℤ) + 1)).Monic :=
  mod_cast ClebschGordanRing.monic_S (k + 1)

/-- The polynomial `S_{k+1}` has degree `k + 1`. -/
theorem natDegree_level (k : ℕ) : (S ℤ ((k : ℤ) + 1)).natDegree = k + 1 :=
  mod_cast ClebschGordanRing.natDegree_S (k + 1)

/-- The classes of `S_{-1}, S_0, …, S_{k+1}` lie in the span of the basis elements. -/
theorem cls_mem_span (k : ℕ) (n : ℤ) (h0 : -1 ≤ n) (h1 : n ≤ k + 1) :
    cls k n ∈ Submodule.span ℤ (Set.range fun i : Fin (k + 1) => cls k ((i : ℕ) : ℤ)) :=
  mk_S_mem_span k h0 h1

/-- The classes of `S_0, …, S_k` span the quotient of level `k`. -/
theorem top_le_span_cls (k : ℕ) :
    ⊤ ≤ Submodule.span ℤ (Set.range fun i : Fin (k + 1) => cls k ((i : ℕ) : ℤ)) :=
  top_le_span_mk_S k

/-- The root of `S_{k+1}` in the quotient annihilates `S_{k+1}`, and its values on the
polynomials `S` are odd under the reflection of the index about `k + 1`. -/
theorem aeval_S_reflection (k m : ℕ) :
    Polynomial.aeval (AdjoinRoot.root (Polynomial.Chebyshev.S ℤ ((k : ℤ) + 1)))
        (Polynomial.Chebyshev.S ℤ ((k : ℤ) + 1)) = 0 ∧
      Polynomial.aeval (AdjoinRoot.root (Polynomial.Chebyshev.S ℤ ((k : ℤ) + 1)))
          (Polynomial.Chebyshev.S ℤ ((k : ℤ) + 1 + m)) =
        -Polynomial.aeval (AdjoinRoot.root (Polynomial.Chebyshev.S ℤ ((k : ℤ) + 1)))
          (Polynomial.Chebyshev.S ℤ ((k : ℤ) + 1 - m)) := by
  rw [AdjoinRoot.aeval_eq, AdjoinRoot.aeval_eq, AdjoinRoot.aeval_eq]
  exact ⟨AdjoinRoot.mk_self, mk_S_add_eq_neg k m⟩

/-- The classes of `S_0, …, S_k` are a basis of the quotient of level `k` over `ℤ`. -/
theorem exists_basis_cls (k : ℕ) :
    ∃ b : Module.Basis (Fin (k + 1)) ℤ (AdjoinRoot (S ℤ ((k : ℤ) + 1))),
      ∀ i, b i = cls k ((i : ℕ) : ℤ) :=
  exists_basis_mk_S k

/-- The quotient of `ℤ[X]` by `S_{k+1}`, with the basis of the classes of `S_0, …, S_k` and the
identity as duality, is the Verlinde ring of `sl₂` at level `k`. -/
theorem exists_basis_isSl2VerlindeRing (k : ℕ) :
    ∃ b : Module.Basis (Fin (k + 1)) ℤ (AdjoinRoot (S ℤ ((k : ℤ) + 1))),
      (∀ i, b i = cls k ((i : ℕ) : ℤ)) ∧ IsSl2VerlindeRing k b id := by
  obtain ⟨b, hb⟩ := exists_basis_cls k
  refine ⟨b, hb, ?_, fun _ => rfl, fun i j => ?_⟩
  · rw [hb, cls]
    simp
  · rw [hb, hb, cls_mul_cls_truncated, Nat.max_zero]
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs
    · rw [hb]
    · rfl

end QuantumSl2.VerlindeRingModel
