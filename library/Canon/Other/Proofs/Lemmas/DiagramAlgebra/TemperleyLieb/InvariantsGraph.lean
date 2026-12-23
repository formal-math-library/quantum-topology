import Canon.Other.Proofs.Lemmas.Combinatorics.ColourCount
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.InvariantsMultiplicity
import Mathlib.Algebra.BigOperators.Fin

/-!
# Counting the states of a graph

A colouring of the edges of a finite graph by colours up to `N` has as many states as the product
over the vertices of the multiplicities of the trivial summand. The colours with their Chebyshev
polynomials form a system of colours, so that the total `stateCount` is one of the counts studied
for such systems: it grows polynomially, contracting an edge that is no loop only rescales `N`, and
it is monotone in the first Betti number.

## Main definitions

* `Canon.TL.stateCount`: the number of states of a graph at a level.
* `Canon.TL.chebyshevColours`: the system of Chebyshev colours.

## Main statements

* `Canon.TL.stateCount_eq`: the states are those of the system of colours.
-/

noncomputable section

open Finset Polynomial

namespace Canon.TL

variable {V E : Type*} [DecidableEq V] [Fintype E] {N : ℕ}

/-- The product of the colours at the ends of the edges at a vertex. -/
def vertexProduct (endPoint : E × Bool → V) (c : E → Fin (N + 1)) (v : V) : ℤ[X] :=
  ∏ x : E × Bool, if endPoint x = v then Chebyshev.S ℤ ((c x.1 : ℕ) : ℤ) else 1

/-- The number of states of a graph at level `N`. -/
def stateCount [Fintype V] [DecidableEq E] (endPoint : E × Bool → V) (N : ℕ) : ℤ :=
  ∑ c : E → Fin (N + 1), ∏ v, multiplicity 0 (vertexProduct endPoint c v)

/-- The product at a vertex is positive. -/
theorem isPositive_vertexProduct (endPoint : E × Bool → V) (c : E → Fin (N + 1)) (v : V) :
    IsPositive (vertexProduct endPoint c v) :=
  isPositive_prod fun x _ => by
    split_ifs
    exacts [isPositive_chebyshevS _, isPositive_one]

/-- The colours of the Temperley–Lieb category, with their Chebyshev polynomials as characters. -/
def chebyshevColours : ColourCount ℕ ℤ ℤ[X] where
  char a := Chebyshev.S ℤ a
  dual := id
  colours N := range (N + 1)
  trivialColour := 0
  mult := multiplicity 0
  count s := (multiplicity 0 (s.map fun a : ℕ => Chebyshev.S ℤ (a : ℤ)).prod).toNat
  dim := aeval 2
  size a := a + 1
  colours_mono _ _ h := range_mono (by omega)
  trivial_mem _ := by simp
  char_trivial := by simp
  dual_mem h := h
  dual_dual _ := rfl
  dual_trivial := rfl
  mult_char_mul {_ a b} _ _ := by
    classical
    rw [multiplicity_zero_chebyshevS_mul]
    simp only [id_eq, eq_comm]
  count_eq s _ := Int.toNat_of_nonneg <| Multiset.prod_induction IsPositive _
    (fun _ _ => IsPositive.mul) isPositive_one
    (fun p hp => by obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 hp; exact isPositive_chebyshevS a) 0
  mul_mem_span {N M a b} ha hb := by
    simp only [mem_range] at ha hb
    rw [chebyshevS_mul_nat]
    refine Submodule.sum_mem _ fun j hj => Submodule.subset_span ⟨_, ?_, rfl⟩
    simp only [mem_range] at hj
    simp only [coe_range, Set.mem_Iio]
    omega
  dim_char {_ a} _ := by simp [Chebyshev.S_eval_two]
  exists_polynomial_bound := ⟨1, 1, fun N => ⟨by simp, fun a ha => by
    simp only [mem_range] at ha
    simp only [one_mul, pow_one]
    omega⟩⟩

/-- The states are those of the system of Chebyshev colours. -/
theorem stateCount_eq {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (endPoint : E × Bool → V) (N : ℕ) :
    stateCount endPoint N = (chebyshevColours.stateCount endPoint N : ℤ) := by
  let τ : Fin (N + 1) ≃ chebyshevColours.colours N :=
    { toFun := fun a => ⟨a, mem_range.2 a.isLt⟩
      invFun := fun a => ⟨a.1, mem_range.1 a.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [stateCount, ColourCount.stateCount, Nat.cast_sum]
  refine Fintype.sum_equiv ((Equiv.refl E).arrowCongr τ) _ _ fun c => ?_
  rw [Nat.cast_prod]
  refine prod_congr rfl fun v _ => ?_
  rw [chebyshevColours.count_eq (N := N) _ fun a ha =>
    chebyshevColours.mem_colours_of_mem_vertexColours _ _ v ha]
  show multiplicity 0 _ = multiplicity 0 _
  congr 1
  rw [vertexProduct, ColourCount.vertexColours, Multiset.map_map, ← prod_eq_multiset_prod,
    prod_filter]
  refine prod_congr rfl fun x _ => ?_
  rcases x with ⟨e, _ | _⟩ <;> rfl

end Canon.TL
