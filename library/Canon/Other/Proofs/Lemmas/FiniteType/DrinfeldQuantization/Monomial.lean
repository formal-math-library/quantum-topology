import Canon.Other.Proofs.FiniteType.DrinfeldQuantization.Twist
import Mathlib.LinearAlgebra.Span.Defs

/-!
# Monomials in the legs of a tensor power of an enveloping algebra

Words of elements of `g` on strands are read from the bottom, so that the first letter of a word is
the rightmost factor of its value. The monomials with at most `d` letters span the filtration.

## Main definitions

* `Canon.FiniteType.EnvelopingPower.wordValue`: the value of words on the strands.
* `Canon.FiniteType.EnvelopingPower.monomial`: the value of a list of letters tagged by strands.
* `Canon.FiniteType.EnvelopingPower.degreeLE`: the span of the monomials of bounded length.
* `Canon.FiniteType.EnvelopingPower.invariants`: the invariants of the diagonal adjoint action.
-/

open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace Canon.FiniteType.EnvelopingPower

variable {k : Type*} [CommRing k] {g : Type*} [LieRing g] [LieAlgebra k g] {n : ℕ}

/-- The value of words of elements of `g`, one on each strand and read from the bottom. -/
def wordValue (w : Fin n → List g) : EnvelopingPower k g n :=
  PiTensorProduct.tprod k fun s => ((w s).map (UniversalEnvelopingAlgebra.ι k)).reverse.prod

/-- The value of a list of elements of `g` tagged by strands, read from the bottom. -/
def monomial (L : List (Fin n × g)) : EnvelopingPower k g n :=
  (L.map fun p => leg (k := k) p.1 p.2).reverse.prod

variable (k g n) in
/-- The elements that are combinations of products of at most `d` elements of the legs. -/
def degreeLE (d : ℕ) : Submodule k (EnvelopingPower k g n) :=
  Submodule.span k {u | ∃ L : List (Fin n × g), L.length ≤ d ∧ monomial L = u}

variable (k g n) in
/-- The invariants of the diagonal adjoint action of `g`. -/
def invariants : Submodule k (EnvelopingPower k g n) where
  carrier := {u | IsInvariant u}
  add_mem' hu hv x := (hu x).add_right (hv x)
  zero_mem' _ := Commute.zero_right _
  smul_mem' r _ hu x := (hu x).smul_right r

@[simp]
theorem monomial_nil : monomial (k := k) ([] : List (Fin n × g)) = 1 :=
  rfl

theorem monomial_append (L M : List (Fin n × g)) :
    monomial (k := k) (L ++ M) = monomial M * monomial L := by
  simp [monomial]

theorem monomial_cons (p : Fin n × g) (L : List (Fin n × g)) :
    monomial (k := k) (p :: L) = monomial L * leg p.1 p.2 := by
  simp [monomial]

/-- The monomial of letters listed strand by strand, in any order of the strands, is the value
of the words. -/
theorem monomial_flatMap_of_mem {S : List (Fin n)} (hS : S.Nodup) (hmem : ∀ s, s ∈ S)
    (w : Fin n → List g) :
    monomial (k := k) (S.flatMap fun s => (w s).map (Prod.mk s)) = wordValue w := by
  let P : Fin n → UniversalEnvelopingAlgebra k g := fun s =>
    ((w s).map (UniversalEnvelopingAlgebra.ι k)).reverse.prod
  suffices h : ∀ S : List (Fin n), S.Nodup →
      monomial (k := k) (S.flatMap fun s => (w s).map (Prod.mk s)) =
        PiTensorProduct.tprod k fun s => if s ∈ S then P s else 1 by
    rw [h S hS]
    simp [hmem, wordValue, P]
  clear hmem hS S
  intro S hS
  induction S with
  | nil => simp [PiTensorProduct.one_def, Pi.one_def]
  | cons s S ih =>
    obtain ⟨hs, hS⟩ := List.nodup_cons.1 hS
    have hone : monomial (k := k) ((w s).map (Prod.mk s)) =
        PiTensorProduct.singleAlgHom (R := k)
          (A := fun _ : Fin n => UniversalEnvelopingAlgebra k g) s (P s) := by
      simp only [P, monomial, map_list_prod, List.map_reverse, List.map_map]
      rfl
    rw [List.flatMap_cons, monomial_append, ih hS, hone, PiTensorProduct.singleAlgHom_apply,
      PiTensorProduct.tprod_mul_tprod]
    refine congrArg _ (funext fun i => ?_)
    rcases eq_or_ne i s with rfl | hi
    · simp [hs]
    · simp [hi]

/-- The monomial of letters listed strand by strand is the value of the words. -/
theorem monomial_flatMap (w : Fin n → List g) :
    monomial (k := k) ((List.finRange n).flatMap fun s => (w s).map (Prod.mk s)) = wordValue w :=
  monomial_flatMap_of_mem (List.nodup_finRange n) List.mem_finRange w

end Canon.FiniteType.EnvelopingPower
