import Mathlib.Algebra.IsPrimePow
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.GroupTheory.Torsion
import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Topology.Defs.Basic


noncomputable section

open Polynomial

namespace Polynomial

variable (R : Type*) [CommRing R]

def qPochhammer (n : ℕ) : R[X] := ∏ i ∈ Finset.range n, (1 - X ^ (i + 1))

def cyclotomicCompletionSubring : Subring (∀ n : ℕ, R[X] ⧸ Ideal.span {qPochhammer R n}) where
  carrier := {f | ∀ m n (h : m ≤ n), Ideal.Quotient.factor
    (show Ideal.span {qPochhammer R n} ≤ Ideal.span {qPochhammer R m} from
      Ideal.span_singleton_le_span_singleton.2 <|
        Finset.prod_dvd_prod_of_subset _ _ _ (Finset.range_subset_range.2 h)) (f n) = f m}
  one_mem' := fun m n h => by simp only [Pi.one_apply, map_one]
  mul_mem' := fun ha hb m n h => by simp only [Pi.mul_apply, map_mul, ha m n h, hb m n h]
  zero_mem' := fun m n h => by simp only [Pi.zero_apply, map_zero]
  add_mem' := fun ha hb m n h => by simp only [Pi.add_apply, map_add, ha m n h, hb m n h]
  neg_mem' := fun ha m n h => by simp only [Pi.neg_apply, map_neg, ha m n h]

abbrev CyclotomicCompletion : Type _ := cyclotomicCompletionSubring R

def toCyclotomicCompletion : R[X] →+* CyclotomicCompletion R :=
  (RingHom.pi fun n => Ideal.Quotient.mk (Ideal.span {qPochhammer R n})).codRestrict _
    fun f m n h => by simp only [RingHom.pi_apply, Ideal.Quotient.factor_mk]

end Polynomial

abbrev HabiroRing : Type := CyclotomicCompletion ℤ

namespace HabiroRing

/-- The residue of `f` modulo `(q)_n`: its component at level `n`. -/
def component (f : HabiroRing) (n : ℕ) : ℤ[X] ⧸ Ideal.span {qPochhammer ℤ n} := f.1 n

def Adjacent (ζ ξ : CommGroup.torsion ℂˣ) : Prop :=
  orderOf (ζ * ξ⁻¹) = 1 ∨ IsPrimePow (orderOf (ζ * ξ⁻¹))

@[instance_reducible]
def rootsOfUnityTopology : TopologicalSpace (CommGroup.torsion ℂˣ) where
  IsOpen U := ∀ ζ ∈ U, {ξ | Adjacent ζ ξ ∧ ξ ∉ U}.Finite
  isOpen_univ := fun ζ _ => by
    simp only [Set.mem_univ, not_true_eq_false, and_false, Set.ofPred_false, Set.finite_empty]
  isOpen_inter U V hU hV := fun ζ hζ =>
    ((hU ζ hζ.1).union (hV ζ hζ.2)).subset fun ξ hξ => by
      by_cases h : ξ ∈ U
      · exact Or.inr ⟨hξ.1, fun hV => hξ.2 ⟨h, hV⟩⟩
      · exact Or.inl ⟨hξ.1, h⟩
  isOpen_sUnion S hS := fun ζ hζ => by
    obtain ⟨U, hUS, hζU⟩ := Set.mem_sUnion.1 hζ
    exact (hS U hUS ζ hζU).subset fun ξ hξ => ⟨hξ.1, fun h => hξ.2 (Set.mem_sUnion_of_mem h hUS)⟩

def evalRootOfUnity (ζ : CommGroup.torsion ℂˣ) :
    HabiroRing →+* Algebra.adjoin ℤ {((ζ : ℂˣ) : ℂ)} :=
  (Ideal.Quotient.lift (Ideal.span {qPochhammer ℤ (orderOf (ζ : ℂˣ))})
      (aeval (⟨((ζ : ℂˣ) : ℂ), Algebra.self_mem_adjoin_singleton ℤ _⟩ :
        Algebra.adjoin ℤ {((ζ : ℂˣ) : ℂ)})).toRingHom
      (fun a ha => by
        obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
        have hpos : 0 < orderOf (ζ : ℂˣ) := (ζ.2 : IsOfFinOrder (ζ : ℂˣ)).orderOf_pos
        have hpow : (⟨((ζ : ℂˣ) : ℂ), Algebra.self_mem_adjoin_singleton ℤ _⟩ :
            Algebra.adjoin ℤ {((ζ : ℂˣ) : ℂ)}) ^ orderOf (ζ : ℂˣ) = 1 :=
          Subtype.ext <| by
            rw [SubmonoidClass.coe_pow, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one]; rfl
        rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, qPochhammer, map_prod]
        refine mul_eq_zero_of_right _ (Finset.prod_eq_zero
          (Finset.mem_range.2 (Nat.sub_lt hpos one_pos)) ?_)
        rw [Nat.sub_add_cancel (m := 1) hpos, map_sub, map_one, map_pow, aeval_X, hpow,
          sub_self])).comp
    ((Pi.evalRingHom (fun n => ℤ[X] ⧸ Ideal.span {qPochhammer ℤ n}) (orderOf (ζ : ℂˣ))).comp
      (Subring.subtype _))

end HabiroRing
