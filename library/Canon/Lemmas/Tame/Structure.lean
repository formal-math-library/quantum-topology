import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Module.PID
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.DirectSum.TensorProduct
import Mathlib.LinearAlgebra.TensorProduct.Quotient

/-!
# Sums of cyclic modules over a principal ideal domain

A module over a principal ideal domain that splits into cyclic submodules is isomorphic to a
direct sum of copies of the ring and of quotients of the ring by powers of irreducible
elements.

The last section computes the dimension of the base change to a field of a direct sum of cyclic
modules `A ⧸ (c k)` over any commutative ring `A`: a summand contributes `1` when `c k` maps to
zero in the field and `0` otherwise.
-/

namespace Skein

open Submodule
open scoped DirectSum

universe u v

variable {R : Type u} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
  {S : Type v} [AddCommGroup S] [Module R S]

/-- A cyclic module over a principal ideal domain is isomorphic to a direct sum of modules
`R ⧸ (c k)` in which every `c k` is zero or a power of an irreducible element: either the
module is free of rank one, or it is a finitely generated torsion module. -/
theorem exists_linearEquiv_directSum_of_span_singleton (x : S) :
    ∃ (κ : Type u) (c : κ → R),
      (∀ k, c k = 0 ∨ ∃ (q : R) (s : ℕ), Irreducible q ∧ c k = q ^ s) ∧
      Nonempty (span R {x} ≃ₗ[R] ⨁ k, R ⧸ Ideal.span {c k}) := by
  classical
  by_cases h : Ideal.torsionOf R S x = ⊥
  · refine ⟨PUnit, fun _ => 0, fun _ => Or.inl rfl, ⟨?_⟩⟩
    have h0 : Ideal.torsionOf R S x = Ideal.span {(0 : R)} := by
      rw [h, Ideal.span_singleton_eq_bot.2 rfl]
    exact (Ideal.quotTorsionOfEquivSpanSingleton R S x).symm.trans
      ((Submodule.quotEquivOfEq _ _ h0).trans
        (DirectSum.lid R (R ⧸ Ideal.span {(0 : R)}) PUnit).symm)
  · have htors : Module.IsTorsion R (R ⧸ Ideal.torsionOf R S x) := by
      intro y
      obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
      refine ⟨⟨a, mem_nonZeroDivisors_of_ne_zero ha0⟩, ?_⟩
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
      change a • Ideal.Quotient.mk _ r = 0
      have h1 : a • Ideal.Quotient.mk (Ideal.torsionOf R S x) r =
          Ideal.Quotient.mk (Ideal.torsionOf R S x) (r * a) := by
        rw [mul_comm]
        rfl
      rw [h1, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_left _ r ha
    obtain ⟨ι, _, p, hp, e, ⟨f⟩⟩ := Module.equiv_directSum_of_isTorsion htors
    exact ⟨ι, fun i => p i ^ e i, fun i => Or.inr ⟨p i, e i, hp i, rfl⟩,
      ⟨(Ideal.quotTorsionOfEquivSpanSingleton R S x).symm.trans f⟩⟩

/-- A module over a principal ideal domain that is spanned by independent cyclic submodules is
isomorphic to a direct sum of modules `R ⧸ (c k)` in which every `c k` is zero or a power of an
irreducible element. -/
theorem exists_linearEquiv_directSum_of_iSupIndep
    (h : ∃ g : Set S, iSupIndep (fun x : g => span R {(x : S)}) ∧
      ⨆ x : g, span R {(x : S)} = ⊤) :
    ∃ (κ : Type (max u v)) (c : κ → R),
      (∀ k, c k = 0 ∨ ∃ (q : R) (s : ℕ), Irreducible q ∧ c k = q ^ s) ∧
      Nonempty (S ≃ₗ[R] ⨁ k, R ⧸ Ideal.span {c k}) := by
  classical
  obtain ⟨g, hg⟩ := h
  have hint : DirectSum.IsInternal fun x : g => span R {(x : S)} :=
    (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2 hg
  choose K c hc e using fun x : g =>
    exists_linearEquiv_directSum_of_span_singleton (R := R) (x : S)
  refine ⟨Σ x : g, K x, fun k => c k.1 k.2, fun k => hc k.1 k.2, ⟨?_⟩⟩
  exact ((LinearEquiv.ofBijective (DirectSum.coeLinearMap fun x : g => span R {(x : S)})
    hint).symm.trans (DFinsupp.mapRange.linearEquiv fun x => (e x).some)).trans
    (DirectSum.sigmaLcurryEquiv R (δ := fun (x : g) (k : K x) => R ⧸ Ideal.span {c x k})).symm

section BaseChange

open scoped TensorProduct

variable {A : Type v} [CommRing A] {F : Type v} [Field F] [Algebra A F]

/-- The base change to a field of a cyclic module `A ⧸ (c)` has dimension `1` when `c` maps to
zero in the field. -/
theorem rank_tensorProduct_quotient_span_singleton_eq_one {c : A} (hc : algebraMap A F c = 0) :
    Module.rank F (F ⊗[A] (A ⧸ Ideal.span {c})) = 1 := by
  have hJ : (Ideal.span {c}).map (algebraMap A F) = ⊥ := by
    rw [Ideal.map_span, Set.image_singleton, hc, Ideal.span_singleton_eq_bot]
  rw [← (Ideal.qoutMapEquivTensorQout F (I := Ideal.span {c})).rank_eq,
    (Submodule.quotEquivOfEqBot _ hJ).rank_eq, Module.rank_self]

/-- The base change to a field of a cyclic module `A ⧸ (c)` has dimension `0` when `c` does not
map to zero in the field. -/
theorem rank_tensorProduct_quotient_span_singleton_eq_zero {c : A} (hc : algebraMap A F c ≠ 0) :
    Module.rank F (F ⊗[A] (A ⧸ Ideal.span {c})) = 0 := by
  have hJ : (Ideal.span {c}).map (algebraMap A F) = ⊤ := by
    rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_eq_top]
    exact hc.isUnit
  have hsub : Subsingleton (F ⧸ (Ideal.span {c}).map (algebraMap A F)) :=
    Ideal.Quotient.subsingleton_iff.2 hJ
  rw [← (Ideal.qoutMapEquivTensorQout F (I := Ideal.span {c})).rank_eq]
  exact rank_subsingleton' F _

/-- Two fields into which the same coefficients `c k` map to zero give base changes of the same
dimension of the direct sum of the cyclic modules `A ⧸ (c k)`. -/
theorem rank_tensorProduct_directSum_quotient_span_singleton_congr {F' : Type v} [Field F']
    [Algebra A F'] {κ : Type u} (c : κ → A)
    (h : ∀ k, algebraMap A F (c k) = 0 ↔ algebraMap A F' (c k) = 0) :
    Module.rank F (F ⊗[A] ⨁ k, A ⧸ Ideal.span {c k}) =
      Module.rank F' (F' ⊗[A] ⨁ k, A ⧸ Ideal.span {c k}) := by
  classical
  rw [(TensorProduct.directSumRight A F F fun k => A ⧸ Ideal.span {c k}).rank_eq,
    (TensorProduct.directSumRight A F' F' fun k => A ⧸ Ideal.span {c k}).rank_eq,
    rank_directSum, rank_directSum]
  congr 1
  funext k
  by_cases hk : algebraMap A F (c k) = 0
  · rw [rank_tensorProduct_quotient_span_singleton_eq_one hk,
      rank_tensorProduct_quotient_span_singleton_eq_one ((h k).1 hk)]
  · rw [rank_tensorProduct_quotient_span_singleton_eq_zero hk,
      rank_tensorProduct_quotient_span_singleton_eq_zero fun h0 => hk ((h k).2 h0)]

end BaseChange

end Skein
