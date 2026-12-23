import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.FrobeniusStalk
import Mathlib.RingTheory.Jacobson.Ring

/-!
# The stalks of constant Weil sheaves of rank one

## Main definitions

* `WebsterWilliamson.rankOneSystem S F u`: the constant Weil sheaf of rank one where the geometric
  Frobenius automorphism acts by the number `u`.

## Main results

* `WebsterWilliamson.withEigenvalue_rankOneSystem_iff`: the eigenvalues on its stalks.
-/

open CategoryTheory

noncomputable section

namespace WebsterWilliamson

open QuotientStack StatementNotions.WebsterWilliamson

/-- The eigenvalue of the multiplication by a number. -/
theorem hasEigenvalue_scalarAut_iff {O K : Type} [CommRing O] [Field K] [Algebra O K] {u : Oˣ}
    {α : K} : Module.End.HasEigenvalue
      (LinearMap.baseChange K (scalarAut (ModuleCat.of O O) u).hom.hom) α ↔
        algebraMap O K u = α := by
  have h : (scalarAut (ModuleCat.of O O) u).hom.hom = (u : O) • LinearMap.id := rfl
  have h' (x : TensorProduct O K O) :
      LinearMap.baseChange K ((u : O) • LinearMap.id) x = algebraMap O K u • x := by
    rw [LinearMap.baseChange_smul, LinearMap.baseChange_id]
    exact (algebraMap_smul K (u : O) x).symm
  rw [h]
  constructor
  · intro hα
    obtain ⟨x, hx⟩ := hα.exists_hasEigenvector
    exact smul_left_injective _ hx.2 ((h' x).symm.trans hx.apply_eq_smul)
  · rintro rfl
    have : Nontrivial (TensorProduct O K O) := (TensorProduct.rid O K).toEquiv.nontrivial
    obtain ⟨x, hx⟩ := exists_ne (0 : TensorProduct O K O)
    exact Module.End.hasEigenvalue_of_hasEigenvector (x := x)
      (Module.End.hasEigenvector_iff.2 ⟨Module.End.mem_eigenspace_iff.2 (h' x), hx⟩)

/-- A variety over a finite field has a point over a finite extension. -/
theorem exists_algHom_pow_eq (k F A : Type) [Field k] [Fintype k] [Field F] [Algebra k F]
    [IsAlgClosure k F] [CommRing A] [Nontrivial A] [Algebra k A] [Algebra.FiniteType k A] :
    ∃ (e : A →ₐ[k] F) (r : ℕ), r ≠ 0 ∧ ∀ a, e a ^ Fintype.card k ^ r = e a := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal A
  let := Ideal.Quotient.field m
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  have : Module.Finite k (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing k (A ⧸ m)
  have : Finite (A ⧸ m) := Module.finite_of_finite k
  have := Fintype.ofFinite (A ⧸ m)
  refine ⟨IsAlgClosed.lift.comp (Ideal.Quotient.mkₐ k m), Module.finrank k (A ⧸ m),
    Module.finrank_pos.ne', fun a ↦ ?_⟩
  rw [← Module.card_eq_pow_finrank, AlgHom.comp_apply, ← map_pow, FiniteField.pow_card]

variable {k : Type} [Field k] [Fintype k] (S : QuotientStack k) (F : Type) [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}
  (u : (IntegerRing E)ˣ)

/-- The constant Weil sheaf of rank one where the geometric Frobenius automorphism acts by a
number. -/
def rankOneSystem : WeilSystem S F (IntegerRing E) :=
  Weil.constantSystem S F ((Weil.adicSystem ℓ).mapIso (scalarAut (.of _ (IntegerRing E)) u))

variable {S F} [FiniteDimensional ℚ_[ℓ] E] {K : Type} [Field K] [Algebra (IntegerRing E) K]
  [CharZero K]

/-- The `n`-th power of the number is the eigenvalue of `F_(q ^ n)^*` on the stalks. -/
theorem withEigenvalue_rankOneSystem_iff {P : (lisseEtaleTopology S F).Point} {n : ℕ}
    (f : frobeniusPoint^[n] P ≅ P) {α : K} :
    withEigenvalue α ((frobeniusStalk f).obj (rankOneSystem S F u)) ↔
      algebraMap (IntegerRing E) K u ^ n = α := by
  have : IsAdicComplete (Ideal.span {(ℓ : IntegerRing E)})
    (ModuleCat.of (IntegerRing E) (IntegerRing E)) := isAdicComplete_integerRing E (IntegerRing E)
  obtain ⟨i⟩ := nonempty_frobeniusStalk_constantSystem_iso (ℓ := ℓ)
    (scalarAut (ModuleCat.of (IntegerRing E) (IntegerRing E)) u) f
  refine ((withEigenvalue α).prop_iff_of_iso i).trans ?_
  rw [← map_pow, ← map_pow]
  exact hasEigenvalue_scalarAut_iff

end WebsterWilliamson
