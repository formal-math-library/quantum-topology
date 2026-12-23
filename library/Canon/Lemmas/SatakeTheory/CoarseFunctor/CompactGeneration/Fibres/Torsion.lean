import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Fibres.ConstantAction
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Fibres.ConstantForms
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Point.Exactness

/-!
# Exactness of forms over a constant algebra for modules with support

Let `S` be a smooth algebra with coordinates over an algebraically closed field of characteristic
zero and `L` a Lie–Rinehart algebra over `S` that is an extension of scalars of a Lie algebra `G`.
If at each common zero of some functions an element of `L` contracts towards the point, then forms
on `G × H` with values in a D-module supported there are exact, for a Lie algebra `H` that acts too.

## Main results

* `SatakeTheory.CoarseFunctor.Fibres.acyclic_forms_of_isContracting`
-/

universe u

noncomputable section

open scoped TensorProduct

open CategoryTheory ClassicalLanglands DerivedGeometry
open SatakeTheory.CoarseFunctor.Point (IsContracting operatorAction fieldOperator)

attribute [local instance] SatakeTheory.CoarseFunctor.Point.tensorLieRingModule
  SatakeTheory.CoarseFunctor.Fibres.tensorLieRingModule

namespace SatakeTheory.CoarseFunctor.Fibres

/-- The action of the first factor of a product of Lie rings. -/
abbrev fstLieRingModule (G H N : Type*) [LieRing G] [LieRing H] [AddCommGroup N]
    [LieRingModule (G × H) N] : LieRingModule G N where
  bracket x n := ⁅((x, 0) : G × H), n⁆
  add_lie x y n := by rw [← add_lie, Prod.mk_add_mk, add_zero]
  lie_add x := lie_add _
  leibniz_lie x y n := by
    have h : ⁅((x, 0) : G × H), ((y, 0) : G × H)⁆ = (⁅x, y⁆, 0) := Prod.ext rfl (lie_zero (0 : H))
    rw [leibniz_lie, h]

variable {k : Type*} {S L E : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing S]
  [Algebra k S] [Algebra.FiniteType k S] {n : ℕ} (c : CoordinateSystem k S (Fin n)) [LieRing L]
  [LieAlgebra k L] [Module S L] [LieRingModule L S] [LieRinehartRing S L]
  [LieRinehartAlgebra k S L] [Module.Finite S L] [Module.Projective S L] [AddCommGroup E]
  [Module S E] [Module.Finite S E] [Module.Projective S E] [LieRingModule L E]
  [IsFlatConnection S L E] {G H : Type*} [LieRing G] [LieAlgebra k G] [Module.Finite k G]
  [LieRing H] [LieAlgebra k H] [Module.Finite k H] [LieRingModule (G × H) k]
  [LieRinehartRing k (G × H)] [LieRingModule (G × H) S] [IsFlatConnection k (G × H) S] [Module k E]
  [IsScalarTower k S E] [LieRingModule (G × H) E] [IsEquivariantModule S (G × H) E]
  [IsFlatConnection k (G × H) E] (ρ : ConstantAction k S (G × H) (differentialOperators k S))

include c in
/-- **Exactness of forms on a constant algebra** with values in a D-module that is supported where
there are contracting elements. -/
theorem acyclic_forms_of_isContracting (hk : ∀ (x : G × H) (a : k), ⁅x, a⁆ = 0) {γ : G →ₗ⁅k⁆ L}
    (hγ : IsBaseChange S γ.toLinearMap) (hcoeff : ρ.coeff = (operatorAction k S L).coeff)
    (hfield : ∀ x : G, ρ.field (x, 0) = fieldOperator k S (γ x))
    (hE : ∀ (x : G) (e : E), ⁅((x, 0) : G × H), e⁆ = ⁅γ x, e⁆) {κ : Type*} [Finite κ] {h : κ → S}
    (hcontr : ∀ t : S →ₐ[k] k, (∀ i, t (h i) = 0) → ∃ ξ : L, IsContracting (RingHom.ker t) E ξ)
    {M : Type u} [AddCommGroup M] [Module (differentialOperators k S) M]
    (hM : ∀ (i : κ) (m : M), ∃ j : ℕ, ρ.coeff (h i ^ j) • m = 0) :
    (formsComplex k ℤ (G × H) (E ⊗[S] ρ.Representation M)).Acyclic := by
  let _ : LieRingModule G k := fstLieRingModule G H k
  let _ : LieRingModule G (E ⊗[S] ρ.Representation M) := fstLieRingModule G H _
  have h₀ (x : G) (a : k) : ⁅x, a⁆ = 0 := hk (x, 0) a
  have : LieRinehartRing k G :=
    { lie_smul_eq_mul' := fun a b x => by rw [h₀, h₀, mul_zero]
      leibniz_mul_right' := fun x a b => by rw [h₀, h₀, h₀, smul_zero, zero_mul, add_zero]
      leibniz_smul_right' := fun x y a => by rw [h₀, zero_smul, add_zero, lie_smul] }
  have hx (a : k) (x : G) : ((a • x, 0) : G × H) = a • (x, 0) := by rw [Prod.smul_mk, smul_zero]
  have : IsFlatConnection k G (E ⊗[S] ρ.Representation M) :=
    { smul_lie := fun a x t => (congrArg (⁅·, t⁆) (hx a x)).trans (IsFlatConnection.smul_lie a _ t)
      lie_smul := fun x => IsFlatConnection.lie_smul ((x, 0) : G × H) }
  let j₀ : (operatorAction k S L).Connection M ≃ₗ[S] ρ.Representation M :=
    { AddEquiv.refl M with
      map_smul' := fun s m => congrArg (fun f : S →+* _ => f s • (m : M)) hcoeff.symm }
  let j := (TensorProduct.congr (.refl S E) j₀).restrictScalars k
  refine acyclic_forms_prod h₀ (fun _ _ => rfl) (acyclic_forms_of_isBaseChange hγ γ.map_lie j
    (fun x t => ?_) (acyclic_forms_iff.2 (Point.exact_of_isContracting c
      (I := Ideal.span (Set.range h)) (fun t ht => hcontr t fun i =>
        ht (Ideal.subset_span (Set.mem_range_self i))) (Point.isTorsionBy_span_range ?_))))
  · induction t using TensorProduct.induction_on with
    | zero => simp only [lie_zero, map_zero]
    | tmul e m =>
      have hm : j₀ ⁅γ x, m⁆ = ⁅((x, 0) : G × H), j₀ m⁆ := congrArg (· • (m : M)) (hfield x).symm
      change j (⁅γ x, e⁆ ⊗ₜ m + e ⊗ₜ ⁅γ x, m⁆) = ⁅((x, 0) : G × H), e ⊗ₜ[S] j₀ m⁆
      rw [lie_tmul, hE, ← hm, map_add]
      rfl
    | add s t hs ht => simp only [lie_add, map_add, hs, ht]
  · exact hcoeff ▸ hM

end SatakeTheory.CoarseFunctor.Fibres
