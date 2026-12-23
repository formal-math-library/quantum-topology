import Canon.Lemmas.StatementNotions.AmpleGeneratorProduct.LineBundle
import Canon.StatementNotions.AmpleGeneratorProduct

/-!
# External products of few line bundles

## Main results

* `StatementNotions.externalProduct_eq_foldr`: the inverse images as inverse images along functors.
* `StatementNotions.externalProduct_succ`
* `StatementNotions.nonempty_externalProduct_iso`: the external product of one line bundle.
-/

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands

namespace StatementNotions

variable {k : Type u} [Field k] {C G : Over (Spec (CommRingCat.of k))} [GrpObj G]

attribute [local instance] isAffineHom_asOver flat_asOver locallyOfFinitePresentation_asOver

/-- The external product, with its inverse images along the functors of the stacks. -/
theorem externalProduct_eq_foldr {r : ℕ} {A : Fin r → Type u} [∀ i, CommRing (A i)]
    [∀ i, HopfAlgebra k (A i)] [∀ i, Algebra.FiniteType k (A i)]
    (p : ∀ i, G ⟶ (Spec (CommRingCat.of (A i))).asOver (Spec (CommRingCat.of k)))
    [∀ i, IsMonHom (p i)] (N : ∀ i, StackModule (Bun.toBase (C := C)
      (G := (Spec (CommRingCat.of (A i))).asOver (Spec (CommRingCat.of k))))) :
    externalProduct p N = (List.ofFn fun i => (N i).pullbackAlong (π' := Bun.toBase)
      (inducedBundle C (p i)) rfl).foldr StackModule.tensor
        (StackModule.const _ (Scheme.Modules.structureModule _)) :=
  rfl

/-- The external product of a non-empty family of modules. -/
theorem externalProduct_succ {r : ℕ} {A : Fin (r + 1) → Type u} [∀ i, CommRing (A i)]
    [∀ i, HopfAlgebra k (A i)] [∀ i, Algebra.FiniteType k (A i)]
    (p : ∀ i, G ⟶ (Spec (CommRingCat.of (A i))).asOver (Spec (CommRingCat.of k)))
    [∀ i, IsMonHom (p i)] (N : ∀ i, StackModule (Bun.toBase (C := C)
      (G := (Spec (CommRingCat.of (A i))).asOver (Spec (CommRingCat.of k))))) :
    externalProduct p N =
      ((N 0).pullbackAlong (π' := Bun.toBase) (inducedBundle C (p 0)) rfl).tensor
        (externalProduct (fun i => p i.succ) fun i => N i.succ) := by
  rw [externalProduct_eq_foldr, List.ofFn_succ, List.foldr_cons, externalProduct_eq_foldr]

/-- The external product of one line bundle is its inverse image. -/
theorem nonempty_externalProduct_iso {A : Fin 1 → Type u} [∀ i, CommRing (A i)]
    [∀ i, HopfAlgebra k (A i)] [∀ i, Algebra.FiniteType k (A i)]
    (p : ∀ i, G ⟶ (Spec (CommRingCat.of (A i))).asOver (Spec (CommRingCat.of k)))
    [∀ i, IsMonHom (p i)] {N : ∀ i, StackModule (Bun.toBase (C := C)
      (G := (Spec (CommRingCat.of (A i))).asOver (Spec (CommRingCat.of k))))}
    (hN : (N 0).IsLineBundle) : Nonempty (externalProduct p N ≅
      (N 0).pullbackAlong (π' := Bun.toBase) (inducedBundle C (p 0)) rfl) := by
  rw [externalProduct_succ, externalProduct_eq_foldr, List.ofFn_zero, List.foldr_nil]
  exact nonempty_tensor_const_iso (hN.pullbackAlong _ rfl)

end StatementNotions
