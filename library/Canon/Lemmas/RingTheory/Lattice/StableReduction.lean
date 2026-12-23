/-
Reduction of a group action that keeps a free lattice.
-/
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Reduction of a group action that keeps a free lattice

A group acting linearly on a vector space and carrying a lattice onto itself acts on the quotient
of the lattice by every ideal of the coefficient ring; a lattice spanned by a basis of the space
has a quotient of the same rank over every quotient field.

## Main results

* `Submodule.finrank_quotient_smul_top_of_basis`
* `Submodule.finite_quotient_smul_top`
* `Submodule.exists_monoidHom_quotient_smul_top`
-/

open Module

namespace Submodule

variable {R K V : Type*} [CommRing R] [CommRing K] [Algebra R K] [AddCommGroup V] [Module R V]
  [Module K V] [IsScalarTower R K V]

/-- The quotient by an ideal of a lattice spanned by a basis of the space has the rank of the
space. -/
theorem finrank_quotient_smul_top_of_basis [Nontrivial K]
    (hRK : Function.Injective (algebraMap R K))
    {ι : Type*} [Finite ι] (b : Basis ι K V) {L : Submodule R V}
    (hL : span R (Set.range b) = L) (I : Ideal R) [Nontrivial (R ⧸ I)] :
    finrank (R ⧸ I) (L ⧸ I • (⊤ : Submodule R L)) = finrank K V := by
  have := Fintype.ofFinite ι
  have : Nontrivial R := RingHom.domain_nontrivial (Ideal.Quotient.mk I)
  subst hL
  let e : Basis ι R (span R (Set.range b)) :=
    Basis.span (b.linearIndependent.restrict_scalars (by simpa [Algebra.smul_def] using hRK))
  have : Module.Free R (span R (Set.range b)) := .of_basis e
  rw [← ((TensorProduct.quotTensorEquivQuotSMul (span R (Set.range b)) I).extendScalarsOfSurjective
      Ideal.Quotient.mk_surjective).finrank_eq,
    finrank_baseChange, finrank_eq_card_basis e, finrank_eq_card_basis b]

/-- The quotient by an ideal of finite index of a finitely generated submodule is finite. -/
theorem finite_quotient_smul_top {L : Submodule R V} (hL : L.FG) (I : Ideal R)
    [Finite (R ⧸ I)] : Finite (L ⧸ I • (⊤ : Submodule R L)) :=
  have : Module.Finite R L := Module.Finite.iff_fg.2 hL
  have : Module.Finite (R ⧸ I) (L ⧸ I • (⊤ : Submodule R L)) :=
    Module.Finite.of_restrictScalars_finite R _ _
  Module.finite_of_finite (R ⧸ I)

/-- A group that carries a submodule onto itself acts on its quotient by every ideal. -/
theorem exists_monoidHom_quotient_smul_top {G : Type*} [Group G] (ρ : G →* (V ≃ₗ[K] V))
    {L : Submodule R V} (hρ : ∀ g, ρ g '' (L : Set V) = L) (I : Ideal R) :
    ∃ ρ' : G →* ((L ⧸ I • (⊤ : Submodule R L)) ≃ₗ[R ⧸ I] (L ⧸ I • (⊤ : Submodule R L))),
      ∀ (g : G) (x y : L), ρ g (x : V) = (y : V) →
        ρ' g (Quotient.mk x) = Quotient.mk y := by
  have hmem : ∀ g, ∀ x ∈ L, ρ g x ∈ L := fun g x hx =>
    (hρ g).le (Set.mem_image_of_mem _ hx)
  let m : G →* Module.End R L :=
    { toFun := fun g => (((ρ g).toLinearMap.restrictScalars R).domRestrict L).codRestrict L
        fun x => hmem g x x.2
      map_one' := LinearMap.ext fun x => Subtype.ext (by simp)
      map_mul' := fun g g' => LinearMap.ext fun x => Subtype.ext (by simp; rfl) }
  let q : G →* Module.End (R ⧸ I) (L ⧸ I • (⊤ : Submodule R L)) :=
    { toFun := fun g => ((I • (⊤ : Submodule R L)).mapQ _ (m g)
        (smul_top_le_comap_smul_top I (m g))).extendScalarsOfSurjective Ideal.Quotient.mk_surjective
      map_one' := LinearMap.ext fun x => by
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        simp
      map_mul' := fun g g' => LinearMap.ext fun x => by
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        simp }
  refine ⟨(LinearMap.GeneralLinearGroup.generalLinearEquiv _ _).toMonoidHom.comp q.toHomUnits,
    fun g x y h => ?_⟩
  show Quotient.mk (m g x) = Quotient.mk y
  exact congrArg _ (Subtype.ext h)

end Submodule
