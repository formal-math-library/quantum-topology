/-
Spherical classes of representations.
-/
import Canon.Lemmas.Hopf.FDRepPivotal
import Canon.Lemmas.TensorCat.SplittingFamily
import Canon.TensorCat.AdditiveSpherical
import Canon.Tilting.Category

/-!
# Spherical classes of representations

A spherical class of finite-dimensional representations is an additive spherical category, with
traces given by `K_{2ρ}`.

## Main results

* `QuantumGroup.RestrictedUq.leftTrace_eq_smul`, `rightTrace_eq_smul`: the left trace of an
  endomorphism `f` is the trace of `K_{-2ρ} ∘ f`, the right trace that of `K_{2ρ} ∘ f`;
* `QuantumGroup.RestrictedUq.isAdditiveSpherical_fullSubcategory`: if the subcategory is
  spherical, it is an additive spherical category over `k`: the endomorphisms of the unit are
  the scalars and the morphism spaces are finite-dimensional;
-/

universe u

namespace QuantumGroup.RestrictedUq

open CategoryTheory MonoidalCategory

variable {I : Type*} [Fintype I] (C : CartanDatum I) {k : Type u} [Field k] [Algebra ℚ k]
  (ζ : kˣ)
  (P : ObjectProperty (Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)))
  [P.IsMonoidal] [Fact C.IsFiniteType] [Fact (∀ M, P M → P Mᘁ)]

/-- The left trace of an endomorphism `f` of a representation in `P`, for the pivotal
structure of `K_{2ρ}`, is the trace of `K_{-2ρ} ∘ f`. -/
theorem leftTrace_eq_smul {X : P.FullSubcategory} (f : X ⟶ X) :
    PivotalCategoryB.leftTrace f =
      Hopf.quantumTraceB X.obj.ρ (K (RootDatum.rootLattice C) k ζ (-C.twoRho)) f.hom.1 •
        𝟙 (𝟙_ P.FullSubcategory) := by
  apply ObjectProperty.hom_ext
  have h := Hopf.FDRep.leftTrace_eq (isPivotalElem_K_twoRho C ζ Fact.out) f.hom
  rw [antipode_K] at h
  exact h

/-- The right trace of an endomorphism `f` of a representation in `P`, for the pivotal
structure of `K_{2ρ}`, is the trace of `K_{2ρ} ∘ f`. -/
theorem rightTrace_eq_smul {X : P.FullSubcategory} (f : X ⟶ X) :
    PivotalCategoryB.rightTrace f =
      Hopf.quantumTraceB X.obj.ρ (K (RootDatum.rootLattice C) k ζ C.twoRho) f.hom.1 •
        𝟙 (𝟙_ P.FullSubcategory) := by
  apply ObjectProperty.hom_ext
  exact Hopf.FDRep.rightTrace_eq (isPivotalElem_K_twoRho C ζ Fact.out) f.hom

omit [Fintype I] [Fact C.IsFiniteType] [Fact (∀ M, P M → P Mᘁ)] in
/-- The identity of the unit object of the full subcategory on `P` is not zero. -/
theorem id_tensorUnit_fullSubcategory_ne_zero : 𝟙 (𝟙_ P.FullSubcategory) ≠ 0 := fun h =>
  Hopf.FDRep.id_unit_ne_zero (congrArg (fun f => f.hom) h)

/-- A spherical class of finite-dimensional representations of the restricted quantum group,
closed under tensor products and duals, is an additive spherical category over the ground
field: the endomorphisms of the trivial representation are the scalars, and the spaces of
homomorphisms are finite-dimensional. -/
theorem isAdditiveSpherical_fullSubcategory [IsSpherical P.FullSubcategory] :
    IsAdditiveSpherical k P.FullSubcategory where
  algebraMap_bijective :=
    bijective_algebraMap_end_of_forall_exists_smul (id_tensorUnit_fullSubcategory_ne_zero C ζ P)
      fun f => ⟨f.hom.1 (1 : k), ObjectProperty.hom_ext _ (Hopf.FDRep.unit_end_val f.hom).symm⟩
  finite_hom X Y :=
    Module.Finite.of_surjective
      ({ toFun := ObjectProperty.homMk
         map_add' := fun _ _ => rfl
         map_smul' := fun _ _ => rfl } : (X.obj ⟶ Y.obj) →ₗ[k] (X ⟶ Y))
      fun f => ⟨f.hom, rfl⟩

end QuantumGroup.RestrictedUq
