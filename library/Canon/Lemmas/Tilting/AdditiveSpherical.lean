/-
Classes of finite-dimensional representations of the restricted quantum group as additive
spherical categories.
-/
import Canon.Tilting.Category
import Canon.TensorCat.AdditiveSpherical
import Canon.Lemmas.Hopf.FDRepDual
import Canon.Lemmas.Hopf.FDRepPivotal
import Canon.Lemmas.TensorCat.SplittingFamily
import Canon.Lemmas.Tilting.QuantumDimReal

/-!
# Categories of representations of the restricted quantum group: traces and scalars

Let `P` be a class of finite-dimensional representations of the restricted quantum group of a
Cartan datum of finite type, at a unit `ζ` of a field `k` of characteristic zero, that contains
the trivial representation, the tensor product of any two of its members and the dual of each
of its members, such as the class of tilting modules.  For the pivotal structure of `K_{2ρ}` on
the full subcategory on `P`:

* `QuantumGroup.RestrictedUq.leftTrace_eq_smul`, `rightTrace_eq_smul`: the left trace of an
  endomorphism `f` is the trace of `K_{-2ρ} ∘ f`, the right trace that of `K_{2ρ} ∘ f`;
* `QuantumGroup.RestrictedUq.scalarDim_eq_trace`: the dimension of an object is the trace of
  `K_{-2ρ}`;
* `QuantumGroup.RestrictedUq.isAdditiveSpherical_fullSubcategory`: if the subcategory is
  spherical, it is an additive spherical category over `k`: the endomorphisms of the unit are
  the scalars and the morphism spaces are finite-dimensional;
* `QuantumGroup.RestrictedUq.star_scalarDim`: over the complex numbers, at a root of unity, the
  dimensions of the objects of a spherical subcategory of representations of type 1 are real.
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

/-- The dimension of a representation in `P`, for the pivotal structure of `K_{2ρ}`, is the
trace of `K_{-2ρ}`. -/
theorem scalarDim_eq_trace (X : P.FullSubcategory) :
    PivotalCategoryB.scalarDim k X =
      LinearMap.trace k X.obj.V (X.obj.ρ (K (RootDatum.rootLattice C) k ζ (-C.twoRho))) := by
  rw [PivotalCategoryB.scalarDim, PivotalCategoryB.dim, leftTrace_eq_smul,
    TensorCat.endScalar_smul_id k (id_tensorUnit_fullSubcategory_ne_zero C ζ P)]
  exact congrArg _ (LinearMap.comp_id _)

/-- In a spherical class of representations the traces of `K_{2ρ} ∘ f` and of `K_{-2ρ} ∘ f`
agree for every endomorphism `f`. -/
theorem quantumTrace_K_twoRho_eq_of_isSpherical [IsSpherical P.FullSubcategory]
    {X : P.FullSubcategory} (f : X ⟶ X) :
    Hopf.quantumTraceB X.obj.ρ (K (RootDatum.rootLattice C) k ζ C.twoRho) f.hom.1 =
      Hopf.quantumTraceB X.obj.ρ (K (RootDatum.rootLattice C) k ζ (-C.twoRho)) f.hom.1 := by
  have h := IsSpherical.leftTrace_eq_rightTrace f
  rw [leftTrace_eq_smul, rightTrace_eq_smul] at h
  exact (TensorCat.smul_id_injective k (id_tensorUnit_fullSubcategory_ne_zero C ζ P) h).symm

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

namespace QuantumGroup.RestrictedUq

open CategoryTheory MonoidalCategory

variable {I : Type*} [Fintype I] (C : CartanDatum I) (ζ : ℂˣ)
  (P : ObjectProperty (Hopf.FDRep ℂ (RestrictedUq (RootDatum.rootLattice C) ℂ ζ)))
  [P.IsMonoidal] [Fact C.IsFiniteType] [Fact (∀ M, P M → P Mᘁ)]

/-- **Quantum dimensions at roots of unity are real.**  Over the complex numbers, at a root of
unity `ζ`, in a spherical class of finite-dimensional representations of type 1 of the
restricted quantum group, the dimension of every object is a real number: the trace of
`K_{-2ρ}` is the complex conjugate of the trace of `K_{2ρ}`, and the two traces agree. -/
theorem star_scalarDim [IsSpherical P.FullSubcategory] (hζ : IsOfFinOrder ζ)
    (hP : ∀ M, P M → IsTypeOne M.ρ) (X : P.FullSubcategory) :
    (starRingEnd ℂ) (PivotalCategoryB.scalarDim ℂ X) = PivotalCategoryB.scalarDim ℂ X := by
  rw [scalarDim_eq_trace, (hP _ X.property).star_trace_K hζ, neg_neg]
  have h := quantumTrace_K_twoRho_eq_of_isSpherical C ζ P (𝟙 X)
  exact (congrArg _ (LinearMap.comp_id _)).symm.trans (h.trans (congrArg _ (LinearMap.comp_id _)))

end QuantumGroup.RestrictedUq

namespace Tilting

open QuantumGroup CategoryTheory MonoidalCategory

variable {I : Type*} [Fintype I] (C : CartanDatum I) (ζ : ℂˣ) [Fact C.IsFiniteType]
  [Fact (∀ M, isTilting C ζ M → isTilting C ζ Mᘁ)] [(isTilting C ζ).IsMonoidal]
  [IsSpherical (isTilting C ζ).FullSubcategory]

/-- At a complex root of unity the dimension of every tilting module, for the pivotal structure
of `K_{2ρ}`, is a real number. -/
theorem star_scalarDim (hζ : IsOfFinOrder ζ) (T : (isTilting C ζ).FullSubcategory) :
    (starRingEnd ℂ) (PivotalCategoryB.scalarDim ℂ T) = PivotalCategoryB.scalarDim ℂ T :=
  RestrictedUq.star_scalarDim C ζ (isTilting C ζ) hζ (fun _ h => h.1) T

/-- The tilting modules, once they form a spherical category, form an additive spherical
category over the complex numbers. -/
theorem isAdditiveSpherical_isTilting :
    IsAdditiveSpherical ℂ (isTilting C ζ).FullSubcategory :=
  RestrictedUq.isAdditiveSpherical_fullSubcategory C ζ (isTilting C ζ)

end Tilting
