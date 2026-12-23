/-
Properties of extension of scalars to the category at generic parameter.
-/
import Canon.Lemmas.StandardForms.SkeinBaseChange.Algebra.Braiding
import Canon.Lemmas.StandardForms.SkeinBaseChange.Algebra.LatticeIso
import Canon.Lemmas.StandardForms.SkeinBaseChange.Proofs.Forward.NaturalMap
import Canon.StandardForms.SkeinBaseChange.BaseChange
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Extension of scalars to the category at generic `q`

Extension of scalars from `Rep_q^fd(G)` over `ℤ[T, T⁻¹]` to the category at generic `q` is a
braided, additive, semilinear and faithful functor that keeps the twist; morphisms between
extended objects have denominators, and every object is isomorphic to an extended one.  So the
natural map of skein modules exists.

## Main results

* `StandardForms.SkeinBaseChange.exists_smul_eq_genericExtension_map`: denominators.
* `StandardForms.SkeinBaseChange.exists_genericExtension_iso`: every object comes from one over
  `ℤ[T, T⁻¹]`.
* `StandardForms.SkeinBaseChange.exists_isGenericBaseChange`: the natural map exists.
-/

open CategoryTheory MonoidalCategory QuantumGroup TensorProduct
open scoped LaurentPolynomial Manifold ContDiff

noncomputable section

namespace StandardForms.SkeinBaseChange

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℤ[T;T⁻¹]ˣ}
  (D : RibbonDatum G ℤ[T;T⁻¹] q) (hD : (D.qRoot : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1)

/-- Extension of scalars to the category at generic `q` is braided. -/
instance genericExtensionBraided : (genericExtension D hD).Braided where
  toMonoidal := genericExtensionMonoidal D hD
  braided := genericExtension_braided D hD

/-- Extension of scalars to the category at generic `q` is additive. -/
instance : (genericExtension D hD).Additive where
  map_add {_ _ f g} := ObjectProperty.hom_ext _
    (LusztigRep.hom_ext (LinearMap.baseChange_add f.hom.1 g.hom.1))

/-- Extension of scalars to the category at generic `q` is faithful. -/
instance : (genericExtension D hD).Faithful where
  map_injective h := extendScalars_map_injective h

/-- Extension of scalars to the category at generic `q` multiplies by the image of the scalar. -/
theorem genericExtension_map_smul {X Y : (D.laurentRibbon hD).Obj} (a : ℤ[T;T⁻¹]) (f : X ⟶ Y) :
    (genericExtension D hD).map (a • f) =
      algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) a • (genericExtension D hD).map f :=
  extendScalars_map_smul a f

/-- A morphism between extended objects becomes an extended morphism after multiplication by a
nonzero Laurent polynomial. -/
theorem exists_smul_eq_genericExtension_map {X Y : (D.laurentRibbon hD).Obj}
    (g : (genericExtension D hD).obj X ⟶ (genericExtension D hD).obj Y) :
    ∃ c : ℤ[T;T⁻¹], c ≠ 0 ∧ ∃ f : X ⟶ Y,
      algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) c • g = (genericExtension D hD).map f :=
  exists_smul_eq_extendScalars_map g

/-- Every object of the category at generic `q` is isomorphic to an extended one. -/
theorem exists_genericExtension_iso (Y : (genericRibbon D hD).Obj) :
    ∃ X : (D.laurentRibbon hD).Obj, Nonempty ((genericExtension D hD).obj X ≅ Y) :=
  exists_extendScalars_iso Y

/-- **The natural map of skein modules exists.** -/
theorem exists_isGenericBaseChange {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold J ∞ M]
    (o : Manifold.Orientation J M) :
    ∃ φ : FractionRing ℤ[T;T⁻¹] ⊗[ℤ[T;T⁻¹]]
        RibbonSkein.skeinModule ℤ[T;T⁻¹] (D.laurentRibbon hD).twist o →ₗ[FractionRing ℤ[T;T⁻¹]]
      RibbonSkein.skeinModule (FractionRing ℤ[T;T⁻¹]) (genericRibbon D hD).twist o,
      IsGenericBaseChange D hD φ :=
  have := FiniteDimensional.complete ℝ E
  exists_isInducedMap (genericExtension D hD) (genericRibbon D hD).isRibbon
    (genericExtension_twist D hD) (genericExtension_map_smul D hD)

end StandardForms.SkeinBaseChange

end
