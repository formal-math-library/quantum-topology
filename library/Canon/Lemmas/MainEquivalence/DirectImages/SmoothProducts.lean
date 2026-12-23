import Canon.LanglandsStatement.SatakeFunctor.PuncturedDiscRing
import Canon.Lemmas.AlgebraicGeometry.ProperInduction
import Mathlib.AlgebraicGeometry.Group.Affine

/-!
# Products with smooth affine schemes

Products of smooth schemes, and of separated schemes of finite type, are so. A map to a product of
affine schemes is smooth if its homomorphism of algebras is smooth.

## Main results

* `SatakeTheory.MainEquivalence.smooth_tensor`: products of smooth schemes.
* `SatakeTheory.MainEquivalence.isSeparatedFiniteType_tensor`: products of separated schemes.
* `SatakeTheory.MainEquivalence.smooth_lift_testHom`: smooth maps to products.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory Opposite
open LanglandsStatement (testScheme testHom)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k]

/-- Products of smooth schemes. -/
theorem smooth_tensor (X Z : Over (Spec (CommRingCat.of k))) [Smooth X.hom] [Smooth Z.hom] :
    Smooth (X ⊗ Z).hom :=
  inferInstanceAs (Smooth (Limits.pullback.fst X.hom Z.hom ≫ X.hom))

/-- Smooth affine schemes. -/
theorem smooth_testScheme (R : CommAlgCat.{u} k) [Algebra.Smooth k R] : Smooth (testScheme R).hom :=
  HasRingHomProperty.Spec_iff.2 (RingHom.smooth_algebraMap.2 inferInstance)

/-- Smooth affine schemes are separated and of finite type. -/
theorem isSeparatedFiniteType_testScheme (R : CommAlgCat.{u} k) [Smooth (testScheme R).hom] :
    IsSeparatedFiniteType (testScheme R) :=
  ⟨inferInstanceAs (IsSeparated (Spec.map _)), inferInstance,
    inferInstanceAs (QuasiCompact (Spec.map _))⟩

/-- Products of separated schemes of finite type. -/
theorem isSeparatedFiniteType_tensor {X Z : Over (Spec (CommRingCat.of k))}
    (hX : IsSeparatedFiniteType X) (hZ : IsSeparatedFiniteType Z) :
    IsSeparatedFiniteType (X ⊗ Z) := by
  obtain ⟨_, _, _⟩ := hX
  obtain ⟨_, _, _⟩ := hZ
  exact ⟨inferInstanceAs (IsSeparated (Limits.pullback.fst X.hom Z.hom ≫ X.hom)),
    inferInstanceAs (LocallyOfFiniteType (Limits.pullback.fst X.hom Z.hom ≫ X.hom)),
    inferInstanceAs (QuasiCompact (Limits.pullback.fst X.hom Z.hom ≫ X.hom))⟩

/-- Maps to products of affine schemes. -/
theorem smooth_lift_testHom {B R E : CommAlgCat.{u} k} {ρ : B ⟶ E} {σ : R ⟶ E}
    (h : (Algebra.TensorProduct.productMap ρ.hom σ.hom).toRingHom.Smooth) :
    Smooth (lift (testHom ρ) (testHom σ)).left := by
  let F := algSpec (CommRingCat.of k)
  have := preservesLimitsOfSize_algSpec.{0, 0, u} (R := CommRingCat.of k)
  let g : B ⊗ R ⟶ E := CommAlgCat.ofHom (Algebra.TensorProduct.productMap ρ.hom σ.hom)
  have h₁ : lift (testHom ρ) (testHom σ) = F.map g.op ≫ prodComparison F (op B) (op R) := by
    ext1
    · rw [lift_fst, Category.assoc, prodComparison_fst, ← F.map_comp]
      refine congrArg F.map (Quiver.Hom.unop_inj (CommAlgCat.hom_ext ?_))
      exact (Algebra.TensorProduct.productMap_left ρ.hom σ.hom).symm
    · rw [lift_snd, Category.assoc, prodComparison_snd, ← F.map_comp]
      refine congrArg F.map (Quiver.Hom.unop_inj (CommAlgCat.hom_ext ?_))
      exact (Algebra.TensorProduct.productMap_right ρ.hom σ.hom).symm
  have h₂ : Smooth (F.map g.op).left := HasRingHomProperty.Spec_iff.2 h
  have h₃ : IsIso (prodComparison F (op B) (op R)).left :=
    inferInstanceAs (IsIso ((Over.forget _).map (prodComparison F (op B) (op R))))
  rw [h₁, Over.comp_left]
  infer_instance

end SatakeTheory.MainEquivalence

end
