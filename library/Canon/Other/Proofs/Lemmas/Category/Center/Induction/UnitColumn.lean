import Canon.Other.Proofs.Lemmas.Category.FSIndicator.IndicatorField
import Canon.Other.Proofs.Lemmas.Category.Modular.BraidedImage
import Canon.Other.Proofs.Lemmas.Category.Modular.CharacterSymmetry

/-!
# The multiplicities of the unit as a column of the double braidings of the centre

For a spherical fusion category the multiplicities of the unit in the underlying objects of the
simple objects of the centre are an eigenvector of the matrix of the double braidings, with the
dimension of the category as eigenvalue.
-/

open CategoryTheory MonoidalCategory Module

namespace Canon.DrinfeldCenter

universe w v u

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [IsFusionCategory k C]

/-- The morphisms to the unit are as many as the multiplicity of the unit class. -/
theorem finrank_hom_unit_eq_multiplicity (A : C) :
    finrank k (A ⟶ 𝟙_ C) = multiplicity k A (unitClass k C) := by
  have := IsMultifusionCategory.toIsSemisimpleCategory k (C := C)
  rw [multiplicity_eq_finrank_hom, GrothendieckRing.finrank_hom_comm k A]
  exact (Linear.homCongr k (nonempty_unitClass_iso (k := k)).some.symm (Iso.refl A)).finrank_eq

variable [PivotalCategory C] [IsSpherical C] [IsFusionCategory k (DrinfeldCenter C)]

/-- The double braidings with a simple object of the centre, weighted by the multiplicities of the
unit, sum to the dimension of the category times the multiplicity of the unit in it. -/
theorem sum_multiplicity_unit_mul_hopfLinkScalar [Finite (SimpleClass (DrinfeldCenter C))]
    (Y : SimpleClass (DrinfeldCenter C)) :
    ∑ W : SimpleClass (DrinfeldCenter C),
        (multiplicity k W.rep.1 (unitClass k C) : k) * hopfLinkScalar k W.rep Y.rep =
      globalDim k C * multiplicity k Y.rep.1 (unitClass k C) := by
  have htr : ∀ W : DrinfeldCenter C, LinearMap.trace k _ (rotationPow k W (𝟙_ C) 0 (0 : ℤ)) =
      (multiplicity k W.1 (unitClass k C) : k) := fun W => by
    change LinearMap.trace k (W.1 ⟶ 𝟙_ C) 1 = _
    rw [LinearMap.trace_one, finrank_hom_unit_eq_multiplicity]
  have h := FSRotation.sum_trace_rotationPow_mul_hopfLinkScalar (k := k) (𝟙_ C) 0 0 Y
  simp only [Nat.cast_zero, neg_zero, htr] at h
  rw [h]
  obtain ⟨a⟩ := (GrothendieckRing.dualClass_eq_iff k Y _).1 rfl
  have := IsMultifusionCategory.toIsSemisimpleCategory k (C := C)
  let a' : (GrothendieckRing.dualClass k Y).rep.1 ≅ (Y.rep.1ᘁ : C) := (forget C).mapIso a.symm
  rw [multiplicity_congr k a',
    GrothendieckRing.multiplicity_of_exactPairing k Y.rep.1, dualClass_unitClass_eq]

omit [PivotalCategory C] [IsSpherical C] [IsAlgClosed k] in
/-- The multiplicities in the underlying object are those in the simple classes of the centre,
counted with their multiplicities. -/
theorem multiplicity_fst_eq_sum [Fintype (SimpleClass (DrinfeldCenter C))] (A : DrinfeldCenter C)
    (s : SimpleClass C) :
    multiplicity k A.1 s = ∑ z : SimpleClass (DrinfeldCenter C),
      multiplicity k A z * multiplicity k z.rep.1 s := by
  have := IsMultifusionCategory.toIsSemisimpleCategory k (C := C)
  have := IsMultifusionCategory.toIsSemisimpleCategory k (C := DrinfeldCenter C)
  have : (forget C).Additive := ⟨fun {_ _ _ _} => rfl⟩
  exact multiplicity_map (k := k) (forget C) A s

end Canon.DrinfeldCenter
