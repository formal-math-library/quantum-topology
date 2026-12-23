import Canon.Other.Proofs.Category.Fusion.Basic
import Canon.Other.Proofs.Category.Fusion.VecG

/-!
# Twisted graded vector spaces as a pointed fusion category

Over a field, `Vec_G^ω` is a pointed fusion category when the group `G` is finite.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace Canon.VecG

variable {k : Type v} [Field k] {G : Type u} [Group G] (ω : ThreeCocycle G kˣ)

/-- Over a field, `Vec_G^ω` for a finite group `G` is a fusion category. -/
instance instIsFusionCategory [Finite G] : IsFusionCategory k (VecG ω) where
  isSemisimpleObject := (GradedVect.isSemisimpleCategory (k := k) (ι := G)).isSemisimpleObject
  finiteDimensional_hom X Y := GradedVect.finite_hom X Y
  finite_simpleClass :=
    Finite.of_surjective (GradedVect.simpleClassSingle (k := k) (ι := G))
      GradedVect.bijective_simpleClassSingle.2
  finrank_end_unit := (GradedVect.isSplittingFamily_single (k := k)).finrank_end_eq_one (1 : G)

/-- Each `δ_g` is invertible, so `Vec_G^ω` is pointed. -/
theorem isPointed : IsPointed (VecG ω) := fun X hX => by
  obtain ⟨g, ⟨e⟩⟩ :=
    @IsSplittingFamily.exists_iso_of_simple k _ (GradedVect k G) _ _ _ _ _
      GradedVect.isSplittingFamily_single X hX
  have e' : X ≅ δ ω g := e
  refine ⟨δ ω g⁻¹, ⟨?_⟩, ⟨?_⟩⟩
  · exact whiskerRightIso e' _ ≪≫ tensorδIso ω g g⁻¹ ≪≫
      eqToIso (congrArg (δ ω) (mul_inv_cancel g))
  · exact whiskerLeftIso _ e' ≪≫ tensorδIso ω g⁻¹ g ≪≫
      eqToIso (congrArg (δ ω) (inv_mul_cancel g))

end Canon.VecG
