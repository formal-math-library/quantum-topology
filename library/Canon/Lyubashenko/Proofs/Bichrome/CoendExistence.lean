/-
Existence of the coend of a finite ribbon category with product, counit and twist.
-/
import Canon.Lyubashenko.Proofs.SurgeryAlgebra
import Canon.Lemmas.TensorCat.TwistIntegral
import Canon.TensorCat.ThreeModular

/-!
# The structure of the coend exists

A finite tensor category over an algebraically closed field with simple unit, a braiding and a
twist has a coend of `X ⊗ X∨` with a product, a counit and the automorphism of the twist.

## Main results

* `Lyubashenko.Bichrome.exists_coendStructure`: the existence clause of
  `Lyubashenko.renormalized_invariant`.
-/

open CategoryTheory MonoidalCategory

universe v

namespace Lyubashenko.Bichrome

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C]

/-- The coend of a finite braided tensor category exists, with product, counit and the
automorphism given by a twist. -/
theorem exists_coendStructure (hC : TensorCat.IsFiniteTensorCategory k C) (h1 : Simple (𝟙_ C))
    (θ : 𝟭 C ≅ 𝟭 C) :
    ∃ (F : C) (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F) (hF : TensorCat.IsDualCoend (𝟭 C) F i)
        (m : F ⊗ F ⟶ F) (ε : F ⟶ 𝟙_ C) (θF : F ≅ F),
      TensorCat.IsDualCoendMul (𝟭 C) hF m ∧ TensorCat.IsCoendCounit (𝟭 C) F i ε ∧
        ∀ X : C, i X ≫ θF.hom = ((θ.hom.app X : X ⟶ X) ▷ (ᘁX : C)) ≫ i X := by
  obtain ⟨F, i, w, hw⟩ := exists_isLeftCoendPairing hC h1
  have hF : TensorCat.IsDualCoend (𝟭 C) F i := hw.1
  obtain ⟨m, hm⟩ := hF.exists_isDualCoendMul
  obtain ⟨ε, hε⟩ := hF.exists_isCoendCounit
  obtain ⟨N, hN, -⟩ := hF.exists_twistAuto θ
  exact ⟨F, i, hF, m, ε, N, hm, hε, hN⟩

end Lyubashenko.Bichrome
