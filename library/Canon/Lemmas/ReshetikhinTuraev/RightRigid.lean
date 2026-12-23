import Canon.Lemmas.TensorCat.SMatrixRightRigid
import Canon.ReshetikhinTuraev.Invariant

/-!
# The Reshetikhin–Turaev invariant and the choice of duals

The invariant is defined with chosen right duals.  It does not depend on them: the trace of a
twist is the same for all choices, hence so are modularity, the dimension and the values of
braid words.

## Main results

* `TensorCat.isModular_iff_of_rightRigid`
* `ReshetikhinTuraev.braidClosureValue_eq_of_rightRigid`
* `ReshetikhinTuraev.isInvariant_iff_of_rightRigid`
-/

open CategoryTheory MonoidalCategory Limits
open scoped Manifold

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  (k : Type w) [Field k] [Preadditive C] [Linear k C]

namespace TensorCat

/-- Being modular does not depend on the choice of the duals. -/
theorem isModular_iff_of_rightRigid (r₁ r₂ : RightRigidCategory C) (θ : 𝟭 C ≅ 𝟭 C) :
    @IsModular k _ C _ _ _ _ _ r₁ θ ↔ @IsModular k _ C _ _ _ _ _ r₂ θ := by
  unfold IsModular
  rw [isPremodular_iff_of_rightRigid k r₁ r₂ θ, sMatrix_eq_of_rightRigid k r₁ r₂ θ]

end TensorCat

namespace ReshetikhinTuraev

/-- The value of a braid word does not depend on the choice of the duals. -/
theorem braidClosureValue_eq_of_rightRigid (r₁ r₂ : RightRigidCategory C) (θ : 𝟭 C ≅ 𝟭 C)
    [Fintype (TensorCat.SimpleClass C)] [HasBiproduct fun a : TensorCat.SimpleClass C => a.out]
    (D : k) {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    @braidClosureValue k _ C _ _ _ r₁ _ _ θ _ _ D n w =
      @braidClosureValue k _ C _ _ _ r₂ _ _ θ _ _ D n w := by
  unfold braidClosureValue braidClosureValue.ofFamily braidClosureValue.gaussSumInv
    braidClosureValue.kirbySum braidClosureValue.colouredTrace
  simp only [TensorCat.ribbonScalarDim_eq_of_rightRigid k r₁ r₂,
    TensorCat.ribbonTrace_eq_of_rightRigid r₁ r₂]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] (o : Manifold.Orientation I M)

/-- The Reshetikhin–Turaev invariant does not depend on the choice of the duals. -/
theorem isInvariant_iff_of_rightRigid (r₁ r₂ : RightRigidCategory C) (θ : 𝟭 C ≅ 𝟭 C) (D z : k) :
    @IsInvariant k _ C _ _ _ r₁ _ _ _ _ _ _ _ _ θ D M _ _ _ o z ↔
      @IsInvariant k _ C _ _ _ r₂ _ _ _ _ _ _ _ _ θ D M _ _ _ o z := by
  unfold IsInvariant IsInvariant.IsSurgeryValue
  simp only [TensorCat.isModular_iff_of_rightRigid k r₁ r₂ θ,
    TensorCat.premodularDim_eq_of_rightRigid k r₁ r₂ θ, braidClosureValue_eq_of_rightRigid k r₁ r₂]

end ReshetikhinTuraev
