/-
Non-degeneracy and factorizability read off the Müger centre.
-/
import Canon.Lemmas.TensorCat.Shimizu.DualTranslation
import Canon.Lemmas.TensorCat.Shimizu.Nondegenerate

/-!
# Non-degeneracy and factorizability read off the Müger centre

For a braided finite tensor category with simple unit over an algebraically closed field the
Müger centre decides each of the conditions, which is the practical way to settle examples.

* `TensorCat.isNondegeneratePairing_iff_hasTrivialMugerCenter`
* `TensorCat.isFactorizable_iff_hasTrivialMugerCenter`
-/

open CategoryTheory MonoidalCategory

universe v

namespace TensorCat

variable {k : Type v} [Field k] [IsAlgClosed k]
variable {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C] [IsFiniteAbelian k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RigidCategory C] [Simple (𝟙_ C)]

include k in
/-- The pairing of the coend is non-degenerate exactly when the Müger centre is trivial. -/
theorem isNondegeneratePairing_iff_hasTrivialMugerCenter {F : C}
    {i : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} {ω : F ⊗ F ⟶ 𝟙_ C} (hω : IsRightCoendPairing F i ω) :
    IsNondegeneratePairing ω ↔ HasTrivialMugerCenter C := by
  obtain ⟨hF, hl⟩ := (isRightCoendPairing_iff_isLeftCoendPairing hω.1 ω).1 hω
  refine ⟨fun h => hasTrivialMugerCenter_of_injective_pairing (k := k) hF hl
    (isWeaklyFactorizablePairing_of_isNondegeneratePairing h).1, fun h => ?_⟩
  obtain ⟨P, _, _, _, T, G, hG⟩ :=
    exists_isFactorizationFunctor (k := k) (C := C) ⟨inferInstance⟩
  exact hG.isNondegeneratePairing_of_hasTrivialMugerCenter h hF hl

/-- A category is factorizable exactly when its Müger centre is trivial. -/
theorem isFactorizable_iff_hasTrivialMugerCenter :
    IsFactorizable k C ↔ HasTrivialMugerCenter C := by
  obtain ⟨P, _, _, _, T, G, hG⟩ :=
    exists_isFactorizationFunctor (k := k) (C := C) ⟨inferInstance⟩
  rw [hG.isFactorizable_iff ⟨inferInstance⟩]
  refine ⟨fun h => hG.hasTrivialMugerCenter_of_full fun e => ?_, fun h => ?_⟩
  · obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := C)
    subst ha
    have : Module.Finite k (𝟙_ C ⟶ 𝟙_ C) := IsLocallyFinite.finite_hom _ _
    exact (endomorphism_simple_eq_smul_id k e).imp fun c h => h.symm
  obtain ⟨P', _, _, _, T', -, hT'⟩ := IsFiniteAbelian.exists_isDeligneTensorProduct k C C
  obtain ⟨M, hM, -, -, ⟨ψ⟩⟩ := hT'.exists_multiplication ⟨inferInstance⟩
  obtain ⟨A, ev, j, -, -, -, hA⟩ := exists_coend_on_deligneSquare hT' hM ψ
  obtain ⟨ω, hω, -⟩ := existsUnique_isLeftCoendPairing hA
  exact hG.isEquivalence_of_isNondegeneratePairing hA hω.2
    (hG.isNondegeneratePairing_of_hasTrivialMugerCenter h hA hω.2)

end TensorCat
