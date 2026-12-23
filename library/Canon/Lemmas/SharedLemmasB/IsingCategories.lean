import Canon.Lemmas.Checks.TensorCat.TrivialMugerCenter
import Canon.Lemmas.TensorCat.IsingBraiding
import Canon.Lemmas.TensorCat.ModularityCriterion
import Canon.TensorCat.IsingModular

/-!
# Ising braided categories are Ising modular categories

An Ising braided category over an algebraically closed field of characteristic zero has trivial
Müger centre, and the dimension of a pre-modular category is not zero.  So a ribbon structure on an
Ising braided category makes it a modular category.

## Main results

* `SharedLemmasB.IsingCategories.isIsingModular_iff`: the Ising modular categories are the Ising
  braided categories with a ribbon structure.
-/

open CategoryTheory MonoidalCategory TensorCat

universe w v u

namespace SharedLemmasB.IsingCategories

/-- **Ising braided categories are modular.**  In characteristic zero a braided fusion category with
an automorphism `θ` of its identity functor is an Ising modular category exactly when it is an Ising
braided category and `θ` is a ribbon structure. -/
theorem isIsingModular_iff (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C]
    [RightRigidCategory C] [IsFusion k C] (θ : 𝟭 C ≅ 𝟭 C) :
    IsIsingModular k θ ↔ IsIsingBraided k C ∧ IsRibbon θ := by
  refine ⟨fun ⟨h, _, h'⟩ => ⟨h', h.1.2⟩, fun ⟨h, hθ⟩ => ⟨?_, inferInstance, h⟩⟩
  have hC : IsPremodular k θ := ⟨inferInstance, hθ⟩
  exact (isModular_iff_premodularDim_ne_zero_and_hasTrivialMugerCenter k θ hC fun X _ =>
    IsLocallyFinite.bijective_algebraMap_end k X).2
      ⟨Checks.premodularDim_ne_zero k hC, h.hasTrivialMugerCenter⟩

end SharedLemmasB.IsingCategories
