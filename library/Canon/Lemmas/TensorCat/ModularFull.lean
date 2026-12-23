/-
Braided functors out of modular categories.
-/
import Canon.Lemmas.TensorCat.ModularityCriterion
import Canon.Lemmas.TensorCat.WittGroup.FullyFaithful

/-!
# Braided functors out of modular categories

* `TensorCat.IsModular.full_of_braided`: a braided linear functor between modular categories is
  fully faithful, since the source has trivial Müger centre (Drinfeld, Gelaki, Nikshych and
  Ostrik, Corollary 3.26).
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w v v' u u'

/-- A braided linear functor between modular categories over an algebraically closed field of
characteristic zero is fully faithful. -/
theorem IsModular.full_of_braided {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
    {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    [BraidedCategory D] [RightRigidCategory D] {θ' : 𝟭 D ≅ 𝟭 D}
    (hθ : IsModular k θ) (hθ' : IsModular k θ') (F : C ⥤ D) [F.Braided] [F.Additive]
    [F.Linear k] : F.Full ∧ F.Faithful := by
  have := hθ.1.1
  have := hθ'.1.1
  have hC : HasTrivialMugerCenter C :=
    ((isModular_iff_premodularDim_ne_zero_and_hasTrivialMugerCenter k θ hθ.1 fun X _ =>
      IsLocallyFinite.bijective_algebraMap_end k X).1 hθ).2
  have hunit : Simple (𝟙_ D) := simple_unit_of_isSemisimple k
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := D)
  refine ⟨full_of_hasTrivialMugerCenter k F hC (IsFusion.unit_end (k := k) (C := D)).2,
    faithful_of_monoidal k F ?_⟩
  exact id_nonzero _

end TensorCat
