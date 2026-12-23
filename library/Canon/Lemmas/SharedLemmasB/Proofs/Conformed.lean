/-
3-conformed categories in the library's two forms.
-/
import Canon.Bridge.Proofs.TensorCat.Ribbon
import Canon.Lemmas.TensorCat.SplittingFamily

/-!
# 3-conformed categories

`TensorCat.IsThreeConformed` is a condition on a ribbon structure, `Canon.IsThreeConformed` one on
a ribbon fusion category.  For the category of a ribbon structure the first is the second together
with the condition that the structure is that of a pre-modular category.

## Main results

* `SharedLemmasB.isThreeConformed_iff`: the two notions agree for pre-modular categories.
-/

universe w v u

open CategoryTheory MonoidalCategory TensorCat

namespace SharedLemmasB

/-- **The two notions of a 3-conformed category agree** for pre-modular categories. -/
theorem isThreeConformed_iff (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [RigidCategory C] [BraidedCategory C] [Canon.IsFusionCategory k C]
    [Finite (Canon.SimpleClass C)] [∀ s : Canon.SimpleClass C, Canon.HasScalarEnd_o k s.rep]
    {θ : 𝟭 C ≅ 𝟭 C} (h : IsRibbon θ) (hP : IsPremodular k θ) :
    letI := toOtherRibbonCategory θ h
    IsThreeConformed k θ ↔ Canon.IsThreeConformed k C := by
  have : Fact (∀ X : C, Simple X → IsSimpleObject k X) := ⟨fun X _ => by
    obtain ⟨s, hs⟩ := otherSimpleClassEquiv.surjective (SimpleClass.mk X)
    obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso X
    rw [← hs, out_otherSimpleClassEquiv] at e
    refine bijective_algebraMap_end_of_iso ?_ e
    rw [show ⇑(algebraMap k (End s.rep)) = fun c : k => c • 𝟙 s.rep from
      funext fun c => algebraMap_end_apply s.rep c]
    exact Canon.HasScalarEnd_o.bijective_smul_id⟩
  rw [Canon.IsThreeConformed, otherGaussSum_eq k h hP, otherGaussSumInv_eq k h hP]
  refine ⟨fun h => ⟨h.2 1, h.2 (-1)⟩, fun h => ⟨hP, fun ε => ?_⟩⟩
  rcases Int.units_eq_one_or ε with rfl | rfl
  exacts [h.1, h.2]

end SharedLemmasB
