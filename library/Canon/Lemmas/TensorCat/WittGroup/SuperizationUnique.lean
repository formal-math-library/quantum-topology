/-
The superization of a braided category is unique.
-/
import Canon.Lemmas.FurtherTheorems.SymmetricCentre.ProductUnique
import Canon.Lemmas.TensorCat.Condensation.Transport
import Canon.Lemmas.TensorCat.KongZheng.FullyFaithful.Comparison
import Canon.TensorCat.SuperWittGroup

/-!
# The superization is unique

The superizations of a braided category are the braided categories with a functor from the super
vector spaces that are equivalent to one of them, compatibly with these functors.

## Main results

* `TensorCat.IsSuperization.iff_exists_equivalence`.
-/

open CategoryTheory MonoidalCategory

universe v u u₁ u₂

namespace TensorCat

variable {k : Type v} [Field k] {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] {P : Type u} [Category.{v} P] [Preadditive P]
  [Linear k P] [MonoidalCategory P] [MonoidalPreadditive P] [BraidedCategory P]
  {P' : Type u₂} [Category.{v} P'] [Preadditive P'] [Linear k P'] [MonoidalCategory P']
  [MonoidalPreadditive P'] [BraidedCategory P'] {e : (SuperVec k).1 ⥤ P}
  {e' : (SuperVec k).1 ⥤ P'}

/-- **The superization is unique**: another braided category over the super vector spaces is a
superization of the same category exactly when it is braided equivalent to the first one over the
super vector spaces. -/
theorem IsSuperization.iff_exists_equivalence (h : IsSuperization k C e) :
    IsSuperization k C e' ↔ ∃ (G : P ⥤ P') (_ : G.Braided),
      G.IsEquivalence ∧ G.Additive ∧ G.Linear k ∧ Nonempty (e ⋙ G ≅ e') := by
  obtain ⟨T, _, hT, hb, ⟨i⟩⟩ := h
  constructor
  · rintro ⟨T', _, hT', hb', ⟨i'⟩⟩
    obtain ⟨G, hG, j, hGe, hGa, hGl, -⟩ := hT.exists_monoidal_equivalence hb hT' hb'
    exact ⟨G, hG, hGe, hGa, hGl, ⟨Functor.isoWhiskerRight i G ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ j ≪≫ i'.symm⟩⟩
  · rintro ⟨G, _, _, _, _, ⟨j⟩⟩
    exact ⟨T ⋙ G, inferInstance, hT.comp_isEquivalence G,
      FurtherTheorems.SymmetricCentre.isProdBraided_comp_braided hb G,
      ⟨j.symm ≪≫ Functor.isoWhiskerRight i G ≪≫ Functor.associator _ _ _⟩⟩

end TensorCat
