/-
Equivalence of braided G-crossed categories is symmetric and transitive.
-/
import Canon.TensorCat.GCrossed
import Canon.Lemmas.TensorCat.Gauging.CrossedFunctor

/-!
# Equivalence of braided G-crossed categories is symmetric and transitive

* `TensorCat.BraidedGCrossed.isEquivalent_trans`: equivalences compose.
* `TensorCat.BraidedGCrossed.isEquivalent_symm`: the inverse of an equivalence of braided
  `G`-crossed categories is one.

The data of the composite and of the inverse are those of
`Canon.Lemmas.TensorCat.Gauging.CrossedFunctor`.
-/

namespace TensorCat

namespace BraidedGCrossed

open CategoryTheory MonoidalCategory

universe w w' v v' v'' u u' u''

variable {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  {E : Type u''} [Category.{v''} E] [Preadditive E] [Linear k E] [MonoidalCategory E]

/-- Equivalence of braided `G`-crossed categories is transitive. -/
theorem isEquivalent_trans {S : BraidedGCrossed k G C} {S' : BraidedGCrossed k G D}
    {S'' : BraidedGCrossed k G E} (h : S.IsEquivalent S') (h' : S'.IsEquivalent S'') :
    S.IsEquivalent S'' := by
  obtain ⟨F, hFm, hF, η, hT, hE, hη, hγ, hc⟩ := h
  obtain ⟨F', hFm', hF', η', hT', hE', hη', hγ', hc'⟩ := h'
  have := hT.additive
  have := hT'.additive
  have := hT.linear
  have := hT'.linear
  have := hη
  have := hη'
  exact ⟨F ⋙ F', inferInstance, fun g X hX => hF' g _ (hF g X hX),
    Equivariant.compComparison η η', IsTensorFunctor.of_isEquivalence (F ⋙ F'), inferInstance,
    fun g => inferInstance, Equivariant.CompatibleWithγ.comp hγ hγ', comp_map_braiding hc hc'⟩

/-- Equivalence of braided `G`-crossed categories is symmetric. -/
theorem isEquivalent_symm {S : BraidedGCrossed k G C} {S' : BraidedGCrossed k G D}
    (h : S.IsEquivalent S') : S'.IsEquivalent S := by
  obtain ⟨F, hFm, hF, η, hT, hE, hη, hγ, hc⟩ := h
  obtain ⟨e, rfl⟩ : ∃ e : C ≌ D, e.functor = F := ⟨F.asEquivalence, rfl⟩
  have := hT.additive
  have := hT.linear
  let _ := e.inverseMonoidal
  have := isMonoidal_inverseMonoidal e
  have := hη
  exact ⟨e.inverse, inferInstance, component_inverse_obj hF,
    Equivariant.inverseComparison e η, IsTensorFunctor.of_isEquivalence e.inverse,
    inferInstance, fun g => inferInstance, Equivariant.CompatibleWithγ.inverse hγ,
    inverse_map_braiding η hF (component_inverse_obj hF) hc⟩

end BraidedGCrossed

end TensorCat
