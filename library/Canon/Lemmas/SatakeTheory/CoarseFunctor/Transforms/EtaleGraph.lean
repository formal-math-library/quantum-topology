import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

/-!
# Graphs of open sets where a proper map is étale

Let a proper map of schemes over a field be étale on an open set.  In its base change to this set
the graph of the inclusion is open and closed.

## Main results

* `SatakeTheory.Transforms.isClosedImmersion_graph`
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace SatakeTheory.Transforms

variable {k : Type u} [Field k] {S T U Q : Over (Spec (.of k))} {p : S ⟶ T} {j : U ⟶ S}
  {a : Q ⟶ U} {b : Q ⟶ S} {δ : U ⟶ Q}

/-- **The graph is open and closed**, in a separated scheme of finite type. -/
theorem isClosedImmersion_graph (h : IsPullback a b (j ≫ p) p) [IsProper p.left]
    [IsOpenImmersion j.left] (hp : Etale (j.left ≫ p.left)) [IsSeparated T.hom]
    [LocallyOfFiniteType T.hom] [QuasiCompact T.hom] (h₁ : δ ≫ a = 𝟙 U) (h₂ : δ ≫ b = j) :
    IsClosedImmersion δ.left ∧ IsOpen (Set.range δ.left) ∧ IsSeparated Q.hom ∧
      LocallyOfFiniteType Q.hom ∧ QuasiCompact Q.hom := by
  have sq : IsPullback a.left b.left (j.left ≫ p.left) p.left := h.map (Over.forget _)
  have ha : IsProper a.left := MorphismProperty.of_isPullback sq.flip inferInstance
  have hb : Etale b.left := MorphismProperty.of_isPullback sq inferInstance
  have hδ₁ : IsClosedImmersion (δ.left ≫ a.left) := by
    rw [← Over.comp_left, h₁, Over.id_left]
    infer_instance
  have hδ₂ : Etale (δ.left ≫ b.left) := by
    rw [← Over.comp_left, h₂]
    infer_instance
  have hδ : Etale δ.left := Etale.of_comp _ b.left
  have hS : S.hom = p.left ≫ T.hom := (Over.w p).symm
  have hQ : Q.hom = a.left ≫ j.left ≫ p.left ≫ T.hom := by simp
  have : LocallyOfFiniteType S.hom := hS ▸ inferInstance
  have : IsLocallyNoetherian S.left := LocallyOfFiniteType.isLocallyNoetherian S.hom
  refine ⟨IsClosedImmersion.of_comp _ a.left, δ.left.isOpenMap.isOpen_range, ?_, ?_, ?_⟩ <;>
  · rw [hQ]
    infer_instance

end SatakeTheory.Transforms
