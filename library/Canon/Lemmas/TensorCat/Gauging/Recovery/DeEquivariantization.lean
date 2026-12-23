/-
The central functor of an embedding of the representations.
-/
import Canon.Lemmas.TensorCat.Gauging.CentralOfBraided
import Canon.TensorCat.Gauging.EquivariantBraiding
import Canon.TensorCat.Gauging.RepEmbedding

/-!
# The central functor of an embedding of the representations

The central functor of a braided functor `V ↦ V ⊗ 𝟙` from the representations of `G` to an
equivariantization is a functor `V ↦ V ⊗ 𝟙` through the same maps.
-/

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal

universe v u w

namespace TensorCat.Gauging

variable {k : Type w} [Field k] {G : Type w} [Group G] [Finite G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} [BraidedCategory (Equivariant S.action)]
  {ι : Rep.FinDim k G ⥤ Equivariant S.action} [ι.Braided]

omit [Finite G] in
/-- The central functor of a functor `V ↦ V ⊗ 𝟙` through maps `e` is one through the same
maps. -/
theorem isRepEmbeddingVia_centralFunctor
    {e : ∀ V : Rep.FinDim k G, V.obj.V →ₗ[k] (𝟙_ C ⟶ (ι.obj V).obj)}
    (he : Equivariant.IsRepEmbeddingVia ι e) :
    Equivariant.IsRepEmbeddingVia
      ((centralFunctorOfBraided ι).toFunctor ⋙ Center.forget (Equivariant S.action)) e := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := he
  refine ⟨h1, h2, h3, h4.trans (congrArg Subtype.val ?_), fun V V' x x' =>
    (h5 V V' x x').trans (congrArg (fun t : ι.obj V ⊗ ι.obj V' ⟶ ι.obj (V ⊗ V') =>
      (λ_ (𝟙_ C)).inv ≫ (e V x ⊗ₘ e V' x') ≫ t.1) ?_)⟩
  · change ε ι = 𝟙 _ ≫ 𝟙 _ ≫ ε ι
    rw [Category.id_comp, Category.id_comp]
  · change μ ι V V' = 𝟙 _ ≫ 𝟙 _ ≫ μ ι V V'
    rw [Category.id_comp, Category.id_comp]

end TensorCat.Gauging
