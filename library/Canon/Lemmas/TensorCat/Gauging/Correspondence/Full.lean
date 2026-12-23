/-
The equivariantization is full on transformations.
-/
import Canon.Lemmas.TensorCat.Gauging.Correspondence.Faithful
import Canon.Lemmas.TensorCat.Gauging.EquivariantMapTwoCellRep

/-!
# Fullness on 2-morphisms

A monoidal transformation between the functors of equivariantizations of two functors of braided
`G`-crossed fusion categories that respects isomorphisms carrying the embedded vectors to the
embedded vectors is that of a transformation of the two functors.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open Functor.LaxMonoidal

universe w v u

namespace TensorCat.BraidedGCrossedFusion

variable {k : Type w} [Field k] {G : Type w} [Group G] [Finite G]

/-- A monoidal transformation between functors of equivariantizations that is compatible with
vector-carrying isomorphisms of the embeddings of the representations comes from exactly one
transformation. -/
theorem existsUnique_hom₂ {X X' : BraidedGCrossedFusion.{w, w, v, u} k G} {F F' : X ⟶ X'}
    {ι : Rep.FinDim k G ⥤ Equivariant X.crossed.action} [ι.Monoidal]
    {ι' : Rep.FinDim k G ⥤ Equivariant X'.crossed.action}
    {vec : ∀ V : Rep.FinDim k G, V.obj.V →ₗ[k] (𝟙_ X.carrier ⟶ (ι.obj V).obj)}
    {vec' : ∀ V : Rep.FinDim k G, V.obj.V →ₗ[k] (𝟙_ X'.carrier ⟶ (ι'.obj V).obj)}
    (hv : Equivariant.IsRepEmbeddingVia ι vec)
    (θ : ι ⋙ F.equivariantFunctor ≅ ι') (θ' : ι ⋙ F'.equivariantFunctor ≅ ι')
    (hθ : ∀ V x, ε F.functor ≫ F.functor.map (vec V x) ≫ (θ.hom.app V).1 = vec' V x)
    (hθ' : ∀ V x, ε F'.functor ≫ F'.functor.map (vec V x) ≫ (θ'.hom.app V).1 = vec' V x)
    (σ : F.equivariantFunctor ⟶ F'.equivariantFunctor) [NatTrans.IsMonoidal σ]
    (hσ : ∀ V, σ.app (ι.obj V) ≫ θ'.hom.app V = θ.hom.app V) :
    ∃! τ : F ⟶ F', ∀ A : Equivariant X.crossed.action, (σ.app A).1 = τ.app.app A.obj := by
  have : Fintype G := Fintype.ofFinite G
  have : HasFiniteBiproducts X.carrier := IsLocallyFinite.hasFiniteBiproducts k X.carrier
  have : MonoidalPreadditive X.carrier := IsMultitensor.monoidalPreadditiveB (k := k)
  refine BraidedGCrossed.Hom.existsUnique_hom₂ hv σ fun V x => ?_
  have key : ∀ (b : F.functor.obj (ι.obj V).obj ⟶ F'.functor.obj (ι.obj V).obj)
      (t : F.functor.obj (ι.obj V).obj ⟶ (ι'.obj V).obj)
      (t' : F'.functor.obj (ι.obj V).obj ⟶ (ι'.obj V).obj), Mono t' → b ≫ t' = t →
      ε F.functor ≫ F.functor.map (vec V x) ≫ t = vec' V x →
      ε F'.functor ≫ F'.functor.map (vec V x) ≫ t' = vec' V x →
      ε F.functor ≫ F.functor.map (vec V x) ≫ b = ε F'.functor ≫ F'.functor.map (vec V x) :=
    fun b t t' _ h₁ h₂ h₃ => by
      rw [← cancel_mono t', Category.assoc, Category.assoc, Category.assoc, h₁, h₂, h₃]
  refine key _ _ _ ?_ (congrArg Subtype.val (hσ V)) (hθ V x) (hθ' V x)
  exact (⟨⟨(θ'.inv.app V).1, congrArg Subtype.val (θ'.hom_inv_id_app V),
    congrArg Subtype.val (θ'.inv_hom_id_app V)⟩⟩ : IsIso (θ'.hom.app V).1).mono_of_iso
    (θ'.hom.app V).1

end TensorCat.BraidedGCrossedFusion
