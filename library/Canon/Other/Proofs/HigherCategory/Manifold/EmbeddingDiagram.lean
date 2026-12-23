import Canon.Other.Proofs.HigherCategory.Manifold.Embedding
import Mathlib.AlgebraicTopology.SimplicialNerve
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# The symmetric monoidal `∞`-category of finitary manifolds and embeddings

Applying the homotopy coherent nerve to the categories of labelled manifolds gives a diagram over
finite pointed sets whose value at `⟨m⟩` is the `∞`-category of `m`-tuples of manifolds and whose
maps take disjoint unions.
-/

open CategoryTheory MonoidalCategory Opposite Simplicial

namespace Canon

namespace LabelledManifold

variable {n : ℕ} {X Y Z : SegalGamma}

/-- Pushing forward along a map of finite pointed sets, as a simplicial functor. -/
noncomputable def pushFunctor (n : ℕ) (f : X ⟶ Y) :
    EnrichedFunctor SSet.{0} (ForgetEnrichment SSet.{0} (LabelledManifold n X))
      (ForgetEnrichment SSet.{0} (LabelledManifold n Y)) where
  obj A := ForgetEnrichment.of SSet.{0} ((ForgetEnrichment.to SSet.{0} A).push f)
  map A B :=
    { app := fun L ↦ ↾fun φ ↦ EmbeddingFamily.push f φ
      naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl }
  map_id A := NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)
  map_comp A B C := NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)

/-- Families between equal manifolds which agree at equal points are equal. -/
theorem embeddingFamily_heq {A A' B B' : LabelledManifold n X} {l : ℕ} (hA : A = A') (hB : B = B')
    {φ : EmbeddingFamily A B l} {φ' : EmbeddingFamily A' B' l}
    (h : ∀ s (x : A.support) (x' : A'.support), x.1 ≍ x'.1 →
      (φ.toFun (s, x)).1 ≍ (φ'.toFun (s, x')).1) : φ ≍ φ' := by
  subst hA hB
  exact heq_of_eq (EmbeddingFamily.ext (ContinuousMap.ext fun p ↦
    Subtype.ext (eq_of_heq (h p.1 p.2 p.2 HEq.rfl))))

theorem eqToHom_app_heq {A A' B B' : LabelledManifold n X} (hA : A = A') (hB : B = B')
    (h : embeddingSpace A B = embeddingSpace A' B') (L : SimplexCategoryᵒᵖ)
    (φ : (embeddingSpace A B).obj L) : (eqToHom h).app L φ ≍ φ := by
  subst hA hB
  rfl

theorem pushFunctor_id : pushFunctor n (𝟙 X) = EnrichedFunctor.id SSet.{0} _ := by
  refine EnrichedFunctor.ext _ (fun A ↦ push_id _) fun A B ↦ ?_
  refine NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ fun φ ↦ eq_of_heq ?_)
  refine (eqToHom_app_heq (push_id _) (push_id _) _ _ (EmbeddingFamily.push (𝟙 X) φ)).trans ?_
  refine embeddingFamily_heq (push_id _) (push_id _) fun s x x' hx ↦ ?_
  obtain ⟨a, ha⟩ := x
  obtain ⟨a', ha'⟩ := x'
  obtain rfl : a = a' := eq_of_heq hx
  rfl

theorem pushFunctor_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    pushFunctor n (f ≫ g) = (pushFunctor n f).comp SSet.{0} (pushFunctor n g) := by
  refine EnrichedFunctor.ext _ (fun A ↦ push_comp f g _) fun A B ↦ ?_
  refine NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ fun φ ↦ eq_of_heq ?_)
  refine (eqToHom_app_heq (push_comp f g _) (push_comp f g _) _ _
    (EmbeddingFamily.push (f ≫ g) φ)).trans ?_
  refine embeddingFamily_heq (push_comp f g _) (push_comp f g _) fun s x x' hx ↦ ?_
  obtain ⟨a, ha⟩ := x
  obtain ⟨a', ha'⟩ := x'
  obtain rfl : a = a' := eq_of_heq hx
  rfl

end LabelledManifold

/-- The symmetric monoidal `∞`-category of finitary `n`-manifolds and open embeddings: the diagram
over finite pointed sets of the coherent nerves of the categories of labelled manifolds, whose maps
take disjoint unions.


-/
noncomputable def manifoldDiagram (n : ℕ) : SegalGamma ⥤ SSet.{1} where
  obj X := SimplicialNerve (ForgetEnrichment SSet.{0} (LabelledManifold n X))
  map f :=
    { app := fun m ↦ ↾fun σ ↦ σ.comp SSet.{0} (LabelledManifold.pushFunctor n f)
      naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ rfl }
  map_id X := by
    refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ ?_)
    change σ.comp SSet.{0} (LabelledManifold.pushFunctor n (𝟙 X)) = σ
    rw [LabelledManifold.pushFunctor_id]
    refine EnrichedFunctor.ext _ (fun _ ↦ rfl) fun _ _ ↦ ?_
    simp [EnrichedFunctor.comp, EnrichedFunctor.id]
  map_comp f g := by
    refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ ?_)
    change σ.comp SSet.{0} (LabelledManifold.pushFunctor n (f ≫ g)) =
      (σ.comp SSet.{0} (LabelledManifold.pushFunctor n f)).comp SSet.{0}
        (LabelledManifold.pushFunctor n g)
    rw [LabelledManifold.pushFunctor_comp]
    refine EnrichedFunctor.ext _ (fun _ ↦ rfl) fun _ _ ↦ ?_
    simp [EnrichedFunctor.comp]

end Canon
