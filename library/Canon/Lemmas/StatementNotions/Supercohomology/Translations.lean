import Canon.Lemmas.HigherFusion.FusionTwo.SignedWords
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Nerve.Zigzag
import Canon.Lemmas.StatementNotions.Supercohomology.ComponentClasses

/-!
# Translations of superspaces

Let `W` be a category with an involution of its identity functor and a product that is compatible
with the involution, associative and unital up to zigzags of natural transformations.  The product
with an object `V` that has an inverse up to a zigzag is a weak equivalence of the classifying space
of `W`.  If the involution of `V` comes from signed words, then this translation carries each
component of the superspace of `W` to the component of the product with `V`.

## Main definitions

* `HigherFusion.IdInvolution.prod`: the involution of a product of categories.
* `HigherFusion.IdInvolution.classOf`: the component of an object in the superspace.

## Main results

* `HigherFusion.IdInvolution.isWeakEquivalence_translation`: translations by invertible objects.
* `HigherFusion.IdInvolution.areEquivalent_component_translation`: components of a translation.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherFusion
open FurtherProofs.MultifusionClassification (isWeakEquivalence_nerveMap_of_zigzag)

universe u

namespace HigherFusion

/-- The product with a category of signed words does not change the classifying space. -/
theorem SignedWords.isWeakEquivalence_fst {W : Type u} [SmallCategory W] :
    IsWeakEquivalence (nerveMap (CategoryTheory.Prod.fst W SignedWords.{u})) := by
  refine isWeakEquivalence_nerveMap_of_zigzag _ (CategoryTheory.Prod.sectL W star) ?_ (.refl _)
  let P : (SignedWords.{u} ⥤ SignedWords.{u}) ⥤ (W × SignedWords.{u} ⥤ W × SignedWords.{u}) :=
    CategoryTheory.Prod.sectR (𝟭 W) _ ⋙ prodFunctor
  exact zigzag_obj_of_zigzag P zigzag_const

namespace IdInvolution

/-- The involution of a product of categories. -/
def prod {C D : Type*} [Category* C] [Category* D] (θ : IdInvolution C) (η : IdInvolution D) :
    IdInvolution (C × D) where
  app X := (θ.app X.1, η.app X.2)
  naturality f := Prod.ext (θ.naturality f.1) (η.naturality f.2)
  square X := Prod.ext (θ.square X.1) (η.square X.2)

variable {W : Type u} [SmallCategory W] {θ : IdInvolution W}

/-- The component of an object. -/
noncomputable def classOf (θ : IdInvolution W) (X : W) : SSet.π₀ θ.superspace.X :=
  SSet.π₀.mk (X := nerve W) (ComposableArrows.mk₀ X)

/-- Objects are in the same component if and only if a zigzag joins them. -/
theorem classOf_eq_iff {X Y : W} : θ.classOf X = θ.classOf Y ↔ Zigzag X Y := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have key {x y : (nerve W) _⦋0⦌}
        (h : Relation.EqvGen (fun x y => Nonempty (SSet.Edge (X := nerve W) x y)) x y) :
        Zigzag (nerveEquiv x) (nerveEquiv y) := by
      induction h with
      | rel x y h => exact .of_hom (nerve.homEquiv h.some)
      | refl x => exact .refl _
      | symm x y _ h => exact h.symm
      | trans x y z _ _ h h' => exact h.trans h'
    exact key ((SSet.π₀.mk_eq_mk_iff _ _).1 h)
  · induction h with
    | refl => rfl
    | tail _ h e =>
      obtain ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩ := h
      · exact e.trans (SSet.π₀.sound (nerve.edgeMk f))
      · exact e.trans (SSet.π₀.sound (nerve.edgeMk f)).symm

variable {μ : W × W ⥤ W}

/-- **Translations by invertible objects** are weak equivalences. -/
theorem isWeakEquivalence_translation {U V V' : W}
    (h : ∀ V V', Zigzag (CategoryTheory.Prod.sectL W V ⋙ μ ⋙ CategoryTheory.Prod.sectL W V' ⋙ μ)
      (CategoryTheory.Prod.sectL W (μ.obj (V, V')) ⋙ μ))
    (hU : Zigzag (CategoryTheory.Prod.sectL W U ⋙ μ) (𝟭 W))
    (h₁ : Zigzag (μ.obj (V, V')) U) (h₂ : Zigzag (μ.obj (V', V)) U) :
    IsWeakEquivalence (nerveMap (CategoryTheory.Prod.sectL W V ⋙ μ)) := by
  let T : W ⥤ W ⥤ W := Functor.curry.obj (CategoryTheory.Prod.swap W W ⋙ μ)
  have h' {X Y : W} (e : Zigzag X Y) : Zigzag (CategoryTheory.Prod.sectL W X ⋙ μ)
    (CategoryTheory.Prod.sectL W Y ⋙ μ) := zigzag_obj_of_zigzag T e
  exact isWeakEquivalence_nerveMap_of_zigzag _ (CategoryTheory.Prod.sectL W V' ⋙ μ)
    ((h V V').trans ((h' h₁).trans hU)) ((h V' V).trans ((h' h₂).trans hU))

/-- **The components of a translation**: the translation by an object on which signed words act
carries each component to the component of the product. -/
theorem areEquivalent_component_translation
    (hμ : ∀ X, μ.map ((θ.prod θ).app X) = θ.app (μ.obj X)) {F : SignedWords.{u} ⥤ W}
    (hF : ∀ X, F.map (SignedWords.signs.app X) = θ.app (F.obj X))
    (h : IsWeakEquivalence (nerveMap (CategoryTheory.Prod.sectL W (F.obj .star) ⋙ μ))) (X : W) :
    (θ.superspace.component (θ.classOf X)).AreEquivalent
      (θ.superspace.component (θ.classOf (μ.obj (X, F.obj .star)))) := by
  let σ : IdInvolution (W × SignedWords.{u}) := θ.prod SignedWords.signs
  let p : σ.superspace ⟶ θ.superspace :=
    superspaceMap (CategoryTheory.Prod.fst W SignedWords.{u}) fun _ => rfl
  have hp : IsEquivariantWeakEquivalence p := SignedWords.isWeakEquivalence_fst
  let q : σ.superspace ⟶ θ.superspace := superspaceMap ((𝟭 W).prod F ⋙ μ) fun X => by
    have e : ((𝟭 W).prod F).map (σ.app X) = (θ.prod θ).app (X.1, F.obj X.2) :=
      Prod.ext rfl (hF X.2)
    exact (congrArg μ.map e).trans (hμ _)
  have hq : IsEquivariantWeakEquivalence q := by
    have hs : IsWeakEquivalence (nerveMap (CategoryTheory.Prod.sectL W SignedWords.star.{u})) :=
      .of_comp_right SignedWords.isWeakEquivalence_fst (isWeakEquivalence_id (nerve W))
    have e : CategoryTheory.Prod.sectL W SignedWords.star ⋙ (𝟭 W).prod F ⋙ μ =
        CategoryTheory.Prod.sectL W (F.obj .star) ⋙ μ :=
      CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ =>
        heq_of_eq (congrArg μ.map (Prod.ext rfl (F.map_id _)))
    exact .of_comp_left hs ((congrArg (fun G => IsWeakEquivalence (nerveMap G)) e).mpr h)
  have hp' := Superspace.isEquivariantWeakEquivalence_component hp (σ.classOf (X, .star))
  have hq' := Superspace.isEquivariantWeakEquivalence_component hq (σ.classOf (X, .star))
  have e₁ : SSet.mapπ₀ p.hom (σ.classOf (X, .star)) = θ.classOf X :=
    congrArg SSet.π₀.mk (ComposableArrows.ext₀ rfl)
  have e₂ : SSet.mapπ₀ q.hom (σ.classOf (X, .star)) = θ.classOf (μ.obj (X, F.obj .star)) :=
    congrArg SSet.π₀.mk (ComposableArrows.ext₀ rfl)
  rw [← e₁, ← e₂]
  exact .trans _ _ _ (.symm _ _ (.rel _ _ ⟨_, hp'⟩)) (.rel _ _ ⟨_, hq'⟩)

end IdInvolution

end HigherFusion
