import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.Group.Affine

/-!
# Functors of points with values in algebras

## Main results

* `WebsterWilliamson.nonempty_iso_of_points`: a scheme is determined by its points with values in
  algebras.
-/

open AlgebraicGeometry CategoryTheory Limits Opposite

namespace WebsterWilliamson

variable {R : CommRingCat.{0}} {X Y : Over (Spec R)}

/-- Morphisms of schemes are determined by their effect on points with values in algebras. -/
theorem over_hom_ext {f g : X ⟶ Y}
    (h : ∀ (A : CommAlgCat R) (t : (algSpec R).obj (op A) ⟶ X), t ≫ f = t ≫ g) : f = g := by
  refine Over.OverMorphism.ext (X.left.affineCover.hom_ext _ _ fun i ↦ ?_)
  let U : Over (Spec R) := Over.mk (X.left.affineCover.f i ≫ X.hom)
  obtain ⟨⟨A⟩, ⟨e⟩⟩ := essImage_algSpec.2 (inferInstanceAs (IsAffine (X.left.affineCover.X i)) :
    IsAffine U.left)
  have h₁ := h A (e.hom ≫ Over.homMk (X.left.affineCover.f i))
  rw [Category.assoc, Category.assoc, cancel_epi] at h₁
  exact congr(($h₁).left)

/-- A natural map of points with values in algebras is given by a morphism of schemes. -/
theorem exists_over_hom
    (η : (algSpec R).rightOp ⋙ yoneda.obj X ⟶ (algSpec R).rightOp ⋙ yoneda.obj Y) :
    ∃ f : X ⟶ Y, ∀ (A : CommAlgCat R) (t : (algSpec R).obj (op A) ⟶ X), t ≫ f = η.app A t := by
  let 𝒰 := X.left.affineCover
  let U (i : 𝒰.I₀) : Over (Spec R) := Over.mk (𝒰.f i ≫ X.hom)
  let u (i) : U i ⟶ X := Over.homMk (𝒰.f i)
  have nat {A B : CommAlgCat R} (t : (algSpec R).obj (op A) ⟶ (algSpec R).obj (op B))
      (x : (algSpec R).obj (op B) ⟶ X) :
      η.app A (t ≫ x) = t ≫ (η.app B x : (algSpec R).obj (op B) ⟶ Y) := by
    obtain ⟨g, rfl⟩ := (algSpec R).map_surjective t
    exact congr($(η.naturality g.unop) x)
  have h (i) : ∃ s : U i ⟶ Y, ∀ (A : CommAlgCat R) (t : (algSpec R).obj (op A) ⟶ U i),
      t ≫ s = η.app A (t ≫ u i) := by
    obtain ⟨⟨B⟩, ⟨e⟩⟩ := essImage_algSpec.2 (inferInstanceAs (IsAffine (𝒰.X i)) :
      IsAffine (U i).left)
    refine ⟨e.inv ≫ η.app B (e.hom ≫ u i), fun A t ↦ ?_⟩
    rw [← Category.assoc, ← nat, Category.assoc, e.inv_hom_id_assoc]
  choose s hs using h
  have h (i j) : pullback.fst (𝒰.f i) (𝒰.f j) ≫ (s i).left =
      pullback.snd (𝒰.f i) (𝒰.f j) ≫ (s j).left := by
    let P : Over (Spec R) := Over.mk (pullback.fst (𝒰.f i) (𝒰.f j) ≫ 𝒰.f i ≫ X.hom)
    let p₁ : P ⟶ U i := Over.homMk (pullback.fst (𝒰.f i) (𝒰.f j))
    let p₂ : P ⟶ U j := Over.homMk (pullback.snd (𝒰.f i) (𝒰.f j))
      (pullback.condition_assoc _).symm
    have hp : p₁ ≫ u i = p₂ ≫ u j := Over.OverMorphism.ext pullback.condition
    have : p₁ ≫ s i = p₂ ≫ s j := over_hom_ext fun A t ↦ by
      rw [← Category.assoc, hs, Category.assoc, hp, ← Category.assoc, ← hs, Category.assoc]
    exact congr(($this).left)
  let f : X ⟶ Y := Over.homMk (𝒰.glueMorphisms (fun i ↦ (s i).left) h) (𝒰.hom_ext _ _ fun i ↦ by
    rw [← Category.assoc, Scheme.Cover.ι_glueMorphisms]
    exact Over.w (s i))
  have hf (i) : u i ≫ f = s i := Over.OverMorphism.ext (Scheme.Cover.ι_glueMorphisms 𝒰 _ h i)
  refine ⟨f, fun A t ↦ Over.OverMorphism.ext
    (Scheme.Cover.hom_ext (𝒰.pullback₁ t.left) _ _ fun (i : 𝒰.I₀) ↦ ?_)⟩
  let W : Over (Spec R) := Over.mk (pullback.fst t.left (𝒰.f i) ≫ ((algSpec R).obj (op A)).hom)
  let w : W ⟶ (algSpec R).obj (op A) := Over.homMk (pullback.fst t.left (𝒰.f i))
  let w' : W ⟶ U i := Over.homMk (pullback.snd t.left (𝒰.f i))
    ((pullback.condition_assoc _).symm.trans
      (congrArg (pullback.fst t.left (𝒰.f i) ≫ ·) (Over.w t)))
  have hw : w ≫ t = w' ≫ u i := Over.OverMorphism.ext pullback.condition
  have : w ≫ t ≫ f = w ≫ η.app A t := over_hom_ext fun B v ↦ by
    rw [reassoc_of% hw, hf, ← Category.assoc, hs, Category.assoc, ← hw, ← Category.assoc, nat,
      Category.assoc]
  exact congr(($this).left)

/-- A scheme is determined by its functor of points with values in algebras. -/
theorem nonempty_iso_of_points
    (e : (algSpec R).rightOp ⋙ yoneda.obj X ≅ (algSpec R).rightOp ⋙ yoneda.obj Y) :
    Nonempty (X ≅ Y) := by
  obtain ⟨f, hf⟩ := exists_over_hom e.hom
  obtain ⟨g, hg⟩ := exists_over_hom e.inv
  refine ⟨f, g, over_hom_ext fun A t ↦ ?_, over_hom_ext fun A t ↦ ?_⟩
  · rw [← Category.assoc, hf, hg, Category.comp_id]
    exact congr($(e.hom_inv_id_app A) t)
  · rw [← Category.assoc, hg, hf, Category.comp_id]
    exact congr($(e.inv_hom_id_app A) t)

end WebsterWilliamson
