/-
Invertibility of a zigzag composite of finite bimodule categories from a transformation to
the functor induced by the left adjoint of the unit.
-/
import Canon.Lemmas.TensorCat.Dual.InducedAdjoint
import Canon.Lemmas.TensorCat.InducedFunctorComp
import Canon.Lemmas.TensorCat.InducedTransformationExistence
import Canon.TensorCat.TC.Adjunction

/-!
# Zigzag composites and the left adjoint of the unit

Let `η : B ⟶ GF` be a 2-morphism of finite bimodule categories with a left adjoint `π`, let
`h₁ : N ⟶ GF ⊠ N` be the 2-morphism induced by `η` and the identity of `N`, and `q₁` the one
induced by `π` and the identity, from `GF ⊠ N` to `B ⊠ N = N`. Then `h₁ ≫ q₁` is induced by
`η ≫ π`, and the counit of the adjunction induces a 3-morphism `h₁ ≫ q₁ ⟶ 𝟙`. Hence every
3-morphism `τ : Q ⟶ q₁` gives a 3-morphism `h₁ ≫ Q ⟶ 𝟙`, and this is invertible as soon as
it is at the objects `b ⊙ₗ g`.

* `TensorCat.FinBimodCat.Composite.nonempty_comp_iso_id_of_leftUnit`: the statement above.
* `TensorCat.FinBimodCat.Composite.nonempty_comp_iso_id_of_rightUnit`: its mirror image, for
  `h₁ : M ⟶ M ⊠ GF` induced by the identity of `M` and `η`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

namespace FinBimodCat

variable {k : Type w} [Field k]

section Left

variable {B C : FinTensorCat.{w, v, u} k} {N : FinBimodCat k B C} {GF : FinBimodCat k B B}
  {X : FinBimodCat k B C}

/-- Let `π ⊣ η` be an adjunction between 2-morphisms `π : GF ⟶ B` and `η : B ⟶ GF`, where `B`
is the identity bimodule category, let `cX` present `X` as the composite of `GF` and `N`,
let `h₁ : N ⟶ X` be induced by `η` and the identity of `N` through isomorphisms `e₁`, and
`q₁ : X ⟶ N` by `π` and the identity through isomorphisms `eq₁`. If `τ : Q ⟶ q₁` is a
3-morphism such that the composites
`Q (η b ⊠ g) ⟶ q₁ (η b ⊠ g) ≅ π (η b) ⊙ₗ g ⟶ b ⊙ₗ g` of `τ`, `eq₁` and the counit are
isomorphisms, then `h₁ ≫ Q` is isomorphic to the identity of `N`: the 3-morphism
`h₁ ≫ Q ⟶ h₁ ≫ q₁ ⟶ 𝟙`, whose second part is induced by the counit, is invertible. -/
theorem Composite.nonempty_comp_iso_id_of_leftUnit (cX : Composite GF N X)
    {η : regular B ⟶ GF} {π : GF ⟶ regular B} (adj : Bicategory.Adjunction π η)
    {h₁ : N ⟶ X} {q₁ : X ⟶ N}
    {e₁ : ∀ (b : (regular B).carrier) (g : N.carrier),
      h₁.toFunctor.obj (((Composite.leftUnit N).functor.functor.obj b).obj g) ≅
        (cX.functor.functor.obj (η.toFunctor.obj b)).obj ((𝟙 N : N ⟶ N).toFunctor.obj g)}
    (he₁ : (Composite.leftUnit N).IsInducedIso cX η (𝟙 N) h₁ e₁)
    {eq₁ : ∀ (z : GF.carrier) (g : N.carrier),
      q₁.toFunctor.obj ((cX.functor.functor.obj z).obj g) ≅
        ((Composite.leftUnit N).functor.functor.obj (π.toFunctor.obj z)).obj
          ((𝟙 N : N ⟶ N).toFunctor.obj g)}
    (heq₁ : cX.IsInducedIso (Composite.leftUnit N) π (𝟙 N) q₁ eq₁)
    {Q : X ⟶ N} (τ : Q ⟶ q₁)
    (hτ : ∀ (b : (regular B).carrier) (g : N.carrier),
      IsIso (τ.1.app ((cX.functor.functor.obj (η.toFunctor.obj b)).obj g) ≫
        (eq₁ (η.toFunctor.obj b) g).hom ≫
          ((Composite.leftUnit N).functor.functor.map (adj.counit.1.app b)).app g)) :
    Nonempty (h₁ ≫ Q ≅ 𝟙 N) := by
  have hcomp : (Composite.leftUnit N).IsInducedIso (Composite.leftUnit N) (η ≫ π)
      (𝟙 N ≫ 𝟙 N) (h₁ ≫ q₁)
      (fun b g => q₁.toFunctor.mapIso (e₁ b g) ≪≫
        eq₁ (η.toFunctor.obj b) ((𝟙 N : N ⟶ N).toFunctor.obj g)) :=
    IsInducedFunctorIso.comp he₁ heq₁
  obtain ⟨κ, hκ⟩ := hcomp.exists_hom (Composite.leftUnit N).isInducedIso_refl adj.counit
    (Bicategory.leftUnitor (𝟙 N)).hom
  have hκ' : ∀ (b : (regular B).carrier) (g : N.carrier),
      κ.1.app (((Composite.leftUnit N).functor.functor.obj b).obj g) =
        q₁.toFunctor.map (e₁ b g).hom ≫ (eq₁ (η.toFunctor.obj b) g).hom ≫
          ((Composite.leftUnit N).functor.functor.map (adj.counit.1.app b)).app g := by
    intro b g
    have h : κ.1.app (((Composite.leftUnit N).functor.functor.obj b).obj g) ≫
          𝟙 (((Composite.leftUnit N).functor.functor.obj b).obj g) =
        (q₁.toFunctor.map (e₁ b g).hom ≫ (eq₁ (η.toFunctor.obj b) g).hom) ≫
          ((Composite.leftUnit N).functor.functor.map (adj.counit.1.app b)).app g ≫
            ((Composite.leftUnit N).functor.functor.obj b).map (𝟙 g) := hκ b g
    erw [Category.comp_id, CategoryTheory.Functor.map_id, Category.comp_id] at h
    exact h.trans (Category.assoc _ _ _)
  let ζ : h₁ ≫ Q ⟶ 𝟙 N := Bicategory.whiskerLeft h₁ τ ≫ κ
  have hζ : ∀ (b : (regular B).carrier) (g : N.carrier),
      IsIso (ζ.1.app (((Composite.leftUnit N).functor.functor.obj b).obj g)) := by
    intro b g
    have h1 := τ.1.naturality (e₁ b g).hom
    have h2 : ζ.1.app (((Composite.leftUnit N).functor.functor.obj b).obj g) =
        Q.toFunctor.map (e₁ b g).hom ≫
          (τ.1.app ((cX.functor.functor.obj (η.toFunctor.obj b)).obj g) ≫
            (eq₁ (η.toFunctor.obj b) g).hom ≫
              ((Composite.leftUnit N).functor.functor.map (adj.counit.1.app b)).app g) := by
      change τ.1.app (h₁.toFunctor.obj (((Composite.leftUnit N).functor.functor.obj b).obj g)) ≫
        κ.1.app (((Composite.leftUnit N).functor.functor.obj b).obj g) = _
      rw [hκ' b g]
      erw [← reassoc_of% h1]
      rfl
    rw [h2]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ (Iso.isIso_hom (Q.toFunctor.mapIso (e₁ b g)))
      (hτ b g)
  have hiso : IsIso ζ := by
    apply BimoduleFunctor.isIso_of_isIso_val
    have : ∀ n : N.carrier, IsIso (ζ.1.app n) := by
      intro n
      have h1 := ζ.1.naturality (λₗ[B.carrier] n).hom
      have h2 := hζ (𝟙_ B.carrier) n
      have h3 : ζ.1.app n = (h₁ ≫ Q).toFunctor.map (λₗ[B.carrier] n).inv ≫
          ζ.1.app (((Composite.leftUnit N).functor.functor.obj (𝟙_ B.carrier)).obj n) ≫
            (λₗ[B.carrier] n).hom := by
        erw [← h1]
        exact ((Category.assoc _ _ _).symm.trans
          ((congrArg (fun t => t ≫ ζ.1.app n)
            (((h₁ ≫ Q).toFunctor.map_comp _ _).symm.trans
              ((congrArg (h₁ ≫ Q).toFunctor.map (λₗ[B.carrier] n).inv_hom_id).trans
                ((h₁ ≫ Q).toFunctor.map_id _)))).trans (Category.id_comp _))).symm
      rw [h3]
      exact @IsIso.comp_isIso _ _ _ _ _ _ _
        (Iso.isIso_hom ((h₁ ≫ Q).toFunctor.mapIso (λₗ[B.carrier] n).symm))
        (@IsIso.comp_isIso _ _ _ _ _ _ _ h2 (Iso.isIso_hom (λₗ[B.carrier] n)))
    exact NatIso.isIso_of_isIso_app _
  exact ⟨asIso ζ⟩

end Left

section Right

variable {A B : FinTensorCat.{w, v, u} k} {M : FinBimodCat k A B} {GF : FinBimodCat k B B}
  {X : FinBimodCat k A B}

/-- Let `π ⊣ η` be an adjunction between 2-morphisms `π : GF ⟶ B` and `η : B ⟶ GF`, where `B`
is the identity bimodule category, let `cX` present `X` as the composite of `M` and `GF`,
let `h₁ : M ⟶ X` be induced by the identity of `M` and `η` through isomorphisms `e₁`, and
`q₁ : X ⟶ M` by the identity and `π` through isomorphisms `eq₁`. If `τ : Q ⟶ q₁` is a
3-morphism such that the composites
`Q (m ⊠ η b) ⟶ q₁ (m ⊠ η b) ≅ m ⊙ᵣ π (η b) ⟶ m ⊙ᵣ b` of `τ`, `eq₁` and the counit are
isomorphisms, then `h₁ ≫ Q` is isomorphic to the identity of `M`: the 3-morphism
`h₁ ≫ Q ⟶ h₁ ≫ q₁ ⟶ 𝟙`, whose second part is induced by the counit, is invertible. -/
theorem Composite.nonempty_comp_iso_id_of_rightUnit (cX : Composite M GF X)
    {η : regular B ⟶ GF} {π : GF ⟶ regular B} (adj : Bicategory.Adjunction π η)
    {h₁ : M ⟶ X} {q₁ : X ⟶ M}
    {e₁ : ∀ (m : M.carrier) (b : (regular B).carrier),
      h₁.toFunctor.obj (((Composite.rightUnit M).functor.functor.obj m).obj b) ≅
        (cX.functor.functor.obj ((𝟙 M : M ⟶ M).toFunctor.obj m)).obj (η.toFunctor.obj b)}
    (he₁ : (Composite.rightUnit M).IsInducedIso cX (𝟙 M) η h₁ e₁)
    {eq₁ : ∀ (m : M.carrier) (z : GF.carrier),
      q₁.toFunctor.obj ((cX.functor.functor.obj m).obj z) ≅
        ((Composite.rightUnit M).functor.functor.obj ((𝟙 M : M ⟶ M).toFunctor.obj m)).obj
          (π.toFunctor.obj z)}
    (heq₁ : cX.IsInducedIso (Composite.rightUnit M) (𝟙 M) π q₁ eq₁)
    {Q : X ⟶ M} (τ : Q ⟶ q₁)
    (hτ : ∀ (m : M.carrier) (b : (regular B).carrier),
      IsIso (τ.1.app ((cX.functor.functor.obj m).obj (η.toFunctor.obj b)) ≫
        (eq₁ m (η.toFunctor.obj b)).hom ≫
          ((Composite.rightUnit M).functor.functor.obj m).map (adj.counit.1.app b))) :
    Nonempty (h₁ ≫ Q ≅ 𝟙 M) := by
  have hcomp : (Composite.rightUnit M).IsInducedIso (Composite.rightUnit M) (𝟙 M ≫ 𝟙 M)
      (η ≫ π) (h₁ ≫ q₁)
      (fun m b => q₁.toFunctor.mapIso (e₁ m b) ≪≫
        eq₁ ((𝟙 M : M ⟶ M).toFunctor.obj m) (η.toFunctor.obj b)) :=
    IsInducedFunctorIso.comp he₁ heq₁
  obtain ⟨κ, hκ⟩ := hcomp.exists_hom (Composite.rightUnit M).isInducedIso_refl
    (Bicategory.leftUnitor (𝟙 M)).hom adj.counit
  have hκ' : ∀ (m : M.carrier) (b : (regular B).carrier),
      κ.1.app (((Composite.rightUnit M).functor.functor.obj m).obj b) =
        q₁.toFunctor.map (e₁ m b).hom ≫ (eq₁ m (η.toFunctor.obj b)).hom ≫
          ((Composite.rightUnit M).functor.functor.obj m).map (adj.counit.1.app b) := by
    intro m b
    have h : κ.1.app (((Composite.rightUnit M).functor.functor.obj m).obj b) ≫
          𝟙 (((Composite.rightUnit M).functor.functor.obj m).obj b) =
        (q₁.toFunctor.map (e₁ m b).hom ≫ (eq₁ m (η.toFunctor.obj b)).hom) ≫
          ((Composite.rightUnit M).functor.functor.map (𝟙 m)).app
              (π.toFunctor.obj (η.toFunctor.obj b)) ≫
            ((Composite.rightUnit M).functor.functor.obj m).map (adj.counit.1.app b) := hκ m b
    erw [Category.comp_id, CategoryTheory.Functor.map_id, NatTrans.id_app,
      Category.id_comp] at h
    exact h.trans (Category.assoc _ _ _)
  let ζ : h₁ ≫ Q ⟶ 𝟙 M := Bicategory.whiskerLeft h₁ τ ≫ κ
  have hζ : ∀ (m : M.carrier) (b : (regular B).carrier),
      IsIso (ζ.1.app (((Composite.rightUnit M).functor.functor.obj m).obj b)) := by
    intro m b
    have h1 := τ.1.naturality (e₁ m b).hom
    have h2 : ζ.1.app (((Composite.rightUnit M).functor.functor.obj m).obj b) =
        Q.toFunctor.map (e₁ m b).hom ≫
          (τ.1.app ((cX.functor.functor.obj m).obj (η.toFunctor.obj b)) ≫
            (eq₁ m (η.toFunctor.obj b)).hom ≫
              ((Composite.rightUnit M).functor.functor.obj m).map (adj.counit.1.app b)) := by
      change τ.1.app (h₁.toFunctor.obj (((Composite.rightUnit M).functor.functor.obj m).obj b)) ≫
        κ.1.app (((Composite.rightUnit M).functor.functor.obj m).obj b) = _
      rw [hκ' m b]
      erw [← reassoc_of% h1]
      rfl
    rw [h2]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ (Iso.isIso_hom (Q.toFunctor.mapIso (e₁ m b)))
      (hτ m b)
  have hiso : IsIso ζ := by
    apply BimoduleFunctor.isIso_of_isIso_val
    have : ∀ m : M.carrier, IsIso (ζ.1.app m) := by
      intro m
      have h1 := ζ.1.naturality (ρᵣ[B.carrier] m).hom
      have h2 := hζ m (𝟙_ B.carrier)
      have h3 : ζ.1.app m = (h₁ ≫ Q).toFunctor.map (ρᵣ[B.carrier] m).inv ≫
          ζ.1.app (((Composite.rightUnit M).functor.functor.obj m).obj (𝟙_ B.carrier)) ≫
            (ρᵣ[B.carrier] m).hom := by
        erw [← h1]
        exact ((Category.assoc _ _ _).symm.trans
          ((congrArg (fun t => t ≫ ζ.1.app m)
            (((h₁ ≫ Q).toFunctor.map_comp _ _).symm.trans
              ((congrArg (h₁ ≫ Q).toFunctor.map (ρᵣ[B.carrier] m).inv_hom_id).trans
                ((h₁ ≫ Q).toFunctor.map_id _)))).trans (Category.id_comp _))).symm
      rw [h3]
      exact @IsIso.comp_isIso _ _ _ _ _ _ _
        (Iso.isIso_hom ((h₁ ≫ Q).toFunctor.mapIso (ρᵣ[B.carrier] m).symm))
        (@IsIso.comp_isIso _ _ _ _ _ _ _ h2 (Iso.isIso_hom (ρᵣ[B.carrier] m)))
    exact NatIso.isIso_of_isIso_app _
  exact ⟨asIso ζ⟩

end Right

end FinBimodCat

end TensorCat
