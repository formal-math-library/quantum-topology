/-
A functor induced by a comparison functor and the identity, followed by the comparison.
-/
import Canon.Lemmas.PrTensor.BalancedComparison
import Canon.Lemmas.TensorCat.InducedFunctor
import Canon.TensorCat.BimoduleFunctorCategory

/-!
# Induced functors and comparisons of balanced functors

Let `bP : M × N → P` and `bP₂ : M × N → P₂` be balanced functors, let `ε : P → P₂` be a
bimodule functor with isomorphisms `eε m n : ε (bP (m, n)) ≅ bP₂ (m, n)`, and let the bimodule
functor `F : X → Y` be induced by `ε` and by the identity of `K`, with respect to balanced
functors `bX : P × K → X` and `bX₂ : P₂ × K → Y`, through isomorphisms
`eF p x : F (bX (p, x)) ≅ bX₂ (ε p, x)` (`TensorCat.IsInducedFunctorIso`). The composites

`ξ m n x : F (bX (bP (m, n), x)) ≅ bX₂ (ε (bP (m, n)), x) ≅ bX₂ (bP₂ (m, n), x)`

of `eF` with `bX₂ (eε m n, x)` compare the two functors of three variables
`bX (bP (-, -), -)` and `bX₂ (bP₂ (-, -), -)`. This file records two of their properties, for
a fixed `m`:

* `TensorCat.IsInducedFunctorIso.map_comp_comparison_hom`: `ξ` is natural in `n` and `x`;
* `TensorCat.IsInducedFunctorIso.map_balancing_comp_comparison_hom`: `ξ` takes the right
  lineator of `bP (m, -)` followed by the balancing of `bX` to the right lineator of
  `bP₂ (m, -)` followed by the balancing of `bX₂`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

open PrTensorLemmas (IsBalancedComparison)

universe u

variable {k : Type u} [Field k]
variable {A B C D : Type (u + 1)} [Category.{u} A] [MonoidalCategory A] [Category.{u} B]
  [MonoidalCategory B] [Category.{u} C] [MonoidalCategory C] [Category.{u} D]
  [MonoidalCategory D]
variable {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
  [MonoidalRightAction B M]
variable {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction B N] [MonoidalRightAction C N]
variable {K : Type (u + 1)} [Category.{u} K] [Preadditive K] [Linear k K]
  [MonoidalLeftAction C K] [MonoidalRightAction D K] [BimoduleCategory C D K]
variable {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]
  [MonoidalLeftAction A P] [MonoidalRightAction C P] [BimoduleCategory A C P]
variable {P₂ : Type (u + 1)} [Category.{u} P₂] [Preadditive P₂] [Linear k P₂]
  [MonoidalLeftAction A P₂] [MonoidalRightAction C P₂] [BimoduleCategory A C P₂]
variable {X : Type (u + 1)} [Category.{u} X] [Preadditive X] [Linear k X]
  [MonoidalLeftAction A X] [MonoidalRightAction D X] [BimoduleCategory A D X]
variable {Y : Type (u + 1)} [Category.{u} Y] [Preadditive Y] [Linear k Y]
  [MonoidalLeftAction A Y] [MonoidalRightAction D Y] [BimoduleCategory A D Y]
variable {bP : BalancedFunctor k B M N P} [∀ m : M, Functor.RightLinear (bP.functor.obj m) C]
  {bX : BalancedFunctor k C P K X}
  [∀ x : K, Functor.LeftLinear (bX.functor.flip.obj x) A]
  [∀ p : P, Functor.RightLinear (bX.functor.obj p) D]
  {bP₂ : BalancedFunctor k B M N P₂} [∀ m : M, Functor.RightLinear (bP₂.functor.obj m) C]
  {bX₂ : BalancedFunctor k C P₂ K Y}
  [∀ x : K, Functor.LeftLinear (bX₂.functor.flip.obj x) A]
  [∀ p : P₂, Functor.RightLinear (bX₂.functor.obj p) D]

omit [MonoidalRightAction C N] [∀ m : M, Functor.RightLinear (bP.functor.obj m) C]
  [∀ m : M, Functor.RightLinear (bP₂.functor.obj m) C] in
/-- Let `F` be induced by a bimodule functor `ε` and the identity through isomorphisms
`eF p x : F (bX (p, x)) ≅ bX₂ (ε p, x)`, and let `eε m n : ε (bP (m, n)) ≅ bP₂ (m, n)` be a
comparison of balanced functors. For a fixed `m`, the composites
`F (bX (bP (m, n), x)) ≅ bX₂ (ε (bP (m, n)), x) ≅ bX₂ (bP₂ (m, n), x)` are natural in `n` and
in `x`. -/
theorem IsInducedFunctorIso.map_comp_comparison_hom {ε : BimoduleFunctor k A C P P₂}
    {eε : ∀ (m : M) (n : N),
      ε.toFunctor.obj ((bP.functor.obj m).obj n) ≅ (bP₂.functor.obj m).obj n}
    (hε : IsBalancedComparison bP bP₂ ε.toFunctor eε)
    {F : BimoduleFunctor k A D X Y}
    {eF : ∀ (p : P) (x : K),
      F.toFunctor.obj ((bX.functor.obj p).obj x) ≅
        (bX₂.functor.obj (ε.toFunctor.obj p)).obj
          ((BimoduleFunctor.id k C D K).toFunctor.obj x)}
    (hF : IsInducedFunctorIso bX bX₂ ε (BimoduleFunctor.id k C D K) F eF)
    (m : M) {n n' : N} {x x' : K} (g : n ⟶ n') (v : x ⟶ x') :
    F.toFunctor.map ((bX.functor.map ((bP.functor.obj m).map g)).app x ≫
          (bX.functor.obj ((bP.functor.obj m).obj n')).map v) ≫
        (eF ((bP.functor.obj m).obj n') x').hom ≫ (bX₂.functor.map (eε m n').hom).app x' =
      (eF ((bP.functor.obj m).obj n) x).hom ≫ (bX₂.functor.map (eε m n).hom).app x ≫
        (bX₂.functor.map ((bP₂.functor.obj m).map g)).app x ≫
          (bX₂.functor.obj ((bP₂.functor.obj m).obj n')).map v := by
  have h₁ := hF.1 ((bP.functor.obj m).map g) v
  have h₂ := (bX₂.functor.map (eε m n').hom).naturality v
  have h₃ : (bX₂.functor.map (ε.toFunctor.map ((bP.functor.obj m).map g))).app x ≫
        (bX₂.functor.map (eε m n').hom).app x =
      (bX₂.functor.map (eε m n).hom).app x ≫
        (bX₂.functor.map ((bP₂.functor.obj m).map g)).app x := by
    rw [← NatTrans.comp_app, ← Functor.map_comp, hε.2.1 m g, Functor.map_comp,
      NatTrans.comp_app]
  dsimp only [BimoduleFunctor.id_obj] at eF
  dsimp only [BimoduleFunctor.id_obj, BimoduleFunctor.id_map] at h₁ ⊢
  rw [reassoc_of% h₁, h₂, reassoc_of% h₃]

/-- Let `F` be induced by a bimodule functor `ε` and the identity through isomorphisms
`eF p x : F (bX (p, x)) ≅ bX₂ (ε p, x)`, and let the isomorphisms
`eε m n : ε (bP (m, n)) ≅ bP₂ (m, n)` take the right lineators of `bP (m, -)` and `ε` to those
of `bP₂ (m, -)`. Then the composites
`F (bX (bP (m, n), x)) ≅ bX₂ (ε (bP (m, n)), x) ≅ bX₂ (bP₂ (m, n), x)` take the morphism
`bX (bP (m, n ⊙ᵣ γ), x) ⟶ bX (bP (m, n) ⊙ᵣ γ, x) ⟶ bX (bP (m, n), γ ⊙ₗ x)`, the right lineator
of `bP (m, -)` followed by the balancing of `bX`, to the corresponding morphism for `bP₂` and
`bX₂`. -/
theorem IsInducedFunctorIso.map_balancing_comp_comparison_hom
    {ε : BimoduleFunctor k A C P P₂}
    {eε : ∀ (m : M) (n : N),
      ε.toFunctor.obj ((bP.functor.obj m).obj n) ≅ (bP₂.functor.obj m).obj n}
    (hεr : ∀ (m : M) (n : N) (γ : C),
      ε.toFunctor.map (δᵣ (bP.functor.obj m) n γ) ≫
          δᵣ ε.toFunctor ((bP.functor.obj m).obj n) γ ≫ ((eε m n).hom ⊵ᵣ γ) =
        (eε m (n ⊙ᵣ γ)).hom ≫ δᵣ (bP₂.functor.obj m) n γ)
    {F : BimoduleFunctor k A D X Y}
    {eF : ∀ (p : P) (x : K),
      F.toFunctor.obj ((bX.functor.obj p).obj x) ≅
        (bX₂.functor.obj (ε.toFunctor.obj p)).obj
          ((BimoduleFunctor.id k C D K).toFunctor.obj x)}
    (hF : IsInducedFunctorIso bX bX₂ ε (BimoduleFunctor.id k C D K) F eF)
    (m : M) (n : N) (γ : C) (x : K) :
    F.toFunctor.map ((bX.functor.map (δᵣ (bP.functor.obj m) n γ)).app x ≫
          (bX.balancing ((bP.functor.obj m).obj n) γ x).hom) ≫
        (eF ((bP.functor.obj m).obj n) (γ ⊙ₗ x)).hom ≫
          (bX₂.functor.map (eε m n).hom).app (γ ⊙ₗ x) =
      (eF ((bP.functor.obj m).obj (n ⊙ᵣ γ)) x).hom ≫
        (bX₂.functor.map (eε m (n ⊙ᵣ γ)).hom).app x ≫
          (bX₂.functor.map (δᵣ (bP₂.functor.obj m) n γ)).app x ≫
            (bX₂.balancing ((bP₂.functor.obj m).obj n) γ x).hom := by
  have h₁ := hF.1 (δᵣ (bP.functor.obj m) n γ) (𝟙 x)
  have h₂ := hF.2.1 ((bP.functor.obj m).obj n) γ x
  have h₃ := bX₂.balancing_naturality (eε m n).hom (𝟙 γ) (𝟙 x)
  have h₄ : (bX₂.functor.map (ε.toFunctor.map (δᵣ (bP.functor.obj m) n γ))).app x ≫
        (bX₂.functor.map (δᵣ ε.toFunctor ((bP.functor.obj m).obj n) γ)).app x ≫
          (bX₂.functor.map ((eε m n).hom ⊵ᵣ γ)).app x =
      (bX₂.functor.map (eε m (n ⊙ᵣ γ)).hom).app x ≫
        (bX₂.functor.map (δᵣ (bP₂.functor.obj m) n γ)).app x := by
    simp only [← NatTrans.comp_app, ← Functor.map_comp]
    rw [hεr m n γ]
  dsimp only [BimoduleFunctor.id_obj] at eF
  dsimp only [BimoduleFunctor.id_obj, BimoduleFunctor.id_map, BimoduleFunctor.δₗ_id] at h₁ h₂ ⊢
  simp only [CategoryTheory.Functor.map_id, Category.comp_id] at h₁ h₂
  simp only [MonoidalRightAction.actionHom_id, MonoidalLeftAction.actionHom_id,
    MonoidalLeftAction.id_actionHomLeft, CategoryTheory.Functor.map_id, Category.comp_id,
    Category.id_comp] at h₃
  rw [Functor.map_comp, Category.assoc, reassoc_of% h₂, reassoc_of% h₁, ← h₃,
    reassoc_of% h₄]

end TensorCat
