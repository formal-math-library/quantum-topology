/-
The re-bracketing functor of a triple relative Deligne tensor product is a balanced functor of
bimodule categories.
-/
import Canon.Lemmas.PrTensor.BalancedCentering
import Canon.Lemmas.PrTensor.BalancedUniversal
import Canon.Lemmas.TensorCat.Dual.Bracketing
import Canon.Lemmas.TensorCat.Dual.RelativeComparison
import Canon.TensorCat.BimoduleBalanced

/-!
# The re-bracketing functor is a balanced functor of bimodule categories

Let `bP : M × N → P`, `bQ : N × K → Q` and `bY : M × Q → Y` be balanced functors of bimodule
categories, `bP` a relative Deligne tensor product, and let `R : P × K → Y` be a re-bracketing
functor, `ψ m n x : R (bP (m, n), x) ≅ bY (m, bQ (n, x))` (`TensorCat.IsRightBracketing`).
Suppose that the functors `R (-, x)` are left linear and the functors `R (p, -)` are right
linear, with lineators that at the objects `bP (m, n)` are those of `bP`, `bQ` and `bY`
conjugated by `ψ`, the right lineators being natural in `p`. Then `R` is a balanced functor
of bimodule categories (`TensorCat.IsRightBracketing.isBimoduleBalanced`).

Each of the four remaining compatibilities is an equality of two natural families of
morphisms between right exact linear functors `P ⥤ Y`, so that it is enough to check it at
the objects `bP (m, n)` (`TensorCat.IsRelativeDeligneProduct.eq_of_naturality`), where it
follows from the properties of `ψ` and from the compatibilities of `bP`, `bQ` and `bY`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k]
variable {A B C D : Type (u + 1)} [Category.{u} A] [MonoidalCategory A] [Category.{u} B]
  [MonoidalCategory B] [Category.{u} C] [MonoidalCategory C] [Category.{u} D]
  [MonoidalCategory D]
variable {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction A M] [MonoidalRightAction B M]
variable {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction B N] [MonoidalRightAction C N]
variable {K : Type (u + 1)} [Category.{u} K] [Preadditive K] [Linear k K]
  [MonoidalLeftAction C K] [MonoidalRightAction D K]
variable {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]
  [MonoidalLeftAction A P] [MonoidalRightAction C P]
variable {Q : Type (u + 1)} [Category.{u} Q] [Preadditive Q] [Linear k Q]
  [MonoidalLeftAction B Q] [MonoidalRightAction D Q]
variable {Y : Type (u + 1)} [Category.{u} Y] [Preadditive Y] [Linear k Y]
  [MonoidalLeftAction A Y] [MonoidalRightAction D Y]

variable [BimoduleCategory A B M] [BimoduleCategory B C N] [BimoduleCategory C D K]
  [BimoduleCategory A C P] [BimoduleCategory B D Q] [BimoduleCategory A D Y]
variable {bP : BalancedFunctor k B M N P}
  [∀ n : N, Functor.LeftLinear (bP.functor.flip.obj n) A]
  [∀ m : M, Functor.RightLinear (bP.functor.obj m) C]
  {bQ : BalancedFunctor k C N K Q}
  [∀ x : K, Functor.LeftLinear (bQ.functor.flip.obj x) B]
  [∀ n : N, Functor.RightLinear (bQ.functor.obj n) D]
  {bY : BalancedFunctor k B M Q Y}
  [∀ q : Q, Functor.LeftLinear (bY.functor.flip.obj q) A]
  [∀ m : M, Functor.RightLinear (bY.functor.obj m) D]
variable {R : BalancedFunctor k C P K Y}
  {ψ : ∀ (m : M) (n : N) (x : K), (R.functor.obj ((bP.functor.obj m).obj n)).obj x ≅
    (bY.functor.obj m).obj ((bQ.functor.obj n).obj x)}

omit [MonoidalRightAction D K] [BimoduleCategory B C N] [BimoduleCategory C D K]
  [BimoduleCategory A C P] [∀ n : N, Functor.RightLinear (bQ.functor.obj n) D] in
/-- The left lineators of the re-bracketing functor `R` are natural in the second variable:
the first compatibility of a balanced functor of bimodule categories. -/
theorem IsRightBracketing.δₗ_naturality_snd (hψ : IsRightBracketing bP bQ bY R ψ)
    (hP : IsRelativeDeligneProduct k bP)
    (hY : ∃ a : Abelian Y, a.toPreadditive = ‹Preadditive Y›)
    (hbY : bY.IsBimoduleBalanced A D)
    (hPl : ∀ a : A, IsRightExactLinear k ((MonoidalLeftAction.curriedAction A P).obj a))
    (hYl : ∀ a : A, IsRightExactLinear k ((MonoidalLeftAction.curriedAction A Y).obj a))
    [∀ x : K, Functor.LeftLinear (R.functor.flip.obj x) A]
    (hl : ∀ (α : A) (m : M) (n : N) (x : K),
      (R.functor.map (δₗ (bP.functor.flip.obj n) α m)).app x ≫
          δₗ (R.functor.flip.obj x) α ((bP.functor.obj m).obj n) ≫ α ⊴ₗ (ψ m n x).hom =
        (ψ (α ⊙ₗ m) n x).hom ≫ δₗ (bY.functor.flip.obj ((bQ.functor.obj n).obj x)) α m)
    (a : A) (p : P) {x x' : K} (g : x ⟶ x') :
    (R.functor.obj (a ⊙ₗ p)).map g ≫ δₗ (R.functor.flip.obj x') a p =
      δₗ (R.functor.flip.obj x) a p ≫ a ⊴ₗ (R.functor.obj p).map g := by
  refine hP.eq_of_naturality hY
    (H := (MonoidalLeftAction.curriedAction A P).obj a ⋙ R.functor.flip.obj x)
    (H' := R.functor.flip.obj x' ⋙ (MonoidalLeftAction.curriedAction A Y).obj a)
    ((hPl a).comp (R.isRightExactBilinear.2 x)) ((R.isRightExactBilinear.2 x').comp (hYl a))
    (a := fun p => (R.functor.obj (a ⊙ₗ p)).map g ≫ δₗ (R.functor.flip.obj x') a p)
    (b := fun p => δₗ (R.functor.flip.obj x) a p ≫ a ⊴ₗ (R.functor.obj p).map g) ?_ ?_ ?_ p
  · intro p p' f
    have h1 := (R.functor.map (a ⊴ₗ f)).naturality g
    have h2 := δₗ_naturality_right (R.functor.flip.obj x') a f
    dsimp only [Functor.flip_obj_map, Functor.flip_obj_obj] at h2
    change (R.functor.map (a ⊴ₗ f)).app x ≫ (R.functor.obj (a ⊙ₗ p')).map g ≫
        δₗ (R.functor.flip.obj x') a p' =
      ((R.functor.obj (a ⊙ₗ p)).map g ≫ δₗ (R.functor.flip.obj x') a p) ≫
        a ⊴ₗ (R.functor.map f).app x'
    rw [← reassoc_of% h1, h2, Category.assoc]
  · intro p p' f
    have h1 := (R.functor.map f).naturality g
    have h2 := δₗ_naturality_right (R.functor.flip.obj x) a f
    dsimp only [Functor.flip_obj_map, Functor.flip_obj_obj] at h2
    change (R.functor.map (a ⊴ₗ f)).app x ≫ δₗ (R.functor.flip.obj x) a p' ≫
        a ⊴ₗ (R.functor.obj p').map g =
      (δₗ (R.functor.flip.obj x) a p ≫ a ⊴ₗ (R.functor.obj p).map g) ≫
        a ⊴ₗ (R.functor.map f).app x'
    rw [reassoc_of% h2, Category.assoc, ← MonoidalLeftAction.actionHomRight_comp,
      ← MonoidalLeftAction.actionHomRight_comp, h1]
  · intro m n
    have h1 := (R.functor.map (δₗ (bP.functor.flip.obj n) a m)).naturality g
    have h2 := hl a m n x'
    have h3 := hψ.2.2.1 (a ⊙ₗ m) n g
    have h4 := hbY.1 a m ((bQ.functor.obj n).map g)
    have h5 := hψ.2.2.1 m n g
    have h6 := hl a m n x
    dsimp only [Functor.flip_obj_obj] at h1
    change (R.functor.obj (a ⊙ₗ (bP.functor.obj m).obj n)).map g ≫
        δₗ (R.functor.flip.obj x') a ((bP.functor.obj m).obj n) =
      δₗ (R.functor.flip.obj x) a ((bP.functor.obj m).obj n) ≫
        a ⊴ₗ (R.functor.obj ((bP.functor.obj m).obj n)).map g
    rw [← cancel_epi ((R.functor.map (δₗ (bP.functor.flip.obj n) a m)).app x),
      ← cancel_mono (a ⊴ₗ (ψ m n x').hom)]
    simp only [Category.assoc]
    rw [← reassoc_of% h1, h2, reassoc_of% h3, h4,
      ← MonoidalLeftAction.actionHomRight_comp, h5,
      MonoidalLeftAction.actionHomRight_comp, reassoc_of% h6]

omit [BimoduleCategory B C N] [BimoduleCategory C D K] [BimoduleCategory A C P]
  [∀ m : M, Functor.RightLinear (bP.functor.obj m) C]
  [∀ x : K, Functor.LeftLinear (bQ.functor.flip.obj x) B] in
/-- The left and the right lineators of the re-bracketing functor `R` commute with each other
up to the middle associator of `Y`: the third compatibility of a balanced functor of bimodule
categories. -/
theorem IsRightBracketing.δₗ_δᵣ_middleAssocIso (hP : IsRelativeDeligneProduct k bP)
    (hY : ∃ a : Abelian Y, a.toPreadditive = ‹Preadditive Y›)
    (hbY : bY.IsBimoduleBalanced A D)
    (hPl : ∀ a : A, IsRightExactLinear k ((MonoidalLeftAction.curriedAction A P).obj a))
    (hYl : ∀ a : A, IsRightExactLinear k ((MonoidalLeftAction.curriedAction A Y).obj a))
    (hYr : ∀ d : D, IsRightExactLinear k ((MonoidalRightAction.curriedAction D Y).obj d))
    [∀ x : K, Functor.LeftLinear (R.functor.flip.obj x) A]
    [∀ p : P, Functor.RightLinear (R.functor.obj p) D]
    (hl : ∀ (α : A) (m : M) (n : N) (x : K),
      (R.functor.map (δₗ (bP.functor.flip.obj n) α m)).app x ≫
          δₗ (R.functor.flip.obj x) α ((bP.functor.obj m).obj n) ≫ α ⊴ₗ (ψ m n x).hom =
        (ψ (α ⊙ₗ m) n x).hom ≫ δₗ (bY.functor.flip.obj ((bQ.functor.obj n).obj x)) α m)
    (hr₂ : ∀ {p p' : P} (f : p ⟶ p') (x : K) (d : D),
      (R.functor.map f).app (x ⊙ᵣ d) ≫ δᵣ (R.functor.obj p') x d =
        δᵣ (R.functor.obj p) x d ≫ (R.functor.map f).app x ⊵ᵣ d)
    (hr : ∀ (m : M) (n : N) (x : K) (d : D),
      δᵣ (R.functor.obj ((bP.functor.obj m).obj n)) x d ≫ (ψ m n x).hom ⊵ᵣ d =
        (ψ m n (x ⊙ᵣ d)).hom ≫ (bY.functor.obj m).map (δᵣ (bQ.functor.obj n) x d) ≫
          δᵣ (bY.functor.obj m) ((bQ.functor.obj n).obj x) d)
    (a : A) (p : P) (x : K) (d : D) :
    δₗ (R.functor.flip.obj (x ⊙ᵣ d)) a p ≫ a ⊴ₗ δᵣ (R.functor.obj p) x d =
      δᵣ (R.functor.obj (a ⊙ₗ p)) x d ≫ δₗ (R.functor.flip.obj x) a p ⊵ᵣ d ≫
        (BimoduleCategory.middleAssocIso a ((R.functor.obj p).obj x) d).hom := by
  refine hP.eq_of_naturality hY
    (H := (MonoidalLeftAction.curriedAction A P).obj a ⋙ R.functor.flip.obj (x ⊙ᵣ d))
    (H' := R.functor.flip.obj x ⋙ (MonoidalRightAction.curriedAction D Y).obj d ⋙
      (MonoidalLeftAction.curriedAction A Y).obj a)
    ((hPl a).comp (R.isRightExactBilinear.2 (x ⊙ᵣ d)))
    ((R.isRightExactBilinear.2 x).comp ((hYr d).comp (hYl a)))
    (a := fun p => δₗ (R.functor.flip.obj (x ⊙ᵣ d)) a p ≫ a ⊴ₗ δᵣ (R.functor.obj p) x d)
    (b := fun p => δᵣ (R.functor.obj (a ⊙ₗ p)) x d ≫ δₗ (R.functor.flip.obj x) a p ⊵ᵣ d ≫
      (BimoduleCategory.middleAssocIso a ((R.functor.obj p).obj x) d).hom) ?_ ?_ ?_ p
  · intro p p' f
    have h1 := δₗ_naturality_right (R.functor.flip.obj (x ⊙ᵣ d)) a f
    have h2 := hr₂ f x d
    dsimp only [Functor.flip_obj_map, Functor.flip_obj_obj] at h1
    change (R.functor.map (a ⊴ₗ f)).app (x ⊙ᵣ d) ≫ δₗ (R.functor.flip.obj (x ⊙ᵣ d)) a p' ≫
        a ⊴ₗ δᵣ (R.functor.obj p') x d =
      (δₗ (R.functor.flip.obj (x ⊙ᵣ d)) a p ≫ a ⊴ₗ δᵣ (R.functor.obj p) x d) ≫
        a ⊴ₗ ((R.functor.map f).app x ⊵ᵣ d)
    rw [reassoc_of% h1, Category.assoc, ← MonoidalLeftAction.actionHomRight_comp,
      ← MonoidalLeftAction.actionHomRight_comp, h2]
  · intro p p' f
    have h1 := hr₂ (a ⊴ₗ f) x d
    have h2 := δₗ_naturality_right (R.functor.flip.obj x) a f
    have h3 := PrTensorLemmas.actionHomRight_actionHomLeft_middleAssocIso_hom a
      ((R.functor.map f).app x) d
    dsimp only [Functor.flip_obj_map, Functor.flip_obj_obj] at h2
    change (R.functor.map (a ⊴ₗ f)).app (x ⊙ᵣ d) ≫ δᵣ (R.functor.obj (a ⊙ₗ p')) x d ≫
        δₗ (R.functor.flip.obj x) a p' ⊵ᵣ d ≫
          (BimoduleCategory.middleAssocIso a ((R.functor.obj p').obj x) d).hom =
      (δᵣ (R.functor.obj (a ⊙ₗ p)) x d ≫ δₗ (R.functor.flip.obj x) a p ⊵ᵣ d ≫
          (BimoduleCategory.middleAssocIso a ((R.functor.obj p).obj x) d).hom) ≫
        a ⊴ₗ ((R.functor.map f).app x ⊵ᵣ d)
    simp only [Category.assoc]
    rw [reassoc_of% h1, ← MonoidalRightAction.comp_actionHomLeft_assoc, h2,
      MonoidalRightAction.comp_actionHomLeft_assoc, h3]
  · intro m n
    have h1 := hr m n x d
    have h2 := hl a m n (x ⊙ᵣ d)
    have h3 := hbY.1 a m (δᵣ (bQ.functor.obj n) x d)
    have h4 := hbY.2.2.1 a m ((bQ.functor.obj n).obj x) d
    have h5 := hr₂ (δₗ (bP.functor.flip.obj n) a m) x d
    have h6 := PrTensorLemmas.actionHomRight_actionHomLeft_middleAssocIso_hom a
      (ψ m n x).hom d
    have h7 := hl a m n x
    have h8 := hr (a ⊙ₗ m) n x d
    dsimp only [Functor.flip_obj_obj] at h5
    change δₗ (R.functor.flip.obj (x ⊙ᵣ d)) a ((bP.functor.obj m).obj n) ≫
        a ⊴ₗ δᵣ (R.functor.obj ((bP.functor.obj m).obj n)) x d =
      δᵣ (R.functor.obj (a ⊙ₗ (bP.functor.obj m).obj n)) x d ≫
        δₗ (R.functor.flip.obj x) a ((bP.functor.obj m).obj n) ⊵ᵣ d ≫
          (BimoduleCategory.middleAssocIso a
            ((R.functor.obj ((bP.functor.obj m).obj n)).obj x) d).hom
    rw [← cancel_epi ((R.functor.map (δₗ (bP.functor.flip.obj n) a m)).app (x ⊙ᵣ d)),
      ← cancel_mono (a ⊴ₗ ((ψ m n x).hom ⊵ᵣ d))]
    simp only [Category.assoc]
    rw [← MonoidalLeftAction.actionHomRight_comp, h1,
      MonoidalLeftAction.actionHomRight_comp, MonoidalLeftAction.actionHomRight_comp,
      reassoc_of% h2, ← reassoc_of% h3, h4, reassoc_of% h5, ← h6,
      ← MonoidalRightAction.comp_actionHomLeft_assoc,
      ← MonoidalRightAction.comp_actionHomLeft_assoc, Category.assoc, h7,
      MonoidalRightAction.comp_actionHomLeft_assoc, reassoc_of% h8]

omit [MonoidalRightAction D K] [BimoduleCategory C D K]
  [∀ n : N, Functor.RightLinear (bQ.functor.obj n) D] in
/-- The left lineators of the re-bracketing functor `R` commute with its balancing up to the
middle associator of `P`: the fourth compatibility of a balanced functor of bimodule
categories. -/
theorem IsRightBracketing.balancing_δₗ (hψ : IsRightBracketing bP bQ bY R ψ)
    (hP : IsRelativeDeligneProduct k bP)
    (hY : ∃ a : Abelian Y, a.toPreadditive = ‹Preadditive Y›)
    (hbP : bP.IsBimoduleBalanced A C) (hbY : bY.IsBimoduleBalanced A D)
    (hPl : ∀ a : A, IsRightExactLinear k ((MonoidalLeftAction.curriedAction A P).obj a))
    (hPr : ∀ c : C, IsRightExactLinear k ((MonoidalRightAction.curriedAction C P).obj c))
    (hYl : ∀ a : A, IsRightExactLinear k ((MonoidalLeftAction.curriedAction A Y).obj a))
    [∀ x : K, Functor.LeftLinear (R.functor.flip.obj x) A]
    (hl : ∀ (α : A) (m : M) (n : N) (x : K),
      (R.functor.map (δₗ (bP.functor.flip.obj n) α m)).app x ≫
          δₗ (R.functor.flip.obj x) α ((bP.functor.obj m).obj n) ≫ α ⊴ₗ (ψ m n x).hom =
        (ψ (α ⊙ₗ m) n x).hom ≫ δₗ (bY.functor.flip.obj ((bQ.functor.obj n).obj x)) α m)
    (a : A) (p : P) (γ : C) (x : K) :
    (R.balancing (a ⊙ₗ p) γ x).hom ≫ δₗ (R.functor.flip.obj (γ ⊙ₗ x)) a p =
      (R.functor.map (BimoduleCategory.middleAssocIso a p γ).hom).app x ≫
        δₗ (R.functor.flip.obj x) a (p ⊙ᵣ γ) ≫ a ⊴ₗ (R.balancing p γ x).hom := by
  refine hP.eq_of_naturality hY
    (H := (MonoidalLeftAction.curriedAction A P).obj a ⋙
      (MonoidalRightAction.curriedAction C P).obj γ ⋙ R.functor.flip.obj x)
    (H' := R.functor.flip.obj (γ ⊙ₗ x) ⋙ (MonoidalLeftAction.curriedAction A Y).obj a)
    ((hPl a).comp ((hPr γ).comp (R.isRightExactBilinear.2 x)))
    ((R.isRightExactBilinear.2 (γ ⊙ₗ x)).comp (hYl a))
    (a := fun p => (R.balancing (a ⊙ₗ p) γ x).hom ≫ δₗ (R.functor.flip.obj (γ ⊙ₗ x)) a p)
    (b := fun p => (R.functor.map (BimoduleCategory.middleAssocIso a p γ).hom).app x ≫
      δₗ (R.functor.flip.obj x) a (p ⊙ᵣ γ) ≫ a ⊴ₗ (R.balancing p γ x).hom) ?_ ?_ ?_ p
  · intro p p' f
    have h1 := PrTensorLemmas.balancing_hom_naturality_left R (a ⊴ₗ f) γ x
    have h2 := δₗ_naturality_right (R.functor.flip.obj (γ ⊙ₗ x)) a f
    dsimp only [Functor.flip_obj_map, Functor.flip_obj_obj] at h2
    change (R.functor.map ((a ⊴ₗ f) ⊵ᵣ γ)).app x ≫ (R.balancing (a ⊙ₗ p') γ x).hom ≫
        δₗ (R.functor.flip.obj (γ ⊙ₗ x)) a p' =
      ((R.balancing (a ⊙ₗ p) γ x).hom ≫ δₗ (R.functor.flip.obj (γ ⊙ₗ x)) a p) ≫
        a ⊴ₗ (R.functor.map f).app (γ ⊙ₗ x)
    rw [reassoc_of% h1, h2, Category.assoc]
  · intro p p' f
    have h1 : (R.functor.map ((a ⊴ₗ f) ⊵ᵣ γ)).app x ≫
        (R.functor.map (BimoduleCategory.middleAssocIso a p' γ).hom).app x =
        (R.functor.map (BimoduleCategory.middleAssocIso a p γ).hom).app x ≫
          (R.functor.map (a ⊴ₗ (f ⊵ᵣ γ))).app x := by
      simp only [← NatTrans.comp_app, ← Functor.map_comp]
      rw [PrTensorLemmas.actionHomRight_actionHomLeft_middleAssocIso_hom a f γ]
    have h2 := δₗ_naturality_right (R.functor.flip.obj x) a (f ⊵ᵣ γ)
    have h3 := PrTensorLemmas.balancing_hom_naturality_left R f γ x
    dsimp only [Functor.flip_obj_map, Functor.flip_obj_obj] at h2
    change (R.functor.map ((a ⊴ₗ f) ⊵ᵣ γ)).app x ≫
        (R.functor.map (BimoduleCategory.middleAssocIso a p' γ).hom).app x ≫
          δₗ (R.functor.flip.obj x) a (p' ⊙ᵣ γ) ≫ a ⊴ₗ (R.balancing p' γ x).hom =
      ((R.functor.map (BimoduleCategory.middleAssocIso a p γ).hom).app x ≫
          δₗ (R.functor.flip.obj x) a (p ⊙ᵣ γ) ≫ a ⊴ₗ (R.balancing p γ x).hom) ≫
        a ⊴ₗ (R.functor.map f).app (γ ⊙ₗ x)
    simp only [Category.assoc]
    rw [reassoc_of% h1, reassoc_of% h2, ← MonoidalLeftAction.actionHomRight_comp,
      ← MonoidalLeftAction.actionHomRight_comp, h3]
  · intro m n
    have k1 := PrTensorLemmas.balancing_hom_naturality_left R
      (δₗ (bP.functor.flip.obj n) a m) γ x
    have k2 := hl a m n (γ ⊙ₗ x)
    have k3 := hψ.2.2.2.2 (a ⊙ₗ m) n γ x
    have k4 := hbY.1 a m (bQ.balancing n γ x).hom
    have k5 : (R.functor.map (δᵣ (bP.functor.obj (a ⊙ₗ m)) n γ)).app x ≫
        (R.functor.map (δₗ (bP.functor.flip.obj n) a m ⊵ᵣ γ)).app x ≫
          (R.functor.map (BimoduleCategory.middleAssocIso a
            ((bP.functor.obj m).obj n) γ).hom).app x =
        (R.functor.map (δₗ (bP.functor.flip.obj (n ⊙ᵣ γ)) a m)).app x ≫
          (R.functor.map (a ⊴ₗ δᵣ (bP.functor.obj m) n γ)).app x := by
      simp only [← NatTrans.comp_app, ← Functor.map_comp]
      rw [hbP.2.2.1 a m n γ]
    have k6 := δₗ_naturality_right (R.functor.flip.obj x) a (δᵣ (bP.functor.obj m) n γ)
    have k7 := hψ.2.2.2.2 m n γ x
    have k8 := hl a m (n ⊙ᵣ γ) x
    dsimp only [Functor.flip_obj_map, Functor.flip_obj_obj] at k1 k6
    change (R.balancing (a ⊙ₗ (bP.functor.obj m).obj n) γ x).hom ≫
        δₗ (R.functor.flip.obj (γ ⊙ₗ x)) a ((bP.functor.obj m).obj n) =
      (R.functor.map (BimoduleCategory.middleAssocIso a
          ((bP.functor.obj m).obj n) γ).hom).app x ≫
        δₗ (R.functor.flip.obj x) a ((bP.functor.obj m).obj n ⊙ᵣ γ) ≫
          a ⊴ₗ (R.balancing ((bP.functor.obj m).obj n) γ x).hom
    rw [← cancel_epi ((R.functor.map (δₗ (bP.functor.flip.obj n) a m ⊵ᵣ γ)).app x),
      ← cancel_epi ((R.functor.map (δᵣ (bP.functor.obj (a ⊙ₗ m)) n γ)).app x),
      ← cancel_mono (a ⊴ₗ (ψ m n (γ ⊙ₗ x)).hom)]
    simp only [Category.assoc]
    rw [reassoc_of% k1, k2, reassoc_of% k3, k4, reassoc_of% k5, reassoc_of% k6,
      ← MonoidalLeftAction.actionHomRight_comp, ← MonoidalLeftAction.actionHomRight_comp,
      k7, MonoidalLeftAction.actionHomRight_comp, reassoc_of% k8]

/-- The right lineators of the re-bracketing functor `R` commute with its balancing up to the
middle associator of `K`: the fifth compatibility of a balanced functor of bimodule
categories. -/
theorem IsRightBracketing.balancing_δᵣ (hψ : IsRightBracketing bP bQ bY R ψ)
    (hP : IsRelativeDeligneProduct k bP)
    (hY : ∃ a : Abelian Y, a.toPreadditive = ‹Preadditive Y›)
    (hbQ : bQ.IsBimoduleBalanced B D)
    (hPr : ∀ c : C, IsRightExactLinear k ((MonoidalRightAction.curriedAction C P).obj c))
    (hYr : ∀ d : D, IsRightExactLinear k ((MonoidalRightAction.curriedAction D Y).obj d))
    [∀ p : P, Functor.RightLinear (R.functor.obj p) D]
    (hr₂ : ∀ {p p' : P} (f : p ⟶ p') (x : K) (d : D),
      (R.functor.map f).app (x ⊙ᵣ d) ≫ δᵣ (R.functor.obj p') x d =
        δᵣ (R.functor.obj p) x d ≫ (R.functor.map f).app x ⊵ᵣ d)
    (hr : ∀ (m : M) (n : N) (x : K) (d : D),
      δᵣ (R.functor.obj ((bP.functor.obj m).obj n)) x d ≫ (ψ m n x).hom ⊵ᵣ d =
        (ψ m n (x ⊙ᵣ d)).hom ≫ (bY.functor.obj m).map (δᵣ (bQ.functor.obj n) x d) ≫
          δᵣ (bY.functor.obj m) ((bQ.functor.obj n).obj x) d)
    (p : P) (γ : C) (x : K) (d : D) :
    (R.balancing p γ (x ⊙ᵣ d)).hom ≫
        (R.functor.obj p).map (BimoduleCategory.middleAssocIso γ x d).inv ≫
          δᵣ (R.functor.obj p) (γ ⊙ₗ x) d =
      δᵣ (R.functor.obj (p ⊙ᵣ γ)) x d ≫ (R.balancing p γ x).hom ⊵ᵣ d := by
  refine hP.eq_of_naturality hY
    (H := (MonoidalRightAction.curriedAction C P).obj γ ⋙ R.functor.flip.obj (x ⊙ᵣ d))
    (H' := R.functor.flip.obj (γ ⊙ₗ x) ⋙ (MonoidalRightAction.curriedAction D Y).obj d)
    ((hPr γ).comp (R.isRightExactBilinear.2 (x ⊙ᵣ d)))
    ((R.isRightExactBilinear.2 (γ ⊙ₗ x)).comp (hYr d))
    (a := fun p => (R.balancing p γ (x ⊙ᵣ d)).hom ≫
      (R.functor.obj p).map (BimoduleCategory.middleAssocIso γ x d).inv ≫
        δᵣ (R.functor.obj p) (γ ⊙ₗ x) d)
    (b := fun p => δᵣ (R.functor.obj (p ⊙ᵣ γ)) x d ≫ (R.balancing p γ x).hom ⊵ᵣ d) ?_ ?_ ?_ p
  · intro p p' f
    have h1 := PrTensorLemmas.balancing_hom_naturality_left R f γ (x ⊙ᵣ d)
    have h2 := (R.functor.map f).naturality (BimoduleCategory.middleAssocIso γ x d).inv
    have h3 := hr₂ f (γ ⊙ₗ x) d
    change (R.functor.map (f ⊵ᵣ γ)).app (x ⊙ᵣ d) ≫ (R.balancing p' γ (x ⊙ᵣ d)).hom ≫
        (R.functor.obj p').map (BimoduleCategory.middleAssocIso γ x d).inv ≫
          δᵣ (R.functor.obj p') (γ ⊙ₗ x) d =
      ((R.balancing p γ (x ⊙ᵣ d)).hom ≫
          (R.functor.obj p).map (BimoduleCategory.middleAssocIso γ x d).inv ≫
            δᵣ (R.functor.obj p) (γ ⊙ₗ x) d) ≫
        (R.functor.map f).app (γ ⊙ₗ x) ⊵ᵣ d
    simp only [Category.assoc]
    rw [reassoc_of% h1, ← reassoc_of% h2, h3]
  · intro p p' f
    have h1 := hr₂ (f ⊵ᵣ γ) x d
    have h2 := PrTensorLemmas.balancing_hom_naturality_left R f γ x
    change (R.functor.map (f ⊵ᵣ γ)).app (x ⊙ᵣ d) ≫ δᵣ (R.functor.obj (p' ⊙ᵣ γ)) x d ≫
        (R.balancing p' γ x).hom ⊵ᵣ d =
      (δᵣ (R.functor.obj (p ⊙ᵣ γ)) x d ≫ (R.balancing p γ x).hom ⊵ᵣ d) ≫
        (R.functor.map f).app (γ ⊙ₗ x) ⊵ᵣ d
    rw [reassoc_of% h1, Category.assoc, ← MonoidalRightAction.comp_actionHomLeft,
      ← MonoidalRightAction.comp_actionHomLeft, h2]
  · intro m n
    have j1 := hr m n (γ ⊙ₗ x) d
    have j2 := hψ.2.2.1 m n (BimoduleCategory.middleAssocIso γ x d).inv
    have j3 := hψ.2.2.2.2 m n γ (x ⊙ᵣ d)
    have j4 : (bY.functor.obj m).map (bQ.balancing n γ (x ⊙ᵣ d)).hom ≫
        (bY.functor.obj m).map
            ((bQ.functor.obj n).map (BimoduleCategory.middleAssocIso γ x d).inv) ≫
          (bY.functor.obj m).map (δᵣ (bQ.functor.obj n) (γ ⊙ₗ x) d) =
        (bY.functor.obj m).map (δᵣ (bQ.functor.obj (n ⊙ᵣ γ)) x d) ≫
          (bY.functor.obj m).map ((bQ.balancing n γ x).hom ⊵ᵣ d) := by
      simp only [← Functor.map_comp]
      rw [hbQ.2.2.2.2 n γ x d]
    have j5 := δᵣ_naturality_left (bY.functor.obj m) (bQ.balancing n γ x).hom d
    have j6 := hr₂ (δᵣ (bP.functor.obj m) n γ) x d
    have j7 := hψ.2.2.2.2 m n γ x
    have j8 := hr m (n ⊙ᵣ γ) x d
    change (R.balancing ((bP.functor.obj m).obj n) γ (x ⊙ᵣ d)).hom ≫
        (R.functor.obj ((bP.functor.obj m).obj n)).map
            (BimoduleCategory.middleAssocIso γ x d).inv ≫
          δᵣ (R.functor.obj ((bP.functor.obj m).obj n)) (γ ⊙ₗ x) d =
      δᵣ (R.functor.obj ((bP.functor.obj m).obj n ⊙ᵣ γ)) x d ≫
        (R.balancing ((bP.functor.obj m).obj n) γ x).hom ⊵ᵣ d
    rw [← cancel_epi ((R.functor.map (δᵣ (bP.functor.obj m) n γ)).app (x ⊙ᵣ d)),
      ← cancel_mono ((ψ m n (γ ⊙ₗ x)).hom ⊵ᵣ d)]
    simp only [Category.assoc]
    rw [j1, reassoc_of% j2, reassoc_of% j3, reassoc_of% j4, j5, reassoc_of% j6,
      ← MonoidalRightAction.comp_actionHomLeft, ← MonoidalRightAction.comp_actionHomLeft,
      j7, MonoidalRightAction.comp_actionHomLeft, reassoc_of% j8]

/-- A re-bracketing functor `R : P × K → Y`, `R (bP (m, n), x) ≅ bY (m, bQ (n, x))`, of a
triple relative Deligne tensor product of bimodule categories is a balanced functor of
bimodule categories, for left linear structures on the functors `R (-, x)` and right linear
structures on the functors `R (p, -)` whose lineators at the objects `bP (m, n)` are those of
`bP`, `bQ` and `bY` conjugated by `ψ` (`hl`, `hr`), the right lineators being natural in `p`
(`hr₂`). -/
theorem IsRightBracketing.isBimoduleBalanced (hψ : IsRightBracketing bP bQ bY R ψ)
    (hP : IsRelativeDeligneProduct k bP)
    (hY : ∃ a : Abelian Y, a.toPreadditive = ‹Preadditive Y›)
    (hbP : bP.IsBimoduleBalanced A C) (hbQ : bQ.IsBimoduleBalanced B D)
    (hbY : bY.IsBimoduleBalanced A D)
    (hPl : ∀ a : A, IsRightExactLinear k ((MonoidalLeftAction.curriedAction A P).obj a))
    (hPr : ∀ c : C, IsRightExactLinear k ((MonoidalRightAction.curriedAction C P).obj c))
    (hYl : ∀ a : A, IsRightExactLinear k ((MonoidalLeftAction.curriedAction A Y).obj a))
    (hYr : ∀ d : D, IsRightExactLinear k ((MonoidalRightAction.curriedAction D Y).obj d))
    [∀ x : K, Functor.LeftLinear (R.functor.flip.obj x) A]
    [∀ p : P, Functor.RightLinear (R.functor.obj p) D]
    (hl : ∀ (α : A) (m : M) (n : N) (x : K),
      (R.functor.map (δₗ (bP.functor.flip.obj n) α m)).app x ≫
          δₗ (R.functor.flip.obj x) α ((bP.functor.obj m).obj n) ≫ α ⊴ₗ (ψ m n x).hom =
        (ψ (α ⊙ₗ m) n x).hom ≫ δₗ (bY.functor.flip.obj ((bQ.functor.obj n).obj x)) α m)
    (hr₂ : ∀ {p p' : P} (f : p ⟶ p') (x : K) (d : D),
      (R.functor.map f).app (x ⊙ᵣ d) ≫ δᵣ (R.functor.obj p') x d =
        δᵣ (R.functor.obj p) x d ≫ (R.functor.map f).app x ⊵ᵣ d)
    (hr : ∀ (m : M) (n : N) (x : K) (d : D),
      δᵣ (R.functor.obj ((bP.functor.obj m).obj n)) x d ≫ (ψ m n x).hom ⊵ᵣ d =
        (ψ m n (x ⊙ᵣ d)).hom ≫ (bY.functor.obj m).map (δᵣ (bQ.functor.obj n) x d) ≫
          δᵣ (bY.functor.obj m) ((bQ.functor.obj n).obj x) d) :
    R.IsBimoduleBalanced A D :=
  ⟨fun a p _ _ g => hψ.δₗ_naturality_snd hP hY hbY hPl hYl hl a p g,
    fun f x d => hr₂ f x d,
    fun a p x d =>
      IsRightBracketing.δₗ_δᵣ_middleAssocIso hP hY hbY hPl hYl hYr hl hr₂ hr a p x d,
    fun a p γ x => hψ.balancing_δₗ hP hY hbP hbY hPl hPr hYl hl a p γ x,
    fun p γ x d => hψ.balancing_δᵣ hP hY hbQ hPr hYr hr₂ hr p γ x d⟩

end TensorCat
