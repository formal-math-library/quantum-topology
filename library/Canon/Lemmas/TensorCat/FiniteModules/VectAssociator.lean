/-
Over vector spaces, a natural isomorphism between the two ways of composing three bimodule
categories is automatically an associator.
-/
import Canon.Lemmas.TensorCat.FiniteModules.VectCoherence
import Canon.TensorCat.BimoduleAssociator

/-!
# Associators over vector spaces

Let the monoidal category `FGModuleCat k` of finite-dimensional vector spaces act on
`k`-linear categories, by actions that are right exact and linear in each variable.

* `isAssociator_of_natIso`: a bimodule functor is an associator as soon as
  `a (bX (bP (m, n), x)) ≅ bY (m, bQ (n, x))` naturally: by `eq_of_natural_of_unit` the
  compatibility with the balancings and with the lineators is decided at the unit object.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u

namespace TensorCat.FiniteModules

section Associator

variable {k : Type w} [Field k]
variable {M : Type (w + 1)} [Category.{w} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction (FGModuleCat.{w} k) M] [MonoidalRightAction (FGModuleCat.{w} k) M]
  [BimoduleCategory (FGModuleCat.{w} k) (FGModuleCat.{w} k) M]
variable {N : Type (w + 1)} [Category.{w} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction (FGModuleCat.{w} k) N] [MonoidalRightAction (FGModuleCat.{w} k) N]
  [BimoduleCategory (FGModuleCat.{w} k) (FGModuleCat.{w} k) N]
variable {Z : Type (w + 1)} [Category.{w} Z] [Preadditive Z] [Linear k Z]
  [MonoidalLeftAction (FGModuleCat.{w} k) Z] [MonoidalRightAction (FGModuleCat.{w} k) Z]
  [BimoduleCategory (FGModuleCat.{w} k) (FGModuleCat.{w} k) Z]
variable {P : Type (w + 1)} [Category.{w} P] [Preadditive P] [Linear k P]
  [MonoidalLeftAction (FGModuleCat.{w} k) P] [MonoidalRightAction (FGModuleCat.{w} k) P]
  [BimoduleCategory (FGModuleCat.{w} k) (FGModuleCat.{w} k) P]
variable {Q : Type (w + 1)} [Category.{w} Q] [Preadditive Q] [Linear k Q]
  [MonoidalLeftAction (FGModuleCat.{w} k) Q] [MonoidalRightAction (FGModuleCat.{w} k) Q]
  [BimoduleCategory (FGModuleCat.{w} k) (FGModuleCat.{w} k) Q]
variable {X : Type (w + 1)} [Category.{w} X] [Preadditive X] [Linear k X]
  [MonoidalLeftAction (FGModuleCat.{w} k) X] [MonoidalRightAction (FGModuleCat.{w} k) X]
  [BimoduleCategory (FGModuleCat.{w} k) (FGModuleCat.{w} k) X]
variable {Y : Type (w + 1)} [Category.{w} Y] [Preadditive Y] [Linear k Y]
  [MonoidalLeftAction (FGModuleCat.{w} k) Y] [MonoidalRightAction (FGModuleCat.{w} k) Y]
  [BimoduleCategory (FGModuleCat.{w} k) (FGModuleCat.{w} k) Y]

/-- Over finite-dimensional vector spaces, a bimodule functor `a` is an associator for four
balanced functors, whose functors of one variable are linear for the outer actions, as soon
as there are isomorphisms `a (bX (bP (m, n), x)) ≅ bY (m, bQ (n, x))` natural in the three
variables: their compatibility with the balancings and with the lineators is automatic. The
actions of vector spaces on the three source categories are assumed right exact and linear
in each variable. -/
theorem isAssociator_of_natIso
    (hMl : IsRightExactBilinear k (MonoidalLeftAction.curriedAction (FGModuleCat.{w} k) M))
    (hMr : IsRightExactBilinear k (MonoidalRightAction.curriedAction (FGModuleCat.{w} k) M))
    (hNr : IsRightExactBilinear k (MonoidalRightAction.curriedAction (FGModuleCat.{w} k) N))
    (hZr : IsRightExactBilinear k (MonoidalRightAction.curriedAction (FGModuleCat.{w} k) Z))
    (bP : BalancedFunctor k (FGModuleCat.{w} k) M N P)
    [∀ n : N, Functor.LeftLinear (bP.functor.flip.obj n) (FGModuleCat.{w} k)]
    [∀ m : M, Functor.RightLinear (bP.functor.obj m) (FGModuleCat.{w} k)]
    (bX : BalancedFunctor k (FGModuleCat.{w} k) P Z X)
    [∀ x : Z, Functor.LeftLinear (bX.functor.flip.obj x) (FGModuleCat.{w} k)]
    [∀ p : P, Functor.RightLinear (bX.functor.obj p) (FGModuleCat.{w} k)]
    (bQ : BalancedFunctor k (FGModuleCat.{w} k) N Z Q)
    [∀ x : Z, Functor.LeftLinear (bQ.functor.flip.obj x) (FGModuleCat.{w} k)]
    [∀ n : N, Functor.RightLinear (bQ.functor.obj n) (FGModuleCat.{w} k)]
    (bY : BalancedFunctor k (FGModuleCat.{w} k) M Q Y)
    [∀ q : Q, Functor.LeftLinear (bY.functor.flip.obj q) (FGModuleCat.{w} k)]
    [∀ m : M, Functor.RightLinear (bY.functor.obj m) (FGModuleCat.{w} k)]
    (a : BimoduleFunctor k (FGModuleCat.{w} k) (FGModuleCat.{w} k) X Y)
    (e : ∀ (m : M) (n : N) (x : Z),
      a.toFunctor.obj ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x) ≅
        (bY.functor.obj m).obj ((bQ.functor.obj n).obj x))
    (he : ∀ {m m' : M} {n n' : N} {x x' : Z} (f : m ⟶ m') (g : n ⟶ n') (h : x ⟶ x'),
      a.toFunctor.map ((bX.functor.map ((bP.functor.map f).app n ≫
            (bP.functor.obj m').map g)).app x ≫
          (bX.functor.obj ((bP.functor.obj m').obj n')).map h) ≫ (e m' n' x').hom =
        (e m n x).hom ≫ (bY.functor.map f).app ((bQ.functor.obj n).obj x) ≫
          (bY.functor.obj m').map ((bQ.functor.map g).app x ≫ (bQ.functor.obj n').map h))
    (hbP : bP.IsBimoduleBalanced (FGModuleCat.{w} k) (FGModuleCat.{w} k))
    (hbX : bX.IsBimoduleBalanced (FGModuleCat.{w} k) (FGModuleCat.{w} k))
    (hbQ : bQ.IsBimoduleBalanced (FGModuleCat.{w} k) (FGModuleCat.{w} k))
    (hbY : bY.IsBimoduleBalanced (FGModuleCat.{w} k) (FGModuleCat.{w} k)) :
    IsAssociator bP bX bQ bY a := by
  have he₁ : ∀ {m m' : M} (f : m ⟶ m') (n : N) (x : Z),
      a.toFunctor.map ((bX.functor.map ((bP.functor.map f).app n)).app x) ≫ (e m' n x).hom =
        (e m n x).hom ≫ (bY.functor.map f).app ((bQ.functor.obj n).obj x) := by
    intro m m' f n x
    have h := he f (𝟙 n) (𝟙 x)
    simpa using h
  have he₂ : ∀ (m : M) {n n' : N} (g : n ⟶ n') (x : Z),
      a.toFunctor.map ((bX.functor.map ((bP.functor.obj m).map g)).app x) ≫ (e m n' x).hom =
        (e m n x).hom ≫ (bY.functor.obj m).map ((bQ.functor.map g).app x) := by
    intro m n n' g x
    have h := he (𝟙 m) g (𝟙 x)
    simpa using h
  have he₃ : ∀ (m : M) (n : N) {x x' : Z} (h : x ⟶ x'),
      a.toFunctor.map ((bX.functor.obj ((bP.functor.obj m).obj n)).map h) ≫ (e m n x').hom =
        (e m n x).hom ≫ (bY.functor.obj m).map ((bQ.functor.obj n).map h) := by
    intro m n x x' h
    have h' := he (𝟙 m) (𝟙 n) h
    simpa using h'
  refine ⟨hbP, hbX, hbQ, hbY, e, he, ?_, ?_, ?_, ?_⟩
  · intro m β n x
    refine eq_of_natural_of_unit
      (Φ := (((MonoidalRightAction.curriedAction (FGModuleCat.{w} k) M).flip.obj m ⋙
        bP.functor.flip.obj n) ⋙ bX.functor.flip.obj x) ⋙ a.toFunctor)
      (Ψ := (MonoidalLeftAction.curriedAction (FGModuleCat.{w} k) Q).flip.obj
        ((bQ.functor.obj n).obj x) ⋙ bY.functor.obj m)
      ((((hMr.2 m).comp (bP.isRightExactBilinear.2 n)).comp
        (bX.isRightExactBilinear.2 x)).comp a.isRightExactLinear)
      (fun V => a.toFunctor.map ((bX.functor.map (bP.balancing m V n).hom).app x) ≫
        (e m (V ⊙ₗ n) x).hom ≫ (bY.functor.obj m).map (δₗ (bQ.functor.flip.obj x) V n))
      (fun V => (e (m ⊙ᵣ V) n x).hom ≫
        (bY.balancing m V ((bQ.functor.obj n).obj x)).hom) ?_ ?_ ?_ β
    · intro V V' f
      change a.toFunctor.map ((bX.functor.map ((bP.functor.map (m ⊴ᵣ f)).app n)).app x) ≫
          a.toFunctor.map ((bX.functor.map (bP.balancing m V' n).hom).app x) ≫
            (e m (V' ⊙ₗ n) x).hom ≫ (bY.functor.obj m).map (δₗ (bQ.functor.flip.obj x) V' n) =
        (a.toFunctor.map ((bX.functor.map (bP.balancing m V n).hom).app x) ≫
          (e m (V ⊙ₗ n) x).hom ≫ (bY.functor.obj m).map (δₗ (bQ.functor.flip.obj x) V n)) ≫
            (bY.functor.obj m).map (f ⊵ₗ (bQ.functor.obj n).obj x)
      rw [← a.toFunctor.map_comp_assoc, ← NatTrans.comp_app, ← Functor.map_comp,
        balancing_naturality_middle, Functor.map_comp, NatTrans.comp_app,
        a.toFunctor.map_comp_assoc, reassoc_of% he₂ m (f ⊵ₗ n) x, ← Functor.map_comp,
        leftLineator_naturality_left, Functor.map_comp]
      simp only [Category.assoc]
    · intro V V' f
      change a.toFunctor.map ((bX.functor.map ((bP.functor.map (m ⊴ᵣ f)).app n)).app x) ≫
          (e (m ⊙ᵣ V') n x).hom ≫ (bY.balancing m V' ((bQ.functor.obj n).obj x)).hom =
        ((e (m ⊙ᵣ V) n x).hom ≫ (bY.balancing m V ((bQ.functor.obj n).obj x)).hom) ≫
          (bY.functor.obj m).map (f ⊵ₗ (bQ.functor.obj n).obj x)
      rw [reassoc_of% he₁ (m ⊴ᵣ f) n x, balancing_naturality_middle, Category.assoc]
    · change a.toFunctor.map
            ((bX.functor.map (bP.balancing m (𝟙_ (FGModuleCat.{w} k)) n).hom).app x) ≫
          (e m (𝟙_ (FGModuleCat.{w} k) ⊙ₗ n) x).hom ≫
            (bY.functor.obj m).map (δₗ (bQ.functor.flip.obj x) (𝟙_ (FGModuleCat.{w} k)) n) =
        (e (m ⊙ᵣ 𝟙_ (FGModuleCat.{w} k)) n x).hom ≫
          (bY.balancing m (𝟙_ (FGModuleCat.{w} k)) ((bQ.functor.obj n).obj x)).hom
      rw [← cancel_mono ((bY.functor.obj m).map
        (λₗ[FGModuleCat.{w} k] ((bQ.functor.obj n).obj x)).hom)]
      simp only [Category.assoc]
      rw [← Functor.map_comp, leftLineator_unit, ← he₂, ← a.toFunctor.map_comp_assoc,
        ← NatTrans.comp_app, ← Functor.map_comp, bP.triangle, bY.triangle, ← he₁]
  · intro m n γ x
    refine eq_of_natural_of_unit
      (Φ := (((MonoidalRightAction.curriedAction (FGModuleCat.{w} k) N).flip.obj n ⋙
        bP.functor.obj m) ⋙ bX.functor.flip.obj x) ⋙ a.toFunctor)
      (Ψ := ((MonoidalLeftAction.curriedAction (FGModuleCat.{w} k) Z).flip.obj x ⋙
        bQ.functor.obj n) ⋙ bY.functor.obj m)
      ((((hNr.2 n).comp (bP.isRightExactBilinear.1 m)).comp
        (bX.isRightExactBilinear.2 x)).comp a.isRightExactLinear)
      (fun V => a.toFunctor.map ((bX.functor.map (δᵣ (bP.functor.obj m) n V)).app x ≫
        (bX.balancing ((bP.functor.obj m).obj n) V x).hom) ≫ (e m n (V ⊙ₗ x)).hom)
      (fun V => (e m (n ⊙ᵣ V) x).hom ≫
        (bY.functor.obj m).map (bQ.balancing n V x).hom) ?_ ?_ ?_ γ
    · intro V V' f
      change a.toFunctor.map ((bX.functor.map ((bP.functor.obj m).map (n ⊴ᵣ f))).app x) ≫
          a.toFunctor.map ((bX.functor.map (δᵣ (bP.functor.obj m) n V')).app x ≫
            (bX.balancing ((bP.functor.obj m).obj n) V' x).hom) ≫ (e m n (V' ⊙ₗ x)).hom =
        (a.toFunctor.map ((bX.functor.map (δᵣ (bP.functor.obj m) n V)).app x ≫
          (bX.balancing ((bP.functor.obj m).obj n) V x).hom) ≫ (e m n (V ⊙ₗ x)).hom) ≫
            (bY.functor.obj m).map ((bQ.functor.obj n).map (f ⊵ₗ x))
      have h1 : a.toFunctor.map ((bX.functor.map ((bP.functor.obj m).map (n ⊴ᵣ f))).app x) ≫
          a.toFunctor.map ((bX.functor.map (δᵣ (bP.functor.obj m) n V')).app x) =
          a.toFunctor.map ((bX.functor.map (δᵣ (bP.functor.obj m) n V)).app x) ≫
            a.toFunctor.map ((bX.functor.map ((bP.functor.obj m).obj n ⊴ᵣ f)).app x) := by
        rw [← a.toFunctor.map_comp, ← NatTrans.comp_app, ← Functor.map_comp,
          rightLineator_naturality_right, Functor.map_comp, NatTrans.comp_app,
          a.toFunctor.map_comp]
      have h2 : a.toFunctor.map ((bX.functor.map ((bP.functor.obj m).obj n ⊴ᵣ f)).app x) ≫
          a.toFunctor.map (bX.balancing ((bP.functor.obj m).obj n) V' x).hom =
          a.toFunctor.map (bX.balancing ((bP.functor.obj m).obj n) V x).hom ≫
            a.toFunctor.map ((bX.functor.obj ((bP.functor.obj m).obj n)).map (f ⊵ₗ x)) := by
        rw [← a.toFunctor.map_comp, balancing_naturality_middle, a.toFunctor.map_comp]
      simp only [Functor.map_comp, Category.assoc]
      rw [reassoc_of% h1, reassoc_of% h2, he₃]
    · intro V V' f
      change a.toFunctor.map ((bX.functor.map ((bP.functor.obj m).map (n ⊴ᵣ f))).app x) ≫
          (e m (n ⊙ᵣ V') x).hom ≫ (bY.functor.obj m).map (bQ.balancing n V' x).hom =
        ((e m (n ⊙ᵣ V) x).hom ≫ (bY.functor.obj m).map (bQ.balancing n V x).hom) ≫
          (bY.functor.obj m).map ((bQ.functor.obj n).map (f ⊵ₗ x))
      rw [reassoc_of% he₂ m (n ⊴ᵣ f) x, ← Functor.map_comp, balancing_naturality_middle,
        Functor.map_comp, Category.assoc]
    · change a.toFunctor.map
            ((bX.functor.map (δᵣ (bP.functor.obj m) n (𝟙_ (FGModuleCat.{w} k)))).app x ≫
              (bX.balancing ((bP.functor.obj m).obj n) (𝟙_ (FGModuleCat.{w} k)) x).hom) ≫
          (e m n (𝟙_ (FGModuleCat.{w} k) ⊙ₗ x)).hom =
        (e m (n ⊙ᵣ 𝟙_ (FGModuleCat.{w} k)) x).hom ≫
          (bY.functor.obj m).map (bQ.balancing n (𝟙_ (FGModuleCat.{w} k)) x).hom
      rw [← cancel_mono ((bY.functor.obj m).map
        ((bQ.functor.obj n).map (λₗ[FGModuleCat.{w} k] x).hom))]
      simp only [Category.assoc]
      rw [← he₃, ← a.toFunctor.map_comp_assoc, Category.assoc, bX.triangle,
        ← NatTrans.comp_app, ← Functor.map_comp, rightLineator_unit, ← Functor.map_comp,
        bQ.triangle, ← he₂]
  · intro α m n x
    refine eq_of_natural_of_unit
      (Φ := (((MonoidalLeftAction.curriedAction (FGModuleCat.{w} k) M).flip.obj m ⋙
        bP.functor.flip.obj n) ⋙ bX.functor.flip.obj x) ⋙ a.toFunctor)
      (Ψ := (MonoidalLeftAction.curriedAction (FGModuleCat.{w} k) Y).flip.obj
        ((bY.functor.obj m).obj ((bQ.functor.obj n).obj x)))
      ((((hMl.2 m).comp (bP.isRightExactBilinear.2 n)).comp
        (bX.isRightExactBilinear.2 x)).comp a.isRightExactLinear)
      (fun V => a.toFunctor.map ((bX.functor.map (δₗ (bP.functor.flip.obj n) V m)).app x ≫
          δₗ (bX.functor.flip.obj x) V ((bP.functor.obj m).obj n)) ≫
        δₗ a.toFunctor V ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x) ≫
          (V ⊴ₗ (e m n x).hom))
      (fun V => (e (V ⊙ₗ m) n x).hom ≫
        δₗ (bY.functor.flip.obj ((bQ.functor.obj n).obj x)) V m) ?_ ?_ ?_ α
    · intro V V' f
      change a.toFunctor.map ((bX.functor.map ((bP.functor.map (f ⊵ₗ m)).app n)).app x) ≫
          a.toFunctor.map ((bX.functor.map (δₗ (bP.functor.flip.obj n) V' m)).app x ≫
              δₗ (bX.functor.flip.obj x) V' ((bP.functor.obj m).obj n)) ≫
            δₗ a.toFunctor V' ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x) ≫
              (V' ⊴ₗ (e m n x).hom) =
        (a.toFunctor.map ((bX.functor.map (δₗ (bP.functor.flip.obj n) V m)).app x ≫
            δₗ (bX.functor.flip.obj x) V ((bP.functor.obj m).obj n)) ≫
          δₗ a.toFunctor V ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x) ≫
            (V ⊴ₗ (e m n x).hom)) ≫
          (f ⊵ₗ (bY.functor.obj m).obj ((bQ.functor.obj n).obj x))
      have h1 : a.toFunctor.map ((bX.functor.map ((bP.functor.map (f ⊵ₗ m)).app n)).app x) ≫
          a.toFunctor.map ((bX.functor.map (δₗ (bP.functor.flip.obj n) V' m)).app x) =
          a.toFunctor.map ((bX.functor.map (δₗ (bP.functor.flip.obj n) V m)).app x) ≫
            a.toFunctor.map ((bX.functor.map (f ⊵ₗ (bP.functor.obj m).obj n)).app x) := by
        rw [← a.toFunctor.map_comp, ← NatTrans.comp_app, ← Functor.map_comp,
          leftLineator_naturality_left, Functor.map_comp, NatTrans.comp_app,
          a.toFunctor.map_comp]
      have h2 : a.toFunctor.map ((bX.functor.map (f ⊵ₗ (bP.functor.obj m).obj n)).app x) ≫
          a.toFunctor.map (δₗ (bX.functor.flip.obj x) V' ((bP.functor.obj m).obj n)) =
          a.toFunctor.map (δₗ (bX.functor.flip.obj x) V ((bP.functor.obj m).obj n)) ≫
            a.toFunctor.map (f ⊵ₗ (bX.functor.obj ((bP.functor.obj m).obj n)).obj x) := by
        rw [← a.toFunctor.map_comp, leftLineator_naturality_left, a.toFunctor.map_comp]
      simp only [Functor.map_comp, Category.assoc]
      rw [reassoc_of% h1, reassoc_of% h2, δₗ_naturality_left_assoc,
        MonoidalLeftAction.action_exchange]
    · intro V V' f
      change a.toFunctor.map ((bX.functor.map ((bP.functor.map (f ⊵ₗ m)).app n)).app x) ≫
          (e (V' ⊙ₗ m) n x).hom ≫ δₗ (bY.functor.flip.obj ((bQ.functor.obj n).obj x)) V' m =
        ((e (V ⊙ₗ m) n x).hom ≫ δₗ (bY.functor.flip.obj ((bQ.functor.obj n).obj x)) V m) ≫
          (f ⊵ₗ (bY.functor.obj m).obj ((bQ.functor.obj n).obj x))
      rw [reassoc_of% he₁ (f ⊵ₗ m) n x, leftLineator_naturality_left, Category.assoc]
    · change a.toFunctor.map
            ((bX.functor.map (δₗ (bP.functor.flip.obj n) (𝟙_ (FGModuleCat.{w} k)) m)).app x ≫
              δₗ (bX.functor.flip.obj x) (𝟙_ (FGModuleCat.{w} k)) ((bP.functor.obj m).obj n)) ≫
          δₗ a.toFunctor (𝟙_ (FGModuleCat.{w} k))
              ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x) ≫
            (𝟙_ (FGModuleCat.{w} k) ⊴ₗ (e m n x).hom) =
        (e (𝟙_ (FGModuleCat.{w} k) ⊙ₗ m) n x).hom ≫
          δₗ (bY.functor.flip.obj ((bQ.functor.obj n).obj x)) (𝟙_ (FGModuleCat.{w} k)) m
      rw [← cancel_mono (λₗ[FGModuleCat.{w} k]
        ((bY.functor.obj m).obj ((bQ.functor.obj n).obj x))).hom]
      simp only [Category.assoc]
      rw [← MonoidalLeftAction.actionUnitIso_hom_naturality, δₗ_unitality_hom_assoc,
        ← a.toFunctor.map_comp_assoc, Category.assoc, leftLineator_unit,
        ← NatTrans.comp_app, ← Functor.map_comp, leftLineator_unit, leftLineator_unit,
        ← he₁]
  · intro m n x d
    refine eq_of_natural_of_unit
      (Φ := ((MonoidalRightAction.curriedAction (FGModuleCat.{w} k) Z).flip.obj x ⋙
        bX.functor.obj ((bP.functor.obj m).obj n)) ⋙ a.toFunctor)
      (Ψ := (MonoidalRightAction.curriedAction (FGModuleCat.{w} k) Y).flip.obj
        ((bY.functor.obj m).obj ((bQ.functor.obj n).obj x)))
      (((hZr.2 x).comp (bX.isRightExactBilinear.1 _)).comp a.isRightExactLinear)
      (fun V => a.toFunctor.map (δᵣ (bX.functor.obj ((bP.functor.obj m).obj n)) x V) ≫
        δᵣ a.toFunctor ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x) V ≫
          ((e m n x).hom ⊵ᵣ V))
      (fun V => (e m n (x ⊙ᵣ V)).hom ≫
        (bY.functor.obj m).map (δᵣ (bQ.functor.obj n) x V) ≫
          δᵣ (bY.functor.obj m) ((bQ.functor.obj n).obj x) V) ?_ ?_ ?_ d
    · intro V V' f
      change a.toFunctor.map ((bX.functor.obj ((bP.functor.obj m).obj n)).map (x ⊴ᵣ f)) ≫
          a.toFunctor.map (δᵣ (bX.functor.obj ((bP.functor.obj m).obj n)) x V') ≫
            δᵣ a.toFunctor ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x) V' ≫
              ((e m n x).hom ⊵ᵣ V') =
        (a.toFunctor.map (δᵣ (bX.functor.obj ((bP.functor.obj m).obj n)) x V) ≫
          δᵣ a.toFunctor ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x) V ≫
            ((e m n x).hom ⊵ᵣ V)) ≫
          ((bY.functor.obj m).obj ((bQ.functor.obj n).obj x) ⊴ᵣ f)
      rw [← a.toFunctor.map_comp_assoc, rightLineator_naturality_right,
        a.toFunctor.map_comp_assoc, δᵣ_naturality_right_assoc,
        MonoidalRightAction.action_exchange]
      simp only [Category.assoc]
    · intro V V' f
      change a.toFunctor.map ((bX.functor.obj ((bP.functor.obj m).obj n)).map (x ⊴ᵣ f)) ≫
          (e m n (x ⊙ᵣ V')).hom ≫ (bY.functor.obj m).map (δᵣ (bQ.functor.obj n) x V') ≫
            δᵣ (bY.functor.obj m) ((bQ.functor.obj n).obj x) V' =
        ((e m n (x ⊙ᵣ V)).hom ≫ (bY.functor.obj m).map (δᵣ (bQ.functor.obj n) x V) ≫
          δᵣ (bY.functor.obj m) ((bQ.functor.obj n).obj x) V) ≫
          ((bY.functor.obj m).obj ((bQ.functor.obj n).obj x) ⊴ᵣ f)
      rw [reassoc_of% he₃ m n (x ⊴ᵣ f), ← Functor.map_comp_assoc,
        rightLineator_naturality_right, Functor.map_comp_assoc, Category.assoc,
        Category.assoc, rightLineator_naturality_right]
    · change a.toFunctor.map
            (δᵣ (bX.functor.obj ((bP.functor.obj m).obj n)) x (𝟙_ (FGModuleCat.{w} k))) ≫
          δᵣ a.toFunctor ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x)
              (𝟙_ (FGModuleCat.{w} k)) ≫
            ((e m n x).hom ⊵ᵣ 𝟙_ (FGModuleCat.{w} k)) =
        (e m n (x ⊙ᵣ 𝟙_ (FGModuleCat.{w} k))).hom ≫
          (bY.functor.obj m).map (δᵣ (bQ.functor.obj n) x (𝟙_ (FGModuleCat.{w} k))) ≫
            δᵣ (bY.functor.obj m) ((bQ.functor.obj n).obj x) (𝟙_ (FGModuleCat.{w} k))
      rw [← cancel_mono (ρᵣ[FGModuleCat.{w} k]
        ((bY.functor.obj m).obj ((bQ.functor.obj n).obj x))).hom]
      simp only [Category.assoc]
      rw [← MonoidalRightAction.actionUnitIso_hom_naturality, δᵣ_unitality_hom_assoc,
        ← a.toFunctor.map_comp_assoc, rightLineator_unit, rightLineator_unit,
        ← Functor.map_comp, rightLineator_unit, ← he₃]

end Associator

end TensorCat.FiniteModules
