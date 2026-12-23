/-
Bimodule transformations between bimodule functors out of an iterated relative Deligne
tensor product, from their components at the objects `(m ⊠ n) ⊠ x`.
-/
import Canon.Lemmas.TensorCat.DeligneGenerators
import Canon.Lemmas.TensorCat.InducedTransformationExistence
import Canon.Lemmas.TensorCat.RightExactLinear
import Canon.TensorCat.BimoduleFunctorCategory

/-!
# Bimodule transformations out of an iterated relative Deligne tensor product

Let `bP : M × N → P` and `bX : P × K → X` be relative Deligne tensor products of bimodule
categories, so that `X` is `(M ⊠ N) ⊠ K`, and let `F` and `G` be bimodule functors from `X`
to a bimodule category `Y`. A bimodule transformation `F ⟶ G` is determined by its
components at the objects `(m ⊠ n) ⊠ x`, and these can be prescribed.

## Main results

* `TensorCat.IsRelativeDeligneProduct.exists_bimoduleHom_of_triple`: a family of morphisms
  `F ((m ⊠ n) ⊠ x) ⟶ G ((m ⊠ n) ⊠ x)` that is natural in `m`, `n` and `x` and compatible
  with the two balancings and with the lineators of the outer actions is the family of
  components of a morphism of bimodule functors `F ⟶ G`.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u

variable {k : Type w} [Field k]

section Triple

variable {A B C D : Type u} [Category.{v} A] [MonoidalCategory A] [Category.{v} B]
  [MonoidalCategory B] [Category.{v} C] [MonoidalCategory C] [Category.{v} D]
  [MonoidalCategory D]
variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction A M] [MonoidalRightAction B M]
variable {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction B N] [MonoidalRightAction C N]
variable {K : Type u} [Category.{v} K] [Preadditive K] [Linear k K]
  [MonoidalLeftAction C K] [MonoidalRightAction D K]
variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
  [MonoidalLeftAction A P] [MonoidalRightAction C P]
variable {X : Type u} [Category.{v} X] [Preadditive X] [Linear k X]
  [MonoidalLeftAction A X] [MonoidalRightAction D X] [BimoduleCategory A D X]
variable {Y : Type u} [Category.{v} Y] [Preadditive Y] [Linear k Y]
  [MonoidalLeftAction A Y] [MonoidalRightAction D Y] [BimoduleCategory A D Y]

/-- Morphisms of bimodule functors out of `(M ⊠ N) ⊠ K` can be prescribed at the objects
`(m ⊠ n) ⊠ x`: when `bP : M × N → P` and `bX : P × K → X` are relative Deligne tensor
products, the right action of `C` on `P` and the outer actions on `X` and `Y` are right
exact linear in the module variable and `Y` is abelian, every family of morphisms
`t m n x : F (bX (bP (m, n), x)) ⟶ G (bX (bP (m, n), x))` between the values of two bimodule
functors `F, G : X → Y` that is natural in `m`, `n` and `x`, compatible with the balancing of
`bP` over `B` and with the balancing of `bX` over `C` (preceded by the right lineator of
`bP`), and compatible with the left lineators of `bP`, `bX`, `F` and `G` and with the right
lineators of `bX`, `F` and `G`, is the family of components of a morphism `F ⟶ G` of
bimodule functors. -/
theorem IsRelativeDeligneProduct.exists_bimoduleHom_of_triple
    {bP : BalancedFunctor k B M N P}
    [∀ n : N, Functor.LeftLinear (bP.functor.flip.obj n) A]
    [∀ m : M, Functor.RightLinear (bP.functor.obj m) C]
    {bX : BalancedFunctor k C P K X}
    [∀ x : K, Functor.LeftLinear (bX.functor.flip.obj x) A]
    [∀ p : P, Functor.RightLinear (bX.functor.obj p) D]
    {F G : BimoduleFunctor k A D X Y} (hP : IsRelativeDeligneProduct k bP)
    (hX : IsRelativeDeligneProduct k bX)
    (hY : ∃ ab : Abelian Y, ab.toPreadditive = ‹Preadditive Y›)
    (hact : ∀ γ : C, IsRightExactLinear k ((MonoidalRightAction.curriedAction C P).obj γ))
    (hXl : ∀ α : A, IsRightExactLinear k ((MonoidalLeftAction.curriedAction A X).obj α))
    (hXr : ∀ d : D, IsRightExactLinear k ((MonoidalRightAction.curriedAction D X).obj d))
    (hYl : ∀ α : A, IsRightExactLinear k ((MonoidalLeftAction.curriedAction A Y).obj α))
    (hYr : ∀ d : D, IsRightExactLinear k ((MonoidalRightAction.curriedAction D Y).obj d))
    (t : ∀ (m : M) (n : N) (x : K),
      F.toFunctor.obj ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x) ⟶
        G.toFunctor.obj ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x))
    (hnat : ∀ {m m' : M} {n n' : N} {x x' : K} (f : m ⟶ m') (g : n ⟶ n') (u : x ⟶ x'),
      F.toFunctor.map ((bX.functor.map ((bP.functor.map f).app n ≫
            (bP.functor.obj m').map g)).app x ≫
          (bX.functor.obj ((bP.functor.obj m').obj n')).map u) ≫ t m' n' x' =
        t m n x ≫ G.toFunctor.map ((bX.functor.map ((bP.functor.map f).app n ≫
            (bP.functor.obj m').map g)).app x ≫
          (bX.functor.obj ((bP.functor.obj m').obj n')).map u))
    (hB : ∀ (m : M) (β : B) (n : N) (x : K),
      F.toFunctor.map ((bX.functor.map (bP.balancing m β n).hom).app x) ≫ t m (β ⊙ₗ n) x =
        t (m ⊙ᵣ β) n x ≫ G.toFunctor.map ((bX.functor.map (bP.balancing m β n).hom).app x))
    (hC : ∀ (m : M) (n : N) (γ : C) (x : K),
      F.toFunctor.map ((bX.functor.map (δᵣ (bP.functor.obj m) n γ)).app x ≫
            (bX.balancing ((bP.functor.obj m).obj n) γ x).hom) ≫ t m n (γ ⊙ₗ x) =
        t m (n ⊙ᵣ γ) x ≫
          G.toFunctor.map ((bX.functor.map (δᵣ (bP.functor.obj m) n γ)).app x ≫
            (bX.balancing ((bP.functor.obj m).obj n) γ x).hom))
    (hl : ∀ (α : A) (m : M) (n : N) (x : K),
      F.toFunctor.map ((bX.functor.map (δₗ (bP.functor.flip.obj n) α m)).app x ≫
            δₗ (bX.functor.flip.obj x) α ((bP.functor.obj m).obj n)) ≫
          δₗ F.toFunctor α ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x) ≫
            (α ⊴ₗ t m n x) =
        t (α ⊙ₗ m) n x ≫
          G.toFunctor.map ((bX.functor.map (δₗ (bP.functor.flip.obj n) α m)).app x ≫
            δₗ (bX.functor.flip.obj x) α ((bP.functor.obj m).obj n)) ≫
          δₗ G.toFunctor α ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x))
    (hr : ∀ (m : M) (n : N) (x : K) (d : D),
      F.toFunctor.map (δᵣ (bX.functor.obj ((bP.functor.obj m).obj n)) x d) ≫
          δᵣ F.toFunctor ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x) d ≫
            (t m n x ⊵ᵣ d) =
        t m n (x ⊙ᵣ d) ≫
          G.toFunctor.map (δᵣ (bX.functor.obj ((bP.functor.obj m).obj n)) x d) ≫
          δᵣ G.toFunctor ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x) d) :
    ∃ η : F ⟶ G, ∀ (m : M) (n : N) (x : K),
      η.1.app ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x) = t m n x := by
  -- first step: for every `x`, a transformation of functors of the variable `p` of `P`
  have step : ∀ x : K, ∃ φ : bX.functor.flip.obj x ⋙ F.toFunctor ⟶
      bX.functor.flip.obj x ⋙ G.toFunctor, ∀ (m : M) (n : N),
        φ.app ((bP.functor.obj m).obj n) = t m n x := by
    intro x
    refine hP.exists_natTrans hY ((bX.isRightExactBilinear.2 x).comp F.isRightExactLinear)
      ((bX.isRightExactBilinear.2 x).comp G.isRightExactLinear)
      (fun m n => t m n x) ?_ ?_
    · intro m m' n n' f g
      have h1 := hnat f g (𝟙 x)
      simpa using h1
    · intro m β n
      exact hB m β n x
  choose θ hθ using step
  -- the transformations of the first step are natural in `x`
  have hθx : ∀ {x x' : K} (u : x ⟶ x') (p : P),
      F.toFunctor.map ((bX.functor.obj p).map u) ≫ (θ x').app p =
        (θ x).app p ≫ G.toFunctor.map ((bX.functor.obj p).map u) := by
    intro x x' u p
    have key : Functor.whiskerRight (bX.functor.flip.map u) F.toFunctor ≫ θ x' =
        θ x ≫ Functor.whiskerRight (bX.functor.flip.map u) G.toFunctor := by
      refine hP.natTrans_ext hY ((bX.isRightExactBilinear.2 x).comp F.isRightExactLinear)
        ((bX.isRightExactBilinear.2 x').comp G.isRightExactLinear) (fun m n => ?_)
      have h1 := hnat (𝟙 m) (𝟙 n) u
      simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.flip_map_app, hθ]
      simpa using h1
    simpa using congrArg (fun t => t.app p) key
  -- and compatible with the balancing of `bX`
  have hθbal : ∀ (p : P) (γ : C) (x : K),
      F.toFunctor.map (bX.balancing p γ x).hom ≫ (θ (γ ⊙ₗ x)).app p =
        (θ x).app (p ⊙ᵣ γ) ≫ G.toFunctor.map (bX.balancing p γ x).hom := by
    intro p γ x
    have hbn : ∀ {p p' : P} (f : p ⟶ p'),
        (bX.functor.map (f ⊵ᵣ γ)).app x ≫ (bX.balancing p' γ x).hom =
          (bX.balancing p γ x).hom ≫ (bX.functor.map f).app (γ ⊙ₗ x) := by
      intro p p' f
      simpa using bX.balancing_naturality f (𝟙 γ) (𝟙 x)
    let τ₁ : (MonoidalRightAction.curriedAction C P).obj γ ⋙ bX.functor.flip.obj x ⋙
        F.toFunctor ⟶ bX.functor.flip.obj (γ ⊙ₗ x) ⋙ G.toFunctor :=
      { app := fun p => F.toFunctor.map (bX.balancing p γ x).hom ≫ (θ (γ ⊙ₗ x)).app p
        naturality := fun p p' f => by
          change F.toFunctor.map ((bX.functor.map (f ⊵ᵣ γ)).app x) ≫
              F.toFunctor.map (bX.balancing p' γ x).hom ≫ (θ (γ ⊙ₗ x)).app p' =
            (F.toFunctor.map (bX.balancing p γ x).hom ≫ (θ (γ ⊙ₗ x)).app p) ≫
              G.toFunctor.map ((bX.functor.map f).app (γ ⊙ₗ x))
          have h1 := (θ (γ ⊙ₗ x)).naturality f
          change F.toFunctor.map ((bX.functor.map f).app (γ ⊙ₗ x)) ≫
              (θ (γ ⊙ₗ x)).app p' =
            (θ (γ ⊙ₗ x)).app p ≫ G.toFunctor.map ((bX.functor.map f).app (γ ⊙ₗ x)) at h1
          rw [← Category.assoc, ← Functor.map_comp, hbn f, Functor.map_comp, Category.assoc,
            Category.assoc, h1] }
    let τ₂ : (MonoidalRightAction.curriedAction C P).obj γ ⋙ bX.functor.flip.obj x ⋙
        F.toFunctor ⟶ bX.functor.flip.obj (γ ⊙ₗ x) ⋙ G.toFunctor :=
      { app := fun p => (θ x).app (p ⊙ᵣ γ) ≫ G.toFunctor.map (bX.balancing p γ x).hom
        naturality := fun p p' f => by
          change F.toFunctor.map ((bX.functor.map (f ⊵ᵣ γ)).app x) ≫
              (θ x).app (p' ⊙ᵣ γ) ≫ G.toFunctor.map (bX.balancing p' γ x).hom =
            ((θ x).app (p ⊙ᵣ γ) ≫ G.toFunctor.map (bX.balancing p γ x).hom) ≫
              G.toFunctor.map ((bX.functor.map f).app (γ ⊙ₗ x))
          have h1 := (θ x).naturality (f ⊵ᵣ γ)
          change F.toFunctor.map ((bX.functor.map (f ⊵ᵣ γ)).app x) ≫
              (θ x).app (p' ⊙ᵣ γ) =
            (θ x).app (p ⊙ᵣ γ) ≫ G.toFunctor.map ((bX.functor.map (f ⊵ᵣ γ)).app x) at h1
          rw [← Category.assoc, h1, Category.assoc, Category.assoc, ← Functor.map_comp,
            ← Functor.map_comp, hbn f] }
    have key : τ₁ = τ₂ := by
      refine hP.natTrans_ext hY
        ((hact γ).comp ((bX.isRightExactBilinear.2 x).comp F.isRightExactLinear))
        ((bX.isRightExactBilinear.2 (γ ⊙ₗ x)).comp G.isRightExactLinear) (fun m n => ?_)
      change F.toFunctor.map (bX.balancing ((bP.functor.obj m).obj n) γ x).hom ≫
          (θ (γ ⊙ₗ x)).app ((bP.functor.obj m).obj n) =
        (θ x).app ((bP.functor.obj m).obj n ⊙ᵣ γ) ≫
          G.toFunctor.map (bX.balancing ((bP.functor.obj m).obj n) γ x).hom
      have h1 := (θ x).naturality (δᵣ (bP.functor.obj m) n γ)
      change F.toFunctor.map ((bX.functor.map (δᵣ (bP.functor.obj m) n γ)).app x) ≫
          (θ x).app ((bP.functor.obj m).obj n ⊙ᵣ γ) =
        (θ x).app ((bP.functor.obj m).obj (n ⊙ᵣ γ)) ≫
          G.toFunctor.map ((bX.functor.map (δᵣ (bP.functor.obj m) n γ)).app x) at h1
      have h2 := hC m n γ x
      rw [Functor.map_comp, Functor.map_comp, Category.assoc] at h2
      rw [← cancel_epi (F.toFunctor.map ((bX.functor.map (δᵣ (bP.functor.obj m) n γ)).app x)),
        hθ, h2, reassoc_of% h1, hθ]
    exact congrArg (fun t => t.app p) key
  -- second step: the transformations of the first step extend to a transformation on `X`
  obtain ⟨φ, hφ⟩ := hX.exists_natTrans hY F.isRightExactLinear G.isRightExactLinear
    (fun p x => (θ x).app p)
    (fun {p p' x x'} f u => by
      have h1 := (θ x).naturality f
      change F.toFunctor.map ((bX.functor.map f).app x) ≫ (θ x).app p' =
        (θ x).app p ≫ G.toFunctor.map ((bX.functor.map f).app x) at h1
      change F.toFunctor.map ((bX.functor.map f).app x ≫ (bX.functor.obj p').map u) ≫
          (θ x').app p' =
        (θ x).app p ≫
          G.toFunctor.map ((bX.functor.map f).app x ≫ (bX.functor.obj p').map u)
      rw [Functor.map_comp, Functor.map_comp, Category.assoc, hθx u p', reassoc_of% h1])
    (fun p γ x => hθbal p γ x)
  have hφe : ∀ (m : M) (n : N) (x : K),
      φ.app ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x) = t m n x :=
    fun m n x => (hφ _ x).trans (hθ x m n)
  -- the transformation is compatible with the left lineators
  have hleft : ∀ (α : A) (p : X),
      δₗ F.toFunctor α p ≫ (α ⊴ₗ φ.app p) = φ.app (α ⊙ₗ p) ≫ δₗ G.toFunctor α p := by
    intro α p
    let τ₁ : (MonoidalLeftAction.curriedAction A X).obj α ⋙ F.toFunctor ⟶
        G.toFunctor ⋙ (MonoidalLeftAction.curriedAction A Y).obj α :=
      { app := fun p => δₗ F.toFunctor α p ≫ (α ⊴ₗ φ.app p)
        naturality := fun p p' f => by
          change F.toFunctor.map (α ⊴ₗ f) ≫ δₗ F.toFunctor α p' ≫ (α ⊴ₗ φ.app p') =
            (δₗ F.toFunctor α p ≫ (α ⊴ₗ φ.app p)) ≫ (α ⊴ₗ G.toFunctor.map f)
          rw [δₗ_naturality_right_assoc, Category.assoc,
            ← MonoidalLeftAction.actionHomRight_comp, ← MonoidalLeftAction.actionHomRight_comp,
            φ.naturality] }
    let τ₂ : (MonoidalLeftAction.curriedAction A X).obj α ⋙ F.toFunctor ⟶
        G.toFunctor ⋙ (MonoidalLeftAction.curriedAction A Y).obj α :=
      { app := fun p => φ.app (α ⊙ₗ p) ≫ δₗ G.toFunctor α p
        naturality := fun p p' f => by
          change F.toFunctor.map (α ⊴ₗ f) ≫ φ.app (α ⊙ₗ p') ≫ δₗ G.toFunctor α p' =
            (φ.app (α ⊙ₗ p) ≫ δₗ G.toFunctor α p) ≫ (α ⊴ₗ G.toFunctor.map f)
          rw [← Category.assoc, φ.naturality, Category.assoc, Category.assoc,
            δₗ_naturality_right] }
    have key : τ₁ = τ₂ := by
      refine hX.natTrans_ext hY ((hXl α).comp F.isRightExactLinear)
        (G.isRightExactLinear.comp (hYl α)) (fun q x => ?_)
      have key' : Functor.whiskerLeft (bX.functor.flip.obj x) τ₁ =
          Functor.whiskerLeft (bX.functor.flip.obj x) τ₂ := by
        refine hP.natTrans_ext hY
          ((bX.isRightExactBilinear.2 x).comp ((hXl α).comp F.isRightExactLinear))
          ((bX.isRightExactBilinear.2 x).comp (G.isRightExactLinear.comp (hYl α)))
          (fun m n => ?_)
        change δₗ F.toFunctor α ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x) ≫
            (α ⊴ₗ φ.app ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x)) =
          φ.app (α ⊙ₗ (bX.functor.obj ((bP.functor.obj m).obj n)).obj x) ≫
            δₗ G.toFunctor α ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x)
        have h1 := φ.naturality ((bX.functor.map (δₗ (bP.functor.flip.obj n) α m)).app x ≫
          δₗ (bX.functor.flip.obj x) α ((bP.functor.obj m).obj n))
        change F.toFunctor.map ((bX.functor.map (δₗ (bP.functor.flip.obj n) α m)).app x ≫
              δₗ (bX.functor.flip.obj x) α ((bP.functor.obj m).obj n)) ≫
            φ.app (α ⊙ₗ (bX.functor.obj ((bP.functor.obj m).obj n)).obj x) =
          φ.app ((bX.functor.obj ((bP.functor.obj (α ⊙ₗ m)).obj n)).obj x) ≫
            G.toFunctor.map ((bX.functor.map (δₗ (bP.functor.flip.obj n) α m)).app x ≫
              δₗ (bX.functor.flip.obj x) α ((bP.functor.obj m).obj n)) at h1
        rw [← cancel_epi (F.toFunctor.map
          ((bX.functor.map (δₗ (bP.functor.flip.obj n) α m)).app x ≫
            δₗ (bX.functor.flip.obj x) α ((bP.functor.obj m).obj n))), reassoc_of% h1, hφe,
          hφe]
        exact hl α m n x
      exact congrArg (fun t => t.app q) key'
    exact congrArg (fun t => t.app p) key
  -- and with the right lineators
  have hright : ∀ (p : X) (d : D),
      δᵣ F.toFunctor p d ≫ (φ.app p ⊵ᵣ d) = φ.app (p ⊙ᵣ d) ≫ δᵣ G.toFunctor p d := by
    intro p d
    let τ₁ : (MonoidalRightAction.curriedAction D X).obj d ⋙ F.toFunctor ⟶
        G.toFunctor ⋙ (MonoidalRightAction.curriedAction D Y).obj d :=
      { app := fun p => δᵣ F.toFunctor p d ≫ (φ.app p ⊵ᵣ d)
        naturality := fun p p' f => by
          change F.toFunctor.map (f ⊵ᵣ d) ≫ δᵣ F.toFunctor p' d ≫ (φ.app p' ⊵ᵣ d) =
            (δᵣ F.toFunctor p d ≫ (φ.app p ⊵ᵣ d)) ≫ (G.toFunctor.map f ⊵ᵣ d)
          rw [δᵣ_naturality_left_assoc, Category.assoc,
            ← MonoidalRightAction.comp_actionHomLeft, ← MonoidalRightAction.comp_actionHomLeft,
            φ.naturality] }
    let τ₂ : (MonoidalRightAction.curriedAction D X).obj d ⋙ F.toFunctor ⟶
        G.toFunctor ⋙ (MonoidalRightAction.curriedAction D Y).obj d :=
      { app := fun p => φ.app (p ⊙ᵣ d) ≫ δᵣ G.toFunctor p d
        naturality := fun p p' f => by
          change F.toFunctor.map (f ⊵ᵣ d) ≫ φ.app (p' ⊙ᵣ d) ≫ δᵣ G.toFunctor p' d =
            (φ.app (p ⊙ᵣ d) ≫ δᵣ G.toFunctor p d) ≫ (G.toFunctor.map f ⊵ᵣ d)
          rw [← Category.assoc, φ.naturality, Category.assoc, Category.assoc,
            δᵣ_naturality_left] }
    have key : τ₁ = τ₂ := by
      refine hX.natTrans_ext hY ((hXr d).comp F.isRightExactLinear)
        (G.isRightExactLinear.comp (hYr d)) (fun q x => ?_)
      have key' : Functor.whiskerLeft (bX.functor.flip.obj x) τ₁ =
          Functor.whiskerLeft (bX.functor.flip.obj x) τ₂ := by
        refine hP.natTrans_ext hY
          ((bX.isRightExactBilinear.2 x).comp ((hXr d).comp F.isRightExactLinear))
          ((bX.isRightExactBilinear.2 x).comp (G.isRightExactLinear.comp (hYr d)))
          (fun m n => ?_)
        change δᵣ F.toFunctor ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x) d ≫
            (φ.app ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x) ⊵ᵣ d) =
          φ.app ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x ⊙ᵣ d) ≫
            δᵣ G.toFunctor ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x) d
        have h1 := φ.naturality (δᵣ (bX.functor.obj ((bP.functor.obj m).obj n)) x d)
        rw [← cancel_epi (F.toFunctor.map
          (δᵣ (bX.functor.obj ((bP.functor.obj m).obj n)) x d)), reassoc_of% h1, hφe, hφe]
        exact hr m n x d
      exact congrArg (fun t => t.app q) key'
    exact congrArg (fun t => t.app p) key
  exact ⟨⟨φ, hleft, hright⟩, hφe⟩

end Triple

end TensorCat
