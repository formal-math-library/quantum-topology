/-
A functor induced on an iterated balanced functor by a comparison of the inner balanced
functors, at the objects `(m ⊠ n) ⊠ x`.
-/
import Canon.Lemmas.PrTensor.BalancedComparison
import Canon.TensorCat.BimoduleFunctor

/-!
# Induced functors at the objects of an iterated balanced functor

Let `bP : M × N → P` and `bX : P × K → X` be balanced functors of bimodule categories, so
that the objects `bX (bP (m, n), x)` are those of an iterated composite `(M ⊠ N) ⊠ K`, and
let `bP₂ : M × N → P₂` and `bX₂ : P₂ × K → Y` be a second pair of this kind. A bimodule
functor `π : P → P₂` with isomorphisms `eπ m n : π (bP (m, n)) ≅ bP₂ (m, n)` and a bimodule
functor `q : X → Y` with isomorphisms `eq p x : q (bX (p, x)) ≅ bX₂ (π p, x)` give
isomorphisms `q (bX (bP (m, n), x)) ≅ bX₂ (bP₂ (m, n), x)`.

* `TensorCat.exists_iso_of_comparison`: when `eπ` and `eq` take the balancings and the
  lineators of `bP` and `bX` to those of `bP₂` and `bX₂`, so do the composite isomorphisms.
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
  [MonoidalLeftAction A M] [MonoidalRightAction B M] [BimoduleCategory A B M]
variable {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction B N] [MonoidalRightAction C N] [BimoduleCategory B C N]
variable {K : Type (u + 1)} [Category.{u} K] [Preadditive K] [Linear k K]
  [MonoidalLeftAction C K] [MonoidalRightAction D K] [BimoduleCategory C D K]
variable {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]
  [MonoidalLeftAction A P] [MonoidalRightAction C P] [BimoduleCategory A C P]
variable {X : Type (u + 1)} [Category.{u} X] [Preadditive X] [Linear k X]
  [MonoidalLeftAction A X] [MonoidalRightAction D X] [BimoduleCategory A D X]
variable {P₂ : Type (u + 1)} [Category.{u} P₂] [Preadditive P₂] [Linear k P₂]
  [MonoidalLeftAction A P₂] [MonoidalRightAction C P₂] [BimoduleCategory A C P₂]
variable {Y : Type (u + 1)} [Category.{u} Y] [Preadditive Y] [Linear k Y]
  [MonoidalLeftAction A Y] [MonoidalRightAction D Y] [BimoduleCategory A D Y]

variable {bP : BalancedFunctor k B M N P}
  [∀ n : N, Functor.LeftLinear (bP.functor.flip.obj n) A]
  [∀ m : M, Functor.RightLinear (bP.functor.obj m) C]
  {bX : BalancedFunctor k C P K X}
  [∀ x : K, Functor.LeftLinear (bX.functor.flip.obj x) A]
  [∀ p : P, Functor.RightLinear (bX.functor.obj p) D]
  {bP₂ : BalancedFunctor k B M N P₂}
  [∀ n : N, Functor.LeftLinear (bP₂.functor.flip.obj n) A]
  [∀ m : M, Functor.RightLinear (bP₂.functor.obj m) C]
  {bX₂ : BalancedFunctor k C P₂ K Y}
  [∀ x : K, Functor.LeftLinear (bX₂.functor.flip.obj x) A]
  [∀ p : P₂, Functor.RightLinear (bX₂.functor.obj p) D]

omit [BimoduleCategory A B M] [BimoduleCategory B C N] in
/-- Let `π : P → P₂` be a bimodule functor with isomorphisms
`eπ m n : π (bP (m, n)) ≅ bP₂ (m, n)` that are natural, take the balancing of `bP` to that of
`bP₂` and take the lineators of `bP` and `π` to those of `bP₂`, and let `q : X → Y` be a
bimodule functor with isomorphisms `eq p x : q (bX (p, x)) ≅ bX₂ (π p, x)` that exhibit `q` as
induced by `π` and the identity: they are natural, take the balancing of `bX` to that of
`bX₂` and take the lineators of `bX` and `q` to those of `π` and `bX₂`. Then the composite
isomorphisms `θ m n x : q (bX (bP (m, n), x)) ≅ bX₂ (bP₂ (m, n), x)` of `eq` and `eπ` are
natural in the three variables, take the two balancings of the pair `bP`, `bX` to those of
the pair `bP₂`, `bX₂`, and take the left and right lineators of `bP`, `bX` and `q` to those
of `bP₂` and `bX₂`. The right lineators of `bX₂` are assumed natural in the first
variable. -/
theorem exists_iso_of_comparison (hX₂ : bX₂.IsBimoduleBalanced A D)
    {π : BimoduleFunctor k A C P P₂}
    {eπ : ∀ (m : M) (n : N),
      π.toFunctor.obj ((bP.functor.obj m).obj n) ≅ (bP₂.functor.obj m).obj n}
    (hπ : IsBalancedComparison bP bP₂ π.toFunctor eπ)
    (hπl : ∀ (α : A) (m : M) (n : N),
      π.toFunctor.map (δₗ (bP.functor.flip.obj n) α m) ≫
          δₗ π.toFunctor α ((bP.functor.obj m).obj n) ≫ (α ⊴ₗ (eπ m n).hom) =
        (eπ (α ⊙ₗ m) n).hom ≫ δₗ (bP₂.functor.flip.obj n) α m)
    (hπr : ∀ (m : M) (n : N) (γ : C),
      π.toFunctor.map (δᵣ (bP.functor.obj m) n γ) ≫
          δᵣ π.toFunctor ((bP.functor.obj m).obj n) γ ≫ ((eπ m n).hom ⊵ᵣ γ) =
        (eπ m (n ⊙ᵣ γ)).hom ≫ δᵣ (bP₂.functor.obj m) n γ)
    {q : BimoduleFunctor k A D X Y}
    {eq : ∀ (p : P) (x : K),
      q.toFunctor.obj ((bX.functor.obj p).obj x) ≅ (bX₂.functor.obj (π.toFunctor.obj p)).obj x}
    (hq₁ : ∀ {p p' : P} {x x' : K} (f : p ⟶ p') (g : x ⟶ x'),
      q.toFunctor.map ((bX.functor.map f).app x ≫ (bX.functor.obj p').map g) ≫
          (eq p' x').hom =
        (eq p x).hom ≫ (bX₂.functor.map (π.toFunctor.map f)).app x ≫
          (bX₂.functor.obj (π.toFunctor.obj p')).map g)
    (hq₂ : ∀ (p : P) (γ : C) (x : K),
      q.toFunctor.map (bX.balancing p γ x).hom ≫ (eq p (γ ⊙ₗ x)).hom =
        (eq (p ⊙ᵣ γ) x).hom ≫ (bX₂.functor.map (δᵣ π.toFunctor p γ)).app x ≫
          (bX₂.balancing (π.toFunctor.obj p) γ x).hom)
    (hq₃ : ∀ (α : A) (p : P) (x : K),
      q.toFunctor.map (δₗ (bX.functor.flip.obj x) α p) ≫
          δₗ q.toFunctor α ((bX.functor.obj p).obj x) ≫ (α ⊴ₗ (eq p x).hom) =
        (eq (α ⊙ₗ p) x).hom ≫ (bX₂.functor.map (δₗ π.toFunctor α p)).app x ≫
          δₗ (bX₂.functor.flip.obj x) α (π.toFunctor.obj p))
    (hq₄ : ∀ (p : P) (x : K) (d : D),
      q.toFunctor.map (δᵣ (bX.functor.obj p) x d) ≫
          δᵣ q.toFunctor ((bX.functor.obj p).obj x) d ≫ ((eq p x).hom ⊵ᵣ d) =
        (eq p (x ⊙ᵣ d)).hom ≫ δᵣ (bX₂.functor.obj (π.toFunctor.obj p)) x d) :
    ∃ θ : ∀ (m : M) (n : N) (x : K),
        q.toFunctor.obj ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x) ≅
          (bX₂.functor.obj ((bP₂.functor.obj m).obj n)).obj x,
      (∀ (m : M) (n : N) (x : K),
        (θ m n x).hom =
          (eq ((bP.functor.obj m).obj n) x).hom ≫ (bX₂.functor.map (eπ m n).hom).app x) ∧
      (∀ (m : M) (n : N) (x : K),
        (θ m n x).inv =
          (bX₂.functor.map (eπ m n).inv).app x ≫ (eq ((bP.functor.obj m).obj n) x).inv) ∧
      (∀ {m m' : M} {n n' : N} {x x' : K} (f : m ⟶ m') (g : n ⟶ n') (h : x ⟶ x'),
        q.toFunctor.map ((bX.functor.map ((bP.functor.map f).app n ≫
              (bP.functor.obj m').map g)).app x ≫
            (bX.functor.obj ((bP.functor.obj m').obj n')).map h) ≫ (θ m' n' x').hom =
          (θ m n x).hom ≫
            (bX₂.functor.map ((bP₂.functor.map f).app n ≫ (bP₂.functor.obj m').map g)).app x ≫
              (bX₂.functor.obj ((bP₂.functor.obj m').obj n')).map h) ∧
      (∀ (m : M) (β : B) (n : N) (x : K),
        q.toFunctor.map ((bX.functor.map (bP.balancing m β n).hom).app x) ≫
            (θ m (β ⊙ₗ n) x).hom =
          (θ (m ⊙ᵣ β) n x).hom ≫ (bX₂.functor.map (bP₂.balancing m β n).hom).app x) ∧
      (∀ (m : M) (n : N) (γ : C) (x : K),
        q.toFunctor.map ((bX.functor.map (δᵣ (bP.functor.obj m) n γ)).app x ≫
              (bX.balancing ((bP.functor.obj m).obj n) γ x).hom) ≫ (θ m n (γ ⊙ₗ x)).hom =
          (θ m (n ⊙ᵣ γ) x).hom ≫ (bX₂.functor.map (δᵣ (bP₂.functor.obj m) n γ)).app x ≫
            (bX₂.balancing ((bP₂.functor.obj m).obj n) γ x).hom) ∧
      (∀ (α : A) (m : M) (n : N) (x : K),
        q.toFunctor.map ((bX.functor.map (δₗ (bP.functor.flip.obj n) α m)).app x ≫
              δₗ (bX.functor.flip.obj x) α ((bP.functor.obj m).obj n)) ≫
            δₗ q.toFunctor α ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x) ≫
              (α ⊴ₗ (θ m n x).hom) =
          (θ (α ⊙ₗ m) n x).hom ≫
            (bX₂.functor.map (δₗ (bP₂.functor.flip.obj n) α m)).app x ≫
              δₗ (bX₂.functor.flip.obj x) α ((bP₂.functor.obj m).obj n)) ∧
      ∀ (m : M) (n : N) (x : K) (d : D),
        q.toFunctor.map (δᵣ (bX.functor.obj ((bP.functor.obj m).obj n)) x d) ≫
            δᵣ q.toFunctor ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x) d ≫
              ((θ m n x).hom ⊵ᵣ d) =
          (θ m n (x ⊙ᵣ d)).hom ≫ δᵣ (bX₂.functor.obj ((bP₂.functor.obj m).obj n)) x d := by
  have hq₁' : ∀ {p p' : P} (f : p ⟶ p') (x : K),
      q.toFunctor.map ((bX.functor.map f).app x) ≫ (eq p' x).hom =
        (eq p x).hom ≫ (bX₂.functor.map (π.toFunctor.map f)).app x := by
    intro p p' f x
    have h := hq₁ f (𝟙 x)
    simpa using h
  refine ⟨fun m n x => eq ((bP.functor.obj m).obj n) x ≪≫
    (bX₂.functor.mapIso (eπ m n)).app x, fun _ _ _ => rfl, fun _ _ _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro m m' n n' x x' f g h
    have h1 := hq₁ ((bP.functor.map f).app n ≫ (bP.functor.obj m').map g) h
    have h2 : π.toFunctor.map ((bP.functor.map f).app n ≫ (bP.functor.obj m').map g) ≫
          (eπ m' n').hom =
        (eπ m n).hom ≫ (bP₂.functor.map f).app n ≫ (bP₂.functor.obj m').map g := by
      rw [Functor.map_comp, Category.assoc, hπ.2.1 m' g, reassoc_of% (hπ.1 f n)]
    have h3 := (bX₂.functor.map (eπ m' n').hom).naturality h
    have h5 := congrArg (fun t => (bX₂.functor.map t).app x) h2
    simp only [Functor.map_comp, NatTrans.comp_app] at h5
    change q.toFunctor.map _ ≫ (eq _ x').hom ≫ (bX₂.functor.map (eπ m' n').hom).app x' =
      ((eq _ x).hom ≫ (bX₂.functor.map (eπ m n).hom).app x) ≫ _
    simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc] at h1 ⊢
    rw [reassoc_of% h1, h3, reassoc_of% h5]
  · intro m β n x
    have h2 := hπ.2.2 m β n
    have h5 := congrArg (fun t => (bX₂.functor.map t).app x) h2
    simp only [Functor.map_comp, NatTrans.comp_app] at h5
    change q.toFunctor.map _ ≫ (eq _ x).hom ≫ (bX₂.functor.map (eπ m (β ⊙ₗ n)).hom).app x =
      ((eq _ x).hom ≫ (bX₂.functor.map (eπ (m ⊙ᵣ β) n).hom).app x) ≫ _
    rw [reassoc_of% (hq₁' (bP.balancing m β n).hom x), h5, Category.assoc]
  · intro m n γ x
    have h1 := hq₂ ((bP.functor.obj m).obj n) γ x
    have h2 : (bX₂.functor.map ((eπ m n).hom ⊵ᵣ γ)).app x ≫
          (bX₂.balancing ((bP₂.functor.obj m).obj n) γ x).hom =
        (bX₂.balancing (π.toFunctor.obj ((bP.functor.obj m).obj n)) γ x).hom ≫
          (bX₂.functor.map (eπ m n).hom).app (γ ⊙ₗ x) := by
      have h := bX₂.balancing_naturality (eπ m n).hom (𝟙 γ) (𝟙 x)
      simpa using h
    have h3 := hq₁' (δᵣ (bP.functor.obj m) n γ) x
    have h5 := congrArg (fun t => (bX₂.functor.map t).app x) (hπr m n γ)
    simp only [Functor.map_comp, NatTrans.comp_app] at h5
    change q.toFunctor.map (_ ≫ _) ≫ (eq _ (γ ⊙ₗ x)).hom ≫
        (bX₂.functor.map (eπ m n).hom).app (γ ⊙ₗ x) =
      ((eq _ x).hom ≫ (bX₂.functor.map (eπ m (n ⊙ᵣ γ)).hom).app x) ≫ _
    rw [Functor.map_comp, Category.assoc, reassoc_of% h1, ← h2, reassoc_of% h3,
      reassoc_of% h5, Category.assoc]
  · intro α m n x
    have h1 := hq₃ α ((bP.functor.obj m).obj n) x
    have h2 : (bX₂.functor.map (α ⊴ₗ (eπ m n).hom)).app x ≫
          δₗ (bX₂.functor.flip.obj x) α ((bP₂.functor.obj m).obj n) =
        δₗ (bX₂.functor.flip.obj x) α (π.toFunctor.obj ((bP.functor.obj m).obj n)) ≫
          (α ⊴ₗ (bX₂.functor.map (eπ m n).hom).app x) :=
      δₗ_naturality_right (bX₂.functor.flip.obj x) α (eπ m n).hom
    have h3 : q.toFunctor.map ((bX.functor.map (δₗ (bP.functor.flip.obj n) α m)).app x) ≫
          (eq (α ⊙ₗ (bP.functor.obj m).obj n) x).hom =
        (eq ((bP.functor.obj (α ⊙ₗ m)).obj n) x).hom ≫
          (bX₂.functor.map (π.toFunctor.map (δₗ (bP.functor.flip.obj n) α m))).app x :=
      hq₁' (δₗ (bP.functor.flip.obj n) α m) x
    have h5 := congrArg (fun t => (bX₂.functor.map t).app x) (hπl α m n)
    simp only [Functor.map_comp, NatTrans.comp_app] at h5
    change q.toFunctor.map (_ ≫ _) ≫ δₗ q.toFunctor α _ ≫
        (α ⊴ₗ ((eq _ x).hom ≫ (bX₂.functor.map (eπ m n).hom).app x)) =
      ((eq _ x).hom ≫ (bX₂.functor.map (eπ (α ⊙ₗ m) n).hom).app x) ≫ _
    rw [Functor.map_comp, MonoidalLeftAction.actionHomRight_comp, Category.assoc,
      reassoc_of% h1, ← h2, reassoc_of% h3, reassoc_of% h5, Category.assoc]
  · intro m n x d
    have h1 := hq₄ ((bP.functor.obj m).obj n) x d
    have h2 := hX₂.2.1 (eπ m n).hom x d
    change q.toFunctor.map _ ≫ δᵣ q.toFunctor _ d ≫
        (((eq _ x).hom ≫ (bX₂.functor.map (eπ m n).hom).app x) ⊵ᵣ d) =
      ((eq _ (x ⊙ᵣ d)).hom ≫ (bX₂.functor.map (eπ m n).hom).app (x ⊙ᵣ d)) ≫ _
    rw [MonoidalRightAction.comp_actionHomLeft, reassoc_of% h1, ← h2, Category.assoc]

end TensorCat
