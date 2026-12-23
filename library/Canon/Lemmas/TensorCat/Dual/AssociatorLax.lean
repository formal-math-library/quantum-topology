/-
A lax associator induces a morphism from a functor induced by the comparison of the inner
composites to a bimodule functor of associator type.
-/
import Canon.Lemmas.TensorCat.Dual.AssociatorIso
import Canon.Lemmas.TensorCat.Dual.DualPairing
import Canon.Lemmas.TensorCat.Dual.TripleTransformation
import Canon.Lemmas.TensorCat.InducedFunctor

/-!
# From a lax associator to a morphism into an associator

Let `bP : M × N → P`, `bX : P × K → X` be relative Deligne tensor products, and let
`bQ : N × K → Q`, `bY : M × Q → Y` and `bP₂ : M × N → P₂`, `bX₂ : P₂ × K → Y` be balanced
functors of bimodule categories. Suppose that

* `G : X → Y` is a bimodule functor of associator type, with isomorphisms
  `ψ m n x : G (bX (bP (m, n), x)) ≅ bY (m, bQ (n, x))` (`TensorCat.IsAssociatorIso`);
* `ε : P → P₂` is a bimodule functor with a comparison `ε (bP (m, n)) ≅ bP₂ (m, n)`, and
  `F : X → Y` is the bimodule functor induced by `ε` and the identity of `K`
  (`TensorCat.IsInducedFunctorIso`);
* `t m n x : bX₂ (bP₂ (m, n), x) ⟶ bY (m, bQ (n, x))` is a lax associator
  (`TensorCat.IsLaxAssociator`).

Then `TensorCat.IsAssociatorIso.exists_hom_of_isLaxAssociator` gives a morphism `F ⟶ G` of
bimodule functors whose components at the objects `bX (bP (m, n), x)` are the composites
`F (bX (bP (m, n), x)) ≅ bX₂ (ε (bP (m, n)), x) ≅ bX₂ (bP₂ (m, n), x) ⟶ bY (m, bQ (n, x)) ≅
G (bX (bP (m, n), x))`. The five conditions of
`TensorCat.IsRelativeDeligneProduct.exists_bimoduleHom_of_triple` on this family follow from
the matching conditions on the four ingredients.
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
variable {Q : Type (u + 1)} [Category.{u} Q] [Preadditive Q] [Linear k Q]
  [MonoidalLeftAction B Q] [MonoidalRightAction D Q] [BimoduleCategory B D Q]
variable {X : Type (u + 1)} [Category.{u} X] [Preadditive X] [Linear k X]
  [MonoidalLeftAction A X] [MonoidalRightAction D X] [BimoduleCategory A D X]
variable {Y : Type (u + 1)} [Category.{u} Y] [Preadditive Y] [Linear k Y]
  [MonoidalLeftAction A Y] [MonoidalRightAction D Y] [BimoduleCategory A D Y]
variable {P₂ : Type (u + 1)} [Category.{u} P₂] [Preadditive P₂] [Linear k P₂]
  [MonoidalLeftAction A P₂] [MonoidalRightAction C P₂] [BimoduleCategory A C P₂]

variable {bP : BalancedFunctor k B M N P}
  [∀ n : N, Functor.LeftLinear (bP.functor.flip.obj n) A]
  [∀ m : M, Functor.RightLinear (bP.functor.obj m) C]
  {bX : BalancedFunctor k C P K X}
  [∀ x : K, Functor.LeftLinear (bX.functor.flip.obj x) A]
  [∀ p : P, Functor.RightLinear (bX.functor.obj p) D]
  {bQ : BalancedFunctor k C N K Q}
  [∀ x : K, Functor.LeftLinear (bQ.functor.flip.obj x) B]
  [∀ n : N, Functor.RightLinear (bQ.functor.obj n) D]
  {bY : BalancedFunctor k B M Q Y}
  [∀ q : Q, Functor.LeftLinear (bY.functor.flip.obj q) A]
  [∀ m : M, Functor.RightLinear (bY.functor.obj m) D]
  {bP₂ : BalancedFunctor k B M N P₂}
  [∀ n : N, Functor.LeftLinear (bP₂.functor.flip.obj n) A]
  [∀ m : M, Functor.RightLinear (bP₂.functor.obj m) C]
  {bX₂ : BalancedFunctor k C P₂ K Y}
  [∀ x : K, Functor.LeftLinear (bX₂.functor.flip.obj x) A]
  [∀ p : P₂, Functor.RightLinear (bX₂.functor.obj p) D]

omit [BimoduleCategory A B M] [BimoduleCategory B C N] [BimoduleCategory C D K]
  [BimoduleCategory B D Q] in
/-- The statement of `IsAssociatorIso.exists_hom_of_isLaxAssociator` with the four conditions
on the isomorphisms `eF p x : F (bX (p, x)) ≅ bX₂ (ε p, x)` written out, without the identity
bimodule functor of `K`, and with the one property of the lineators of `bX₂` that is used:
the right lineators are natural in the first variable. -/
private theorem exists_hom_of_isLaxAssociator_aux {G : BimoduleFunctor k A D X Y}
    {ψ : ∀ (m : M) (n : N) (x : K),
      G.toFunctor.obj ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x) ≅
        (bY.functor.obj m).obj ((bQ.functor.obj n).obj x)}
    (hψ : IsAssociatorIso bP bX bQ bY G ψ)
    (hP : IsRelativeDeligneProduct k bP) (hX : IsRelativeDeligneProduct k bX)
    (hY : ∃ ab : Abelian Y, ab.toPreadditive = ‹Preadditive Y›)
    (hact : ∀ γ : C, IsRightExactLinear k ((MonoidalRightAction.curriedAction C P).obj γ))
    (hXl : ∀ α : A, IsRightExactLinear k ((MonoidalLeftAction.curriedAction A X).obj α))
    (hXr : ∀ d : D, IsRightExactLinear k ((MonoidalRightAction.curriedAction D X).obj d))
    (hYl : ∀ α : A, IsRightExactLinear k ((MonoidalLeftAction.curriedAction A Y).obj α))
    (hYr : ∀ d : D, IsRightExactLinear k ((MonoidalRightAction.curriedAction D Y).obj d))
    {ε : BimoduleFunctor k A C P P₂}
    {eε : ∀ (m : M) (n : N),
      ε.toFunctor.obj ((bP.functor.obj m).obj n) ≅ (bP₂.functor.obj m).obj n}
    (hε : IsBalancedComparison bP bP₂ ε.toFunctor eε)
    (hεl : ∀ (α : A) (m : M) (n : N),
      ε.toFunctor.map (δₗ (bP.functor.flip.obj n) α m) ≫
          δₗ ε.toFunctor α ((bP.functor.obj m).obj n) ≫ (α ⊴ₗ (eε m n).hom) =
        (eε (α ⊙ₗ m) n).hom ≫ δₗ (bP₂.functor.flip.obj n) α m)
    (hεr : ∀ (m : M) (n : N) (γ : C),
      ε.toFunctor.map (δᵣ (bP.functor.obj m) n γ) ≫
          δᵣ ε.toFunctor ((bP.functor.obj m).obj n) γ ≫ ((eε m n).hom ⊵ᵣ γ) =
        (eε m (n ⊙ᵣ γ)).hom ≫ δᵣ (bP₂.functor.obj m) n γ)
    {F : BimoduleFunctor k A D X Y}
    {eF : ∀ (p : P) (x : K),
      F.toFunctor.obj ((bX.functor.obj p).obj x) ≅
        (bX₂.functor.obj (ε.toFunctor.obj p)).obj x}
    (hF1 : ∀ {p p' : P} {x x' : K} (f : p ⟶ p') (g : x ⟶ x'),
      F.toFunctor.map ((bX.functor.map f).app x ≫ (bX.functor.obj p').map g) ≫
          (eF p' x').hom =
        (eF p x).hom ≫ (bX₂.functor.map (ε.toFunctor.map f)).app x ≫
          (bX₂.functor.obj (ε.toFunctor.obj p')).map g)
    (hF2 : ∀ (p : P) (γ : C) (x : K),
      F.toFunctor.map (bX.balancing p γ x).hom ≫ (eF p (γ ⊙ₗ x)).hom =
        (eF (p ⊙ᵣ γ) x).hom ≫ (bX₂.functor.map (δᵣ ε.toFunctor p γ)).app x ≫
          (bX₂.balancing (ε.toFunctor.obj p) γ x).hom)
    (hF3 : ∀ (a : A) (p : P) (x : K),
      F.toFunctor.map (δₗ (bX.functor.flip.obj x) a p) ≫
          δₗ F.toFunctor a ((bX.functor.obj p).obj x) ≫ a ⊴ₗ (eF p x).hom =
        (eF (a ⊙ₗ p) x).hom ≫ (bX₂.functor.map (δₗ ε.toFunctor a p)).app x ≫
          δₗ (bX₂.functor.flip.obj x) a (ε.toFunctor.obj p))
    (hF4 : ∀ (p : P) (x : K) (d : D),
      F.toFunctor.map (δᵣ (bX.functor.obj p) x d) ≫
          δᵣ F.toFunctor ((bX.functor.obj p).obj x) d ≫ (eF p x).hom ⊵ᵣ d =
        (eF p (x ⊙ᵣ d)).hom ≫ δᵣ (bX₂.functor.obj (ε.toFunctor.obj p)) x d)
    {t : ∀ (m : M) (n : N) (x : K),
      (bX₂.functor.obj ((bP₂.functor.obj m).obj n)).obj x ⟶
        (bY.functor.obj m).obj ((bQ.functor.obj n).obj x)}
    (ht : IsLaxAssociator (A := A) (D := D) bP₂ bX₂ bQ bY t)
    (hX₂ : ∀ {p p' : P₂} (f : p ⟶ p') (x : K) (d : D),
      (bX₂.functor.map f).app (x ⊙ᵣ d) ≫ δᵣ (bX₂.functor.obj p') x d =
        δᵣ (bX₂.functor.obj p) x d ≫ (bX₂.functor.map f).app x ⊵ᵣ d) :
    ∃ τ : F ⟶ G, ∀ (m : M) (n : N) (x : K),
      τ.1.app ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x) =
        (eF ((bP.functor.obj m).obj n) x).hom ≫ (bX₂.functor.map (eε m n).hom).app x ≫
          t m n x ≫ (ψ m n x).inv := by
  obtain ⟨hψ1, hψ2, hψ3, hψ4, hψ5⟩ := hψ
  obtain ⟨hε1, hε2, hε3⟩ := hε
  obtain ⟨ht1, ht2, ht3, ht4, ht5⟩ := ht
  have hF1a : ∀ {p p' : P} (φ : p ⟶ p') (x : K),
      F.toFunctor.map ((bX.functor.map φ).app x) ≫ (eF p' x).hom =
        (eF p x).hom ≫ (bX₂.functor.map (ε.toFunctor.map φ)).app x := by
    intro p p' φ x
    have h := hF1 φ (𝟙 x)
    simpa using h
  refine IsRelativeDeligneProduct.exists_bimoduleHom_of_triple hP hX hY hact hXl hXr hYl hYr
    (fun m n x => (eF ((bP.functor.obj m).obj n) x).hom ≫
      (bX₂.functor.map (eε m n).hom).app x ≫ t m n x ≫ (ψ m n x).inv) ?_ ?_ ?_ ?_ ?_
  · intro m m' n n' x x' f g u
    have h1 := hF1 ((bP.functor.map f).app n ≫ (bP.functor.obj m').map g) u
    have h2 : ε.toFunctor.map ((bP.functor.map f).app n ≫ (bP.functor.obj m').map g) ≫
        (eε m' n').hom =
          (eε m n).hom ≫ (bP₂.functor.map f).app n ≫ (bP₂.functor.obj m').map g := by
      rw [Functor.map_comp, Category.assoc, hε2, reassoc_of% (hε1 f n)]
    have h3 := ht1 f g u
    have h4 := hψ1 f g u
    have h5 : ((bY.functor.map f).app ((bQ.functor.obj n).obj x) ≫
        (bY.functor.obj m').map ((bQ.functor.map g).app x ≫ (bQ.functor.obj n').map u)) ≫
          (ψ m' n' x').inv = (ψ m n x).inv ≫
            G.toFunctor.map ((bX.functor.map ((bP.functor.map f).app n ≫
              (bP.functor.obj m').map g)).app x ≫
                (bX.functor.obj ((bP.functor.obj m').obj n')).map u) := by
      rw [Iso.comp_inv_eq, Category.assoc, h4, Iso.inv_hom_id_assoc]
    have h6 : (bX₂.functor.map (ε.toFunctor.map ((bP.functor.map f).app n ≫
        (bP.functor.obj m').map g))).app x ≫
          (bX₂.functor.obj (ε.toFunctor.obj ((bP.functor.obj m').obj n'))).map u ≫
            (bX₂.functor.map (eε m' n').hom).app x' =
        (bX₂.functor.map (eε m n).hom).app x ≫
          (bX₂.functor.map ((bP₂.functor.map f).app n ≫ (bP₂.functor.obj m').map g)).app x ≫
            (bX₂.functor.obj ((bP₂.functor.obj m').obj n')).map u := by
      rw [(bX₂.functor.map (eε m' n').hom).naturality u, ← NatTrans.comp_app_assoc,
        ← Functor.map_comp, h2, Functor.map_comp, NatTrans.comp_app, Category.assoc]
    simp only [Category.assoc] at h3 h5 ⊢
    rw [reassoc_of% h1, reassoc_of% h6, reassoc_of% h3, h5]
  · intro m β n x
    have h1 := hF1a (bP.balancing m β n).hom x
    have h2 : (bX₂.functor.map (ε.toFunctor.map (bP.balancing m β n).hom)).app x ≫
        (bX₂.functor.map (eε m (β ⊙ₗ n)).hom).app x =
          (bX₂.functor.map (eε (m ⊙ᵣ β) n).hom).app x ≫
            (bX₂.functor.map (bP₂.balancing m β n).hom).app x := by
      rw [← NatTrans.comp_app, ← Functor.map_comp, hε3, Functor.map_comp, NatTrans.comp_app]
    have h3 := ht2 m β n x
    have h4 := hψ2 m β n x
    have h5 : (bX₂.functor.map (bP₂.balancing m β n).hom).app x ≫ t m (β ⊙ₗ n) x ≫
        (ψ m (β ⊙ₗ n) x).inv =
          t (m ⊙ᵣ β) n x ≫ (ψ (m ⊙ᵣ β) n x).inv ≫
            G.toFunctor.map ((bX.functor.map (bP.balancing m β n).hom).app x) := by
      rw [← cancel_mono ((ψ m (β ⊙ₗ n) x).hom ≫
        (bY.functor.obj m).map (δₗ (bQ.functor.flip.obj x) β n))]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [h3, h4, Iso.inv_hom_id_assoc]
    simp only [Category.assoc]
    rw [reassoc_of% h1, reassoc_of% h2, h5]
  · intro m n γ x
    have h1 := hF1a (δᵣ (bP.functor.obj m) n γ) x
    have h2 := hF2 ((bP.functor.obj m).obj n) γ x
    have h3 : (bX₂.balancing (ε.toFunctor.obj ((bP.functor.obj m).obj n)) γ x).hom ≫
        (bX₂.functor.map (eε m n).hom).app (γ ⊙ₗ x) =
          (bX₂.functor.map ((eε m n).hom ⊵ᵣ γ)).app x ≫
            (bX₂.balancing ((bP₂.functor.obj m).obj n) γ x).hom := by
      have h := bX₂.balancing_naturality (eε m n).hom (𝟙 γ) (𝟙 x)
      simpa using h.symm
    have h4 : (bX₂.functor.map (ε.toFunctor.map (δᵣ (bP.functor.obj m) n γ))).app x ≫
        (bX₂.functor.map (δᵣ ε.toFunctor ((bP.functor.obj m).obj n) γ)).app x ≫
          (bX₂.functor.map ((eε m n).hom ⊵ᵣ γ)).app x =
        (bX₂.functor.map (eε m (n ⊙ᵣ γ)).hom).app x ≫
          (bX₂.functor.map (δᵣ (bP₂.functor.obj m) n γ)).app x := by
      rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← Functor.map_comp, ← Functor.map_comp,
        hεr, Functor.map_comp, NatTrans.comp_app]
    have h5 := ht3 m n γ x
    have h6 := hψ3 m n γ x
    have h7 : (bY.functor.obj m).map (bQ.balancing n γ x).hom ≫ (ψ m n (γ ⊙ₗ x)).inv =
        (ψ m (n ⊙ᵣ γ) x).inv ≫
          G.toFunctor.map ((bX.functor.map (δᵣ (bP.functor.obj m) n γ)).app x ≫
            (bX.balancing ((bP.functor.obj m).obj n) γ x).hom) := by
      rw [Iso.comp_inv_eq, Category.assoc, h6, Iso.inv_hom_id_assoc]
    rw [F.toFunctor.map_comp]
    simp only [Category.assoc] at h5 ⊢
    rw [reassoc_of% h2, reassoc_of% h1, reassoc_of% h3, reassoc_of% h4, reassoc_of% h5, h7]
  · intro α m n x
    have h1 : F.toFunctor.map ((bX.functor.map (δₗ (bP.functor.flip.obj n) α m)).app x) ≫
        (eF (α ⊙ₗ (bP.functor.obj m).obj n) x).hom =
          (eF ((bP.functor.obj (α ⊙ₗ m)).obj n) x).hom ≫
            (bX₂.functor.map (ε.toFunctor.map (δₗ (bP.functor.flip.obj n) α m))).app x :=
      hF1a (δₗ (bP.functor.flip.obj n) α m) x
    have h2 := hF3 α ((bP.functor.obj m).obj n) x
    have h3 : δₗ (bX₂.functor.flip.obj x) α (ε.toFunctor.obj ((bP.functor.obj m).obj n)) ≫
        α ⊴ₗ (bX₂.functor.map (eε m n).hom).app x =
          (bX₂.functor.map (α ⊴ₗ (eε m n).hom)).app x ≫
            δₗ (bX₂.functor.flip.obj x) α ((bP₂.functor.obj m).obj n) :=
      (δₗ_naturality_right (bX₂.functor.flip.obj x) α (eε m n).hom).symm
    have h4 : (bX₂.functor.map (ε.toFunctor.map (δₗ (bP.functor.flip.obj n) α m))).app x ≫
        (bX₂.functor.map (δₗ ε.toFunctor α ((bP.functor.obj m).obj n))).app x ≫
          (bX₂.functor.map (α ⊴ₗ (eε m n).hom)).app x =
        (bX₂.functor.map (eε (α ⊙ₗ m) n).hom).app x ≫
          (bX₂.functor.map (δₗ (bP₂.functor.flip.obj n) α m)).app x := by
      rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← Functor.map_comp, ← Functor.map_comp,
        hεl, Functor.map_comp, NatTrans.comp_app]
    have h5 := ht4 α m n x
    have h6 := hψ4 α m n x
    have h7 : δₗ (bY.functor.flip.obj ((bQ.functor.obj n).obj x)) α m ≫
        α ⊴ₗ (ψ m n x).inv =
          (ψ (α ⊙ₗ m) n x).inv ≫
            G.toFunctor.map ((bX.functor.map (δₗ (bP.functor.flip.obj n) α m)).app x ≫
              δₗ (bX.functor.flip.obj x) α ((bP.functor.obj m).obj n)) ≫
            δₗ G.toFunctor α ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x) := by
      rw [Iso.eq_inv_comp, ← reassoc_of% h6, MonoidalLeftAction.actionHomRight_hom_inv,
        Category.comp_id]
    rw [F.toFunctor.map_comp]
    simp only [MonoidalLeftAction.actionHomRight_comp, Category.assoc] at h5 ⊢
    rw [reassoc_of% h2, reassoc_of% h1, reassoc_of% h3, reassoc_of% h4, reassoc_of% h5, h7]
  · intro m n x d
    have h1 := hF4 ((bP.functor.obj m).obj n) x d
    have h2 := hX₂ (eε m n).hom x d
    have h3 := ht5 m n x d
    have h4 := hψ5 m n x d
    have h5 : (bY.functor.obj m).map (δᵣ (bQ.functor.obj n) x d) ≫
        δᵣ (bY.functor.obj m) ((bQ.functor.obj n).obj x) d ≫ (ψ m n x).inv ⊵ᵣ d =
          (ψ m n (x ⊙ᵣ d)).inv ≫
            G.toFunctor.map (δᵣ (bX.functor.obj ((bP.functor.obj m).obj n)) x d) ≫
              δᵣ G.toFunctor ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x) d := by
      rw [Iso.eq_inv_comp, ← reassoc_of% h4, MonoidalRightAction.hom_inv_actionHomLeft,
        Category.comp_id]
    simp only [MonoidalRightAction.comp_actionHomLeft, Category.assoc]
    rw [reassoc_of% h1, ← reassoc_of% h2, reassoc_of% h3, h5]

omit [BimoduleCategory A B M] [BimoduleCategory B C N] [BimoduleCategory B D Q] in
/-- A lax associator gives a morphism of bimodule functors into a functor of associator
type. Let `G` be a bimodule functor with isomorphisms
`ψ m n x : G (bX (bP (m, n), x)) ≅ bY (m, bQ (n, x))` of associator type, let `ε : P → P₂`
be a bimodule functor with a comparison `eε m n : ε (bP (m, n)) ≅ bP₂ (m, n)` of balanced
functors that respects the lineators, let `F` be the bimodule functor induced by `ε` and
the identity of `K`, with isomorphisms `eF p x : F (bX (p, x)) ≅ bX₂ (ε p, x)`, and let
`t m n x : bX₂ (bP₂ (m, n), x) ⟶ bY (m, bQ (n, x))` be a lax associator. When `bP` and `bX`
are relative Deligne tensor products, there is a morphism `F ⟶ G` of bimodule functors
whose component at `bX (bP (m, n), x)` is the composite of `eF`, `bX₂ (eε, x)`, `t` and the
inverse of `ψ`. -/
theorem IsAssociatorIso.exists_hom_of_isLaxAssociator {G : BimoduleFunctor k A D X Y}
    {ψ : ∀ (m : M) (n : N) (x : K),
      G.toFunctor.obj ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x) ≅
        (bY.functor.obj m).obj ((bQ.functor.obj n).obj x)}
    (hψ : IsAssociatorIso bP bX bQ bY G ψ)
    (hP : IsRelativeDeligneProduct k bP) (hX : IsRelativeDeligneProduct k bX)
    (hY : ∃ ab : Abelian Y, ab.toPreadditive = ‹Preadditive Y›)
    (hact : ∀ γ : C, IsRightExactLinear k ((MonoidalRightAction.curriedAction C P).obj γ))
    (hXl : ∀ α : A, IsRightExactLinear k ((MonoidalLeftAction.curriedAction A X).obj α))
    (hXr : ∀ d : D, IsRightExactLinear k ((MonoidalRightAction.curriedAction D X).obj d))
    (hYl : ∀ α : A, IsRightExactLinear k ((MonoidalLeftAction.curriedAction A Y).obj α))
    (hYr : ∀ d : D, IsRightExactLinear k ((MonoidalRightAction.curriedAction D Y).obj d))
    {ε : BimoduleFunctor k A C P P₂}
    {eε : ∀ (m : M) (n : N),
      ε.toFunctor.obj ((bP.functor.obj m).obj n) ≅ (bP₂.functor.obj m).obj n}
    (hε : IsBalancedComparison bP bP₂ ε.toFunctor eε)
    (hεl : ∀ (α : A) (m : M) (n : N),
      ε.toFunctor.map (δₗ (bP.functor.flip.obj n) α m) ≫
          δₗ ε.toFunctor α ((bP.functor.obj m).obj n) ≫ (α ⊴ₗ (eε m n).hom) =
        (eε (α ⊙ₗ m) n).hom ≫ δₗ (bP₂.functor.flip.obj n) α m)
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
    {t : ∀ (m : M) (n : N) (x : K),
      (bX₂.functor.obj ((bP₂.functor.obj m).obj n)).obj x ⟶
        (bY.functor.obj m).obj ((bQ.functor.obj n).obj x)}
    (ht : IsLaxAssociator (A := A) (D := D) bP₂ bX₂ bQ bY t)
    (hX₂ : bX₂.IsBimoduleBalanced A D) :
    ∃ τ : F ⟶ G, ∀ (m : M) (n : N) (x : K),
      τ.1.app ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x) =
        (eF ((bP.functor.obj m).obj n) x).hom ≫ (bX₂.functor.map (eε m n).hom).app x ≫
          t m n x ≫ (ψ m n x).inv := by
  refine exists_hom_of_isLaxAssociator_aux hψ hP hX hY hact hXl hXr hYl hYr hε hεl hεr
    (eF := eF) hF.1 ?_ hF.2.2.1 ?_ ht hX₂.2.1
  · intro p γ x
    have h := hF.2.1 p γ x
    have hid : (bX₂.functor.obj (ε.toFunctor.obj p)).map
        (δₗ (BimoduleFunctor.id k C D K).toFunctor γ x) = 𝟙 _ :=
      (bX₂.functor.obj (ε.toFunctor.obj p)).map_id _
    rw [hid] at h
    exact (congrArg (F.toFunctor.map (bX.balancing p γ x).hom ≫ ·)
      (Category.comp_id _)).symm.trans h
  · intro p x d
    have h := hF.2.2.2 p x d
    have hid : (bX₂.functor.obj (ε.toFunctor.obj p)).map
        (δᵣ (BimoduleFunctor.id k C D K).toFunctor x d) = 𝟙 _ :=
      (bX₂.functor.obj (ε.toFunctor.obj p)).map_id _
    rw [hid] at h
    exact h.trans (congrArg ((eF p (x ⊙ᵣ d)).hom ≫ ·) (Category.id_comp _))

end TensorCat
