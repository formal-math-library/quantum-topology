/-
A morphism of bimodule functors from an associator-type functor to an induced functor, with
components given by a colax associator.
-/
import Canon.Lemmas.TensorCat.Dual.AssociatorIso
import Canon.Lemmas.TensorCat.Dual.DualPairing
import Canon.Lemmas.TensorCat.Dual.InducedComparison
import Canon.Lemmas.TensorCat.Dual.TripleTransformation
import Canon.Lemmas.TensorCat.InducedFunctor

/-!
# Transformations out of an associator-type functor from a colax associator

Let `bP : M × N → P` and `bX : P × K → X` be relative Deligne tensor products of bimodule
categories, so that `X` is `(M ⊠ N) ⊠ K`, and let `F, q : X → Y` be bimodule functors:

* `F` is of associator type for balanced functors `bQ : N × K → Q` and `bY : M × Q → Y`,
  through isomorphisms `ζ m n x : F ((m ⊠ n) ⊠ x) ≅ bY (m, bQ (n, x))`
  (`TensorCat.IsAssociatorIso`);
* `q` is induced by a bimodule functor `π : P → P₂` and the identity of `K`, for a balanced
  functor `bX₂ : P₂ × K → Y`, and `π` compares `bP` with a balanced functor
  `bP₂ : M × N → P₂`, so that `q ((m ⊠ n) ⊠ x) ≅ bX₂ (bP₂ (m, n), x)`.

* `TensorCat.IsAssociatorIso.exists_hom_of_isColaxAssociator`: a colax associator
  `t m n x : bY (m, bQ (n, x)) ⟶ bX₂ (bP₂ (m, n), x)` (`TensorCat.IsColaxAssociator`) is the
  family of components, through these isomorphisms, of a morphism `F ⟶ q` of bimodule
  functors.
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

omit [BimoduleCategory A B M] [BimoduleCategory B C N] [BimoduleCategory B D Q] in
/-- Let `bP : M × N → P` and `bX : P × K → X` be relative Deligne tensor products of bimodule
categories and `F, q : X → Y` bimodule functors into an abelian bimodule category, the
actions being right exact linear in the module variable. Suppose that
* the isomorphisms `ζ m n x : F (bX (bP (m, n), x)) ≅ bY (m, bQ (n, x))` exhibit `F` as of
  associator type for balanced functors `bQ : N × K → Q` and `bY : M × Q → Y`;
* `π : P → P₂` is a bimodule functor with isomorphisms `eπ m n : π (bP (m, n)) ≅ bP₂ (m, n)`
  that are natural and take the balancing and the lineators of `bP` to those of a balanced
  functor `bP₂ : M × N → P₂`;
* the isomorphisms `eq p x : q (bX (p, x)) ≅ bX₂ (π p, x)` exhibit `q` as induced by `π` and
  the identity of `K`, for a balanced functor `bX₂ : P₂ × K → Y` of bimodule categories;
* the morphisms `t m n x : bY (m, bQ (n, x)) ⟶ bX₂ (bP₂ (m, n), x)` form a colax associator.

Then there is a morphism `τ : F ⟶ q` of bimodule functors whose component at
`bX (bP (m, n), x)` is the composite of `ζ m n x`, of `t m n x` and of the inverses of
`bX₂ (eπ m n, x)` and `eq (bP (m, n)) x`. -/
theorem IsAssociatorIso.exists_hom_of_isColaxAssociator {F : BimoduleFunctor k A D X Y}
    {ζ : ∀ (m : M) (n : N) (x : K),
      F.toFunctor.obj ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x) ≅
        (bY.functor.obj m).obj ((bQ.functor.obj n).obj x)}
    (hζ : IsAssociatorIso bP bX bQ bY F ζ)
    (hP : IsRelativeDeligneProduct k bP) (hX : IsRelativeDeligneProduct k bX)
    (hY : ∃ ab : Abelian Y, ab.toPreadditive = ‹Preadditive Y›)
    (hact : ∀ γ : C, IsRightExactLinear k ((MonoidalRightAction.curriedAction C P).obj γ))
    (hXl : ∀ α : A, IsRightExactLinear k ((MonoidalLeftAction.curriedAction A X).obj α))
    (hXr : ∀ d : D, IsRightExactLinear k ((MonoidalRightAction.curriedAction D X).obj d))
    (hYl : ∀ α : A, IsRightExactLinear k ((MonoidalLeftAction.curriedAction A Y).obj α))
    (hYr : ∀ d : D, IsRightExactLinear k ((MonoidalRightAction.curriedAction D Y).obj d))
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
      q.toFunctor.obj ((bX.functor.obj p).obj x) ≅
        (bX₂.functor.obj (π.toFunctor.obj p)).obj
          ((BimoduleFunctor.id k C D K).toFunctor.obj x)}
    (hq : IsInducedFunctorIso bX bX₂ π (BimoduleFunctor.id k C D K) q eq)
    {t : ∀ (m : M) (n : N) (x : K),
      (bY.functor.obj m).obj ((bQ.functor.obj n).obj x) ⟶
        (bX₂.functor.obj ((bP₂.functor.obj m).obj n)).obj x}
    (ht : IsColaxAssociator (A := A) (D := D) bP₂ bX₂ bQ bY t)
    (hX₂ : bX₂.IsBimoduleBalanced A D) :
    ∃ τ : F ⟶ q, ∀ (m : M) (n : N) (x : K),
      τ.1.app ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x) =
        (ζ m n x).hom ≫ t m n x ≫ (bX₂.functor.map (eπ m n).inv).app x ≫
          (eq ((bP.functor.obj m).obj n) x).inv := by
  obtain ⟨θ, -, hθ, θ1, θ2, θ3, θ4, θ5⟩ := exists_iso_of_comparison (bP := bP) (bX := bX)
    hX₂ hπ hπl hπr (q := q) (eq := fun p x => eq p x) (fun f g => hq.1 f g)
    (fun p γ x => by
      have h := hq.2.1 p γ x
      rw [BimoduleFunctor.δₗ_id] at h
      erw [CategoryTheory.Functor.map_id, Category.comp_id] at h
      exact h)
    (fun α p x => hq.2.2.1 α p x)
    (fun p x d => by
      have h := hq.2.2.2 p x d
      rw [BimoduleFunctor.δᵣ_id] at h
      erw [CategoryTheory.Functor.map_id, Category.id_comp] at h
      exact h)
  suffices h : ∃ τ : F ⟶ q, ∀ (m : M) (n : N) (x : K),
      τ.1.app ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x) =
        (ζ m n x).hom ≫ t m n x ≫ (θ m n x).inv by
    obtain ⟨τ, hτ⟩ := h
    exact ⟨τ, fun m n x => by rw [hτ, hθ]⟩
  refine IsRelativeDeligneProduct.exists_bimoduleHom_of_triple (F := F) (G := q)
    hP hX hY hact hXl hXr hYl hYr (fun m n x => (ζ m n x).hom ≫ t m n x ≫ (θ m n x).inv)
    ?_ ?_ ?_ ?_ ?_
  · intro m m' n n' x x' f g u
    have z1 := hζ.1 f g u
    have c1 := ht.1 f g u
    have θ1' := θ1 f g u
    rw [← Iso.eq_comp_inv, Category.assoc, ← Iso.inv_comp_eq] at θ1'
    simp only [Category.assoc] at z1 c1 θ1' ⊢
    rw [reassoc_of% z1, reassoc_of% c1, θ1']
  · intro m β n x
    have z1 := hζ.2.1 m β n x
    have c1 := ht.2.1 m β n x
    have θ1' := θ2 m β n x
    rw [← Iso.eq_comp_inv, Category.assoc, ← Iso.inv_comp_eq] at θ1'
    have z2 : F.toFunctor.map ((bX.functor.map (bP.balancing m β n).hom).app x) ≫
          (ζ m (β ⊙ₗ n) x).hom =
        (ζ (m ⊙ᵣ β) n x).hom ≫ (bY.balancing m β ((bQ.functor.obj n).obj x)).hom ≫
          (bY.functor.obj m).map (μₗ (bQ.functor.flip.obj x) β n) :=
      ((Iso.comp_inv_eq ((bY.functor.obj m).mapIso
        (Functor.LeftLinear.μₗIso (bQ.functor.flip.obj x) β n))).1
          ((Category.assoc _ _ _).trans z1)).trans (Category.assoc _ _ _)
    simp only [Category.assoc] at c1 θ1' ⊢
    rw [reassoc_of% z2, ← reassoc_of% c1, θ1']
  · intro m n γ x
    have z1 := hζ.2.2.1 m n γ x
    have c1 := ht.2.2.1 m n γ x
    have θ1' := θ3 m n γ x
    rw [← Iso.eq_comp_inv, Category.assoc, ← Iso.inv_comp_eq] at θ1'
    simp only [Category.assoc] at z1 c1 θ1' ⊢
    rw [reassoc_of% z1, ← reassoc_of% c1, θ1']
  · intro α m n x
    have z1 := hζ.2.2.2.1 α m n x
    have c1 := ht.2.2.2.1 α m n x
    have h4 := θ4 α m n x
    have hinv : (α ⊴ₗ (θ m n x).hom) ≫ (α ⊴ₗ (θ m n x).inv) = 𝟙 _ := by
      rw [← MonoidalLeftAction.actionHomRight_comp, Iso.hom_inv_id,
        MonoidalLeftAction.actionHomRight_id]
    have θ4' := congrArg (fun s => (θ (α ⊙ₗ m) n x).inv ≫ s ≫ (α ⊴ₗ (θ m n x).inv)) h4
    simp only [Category.assoc, hinv, Category.comp_id, Iso.inv_hom_id_assoc] at θ4'
    simp only [MonoidalLeftAction.actionHomRight_comp, Category.assoc] at z1 c1 ⊢
    rw [reassoc_of% z1, ← reassoc_of% c1, θ4']
  · intro m n x d
    have z1 := hζ.2.2.2.2 m n x d
    have c1 := ht.2.2.2.2 m n x d
    have h5 := θ5 m n x d
    have hinv : ((θ m n x).hom ⊵ᵣ d) ≫ ((θ m n x).inv ⊵ᵣ d) = 𝟙 _ := by
      rw [← MonoidalRightAction.comp_actionHomLeft, Iso.hom_inv_id,
        MonoidalRightAction.id_actionHomLeft]
    have θ5' := congrArg (fun s => (θ m n (x ⊙ᵣ d)).inv ≫ s ≫ ((θ m n x).inv ⊵ᵣ d)) h5
    simp only [Category.assoc, hinv, Category.comp_id, Iso.inv_hom_id_assoc] at θ5'
    simp only [MonoidalRightAction.comp_actionHomLeft, Category.assoc] at z1 c1 ⊢
    rw [reassoc_of% z1, ← reassoc_of% c1, θ5']

end TensorCat
