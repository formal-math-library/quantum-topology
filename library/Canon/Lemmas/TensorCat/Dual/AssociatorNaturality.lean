/-
The associators of the relative Deligne tensor product are natural in the three bimodule
categories.
-/
import Canon.Lemmas.PrTensor.InducedFunctorOneSided
import Canon.Lemmas.TensorCat.AssociatorUnique
import Canon.Lemmas.TensorCat.Dual.AssociatorComp

/-!
# Naturality of the associator

Let `F : M → M'`, `G : N → N'` and `H : K → K'` be bimodule functors.

* `TensorCat.IsAssociatorIso.precomp`: an associator for `M'`, `N'`, `K'`, preceded by a functor
  induced by `F ⊠ G` and `H`, is of associator type for the balanced functors of `M`, `N`, `K`
  and the restrictions of those of `M'`, `N'`, `K'` along `F`, `G` and `H`.
* `TensorCat.IsInducedFunctorIso.restrict_left`: a functor induced by `F` and `G` is induced by
  the identity and `G`, towards the restriction of its target along `F`.
* `TensorCat.FinBimodCat.Composite.IsAssociator.nonempty_iso_comp`: the square formed by two
  associators and the functors induced by `F`, `G` and `H` commutes up to isomorphism.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

open PrTensorLemmas (restrictBalanced)

universe u

variable {k : Type u} [Field k]

section Precomp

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
variable {M' : Type (u + 1)} [Category.{u} M'] [Preadditive M'] [Linear k M']
  [MonoidalLeftAction A M'] [MonoidalRightAction B M'] [BimoduleCategory A B M']
variable {N' : Type (u + 1)} [Category.{u} N'] [Preadditive N'] [Linear k N']
  [MonoidalLeftAction B N'] [MonoidalRightAction C N'] [BimoduleCategory B C N']
variable {K' : Type (u + 1)} [Category.{u} K'] [Preadditive K'] [Linear k K']
  [MonoidalLeftAction C K'] [MonoidalRightAction D K'] [BimoduleCategory C D K']
variable {P' : Type (u + 1)} [Category.{u} P'] [Preadditive P'] [Linear k P']
  [MonoidalLeftAction A P'] [MonoidalRightAction C P'] [BimoduleCategory A C P']
variable {Q' : Type (u + 1)} [Category.{u} Q'] [Preadditive Q'] [Linear k Q']
  [MonoidalLeftAction B Q'] [MonoidalRightAction D Q'] [BimoduleCategory B D Q']
variable {X' : Type (u + 1)} [Category.{u} X'] [Preadditive X'] [Linear k X']
  [MonoidalLeftAction A X'] [MonoidalRightAction D X'] [BimoduleCategory A D X']
variable {Y' : Type (u + 1)} [Category.{u} Y'] [Preadditive Y'] [Linear k Y']
  [MonoidalLeftAction A Y'] [MonoidalRightAction D Y'] [BimoduleCategory A D Y']

variable {bP : BalancedFunctor k B M N P}
  [∀ n : N, Functor.LeftLinear (bP.functor.flip.obj n) A]
  [∀ m : M, Functor.RightLinear (bP.functor.obj m) C]
  {bX : BalancedFunctor k C P K X}
  [∀ x : K, Functor.LeftLinear (bX.functor.flip.obj x) A]
  [∀ p : P, Functor.RightLinear (bX.functor.obj p) D]
  {bP' : BalancedFunctor k B M' N' P'}
  [∀ n : N', Functor.LeftLinear (bP'.functor.flip.obj n) A]
  [∀ m : M', Functor.RightLinear (bP'.functor.obj m) C]
  {bX' : BalancedFunctor k C P' K' X'}
  [∀ x : K', Functor.LeftLinear (bX'.functor.flip.obj x) A]
  [∀ p : P', Functor.RightLinear (bX'.functor.obj p) D]
  {bQ' : BalancedFunctor k C N' K' Q'}
  [∀ x : K', Functor.LeftLinear (bQ'.functor.flip.obj x) B]
  [∀ n : N', Functor.RightLinear (bQ'.functor.obj n) D]
  {bY' : BalancedFunctor k B M' Q' Y'}
  [∀ q : Q', Functor.LeftLinear (bY'.functor.flip.obj q) A]
  [∀ m : M', Functor.RightLinear (bY'.functor.obj m) D]

/-- An associator for `M'`, `N'`, `K'` preceded by a functor induced by `F ⊠ G` and `H` is of
associator type for the restrictions along `F`, `G` and `H`. -/
theorem IsAssociatorIso.precomp {a : BimoduleFunctor k A D X' Y'}
    {e : ∀ (m : M') (n : N') (x : K'),
      a.toFunctor.obj ((bX'.functor.obj ((bP'.functor.obj m).obj n)).obj x) ≅
        (bY'.functor.obj m).obj ((bQ'.functor.obj n).obj x)}
    (he : IsAssociatorIso bP' bX' bQ' bY' a e) (hbX' : bX'.IsBimoduleBalanced A D)
    {F : BimoduleFunctor k A B M M'} {G : BimoduleFunctor k B C N N'}
    {H : BimoduleFunctor k C D K K'} {FG : BimoduleFunctor k A C P P'}
    {ε : ∀ (m : M) (n : N), FG.toFunctor.obj ((bP.functor.obj m).obj n) ≅
      (bP'.functor.obj (F.toFunctor.obj m)).obj (G.toFunctor.obj n)}
    (hε : IsInducedFunctorIso bP bP' F G FG ε) {h : BimoduleFunctor k A D X X'}
    {η : ∀ (p : P) (x : K), h.toFunctor.obj ((bX.functor.obj p).obj x) ≅
      (bX'.functor.obj (FG.toFunctor.obj p)).obj (H.toFunctor.obj x)}
    (hη : IsInducedFunctorIso bX bX' FG H h η) :
    IsAssociatorIso bP bX (restrictBalanced bQ' G H)
      (restrictBalanced bY' F (BimoduleFunctor.id k B D Q')) (h.comp a)
      (fun m n x => a.toFunctor.mapIso (η ((bP.functor.obj m).obj n) x ≪≫
          (bX'.functor.mapIso (ε m n)).app (H.toFunctor.obj x)) ≪≫
        e (F.toFunctor.obj m) (G.toFunctor.obj n) (H.toFunctor.obj x)) := by
  obtain ⟨enat, eB, eC, el, er⟩ := he
  obtain ⟨εnat, εB, εl, εr⟩ := hε
  obtain ⟨ηnat, ηB, ηl, ηr⟩ := hη
  have ηp : ∀ {p p' : P} (f : p ⟶ p') (x : K),
      h.toFunctor.map ((bX.functor.map f).app x) ≫ (η p' x).hom =
        (η p x).hom ≫ (bX'.functor.map (FG.toFunctor.map f)).app (H.toFunctor.obj x) :=
    fun f x => by simpa using ηnat f (𝟙 x)
  have eq₁ : ∀ (m : M') {n n' : N'} (g : n ⟶ n') (x : K'),
      a.toFunctor.map ((bX'.functor.map ((bP'.functor.obj m).map g)).app x) ≫ (e m n' x).hom =
        (e m n x).hom ≫ (bY'.functor.obj m).map ((bQ'.functor.map g).app x) :=
    fun m _ _ g x => by simpa using enat (𝟙 m) g (𝟙 x)
  have eq₂ : ∀ {m m' : M'} (f : m ⟶ m') (n : N') (x : K'),
      a.toFunctor.map ((bX'.functor.map ((bP'.functor.map f).app n)).app x) ≫ (e m' n x).hom =
        (e m n x).hom ≫ (bY'.functor.map f).app ((bQ'.functor.obj n).obj x) :=
    fun f n x => by simpa using enat f (𝟙 n) (𝟙 x)
  have eq₃ : ∀ (m : M') (n : N') {x x' : K'} (j : x ⟶ x'),
      a.toFunctor.map ((bX'.functor.obj ((bP'.functor.obj m).obj n)).map j) ≫ (e m n x').hom =
        (e m n x).hom ≫ (bY'.functor.obj m).map ((bQ'.functor.obj n).map j) :=
    fun m n _ _ j => by simpa using enat (𝟙 m) (𝟙 n) j
  have ηx : ∀ (p : P) {x x' : K} (j : x ⟶ x'),
      h.toFunctor.map ((bX.functor.obj p).map j) ≫ (η p x').hom =
        (η p x).hom ≫ (bX'.functor.obj (FG.toFunctor.obj p)).map (H.toFunctor.map j) :=
    fun p _ _ j => by simpa using ηnat (𝟙 p) j
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro m m' n n' x x' f g j
    let p : P := (bP.functor.obj m).obj n
    let p' : P := (bP.functor.obj m').obj n'
    let u : p ⟶ p' := (bP.functor.map f).app n ≫ (bP.functor.obj m').map g
    have key : h.toFunctor.map ((bX.functor.map u).app x ≫ (bX.functor.obj p').map j) ≫
          (η p' x').hom ≫ (bX'.functor.map (ε m' n').hom).app (H.toFunctor.obj x') =
        (η p x).hom ≫ (bX'.functor.map (ε m n).hom).app (H.toFunctor.obj x) ≫
          (bX'.functor.map ((bP'.functor.map (F.toFunctor.map f)).app (G.toFunctor.obj n) ≫
            (bP'.functor.obj (F.toFunctor.obj m')).map (G.toFunctor.map g))).app
              (H.toFunctor.obj x) ≫
          (bX'.functor.obj ((bP'.functor.obj (F.toFunctor.obj m')).obj
            (G.toFunctor.obj n'))).map (H.toFunctor.map j) := by
      have hε' : (bX'.functor.map (FG.toFunctor.map u)).app (H.toFunctor.obj x) ≫
            (bX'.functor.map (ε m' n').hom).app (H.toFunctor.obj x) =
          (bX'.functor.map (ε m n).hom).app (H.toFunctor.obj x) ≫
            (bX'.functor.map ((bP'.functor.map (F.toFunctor.map f)).app (G.toFunctor.obj n) ≫
              (bP'.functor.obj (F.toFunctor.obj m')).map (G.toFunctor.map g))).app
                (H.toFunctor.obj x) := by
        rw [← NatTrans.comp_app, ← Functor.map_comp, εnat f g, Functor.map_comp,
          NatTrans.comp_app]
      rw [h.toFunctor.map_comp, Category.assoc, reassoc_of% ηx p' j, reassoc_of% ηp,
        (bX'.functor.map (ε m' n').hom).naturality, reassoc_of% hε']
    change a.toFunctor.map (h.toFunctor.map
          ((bX.functor.map u).app x ≫ (bX.functor.obj p').map j)) ≫
        a.toFunctor.map ((η p' x').hom ≫
          (bX'.functor.map (ε m' n').hom).app (H.toFunctor.obj x')) ≫
        (e (F.toFunctor.obj m') (G.toFunctor.obj n') (H.toFunctor.obj x')).hom =
      (a.toFunctor.map ((η p x).hom ≫ (bX'.functor.map (ε m n).hom).app (H.toFunctor.obj x)) ≫
          (e (F.toFunctor.obj m) (G.toFunctor.obj n) (H.toFunctor.obj x)).hom) ≫
        (bY'.functor.map (F.toFunctor.map f)).app
          ((bQ'.functor.obj (G.toFunctor.obj n)).obj (H.toFunctor.obj x)) ≫
          (bY'.functor.obj (F.toFunctor.obj m')).map
            ((bQ'.functor.map (G.toFunctor.map g)).app (H.toFunctor.obj x) ≫
              (bQ'.functor.obj (G.toFunctor.obj n')).map (H.toFunctor.map j))
    rw [← a.toFunctor.map_comp_assoc, key]
    simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]
    rw [eq₃, reassoc_of% eq₁, reassoc_of% eq₂]
  · intro m β n x
    have hε' : (bX'.functor.map (FG.toFunctor.map (bP.balancing m β n).hom)).app
          (H.toFunctor.obj x) ≫
          (bX'.functor.map (ε m (β ⊙ₗ n)).hom).app (H.toFunctor.obj x) ≫
            (bX'.functor.map ((bP'.functor.obj (F.toFunctor.obj m)).map
              (δₗ G.toFunctor β n))).app (H.toFunctor.obj x) =
        (bX'.functor.map (ε (m ⊙ᵣ β) n).hom).app (H.toFunctor.obj x) ≫
          (bX'.functor.map ((bP'.functor.map (δᵣ F.toFunctor m β)).app
            (G.toFunctor.obj n))).app (H.toFunctor.obj x) ≫
          (bX'.functor.map (bP'.balancing (F.toFunctor.obj m) β
            (G.toFunctor.obj n)).hom).app (H.toFunctor.obj x) := by
      simp only [← NatTrans.comp_app, ← Functor.map_comp, εB m β n]
    change a.toFunctor.map (h.toFunctor.map
          ((bX.functor.map (bP.balancing m β n).hom).app x)) ≫
        (a.toFunctor.map ((η ((bP.functor.obj m).obj (β ⊙ₗ n)) x).hom ≫
            (bX'.functor.map (ε m (β ⊙ₗ n)).hom).app (H.toFunctor.obj x)) ≫
          (e (F.toFunctor.obj m) (G.toFunctor.obj (β ⊙ₗ n)) (H.toFunctor.obj x)).hom) ≫
          (bY'.functor.obj (F.toFunctor.obj m)).map
            ((bQ'.functor.map (δₗ G.toFunctor β n)).app (H.toFunctor.obj x) ≫
              δₗ (bQ'.functor.flip.obj (H.toFunctor.obj x)) β (G.toFunctor.obj n)) =
      (a.toFunctor.map ((η ((bP.functor.obj (m ⊙ᵣ β)).obj n) x).hom ≫
          (bX'.functor.map (ε (m ⊙ᵣ β) n).hom).app (H.toFunctor.obj x)) ≫
          (e (F.toFunctor.obj (m ⊙ᵣ β)) (G.toFunctor.obj n) (H.toFunctor.obj x)).hom) ≫
        (bY'.functor.map (δᵣ F.toFunctor m β)).app
            ((bQ'.functor.obj (G.toFunctor.obj n)).obj (H.toFunctor.obj x)) ≫
          (bY'.balancing (F.toFunctor.obj m) β
            ((bQ'.functor.obj (G.toFunctor.obj n)).obj (H.toFunctor.obj x))).hom ≫
            (bY'.functor.obj (F.toFunctor.obj m)).map (𝟙 _)
    simp only [Functor.map_comp, CategoryTheory.Functor.map_id, Category.comp_id,
      Category.assoc]
    rw [← reassoc_of% eq₁ (F.toFunctor.obj m) (δₗ G.toFunctor β n),
      ← reassoc_of% eq₂ (δᵣ F.toFunctor m β), ← eB (F.toFunctor.obj m) β,
      ← a.toFunctor.map_comp_assoc, ← a.toFunctor.map_comp_assoc, ηp,
      ← a.toFunctor.map_comp_assoc]
    simp only [← a.toFunctor.map_comp_assoc, Category.assoc, hε']
  · intro m n γ x
    have hη' : h.toFunctor.map (bX.balancing ((bP.functor.obj m).obj n) γ x).hom ≫
          (η ((bP.functor.obj m).obj n) (γ ⊙ₗ x)).hom =
        (η ((bP.functor.obj m).obj n ⊙ᵣ γ) x).hom ≫
          (bX'.functor.map (δᵣ FG.toFunctor ((bP.functor.obj m).obj n) γ)).app
            (H.toFunctor.obj x) ≫
          (bX'.balancing (FG.toFunctor.obj ((bP.functor.obj m).obj n)) γ
            (H.toFunctor.obj x)).hom ≫
          (bX'.functor.obj (FG.toFunctor.obj ((bP.functor.obj m).obj n))).map
            (μₗ H.toFunctor γ x) := by
      rw [← reassoc_of% ηB ((bP.functor.obj m).obj n) γ x, ← Functor.map_comp,
        Functor.LeftLinear.δₗ_comp_μₗ, CategoryTheory.Functor.map_id, Category.comp_id]
    have hε' : (bX'.functor.map (FG.toFunctor.map (δᵣ (bP.functor.obj m) n γ))).app
          (H.toFunctor.obj x) ≫
          (bX'.functor.map (δᵣ FG.toFunctor ((bP.functor.obj m).obj n) γ)).app
            (H.toFunctor.obj x) ≫
          (bX'.functor.map ((ε m n).hom ⊵ᵣ γ)).app (H.toFunctor.obj x) =
        (bX'.functor.map (ε m (n ⊙ᵣ γ)).hom).app (H.toFunctor.obj x) ≫
          (bX'.functor.map ((bP'.functor.obj (F.toFunctor.obj m)).map
            (δᵣ G.toFunctor n γ))).app (H.toFunctor.obj x) ≫
          (bX'.functor.map (δᵣ (bP'.functor.obj (F.toFunctor.obj m))
            (G.toFunctor.obj n) γ)).app (H.toFunctor.obj x) := by
      simp only [← NatTrans.comp_app, ← Functor.map_comp, εr m n γ]
    have hbn : (bX'.functor.map ((ε m n).hom ⊵ᵣ γ)).app (H.toFunctor.obj x) ≫
          (bX'.balancing ((bP'.functor.obj (F.toFunctor.obj m)).obj (G.toFunctor.obj n)) γ
            (H.toFunctor.obj x)).hom =
        (bX'.balancing (FG.toFunctor.obj ((bP.functor.obj m).obj n)) γ
            (H.toFunctor.obj x)).hom ≫
          (bX'.functor.map (ε m n).hom).app (γ ⊙ₗ H.toFunctor.obj x) := by
      simpa using bX'.balancing_naturality (ε m n).hom (𝟙 γ) (𝟙 (H.toFunctor.obj x))
    have hμ := (bX'.functor.map (ε m n).hom).naturality (μₗ H.toFunctor γ x)
    change a.toFunctor.map (h.toFunctor.map
          ((bX.functor.map (δᵣ (bP.functor.obj m) n γ)).app x ≫
            (bX.balancing ((bP.functor.obj m).obj n) γ x).hom)) ≫
        a.toFunctor.map ((η ((bP.functor.obj m).obj n) (γ ⊙ₗ x)).hom ≫
            (bX'.functor.map (ε m n).hom).app (H.toFunctor.obj (γ ⊙ₗ x))) ≫
          (e (F.toFunctor.obj m) (G.toFunctor.obj n) (H.toFunctor.obj (γ ⊙ₗ x))).hom =
      (a.toFunctor.map ((η ((bP.functor.obj m).obj (n ⊙ᵣ γ)) x).hom ≫
          (bX'.functor.map (ε m (n ⊙ᵣ γ)).hom).app (H.toFunctor.obj x)) ≫
          (e (F.toFunctor.obj m) (G.toFunctor.obj (n ⊙ᵣ γ)) (H.toFunctor.obj x)).hom) ≫
        (bY'.functor.obj (F.toFunctor.obj m)).map
          ((bQ'.functor.map (δᵣ G.toFunctor n γ)).app (H.toFunctor.obj x) ≫
            (bQ'.balancing (G.toFunctor.obj n) γ (H.toFunctor.obj x)).hom ≫
            (bQ'.functor.obj (G.toFunctor.obj n)).map (μₗ H.toFunctor γ x))
    have key : h.toFunctor.map ((bX.functor.map (δᵣ (bP.functor.obj m) n γ)).app x ≫
            (bX.balancing ((bP.functor.obj m).obj n) γ x).hom) ≫
          (η ((bP.functor.obj m).obj n) (γ ⊙ₗ x)).hom ≫
            (bX'.functor.map (ε m n).hom).app (H.toFunctor.obj (γ ⊙ₗ x)) =
        (η ((bP.functor.obj m).obj (n ⊙ᵣ γ)) x).hom ≫
          (bX'.functor.map (ε m (n ⊙ᵣ γ)).hom).app (H.toFunctor.obj x) ≫
          (bX'.functor.map ((bP'.functor.obj (F.toFunctor.obj m)).map
            (δᵣ G.toFunctor n γ))).app (H.toFunctor.obj x) ≫
          ((bX'.functor.map (δᵣ (bP'.functor.obj (F.toFunctor.obj m))
              (G.toFunctor.obj n) γ)).app (H.toFunctor.obj x) ≫
            (bX'.balancing ((bP'.functor.obj (F.toFunctor.obj m)).obj (G.toFunctor.obj n)) γ
              (H.toFunctor.obj x)).hom) ≫
          (bX'.functor.obj ((bP'.functor.obj (F.toFunctor.obj m)).obj
            (G.toFunctor.obj n))).map (μₗ H.toFunctor γ x) := by
      rw [Functor.map_comp, Category.assoc, reassoc_of% hη', reassoc_of% ηp, hμ,
        ← reassoc_of% hbn, reassoc_of% hε', Category.assoc]
    have eC' := eC (F.toFunctor.obj m) (G.toFunctor.obj n) γ (H.toFunctor.obj x)
    rw [← a.toFunctor.map_comp_assoc, key]
    simp only [Functor.map_comp, Category.assoc] at eC' ⊢
    rw [eq₃, reassoc_of% eC', reassoc_of% eq₁]
  · intro α m n x
    have hη' := ηl α ((bP.functor.obj m).obj n) x
    have hε' : (bX'.functor.map (FG.toFunctor.map (δₗ (bP.functor.flip.obj n) α m))).app
          (H.toFunctor.obj x) ≫
          (bX'.functor.map (δₗ FG.toFunctor α ((bP.functor.obj m).obj n))).app
            (H.toFunctor.obj x) ≫
          (bX'.functor.map (α ⊴ₗ (ε m n).hom)).app (H.toFunctor.obj x) =
        (bX'.functor.map (ε (α ⊙ₗ m) n).hom).app (H.toFunctor.obj x) ≫
          (bX'.functor.map ((bP'.functor.map (δₗ F.toFunctor α m)).app
            (G.toFunctor.obj n))).app (H.toFunctor.obj x) ≫
          (bX'.functor.map (δₗ (bP'.functor.flip.obj (G.toFunctor.obj n)) α
            (F.toFunctor.obj m))).app (H.toFunctor.obj x) := by
      simp only [← NatTrans.comp_app, ← Functor.map_comp, εl α m n]
    have hp : h.toFunctor.map ((bX.functor.map (δₗ (bP.functor.flip.obj n) α m)).app x) ≫
          (η (α ⊙ₗ (bP.functor.obj m).obj n) x).hom =
        (η ((bP.functor.obj (α ⊙ₗ m)).obj n) x).hom ≫
          (bX'.functor.map (FG.toFunctor.map (δₗ (bP.functor.flip.obj n) α m))).app
            (H.toFunctor.obj x) :=
      ηp _ x
    have hn := δₗ_naturality_right (bX'.functor.flip.obj (H.toFunctor.obj x)) α (ε m n).hom
    dsimp only [Functor.flip_obj_map, Functor.flip_obj_obj] at hn
    have key : h.toFunctor.map ((bX.functor.map (δₗ (bP.functor.flip.obj n) α m)).app x ≫
            δₗ (bX.functor.flip.obj x) α ((bP.functor.obj m).obj n)) ≫
          δₗ h.toFunctor α ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x) ≫
            (α ⊴ₗ ((η ((bP.functor.obj m).obj n) x).hom ≫
              (bX'.functor.map (ε m n).hom).app (H.toFunctor.obj x))) =
        ((η ((bP.functor.obj (α ⊙ₗ m)).obj n) x).hom ≫
            (bX'.functor.map (ε (α ⊙ₗ m) n).hom).app (H.toFunctor.obj x)) ≫
          (bX'.functor.map ((bP'.functor.map (δₗ F.toFunctor α m)).app
            (G.toFunctor.obj n))).app (H.toFunctor.obj x) ≫
          ((bX'.functor.map (δₗ (bP'.functor.flip.obj (G.toFunctor.obj n)) α
              (F.toFunctor.obj m))).app (H.toFunctor.obj x) ≫
            δₗ (bX'.functor.flip.obj (H.toFunctor.obj x)) α
              ((bP'.functor.obj (F.toFunctor.obj m)).obj (G.toFunctor.obj n))) := by
      rw [MonoidalLeftAction.actionHomRight_comp, Functor.map_comp, Category.assoc,
        reassoc_of% hη', reassoc_of% hp, ← hn, reassoc_of% hε', Category.assoc]
    change a.toFunctor.map (h.toFunctor.map
          ((bX.functor.map (δₗ (bP.functor.flip.obj n) α m)).app x ≫
            δₗ (bX.functor.flip.obj x) α ((bP.functor.obj m).obj n))) ≫
        (a.toFunctor.map (δₗ h.toFunctor α ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x)) ≫
          δₗ a.toFunctor α (h.toFunctor.obj
            ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x))) ≫
          (α ⊴ₗ (a.toFunctor.map ((η ((bP.functor.obj m).obj n) x).hom ≫
              (bX'.functor.map (ε m n).hom).app (H.toFunctor.obj x)) ≫
            (e (F.toFunctor.obj m) (G.toFunctor.obj n) (H.toFunctor.obj x)).hom)) =
      (a.toFunctor.map ((η ((bP.functor.obj (α ⊙ₗ m)).obj n) x).hom ≫
          (bX'.functor.map (ε (α ⊙ₗ m) n).hom).app (H.toFunctor.obj x)) ≫
          (e (F.toFunctor.obj (α ⊙ₗ m)) (G.toFunctor.obj n) (H.toFunctor.obj x)).hom) ≫
        (bY'.functor.map (δₗ F.toFunctor α m)).app
            ((bQ'.functor.obj (G.toFunctor.obj n)).obj (H.toFunctor.obj x)) ≫
          δₗ (bY'.functor.flip.obj
            ((bQ'.functor.obj (G.toFunctor.obj n)).obj (H.toFunctor.obj x))) α
            (F.toFunctor.obj m)
    rw [MonoidalLeftAction.actionHomRight_comp, Category.assoc,
      ← δₗ_naturality_right_assoc, ← a.toFunctor.map_comp_assoc, ← a.toFunctor.map_comp_assoc,
      Category.assoc, key]
    have el' := el α (F.toFunctor.obj m) (G.toFunctor.obj n) (H.toFunctor.obj x)
    simp only [Functor.map_comp, Category.assoc] at el' ⊢
    rw [el', reassoc_of% eq₂]
  · intro m n x d
    have hη' := ηr ((bP.functor.obj m).obj n) x d
    have hn := hbX'.2.1 (ε m n).hom (H.toFunctor.obj x) d
    have key : h.toFunctor.map (δᵣ (bX.functor.obj ((bP.functor.obj m).obj n)) x d) ≫
          δᵣ h.toFunctor ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x) d ≫
            (((η ((bP.functor.obj m).obj n) x).hom ≫
              (bX'.functor.map (ε m n).hom).app (H.toFunctor.obj x)) ⊵ᵣ d) =
        ((η ((bP.functor.obj m).obj n) (x ⊙ᵣ d)).hom ≫
            (bX'.functor.map (ε m n).hom).app (H.toFunctor.obj (x ⊙ᵣ d))) ≫
          (bX'.functor.obj ((bP'.functor.obj (F.toFunctor.obj m)).obj
            (G.toFunctor.obj n))).map (δᵣ H.toFunctor x d) ≫
          δᵣ (bX'.functor.obj ((bP'.functor.obj (F.toFunctor.obj m)).obj
            (G.toFunctor.obj n))) (H.toFunctor.obj x) d := by
      rw [MonoidalRightAction.comp_actionHomLeft, reassoc_of% hη', ← hn,
        NatTrans.naturality_assoc, Category.assoc]
    change a.toFunctor.map (h.toFunctor.map
          (δᵣ (bX.functor.obj ((bP.functor.obj m).obj n)) x d)) ≫
        (a.toFunctor.map (δᵣ h.toFunctor ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x) d) ≫
          δᵣ a.toFunctor (h.toFunctor.obj
            ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x)) d) ≫
          ((a.toFunctor.map ((η ((bP.functor.obj m).obj n) x).hom ≫
              (bX'.functor.map (ε m n).hom).app (H.toFunctor.obj x)) ≫
            (e (F.toFunctor.obj m) (G.toFunctor.obj n) (H.toFunctor.obj x)).hom) ⊵ᵣ d) =
      (a.toFunctor.map ((η ((bP.functor.obj m).obj n) (x ⊙ᵣ d)).hom ≫
          (bX'.functor.map (ε m n).hom).app (H.toFunctor.obj (x ⊙ᵣ d))) ≫
          (e (F.toFunctor.obj m) (G.toFunctor.obj n) (H.toFunctor.obj (x ⊙ᵣ d))).hom) ≫
        (bY'.functor.obj (F.toFunctor.obj m)).map
            ((bQ'.functor.obj (G.toFunctor.obj n)).map (δᵣ H.toFunctor x d) ≫
              δᵣ (bQ'.functor.obj (G.toFunctor.obj n)) (H.toFunctor.obj x) d) ≫
          (bY'.functor.obj (F.toFunctor.obj m)).map (𝟙 _) ≫
          δᵣ (bY'.functor.obj (F.toFunctor.obj m))
            ((bQ'.functor.obj (G.toFunctor.obj n)).obj (H.toFunctor.obj x)) d
    rw [MonoidalRightAction.comp_actionHomLeft, Category.assoc,
      ← δᵣ_naturality_left_assoc, ← a.toFunctor.map_comp_assoc, ← a.toFunctor.map_comp_assoc,
      Category.assoc, key]
    simp only [Functor.map_comp, CategoryTheory.Functor.map_id, Category.assoc,
      Category.id_comp]
    rw [er, reassoc_of% eq₃]

/-- A functor induced by `F` and `G` is induced by the identity and `G`, towards the
restriction of its target along `F`. -/
theorem IsInducedFunctorIso.restrict_left {F : BimoduleFunctor k A B M M'}
    {G : BimoduleFunctor k B C N N'} {h : BimoduleFunctor k A C P P'}
    {ε : ∀ (m : M) (n : N), h.toFunctor.obj ((bP.functor.obj m).obj n) ≅
      (bP'.functor.obj (F.toFunctor.obj m)).obj (G.toFunctor.obj n)}
    (hε : IsInducedFunctorIso bP bP' F G h ε) :
    IsInducedFunctorIso bP (restrictBalanced bP' F (BimoduleFunctor.id k B C N'))
      (BimoduleFunctor.id k A B M) G h ε := by
  obtain ⟨εnat, εB, εl, εr⟩ := hε
  refine ⟨fun f g => εnat f g, fun m β n => ?_, fun α m n => ?_, fun m n γ => ?_⟩
  · change h.toFunctor.map (bP.balancing m β n).hom ≫ (ε m (β ⊙ₗ n)).hom ≫
        (bP'.functor.obj (F.toFunctor.obj m)).map (δₗ G.toFunctor β n) =
      (ε (m ⊙ᵣ β) n).hom ≫
        (bP'.functor.map (F.toFunctor.map (𝟙 _))).app (G.toFunctor.obj n) ≫
          (bP'.functor.map (δᵣ F.toFunctor m β)).app (G.toFunctor.obj n) ≫
            (bP'.balancing (F.toFunctor.obj m) β (G.toFunctor.obj n)).hom ≫
              (bP'.functor.obj (F.toFunctor.obj m)).map (𝟙 _)
    simpa using εB m β n
  · change h.toFunctor.map (δₗ (bP.functor.flip.obj n) α m) ≫
        δₗ h.toFunctor α ((bP.functor.obj m).obj n) ≫ (α ⊴ₗ (ε m n).hom) =
      (ε (α ⊙ₗ m) n).hom ≫
        (bP'.functor.map (F.toFunctor.map (𝟙 _))).app (G.toFunctor.obj n) ≫
          (bP'.functor.map (δₗ F.toFunctor α m)).app (G.toFunctor.obj n) ≫
            δₗ (bP'.functor.flip.obj (G.toFunctor.obj n)) α (F.toFunctor.obj m)
    simpa using εl α m n
  · change h.toFunctor.map (δᵣ (bP.functor.obj m) n γ) ≫
        δᵣ h.toFunctor ((bP.functor.obj m).obj n) γ ≫ ((ε m n).hom ⊵ᵣ γ) =
      (ε m (n ⊙ᵣ γ)).hom ≫
        (bP'.functor.obj (F.toFunctor.obj m)).map (δᵣ G.toFunctor n γ) ≫
          (bP'.functor.obj (F.toFunctor.obj m)).map (𝟙 _) ≫
            δᵣ (bP'.functor.obj (F.toFunctor.obj m)) (G.toFunctor.obj n) γ
    simpa using εr m n γ

end Precomp

namespace FinBimodCat

variable {A B C D : FinTensorCat.{u, u, u + 1} k} {M M' : FinBimodCat k A B}
  {N N' : FinBimodCat k B C} {K K' : FinBimodCat k C D} {P P' : FinBimodCat k A C}
  {Q Q' : FinBimodCat k B D} {X X' Y Y' : FinBimodCat k A D}

/-- The associativity equivalence is natural: with `FG`, `h` induced by `(F, G)`, `(FG, H)`
and `GH`, `v` induced by `(G, H)`, `(F, GH)`, the composites `h ≫ a'` and `a ≫ v` of these
functors with the associators are isomorphic. -/
theorem Composite.IsAssociator.nonempty_iso_comp {cP : Composite M N P} {cX : Composite P K X}
    {cQ : Composite N K Q} {cY : Composite M Q Y} {cP' : Composite M' N' P'}
    {cX' : Composite P' K' X'} {cQ' : Composite N' K' Q'} {cY' : Composite M' Q' Y'}
    {a : X ⟶ Y} {a' : X' ⟶ Y'} (ha : Composite.IsAssociator cP cX cQ cY a)
    (ha' : Composite.IsAssociator cP' cX' cQ' cY' a') {F : M ⟶ M'} {G : N ⟶ N'} {H : K ⟶ K'}
    {FG : P ⟶ P'} {h : X ⟶ X'} {GH : Q ⟶ Q'} {v : Y ⟶ Y'}
    (hFG : cP.IsInduced cP' F G FG) (hh : cX.IsInduced cX' FG H h)
    (hGH : cQ.IsInduced cQ' G H GH) (hv : cY.IsInduced cY' F GH v) :
    Nonempty (h ≫ a' ≅ a ≫ v) := by
  obtain ⟨e, he⟩ := TensorCat.IsAssociator.exists_isAssociatorIso ha
  obtain ⟨e', he'⟩ := TensorCat.IsAssociator.exists_isAssociatorIso ha'
  obtain ⟨ε, hε⟩ := hFG
  obtain ⟨η, hη⟩ := hh
  obtain ⟨θ, hθ⟩ := hGH
  obtain ⟨ρ, hρ⟩ := hv
  have hbQ := PrTensorLemmas.restrictBalanced_isBimoduleBalanced cQ'.functor G H
    cQ'.isBimoduleBalanced
  have hbY := PrTensorLemmas.restrictBalanced_isBimoduleBalanced cY'.functor F
    (BimoduleFunctor.id k B.carrier D.carrier Q'.carrier) cY'.isBimoduleBalanced
  have h₁ := IsAssociatorIso.precomp he' cX'.isBimoduleBalanced hε hη
  have h₂ := IsAssociatorIso.comp he hbY
    (PrTensorLemmas.isBalancedComparison_of_isInducedFunctorIso hθ) hθ.2.2.1 hθ.2.2.2
    (IsInducedFunctorIso.restrict_left hρ)
  exact TensorCat.IsAssociator.nonempty_iso cP.isRelativeDeligneProduct
    cX.isRelativeDeligneProduct Y'.isFiniteAbelian.abelian
    (fun γ => P.rightAction_bilinear.1 γ) (fun α => X.leftAction_bilinear.1 α)
    (fun d => X.rightAction_bilinear.1 d) (fun α => Y'.leftAction_bilinear.1 α)
    (fun d => Y'.rightAction_bilinear.1 d)
    ⟨cP.isBimoduleBalanced, cX.isBimoduleBalanced, hbQ, hbY, _, h₁⟩
    ⟨cP.isBimoduleBalanced, cX.isBimoduleBalanced, hbQ, hbY, _, h₂⟩

end FinBimodCat

end TensorCat
