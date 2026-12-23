/-
Functors out of a composite of four bimodule categories that move the brackets to the right.
-/
import Canon.Lemmas.TensorCat.Dual.QuadrupleTransformation

/-!
# Re-bracketing a composite of four bimodule categories

* `TensorCat.IsQuadBracketingIso`: isomorphisms `a (((m ⊠ n) ⊠ x) ⊠ l) ≅ m ⊠ (n ⊠ (x ⊠ l))` that
  are natural and take the three balancings and the outer lineators of one side to those of the
  other.
* `TensorCat.IsQuadBracketingIso.nonempty_iso`: bimodule functors with such isomorphisms are
  isomorphic.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u

variable {k : Type w} [Field k]
variable {A B C D E : Type u} [Category.{v} A] [MonoidalCategory A] [Category.{v} B]
  [MonoidalCategory B] [Category.{v} C] [MonoidalCategory C] [Category.{v} D]
  [MonoidalCategory D] [Category.{v} E] [MonoidalCategory E]
variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction A M] [MonoidalRightAction B M]
variable {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction B N] [MonoidalRightAction C N]
variable {K : Type u} [Category.{v} K] [Preadditive K] [Linear k K]
  [MonoidalLeftAction C K] [MonoidalRightAction D K]
variable {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L]
  [MonoidalLeftAction D L] [MonoidalRightAction E L]
variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
  [MonoidalLeftAction A P] [MonoidalRightAction C P]
variable {X : Type u} [Category.{v} X] [Preadditive X] [Linear k X]
  [MonoidalLeftAction A X] [MonoidalRightAction D X]
variable {W : Type u} [Category.{v} W] [Preadditive W] [Linear k W]
  [MonoidalLeftAction A W] [MonoidalRightAction E W] [BimoduleCategory A E W]
variable {R : Type u} [Category.{v} R] [Preadditive R] [Linear k R]
  [MonoidalLeftAction C R] [MonoidalRightAction E R]
variable {S : Type u} [Category.{v} S] [Preadditive S] [Linear k S]
  [MonoidalLeftAction B S] [MonoidalRightAction E S]
variable {Z : Type u} [Category.{v} Z] [Preadditive Z] [Linear k Z]
  [MonoidalLeftAction A Z] [MonoidalRightAction E Z] [BimoduleCategory A E Z]

/-- The isomorphisms `e m n x l : a (((m ⊠ n) ⊠ x) ⊠ l) ≅ m ⊠ (n ⊠ (x ⊠ l))` are natural in the
four variables, take the three balancings of the two sides to each other and take the lineators
of the two outer actions to each other. -/
def IsQuadBracketingIso (bP : BalancedFunctor k B M N P)
    [∀ n : N, Functor.LeftLinear (bP.functor.flip.obj n) A]
    [∀ m : M, Functor.RightLinear (bP.functor.obj m) C]
    (bX : BalancedFunctor k C P K X)
    [∀ x : K, Functor.LeftLinear (bX.functor.flip.obj x) A]
    [∀ p : P, Functor.RightLinear (bX.functor.obj p) D]
    (bW : BalancedFunctor k D X L W)
    [∀ l : L, Functor.LeftLinear (bW.functor.flip.obj l) A]
    [∀ ξ : X, Functor.RightLinear (bW.functor.obj ξ) E]
    (bR : BalancedFunctor k D K L R)
    [∀ l : L, Functor.LeftLinear (bR.functor.flip.obj l) C]
    [∀ x : K, Functor.RightLinear (bR.functor.obj x) E]
    (bS : BalancedFunctor k C N R S)
    [∀ r : R, Functor.LeftLinear (bS.functor.flip.obj r) B]
    [∀ n : N, Functor.RightLinear (bS.functor.obj n) E]
    (bZ : BalancedFunctor k B M S Z)
    [∀ s : S, Functor.LeftLinear (bZ.functor.flip.obj s) A]
    [∀ m : M, Functor.RightLinear (bZ.functor.obj m) E]
    (a : BimoduleFunctor k A E W Z)
    (e : ∀ (m : M) (n : N) (x : K) (l : L),
      a.toFunctor.obj
          ((bW.functor.obj ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x)).obj l) ≅
        (bZ.functor.obj m).obj ((bS.functor.obj n).obj ((bR.functor.obj x).obj l))) : Prop :=
  (∀ {m m' : M} {n n' : N} {x x' : K} {l l' : L} (f : m ⟶ m') (g : n ⟶ n') (u : x ⟶ x')
      (j : l ⟶ l'),
    a.toFunctor.map ((bW.functor.map ((bX.functor.map ((bP.functor.map f).app n ≫
            (bP.functor.obj m').map g)).app x ≫
          (bX.functor.obj ((bP.functor.obj m').obj n')).map u)).app l ≫
        (bW.functor.obj ((bX.functor.obj ((bP.functor.obj m').obj n')).obj x')).map j) ≫
        (e m' n' x' l').hom =
      (e m n x l).hom ≫
        (bZ.functor.map f).app ((bS.functor.obj n).obj ((bR.functor.obj x).obj l)) ≫
          (bZ.functor.obj m').map ((bS.functor.map g).app ((bR.functor.obj x).obj l) ≫
            (bS.functor.obj n').map ((bR.functor.map u).app l ≫
              (bR.functor.obj x').map j))) ∧
  (∀ (m : M) (β : B) (n : N) (x : K) (l : L),
    a.toFunctor.map
          ((bW.functor.map ((bX.functor.map (bP.balancing m β n).hom).app x)).app l) ≫
        (e m (β ⊙ₗ n) x l).hom ≫
          (bZ.functor.obj m).map (δₗ (bS.functor.flip.obj ((bR.functor.obj x).obj l)) β n) =
      (e (m ⊙ᵣ β) n x l).hom ≫
        (bZ.balancing m β ((bS.functor.obj n).obj ((bR.functor.obj x).obj l))).hom) ∧
  (∀ (m : M) (n : N) (γ : C) (x : K) (l : L),
    a.toFunctor.map ((bW.functor.map ((bX.functor.map (δᵣ (bP.functor.obj m) n γ)).app x ≫
          (bX.balancing ((bP.functor.obj m).obj n) γ x).hom)).app l) ≫
        (e m n (γ ⊙ₗ x) l).hom ≫
          (bZ.functor.obj m).map ((bS.functor.obj n).map (δₗ (bR.functor.flip.obj l) γ x)) =
      (e m (n ⊙ᵣ γ) x l).hom ≫
        (bZ.functor.obj m).map (bS.balancing n γ ((bR.functor.obj x).obj l)).hom) ∧
  (∀ (m : M) (n : N) (x : K) (d : D) (l : L),
    a.toFunctor.map
          ((bW.functor.map (δᵣ (bX.functor.obj ((bP.functor.obj m).obj n)) x d)).app l ≫
            (bW.balancing ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x) d l).hom) ≫
        (e m n x (d ⊙ₗ l)).hom =
      (e m n (x ⊙ᵣ d) l).hom ≫
        (bZ.functor.obj m).map ((bS.functor.obj n).map (bR.balancing x d l).hom)) ∧
  (∀ (α : A) (m : M) (n : N) (x : K) (l : L),
    a.toFunctor.map ((bW.functor.map
            ((bX.functor.map (δₗ (bP.functor.flip.obj n) α m)).app x ≫
              δₗ (bX.functor.flip.obj x) α ((bP.functor.obj m).obj n))).app l ≫
          δₗ (bW.functor.flip.obj l) α ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x)) ≫
        δₗ a.toFunctor α
            ((bW.functor.obj ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x)).obj l) ≫
          (α ⊴ₗ (e m n x l).hom) =
      (e (α ⊙ₗ m) n x l).hom ≫
        δₗ (bZ.functor.flip.obj ((bS.functor.obj n).obj ((bR.functor.obj x).obj l))) α m) ∧
  ∀ (m : M) (n : N) (x : K) (l : L) (ε : E),
    a.toFunctor.map
          (δᵣ (bW.functor.obj ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x)) l ε) ≫
        δᵣ a.toFunctor
            ((bW.functor.obj ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x)).obj l) ε ≫
          ((e m n x l).hom ⊵ᵣ ε) =
      (e m n x (l ⊙ᵣ ε)).hom ≫
        (bZ.functor.obj m).map ((bS.functor.obj n).map (δᵣ (bR.functor.obj x) l ε)) ≫
          (bZ.functor.obj m).map (δᵣ (bS.functor.obj n) ((bR.functor.obj x).obj l) ε) ≫
            δᵣ (bZ.functor.obj m) ((bS.functor.obj n).obj ((bR.functor.obj x).obj l)) ε

variable {bP : BalancedFunctor k B M N P}
  [∀ n : N, Functor.LeftLinear (bP.functor.flip.obj n) A]
  [∀ m : M, Functor.RightLinear (bP.functor.obj m) C]
  {bX : BalancedFunctor k C P K X}
  [∀ x : K, Functor.LeftLinear (bX.functor.flip.obj x) A]
  [∀ p : P, Functor.RightLinear (bX.functor.obj p) D]
  {bW : BalancedFunctor k D X L W}
  [∀ l : L, Functor.LeftLinear (bW.functor.flip.obj l) A]
  [∀ ξ : X, Functor.RightLinear (bW.functor.obj ξ) E]
  {bR : BalancedFunctor k D K L R}
  [∀ l : L, Functor.LeftLinear (bR.functor.flip.obj l) C]
  [∀ x : K, Functor.RightLinear (bR.functor.obj x) E]
  {bS : BalancedFunctor k C N R S}
  [∀ r : R, Functor.LeftLinear (bS.functor.flip.obj r) B]
  [∀ n : N, Functor.RightLinear (bS.functor.obj n) E]
  {bZ : BalancedFunctor k B M S Z}
  [∀ s : S, Functor.LeftLinear (bZ.functor.flip.obj s) A]
  [∀ m : M, Functor.RightLinear (bZ.functor.obj m) E]
  {a a' : BimoduleFunctor k A E W Z}
  {e : ∀ (m : M) (n : N) (x : K) (l : L),
    a.toFunctor.obj
        ((bW.functor.obj ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x)).obj l) ≅
      (bZ.functor.obj m).obj ((bS.functor.obj n).obj ((bR.functor.obj x).obj l))}
  {e' : ∀ (m : M) (n : N) (x : K) (l : L),
    a'.toFunctor.obj
        ((bW.functor.obj ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x)).obj l) ≅
      (bZ.functor.obj m).obj ((bS.functor.obj n).obj ((bR.functor.obj x).obj l))}

variable (hP : IsRelativeDeligneProduct k bP) (hX : IsRelativeDeligneProduct k bX)
  (hW : IsRelativeDeligneProduct k bW)
  (hZ : ∃ ab : Abelian Z, ab.toPreadditive = ‹Preadditive Z›)
  (hPr : ∀ γ : C, IsRightExactLinear k ((MonoidalRightAction.curriedAction C P).obj γ))
  (hXr : ∀ d : D, IsRightExactLinear k ((MonoidalRightAction.curriedAction D X).obj d))
  (hWl : ∀ α : A, IsRightExactLinear k ((MonoidalLeftAction.curriedAction A W).obj α))
  (hWr : ∀ ε : E, IsRightExactLinear k ((MonoidalRightAction.curriedAction E W).obj ε))
  (hZl : ∀ α : A, IsRightExactLinear k ((MonoidalLeftAction.curriedAction A Z).obj α))
  (hZr : ∀ ε : E, IsRightExactLinear k ((MonoidalRightAction.curriedAction E Z).obj ε))

include hP hX hW hZ hPr hXr hWl hWr hZl hZr

/-- Bimodule functors with re-bracketing isomorphisms to the same functors have a morphism with
the quotients of the isomorphisms as components. -/
theorem IsQuadBracketingIso.exists_hom (he : IsQuadBracketingIso bP bX bW bR bS bZ a e)
    (he' : IsQuadBracketingIso bP bX bW bR bS bZ a' e') :
    ∃ η : a ⟶ a', ∀ (m : M) (n : N) (x : K) (l : L),
      η.1.app ((bW.functor.obj ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x)).obj l) =
        (e m n x l).hom ≫ (e' m n x l).inv := by
  obtain ⟨enat, eB, eC, eD, el, er⟩ := he
  obtain ⟨enat', eB', eC', eD', el', er'⟩ := he'
  refine hP.exists_bimoduleHom_of_quad hX hW hZ hPr hXr hWl hWr hZl hZr
    (fun m n x l => (e m n x l).hom ≫ (e' m n x l).inv) ?_ ?_ ?_ ?_ ?_ ?_
  · intro m m' n n' x x' l l' f g u j
    simp only [← cancel_mono (e' m' n' x' l').hom, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
    rw [enat f g u j, enat' f g u j, Iso.inv_hom_id_assoc]
  · intro m β n x l
    simp only [← cancel_mono ((e' m (β ⊙ₗ n) x l).hom ≫
      (bZ.functor.obj m).map (δₗ (bS.functor.flip.obj ((bR.functor.obj x).obj l)) β n)),
      Category.assoc, Iso.inv_hom_id_assoc]
    rw [eB, eB', Iso.inv_hom_id_assoc]
  · intro m n γ x l
    simp only [← cancel_mono ((e' m n (γ ⊙ₗ x) l).hom ≫
      (bZ.functor.obj m).map ((bS.functor.obj n).map (δₗ (bR.functor.flip.obj l) γ x))),
      Category.assoc, Iso.inv_hom_id_assoc]
    rw [eC, eC', Iso.inv_hom_id_assoc]
  · intro m n x d l
    simp only [← cancel_mono (e' m n x (d ⊙ₗ l)).hom, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
    rw [eD, eD', Iso.inv_hom_id_assoc]
  · intro α m n x l
    have hi : (α ⊴ₗ (e' m n x l).inv) ≫ (α ⊴ₗ (e' m n x l).hom) = 𝟙 _ := by
      rw [← MonoidalLeftAction.actionHomRight_comp, Iso.inv_hom_id,
        MonoidalLeftAction.actionHomRight_id]
    simp only [← cancel_mono (α ⊴ₗ (e' m n x l).hom), MonoidalLeftAction.actionHomRight_comp,
      Category.assoc, hi, Category.comp_id]
    rw [el, el', Iso.inv_hom_id_assoc]
  · intro m n x l ε
    have hi : ((e' m n x l).inv ⊵ᵣ ε) ≫ ((e' m n x l).hom ⊵ᵣ ε) = 𝟙 _ := by
      rw [← MonoidalRightAction.comp_actionHomLeft, Iso.inv_hom_id,
        MonoidalRightAction.id_actionHomLeft]
    simp only [← cancel_mono ((e' m n x l).hom ⊵ᵣ ε), MonoidalRightAction.comp_actionHomLeft,
      Category.assoc, hi, Category.comp_id]
    rw [er, er', Iso.inv_hom_id_assoc]

/-- Bimodule functors with re-bracketing isomorphisms to the same functors are isomorphic. -/
theorem IsQuadBracketingIso.nonempty_iso (he : IsQuadBracketingIso bP bX bW bR bS bZ a e)
    (he' : IsQuadBracketingIso bP bX bW bR bS bZ a' e') : Nonempty (a ≅ a') := by
  obtain ⟨η, hη⟩ := he.exists_hom hP hX hW hZ hPr hXr hWl hWr hZl hZr he'
  obtain ⟨η', hη'⟩ := he'.exists_hom hP hX hW hZ hPr hXr hWl hWr hZl hZr he
  refine ⟨⟨η, η', BimoduleFunctor.hom_ext (hP.natTrans_ext_quad hX hW hZ a.isRightExactLinear
      a.isRightExactLinear fun m n x l => ?_),
    BimoduleFunctor.hom_ext (hP.natTrans_ext_quad hX hW hZ a'.isRightExactLinear
      a'.isRightExactLinear fun m n x l => ?_)⟩⟩ <;>
  simp [hη, hη']

end TensorCat
