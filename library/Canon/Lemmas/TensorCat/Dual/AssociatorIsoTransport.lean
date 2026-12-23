/-
Comparisons between associator isomorphisms for the same four balanced functors.
-/
import Canon.Lemmas.TensorCat.Dual.AssociatorIso
import Canon.Lemmas.TensorCat.Dual.TripleTransformation

/-!
# Transport and comparison of associator isomorphisms

* `TensorCat.IsAssociatorIso.of_hom_inv`: associator isomorphisms move along an isomorphism of
  bimodule functors.
* `TensorCat.IsAssociatorIso.exists_hom`: two bimodule functors with associator isomorphisms to
  the same four balanced functors have a morphism with the quotients of the isomorphisms as
  components.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u

variable {k : Type w} [Field k]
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
variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear k Q]
  [MonoidalLeftAction B Q] [MonoidalRightAction D Q]
variable {X : Type u} [Category.{v} X] [Preadditive X] [Linear k X]
  [MonoidalLeftAction A X] [MonoidalRightAction D X] [BimoduleCategory A D X]
variable {Y : Type u} [Category.{v} Y] [Preadditive Y] [Linear k Y]
  [MonoidalLeftAction A Y] [MonoidalRightAction D Y] [BimoduleCategory A D Y]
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
  {a a' : BimoduleFunctor k A D X Y}
  {e : ∀ (m : M) (n : N) (x : K),
    a.toFunctor.obj ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x) ≅
      (bY.functor.obj m).obj ((bQ.functor.obj n).obj x)}
  {e' : ∀ (m : M) (n : N) (x : K),
    a'.toFunctor.obj ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x) ≅
      (bY.functor.obj m).obj ((bQ.functor.obj n).obj x)}

/-- Associator isomorphisms of `a`, preceded by an isomorphism `η` from `a'` to `a`, are
associator isomorphisms of `a'`. -/
theorem IsAssociatorIso.of_hom_inv (he : IsAssociatorIso bP bX bQ bY a e) (η : a' ≅ a)
    (he' : ∀ m n x, (e' m n x).hom =
      η.hom.1.app ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x) ≫ (e m n x).hom) :
    IsAssociatorIso bP bX bQ bY a' e' := by
  obtain ⟨hnat, hB, hC, hl, hr⟩ := he
  refine ⟨fun {m m' n n' x x'} f g h => ?_, fun m β n x => ?_, fun m n γ x => ?_,
    fun α m n x => ?_, fun m n x d => ?_⟩ <;> simp only [he', Category.assoc]
  · rw [← hnat f g h]
    exact η.hom.1.naturality_assoc _ _
  · rw [← hB m β n x]
    exact η.hom.1.naturality_assoc _ _
  · rw [← hC m n γ x]
    exact η.hom.1.naturality_assoc _ _
  · rw [← hl α m n x, MonoidalLeftAction.actionHomRight_comp]
    have h := η.hom.2.1 α ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x)
    rw [reassoc_of% h]
    exact η.hom.1.naturality_assoc _ _
  · rw [← hr m n x d, MonoidalRightAction.comp_actionHomLeft]
    have h := η.hom.2.2 ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x) d
    rw [reassoc_of% h]
    exact η.hom.1.naturality_assoc _ _

/-- Bimodule functors with associator isomorphisms to the same four balanced functors have a
morphism with the quotients of the isomorphisms as components. -/
theorem IsAssociatorIso.exists_hom (hP : IsRelativeDeligneProduct k bP)
    (hX : IsRelativeDeligneProduct k bX)
    (hY : ∃ ab : Abelian Y, ab.toPreadditive = ‹Preadditive Y›)
    (hact : ∀ γ : C, IsRightExactLinear k ((MonoidalRightAction.curriedAction C P).obj γ))
    (hXl : ∀ α : A, IsRightExactLinear k ((MonoidalLeftAction.curriedAction A X).obj α))
    (hXr : ∀ d : D, IsRightExactLinear k ((MonoidalRightAction.curriedAction D X).obj d))
    (hYl : ∀ α : A, IsRightExactLinear k ((MonoidalLeftAction.curriedAction A Y).obj α))
    (hYr : ∀ d : D, IsRightExactLinear k ((MonoidalRightAction.curriedAction D Y).obj d))
    (he : IsAssociatorIso bP bX bQ bY a e) (he' : IsAssociatorIso bP bX bQ bY a' e') :
    ∃ η : a ⟶ a', ∀ (m : M) (n : N) (x : K),
      η.1.app ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x) =
        (e m n x).hom ≫ (e' m n x).inv := by
  obtain ⟨hnat, hB, hC, hl, hr⟩ := he
  obtain ⟨hnat', hB', hC', hl', hr'⟩ := he'
  refine hP.exists_bimoduleHom_of_triple hX hY hact hXl hXr hYl hYr
    (fun m n x => (e m n x).hom ≫ (e' m n x).inv) ?_ ?_ ?_ ?_ ?_
  · intro m m' n n' x x' f g u
    simp only [← cancel_mono (e' m' n' x').hom, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
    rw [hnat f g u, hnat' f g u, Iso.inv_hom_id_assoc]
  · intro m β n x
    simp only [← cancel_mono ((e' m (β ⊙ₗ n) x).hom ≫
      (bY.functor.obj m).map (δₗ (bQ.functor.flip.obj x) β n)),
      Category.assoc, Iso.inv_hom_id_assoc]
    rw [hB, hB', Iso.inv_hom_id_assoc]
  · intro m n γ x
    simp only [← cancel_mono (e' m n (γ ⊙ₗ x)).hom, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
    rw [hC, hC', Iso.inv_hom_id_assoc]
  · intro α m n x
    have hi : (α ⊴ₗ (e' m n x).inv) ≫ (α ⊴ₗ (e' m n x).hom) = 𝟙 _ := by
      rw [← MonoidalLeftAction.actionHomRight_comp, Iso.inv_hom_id,
        MonoidalLeftAction.actionHomRight_id]
    simp only [← cancel_mono (α ⊴ₗ (e' m n x).hom), MonoidalLeftAction.actionHomRight_comp,
      Category.assoc, hi, Category.comp_id]
    rw [hl, hl', Iso.inv_hom_id_assoc]
  · intro m n x d
    have hi : ((e' m n x).inv ⊵ᵣ d) ≫ ((e' m n x).hom ⊵ᵣ d) = 𝟙 _ := by
      rw [← MonoidalRightAction.comp_actionHomLeft, Iso.inv_hom_id,
        MonoidalRightAction.id_actionHomLeft]
    simp only [← cancel_mono ((e' m n x).hom ⊵ᵣ d), MonoidalRightAction.comp_actionHomLeft,
      Category.assoc, hi, Category.comp_id]
    rw [hr, hr', Iso.inv_hom_id_assoc]

end TensorCat
