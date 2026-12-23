/-
Balanced functors of two right module categories with the arguments exchanged.
-/
import Canon.Lemmas.FactorizationHomology.LeftActionOfRight
import Canon.Lemmas.TensorCat.BraidedPairing
import Canon.Lemmas.TensorCat.Dual.CompositeExtension

/-!
# Moving discs in the other direction

A braided category `A` acts on `M` and on `N` from the right, and so also from the left.  Let `N` be
a braided module category.  Then a balanced functor on `M × N`, which moves discs from `M` to `N`,
is the same as one on `N × M`, which moves them from `N` to `M`: go round with the inverse of the
monodromy and move the disc back.

* `Supplements.moveBack E B`: from `M × N` to `N × M`.
* `Supplements.moveForth E B`: from `N × M` to `M × N`.
* `Supplements.RespectsLoops E Λ B`: the balancing of `B` respects the loops of discs, which the
  moves in both directions preserve.
-/

universe w v u

open CategoryTheory MonoidalCategory MonoidalRightAction TensorCat
open FactorizationHomology.Bridge (leftActionOfRight)

noncomputable section

namespace Supplements

section Monodromy

variable {A N : Type*} [Category* A] [MonoidalCategory A] [BraidedCategory A] [Category* N]
  [MonoidalRightAction A N] (E : BraidedModuleCategory A N)

/-- The inverse monodromy is natural. -/
theorem aut_inv_naturality {n n' : N} {a a' : A} (f : n ⟶ n') (g : a ⟶ a') :
    (f ⊙ᵣₘ g) ≫ (E.aut n' a').inv = (E.aut n a).inv ≫ (f ⊙ᵣₘ g) := by
  rw [Iso.comp_inv_eq, Category.assoc, E.aut_naturality, Iso.inv_hom_id_assoc]

/-- The inverse monodromy of two discs. -/
theorem assoc_hom_comp_aut_inv (n : N) (a b : A) :
    (αᵣ n a b).hom ≫ (E.aut (n ⊙ᵣ a) b).inv ≫ (E.aut n a).inv ⊵ᵣ b =
      (E.aut n (a ⊗ b)).inv ≫ n ⊴ᵣ (β_ a b).hom ≫ n ⊴ᵣ (β_ b a).hom ≫ (αᵣ n a b).hom := by
  have h : (E.aut n a).hom ⊵ᵣ b ≫ (E.aut (n ⊙ᵣ a) b).hom =
      (E.aut (n ⊙ᵣ a) b).hom ≫ (E.aut n a).hom ⊵ᵣ b := by
    have h := E.aut_naturality (E.aut n a).hom (𝟙 b)
    rwa [actionHom_id] at h
  rw [Iso.eq_inv_comp, E.aut_tensor]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← reassoc_of% h, Iso.hom_inv_id_assoc, ← comp_actionHomLeft, Iso.hom_inv_id]
  simp

/-- The inverse monodromy of two discs, with the discs exchanged. -/
theorem assoc_hom_comp_aut_inv' (n : N) (a b : A) :
    (αᵣ n b a).hom ≫ (E.aut n b).inv ⊵ᵣ a ≫ (E.aut (n ⊙ᵣ b) a).inv =
      n ⊴ᵣ (β_ b a).hom ≫ (E.aut n (a ⊗ b)).inv ≫ n ⊴ᵣ (β_ a b).hom ≫ (αᵣ n b a).hom := by
  have e := aut_inv_naturality E (E.aut n b).inv (𝟙 a)
  have e' := aut_inv_naturality E (𝟙 n) (β_ b a).hom
  rw [actionHom_id] at e
  rw [id_actionHom] at e'
  rw [e, assoc_hom_comp_aut_inv, reassoc_of% e']

end Monodromy

section Loops

open scoped MonoidalLeftAction

variable {k : Type w} [Field k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalLeftAction A M]
  {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalRightAction A N]
  {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L]
  {E : ∀ (n : N) (a : A), n ⊙ᵣ a ≅ n ⊙ᵣ a} {Λ : ∀ (a : A) (m : M), a ⊙ₗ m ≅ a ⊙ₗ m}

variable (E Λ) in
/-- The functor `B` on `N × M`, balanced over `A`, takes the loops `E` of the discs in the right
module category `N` to the loops `Λ` in the left module category `M`. -/
def RespectsLoops (B : BalancedFunctor k A N M L) : Prop :=
  ∀ n a m, (B.functor.map (E n a).hom).app m ≫ (B.balancing n a m).hom =
    (B.balancing n a m).hom ≫ (B.functor.obj n).map (Λ a m).hom

/-- Isomorphic balanced functors respect the same loops. -/
theorem RespectsLoops.of_iso {B B' : BalancedFunctor k A N M L} (e : B ≅ B')
    (h : RespectsLoops E Λ B) : RespectsLoops E Λ B' := by
  intro n a m
  let t := (BalancedFunctor.functorIso e).app (n ⊙ᵣ a)
  have h₁ : (B.balancing n a m).hom ≫ (e.hom.natTrans.app n).app (a ⊙ₗ m) =
      t.hom.app m ≫ (B'.balancing n a m).hom := e.hom.comm n a m
  have h₂ : t.hom.app m ≫ (B'.functor.map (E n a).hom).app m =
      (B.functor.map (E n a).hom).app m ≫ t.hom.app m :=
    (congrArg (fun s => s.app m) (e.hom.natTrans.naturality (E n a).hom)).symm
  rw [← cancel_epi (t.hom.app m), reassoc_of% h₂, ← h₁, reassoc_of% h n a m, ← reassoc_of% h₁,
    (e.hom.natTrans.app n).naturality]

end Loops

attribute [local instance] leftActionOfRight

variable {k : Type w} [Field k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A]
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction A M]
  {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalRightAction A N]
  {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L]

section Balancing

variable (B : BalancedFunctor k A M N L)

/-- The balancing of a functor on two right module categories is natural. -/
theorem balancing_natural {m m' : M} {a a' : A} {n n' : N} (f : m ⟶ m') (g : a ⟶ a')
    (h : n ⟶ n') :
    (B.functor.map (f ⊙ᵣₘ g)).app n ≫ (B.functor.obj (m' ⊙ᵣ a')).map h ≫
        (B.balancing m' a' n').hom =
      (B.balancing m a n).hom ≫ (B.functor.map f).app (n ⊙ᵣ a) ≫
        (B.functor.obj m').map (h ⊙ᵣₘ g) :=
  B.balancing_naturality f g h

/-- The balancing of a functor on two right module categories moves two discs one by one. -/
theorem balancing_assoc (m : M) (a b : A) (n : N) :
    (B.functor.map (αᵣ m a b).hom).app n ≫ (B.balancing (m ⊙ᵣ a) b n).hom ≫
        (B.balancing m a (n ⊙ᵣ b)).hom =
      (B.balancing m (a ⊗ b) n).hom ≫
        (B.functor.obj m).map (n ⊴ᵣ (β_ a b).hom ≫ (αᵣ n b a).hom) :=
  B.pentagon m a b n

/-- The balancing is natural in the disc. -/
theorem balancing_natural_disc (m : M) {a a' : A} (g : a ⟶ a') (n : N) :
    (B.functor.map (m ⊴ᵣ g)).app n ≫ (B.balancing m a' n).hom =
      (B.balancing m a n).hom ≫ (B.functor.obj m).map (n ⊴ᵣ g) :=
  B.balancing_naturality_middle m g n

/-- The balancing is natural in the object of the first category. -/
theorem balancing_natural_left {m m' : M} (f : m ⟶ m') (a : A) (n : N) :
    (B.functor.map (f ⊵ᵣ a)).app n ≫ (B.balancing m' a n).hom =
      (B.balancing m a n).hom ≫ (B.functor.map f).app (n ⊙ᵣ a) :=
  B.balancing_naturality_left f a n

/-- The balancing is natural in the object of the second category. -/
theorem balancing_natural_right (m : M) (a : A) {n n' : N} (f : n ⟶ n') :
    (B.functor.obj (m ⊙ᵣ a)).map f ≫ (B.balancing m a n').hom =
      (B.balancing m a n).hom ≫ (B.functor.obj m).map (f ⊵ᵣ a) :=
  B.balancing_naturality_right m a f

end Balancing

variable (E : BraidedModuleCategory A N)

/-- Discs are moved from `N` to `M` instead of from `M` to `N`. -/
def moveBack (B : BalancedFunctor k A M N L) : BalancedFunctor k A N M L where
  functor := B.functor.flip
  isRightExactBilinear := ⟨B.isRightExactBilinear.2, B.isRightExactBilinear.1⟩
  balancing n a m := (B.functor.obj m).mapIso (E.aut n a).symm ≪≫ (B.balancing m a n).symm
  balancing_naturality {n n' a a' m m'} f g h := by
    change (B.functor.obj m).map (f ⊙ᵣₘ g) ≫ (B.functor.map h).app (n' ⊙ᵣ a') ≫
      (B.functor.obj m').map (E.aut n' a').inv ≫ (B.balancing m' a' n').inv =
        ((B.functor.obj m).map (E.aut n a).inv ≫ (B.balancing m a n).inv) ≫
          (B.functor.obj (m ⊙ᵣ a)).map f ≫ (B.functor.map (h ⊙ᵣₘ g)).app n'
    have hx {m m' : M} {n n' : N} (f : m ⟶ m') (g : n ⟶ n') : (B.functor.obj m).map g ≫
        (B.functor.map f).app n' = (B.functor.map f).app n ≫ (B.functor.obj m').map g :=
      (B.functor.map f).naturality g
    rw [← cancel_mono (B.balancing m' a' n').hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [reassoc_of% hx (h ⊙ᵣₘ g) f, balancing_natural, Iso.inv_hom_id_assoc,
      reassoc_of% hx h (f ⊙ᵣₘ g), ← Functor.map_comp, aut_inv_naturality, Functor.map_comp,
      ← reassoc_of% hx h (E.aut n a).inv]
  pentagon n a b m := by
    change (B.functor.obj m).map (αᵣ n a b).hom ≫
      ((B.functor.obj m).map (E.aut (n ⊙ᵣ a) b).inv ≫ (B.balancing m b (n ⊙ᵣ a)).inv) ≫
        (B.functor.obj (m ⊙ᵣ b)).map (E.aut n a).inv ≫ (B.balancing (m ⊙ᵣ b) a n).inv =
      ((B.functor.obj m).map (E.aut n (a ⊗ b)).inv ≫ (B.balancing m (a ⊗ b) n).inv) ≫
        (B.functor.map (m ⊴ᵣ (β_ a b).hom ≫ (αᵣ m b a).hom)).app n
    rw [← cancel_mono (B.balancing (m ⊙ᵣ b) a n).hom, ← cancel_mono (B.balancing m b (n ⊙ᵣ a)).hom]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Functor.map_comp, NatTrans.comp_app]
    rw [balancing_assoc, reassoc_of% balancing_natural_disc, Iso.inv_hom_id_assoc,
      balancing_natural_right, Iso.inv_hom_id_assoc]
    simp only [← Functor.map_comp]
    rw [assoc_hom_comp_aut_inv]
  triangle n m := by
    have h : (B.balancing m (𝟙_ A) n).hom ≫ (B.functor.obj m).map (ρᵣ n).hom =
      (B.functor.map (ρᵣ m).hom).app n := B.triangle m n
    change ((B.functor.obj m).map (E.aut n (𝟙_ A)).inv ≫ (B.balancing m (𝟙_ A) n).inv) ≫
      (B.functor.map (ρᵣ m).hom).app n = (B.functor.obj m).map (ρᵣ n).hom
    rw [E.aut_tensorUnit, ← h]
    simp

/-- Discs are moved from `M` to `N` instead of from `N` to `M`. -/
def moveForth (B : BalancedFunctor k A N M L) : BalancedFunctor k A M N L where
  functor := B.functor.flip
  isRightExactBilinear := ⟨B.isRightExactBilinear.2, B.isRightExactBilinear.1⟩
  balancing m a n := (B.balancing n a m).symm ≪≫ (B.functor.mapIso (E.aut n a).symm).app m
  balancing_naturality {m m' a a' n n'} f g h := by
    change (B.functor.obj n).map (f ⊙ᵣₘ g) ≫ (B.functor.map h).app (m' ⊙ᵣ a') ≫
      (B.balancing n' a' m').inv ≫ (B.functor.map (E.aut n' a').inv).app m' =
        ((B.balancing n a m).inv ≫ (B.functor.map (E.aut n a).inv).app m) ≫
          (B.functor.obj (n ⊙ᵣ a)).map f ≫ (B.functor.map (h ⊙ᵣₘ g)).app m'
    have hy {m m' : M} {n n' : N} (f : m ⟶ m') (g : n ⟶ n') : (B.functor.obj n).map f ≫
        (B.functor.map g).app m' = (B.functor.map g).app m ≫ (B.functor.obj n').map f :=
      (B.functor.map g).naturality f
    rw [← cancel_epi (B.balancing n a m).hom]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [reassoc_of% hy (f ⊙ᵣₘ g) h, ← reassoc_of% balancing_natural B h g f, Iso.hom_inv_id_assoc,
      hy, hy, ← NatTrans.comp_app_assoc, ← NatTrans.comp_app_assoc, ← Functor.map_comp,
      ← Functor.map_comp, aut_inv_naturality]
  pentagon m a b n := by
    change (B.functor.obj n).map (αᵣ m a b).hom ≫
      ((B.balancing n b (m ⊙ᵣ a)).inv ≫ (B.functor.map (E.aut n b).inv).app (m ⊙ᵣ a)) ≫
        (B.balancing (n ⊙ᵣ b) a m).inv ≫ (B.functor.map (E.aut (n ⊙ᵣ b) a).inv).app m =
      ((B.balancing n (a ⊗ b) m).inv ≫ (B.functor.map (E.aut n (a ⊗ b)).inv).app m) ≫
        (B.functor.map (n ⊴ᵣ (β_ a b).hom ≫ (αᵣ n b a).hom)).app m
    have h := balancing_assoc B n b a m
    rw [Functor.map_comp] at h
    rw [← cancel_epi ((B.functor.obj n).map (m ⊴ᵣ (β_ b a).hom)),
      ← cancel_epi (B.balancing n (b ⊗ a) m).hom]
    simp only [Category.assoc]
    rw [← reassoc_of% h, Iso.hom_inv_id_assoc, ← reassoc_of% balancing_natural_left,
      Iso.hom_inv_id_assoc, ← reassoc_of% balancing_natural_disc, Iso.hom_inv_id_assoc]
    simp only [← NatTrans.comp_app, ← Functor.map_comp]
    rw [assoc_hom_comp_aut_inv']
  triangle m n := by
    have h : (B.balancing n (𝟙_ A) m).hom ≫ (B.functor.obj n).map (ρᵣ m).hom =
      (B.functor.map (ρᵣ n).hom).app m := B.triangle n m
    change ((B.balancing n (𝟙_ A) m).inv ≫ (B.functor.map (E.aut n (𝟙_ A)).inv).app m) ≫
      (B.functor.map (ρᵣ n).hom).app m = (B.functor.obj n).map (ρᵣ m).hom
    rw [E.aut_tensorUnit, Iso.refl_inv, CategoryTheory.Functor.map_id, NatTrans.id_app, ← h,
      Category.assoc]
    exact (congrArg _ (Category.id_comp _)).trans (Iso.inv_hom_id_assoc _ _)

variable {Γ : ∀ (m : M) (a : A), m ⊙ᵣ a ≅ m ⊙ᵣ a}

/-- If the moves from `M` to `N` respect the loops, so do those from `N` to `M`. -/
theorem RespectsLoops.moveBack {B : BalancedFunctor k A M N L}
    (h : RespectsLoops Γ (fun (a : A) (n : N) => (E.aut n a).symm) B) :
    RespectsLoops E.aut (fun (a : A) (m : M) => (Γ m a).symm) (moveBack E B) := by
  intro n a m
  have h' : (B.balancing m a n).inv ≫ (B.functor.map (Γ m a).inv).app n =
      (B.functor.obj m).map (E.aut n a).hom ≫ (B.balancing m a n).inv := by
    have h : (B.functor.map (Γ m a).hom).app n ≫ (B.balancing m a n).hom =
      (B.balancing m a n).hom ≫ (B.functor.obj m).map (E.aut n a).inv := h m a n
    rw [Iso.inv_comp_eq, ← cancel_epi ((B.functor.map (Γ m a).hom).app n), reassoc_of% h,
      ← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp,
      Iso.hom_inv_id, ← NatTrans.comp_app, ← Functor.map_comp, Iso.hom_inv_id]
    simp
  change (B.functor.obj m).map (E.aut n a).hom ≫ (B.functor.obj m).map (E.aut n a).inv ≫
    (B.balancing m a n).inv = ((B.functor.obj m).map (E.aut n a).inv ≫ (B.balancing m a n).inv) ≫
      (B.functor.map (Γ m a).inv).app n
  rw [Category.assoc, h', ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, Iso.hom_inv_id,
    Iso.inv_hom_id]

/-- If the moves from `N` to `M` respect the loops, so do those from `M` to `N`. -/
theorem RespectsLoops.moveForth {B : BalancedFunctor k A N M L}
    (h : RespectsLoops E.aut (fun (a : A) (m : M) => (Γ m a).symm) B) :
    RespectsLoops Γ (fun (a : A) (n : N) => (E.aut n a).symm) (moveForth E B) := by
  intro m a n
  have h' : (B.functor.obj n).map (Γ m a).hom ≫ (B.balancing n a m).inv =
      (B.balancing n a m).inv ≫ (B.functor.map (E.aut n a).inv).app m := by
    have h : (B.functor.map (E.aut n a).hom).app m ≫ (B.balancing n a m).hom =
      (B.balancing n a m).hom ≫ (B.functor.obj n).map (Γ m a).inv := h n a m
    rw [Iso.eq_inv_comp, ← cancel_epi ((B.functor.map (E.aut n a).hom).app m), reassoc_of% h,
      ← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp,
      Iso.hom_inv_id, ← NatTrans.comp_app, ← Functor.map_comp, Iso.hom_inv_id]
    simp
  change (B.functor.obj n).map (Γ m a).hom ≫ (B.balancing n a m).inv ≫
    (B.functor.map (E.aut n a).inv).app m = ((B.balancing n a m).inv ≫
      (B.functor.map (E.aut n a).inv).app m) ≫ (B.functor.map (E.aut n a).inv).app m
  rw [reassoc_of% h', Category.assoc]

end Supplements

end
