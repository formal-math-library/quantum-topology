/-
Balanced functors over the category of the annulus, restricted to the discs.
-/
import Canon.Lemmas.Supplements.AnnulusCategory.Moves
import Canon.Lemmas.Supplements.AnnulusTensor.Exchange

/-!
# Restriction of balanced functors to the discs

The category `D` of the annulus acts on `N` from the right and on `M` from the left, and so does
`A`, by discs.  A functor on `N × M` that is balanced over `D` is balanced over `A`, and one that is
balanced over `A` and respects the loops moves the discs of `D`.

* `Supplements.restrictBalanced`: from `D` to `A`.
* `Supplements.RespectsLoops.movesDiscs`: from `A` to the discs of `D`.
-/

universe u

open CategoryTheory MonoidalCategory PrTensor TensorCat
open Functor.LaxMonoidal (μ ε)
open Functor.OplaxMonoidal (δ η)
open scoped MonoidalLeftAction MonoidalRightAction

noncomputable section

namespace Supplements

variable {k : Type u} [Field k]
  {A : Type (u + 1)} [Category.{u} A] [MonoidalCategory A]
  {D : Type (u + 1)} [Category.{u} D] [MonoidalCategory D]
  {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N] [MonoidalRightAction D N]
  [MonoidalRightAction A N]
  {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M] [MonoidalLeftAction D M]
  [MonoidalLeftAction A M]
  {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L]
  {I : A ⥤ D} [I.Monoidal] {ν : I ≅ I}
  {E : ∀ (n : N) (a : A), n ⊙ᵣ a ≅ n ⊙ᵣ a} {ψ : ∀ (n : N) (a : A), n ⊙ᵣ I.obj a ≅ n ⊙ᵣ a}
  (hψ : RestrictsToRight I ν E ψ)
  {Λ : ∀ (a : A) (m : M), a ⊙ₗ m ≅ a ⊙ₗ m} {φ : ∀ (a : A) (m : M), I.obj a ⊙ₗ m ≅ a ⊙ₗ m}
  (hφ : RestrictsToLeft I ν Λ φ)

include hψ in
omit [Preadditive N] [Linear k N] in
/-- The comparison of the right actions, at two discs. -/
theorem RestrictsToRight.assoc_hom_comp_inv (n : N) (a b : A) :
    (αᵣ n a b).hom ≫ (ψ (n ⊙ᵣ a) b).inv = (ψ n (a ⊗ b)).inv ≫ n ⊴ᵣ δ I a b ≫
      (αᵣ n (I.obj a) (I.obj b)).hom ≫ (ψ n a).hom ⊵ᵣ I.obj b := by
  have h := hψ.associativity n a b
  have e : n ⊴ᵣ δ I a b ≫ n ⊴ᵣ μ I a b = 𝟙 _ := by
    rw [← MonoidalRightAction.actionHomRight_comp, Functor.Monoidal.δ_μ,
      MonoidalRightAction.actionHomRight_id]
  rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, ← cancel_epi (n ⊴ᵣ μ I a b), h]
  simp [← MonoidalRightAction.actionHomRight_comp_assoc]

/-- A balanced functor over `D` is balanced over `A`. -/
def restrictBalanced (B : BalancedFunctor k D N M L) : BalancedFunctor k A N M L where
  functor := B.functor
  isRightExactBilinear := B.isRightExactBilinear
  balancing n a m := (B.functor.mapIso (ψ n a).symm).app m ≪≫ B.balancing n (I.obj a) m ≪≫
    (B.functor.obj n).mapIso (φ a m)
  balancing_naturality {n n' a a' m m'} f g h := by
    have e : (f ⊙ᵣₘ g) ≫ (ψ n' a').inv = (ψ n a).inv ≫ (f ⊙ᵣₘ I.map g) := by
      rw [Iso.comp_inv_eq, Category.assoc, hψ.naturality, Iso.inv_hom_id_assoc]
    change (B.functor.map (f ⊙ᵣₘ g)).app m ≫ (B.functor.obj (n' ⊙ᵣ a')).map h ≫
      (B.functor.map (ψ n' a').inv).app m' ≫ (B.balancing n' (I.obj a') m').hom ≫
        (B.functor.obj n').map (φ a' m').hom =
      ((B.functor.map (ψ n a).inv).app m ≫ (B.balancing n (I.obj a) m).hom ≫
        (B.functor.obj n).map (φ a m).hom) ≫ (B.functor.map f).app (a ⊙ₗ m) ≫
          (B.functor.obj n').map (g ⊙ₗₘ h)
    rw [NatTrans.naturality_assoc, ← NatTrans.comp_app_assoc, ← Functor.map_comp, e,
      Functor.map_comp, NatTrans.comp_app_assoc, reassoc_of% B.balancing_naturality f (I.map g) h,
      ← Functor.map_comp, hφ.naturality, Functor.map_comp]
    simp only [Category.assoc]
    rw [← NatTrans.naturality_assoc]
  pentagon n a b m := by
    change (B.functor.map (αᵣ n a b).hom).app m ≫ ((B.functor.map (ψ (n ⊙ᵣ a) b).inv).app m ≫
      (B.balancing (n ⊙ᵣ a) (I.obj b) m).hom ≫ (B.functor.obj (n ⊙ᵣ a)).map (φ b m).hom) ≫
        (B.functor.map (ψ n a).inv).app (b ⊙ₗ m) ≫ (B.balancing n (I.obj a) (b ⊙ₗ m)).hom ≫
          (B.functor.obj n).map (φ a (b ⊙ₗ m)).hom =
      ((B.functor.map (ψ n (a ⊗ b)).inv).app m ≫ (B.balancing n (I.obj (a ⊗ b)) m).hom ≫
        (B.functor.obj n).map (φ (a ⊗ b) m).hom) ≫ (B.functor.obj n).map (αₗ a b m).hom
    have e₁ : (B.functor.map (αᵣ n a b).hom).app m ≫ (B.functor.map (ψ (n ⊙ᵣ a) b).inv).app m =
        (B.functor.map (ψ n (a ⊗ b)).inv).app m ≫ (B.functor.map (n ⊴ᵣ δ I a b)).app m ≫
          (B.functor.map (αᵣ n (I.obj a) (I.obj b)).hom).app m ≫
            (B.functor.map ((ψ n a).hom ⊵ᵣ I.obj b)).app m := by
      simp only [← NatTrans.comp_app, ← Functor.map_comp, hψ.assoc_hom_comp_inv]
    have e₂ : (B.functor.map (ψ n a).hom).app (I.obj b ⊙ₗ m) ≫
        (B.functor.obj (n ⊙ᵣ a)).map (φ b m).hom ≫ (B.functor.map (ψ n a).inv).app (b ⊙ₗ m) =
          (B.functor.obj (n ⊙ᵣ I.obj a)).map (φ b m).hom := by
      rw [NatTrans.naturality, ← NatTrans.comp_app_assoc, ← Functor.map_comp, Iso.hom_inv_id]
      simp
    have e₃ : (αₗ (I.obj a) (I.obj b) m).hom ≫ I.obj a ⊴ₗ (φ b m).hom ≫ (φ a (b ⊙ₗ m)).hom =
        μ I a b ⊵ₗ m ≫ (φ (a ⊗ b) m).hom ≫ (αₗ a b m).hom := (hφ.associativity a b m).symm
    have e₄ : (B.functor.map (n ⊴ᵣ δ I a b)).app m ≫
        (B.balancing n (I.obj a ⊗ I.obj b) m).hom ≫ (B.functor.obj n).map (μ I a b ⊵ₗ m) =
          (B.balancing n (I.obj (a ⊗ b)) m).hom := by
      rw [B.balancing_naturality_middle_assoc, ← Functor.map_comp,
        ← MonoidalLeftAction.comp_actionHomLeft]
      simp
    simp only [Category.assoc]
    rw [reassoc_of% e₁, B.balancing_naturality_left_assoc, reassoc_of% e₂,
      reassoc_of% B.balancing_naturality_right, reassoc_of% B.pentagon]
    simp only [← Functor.map_comp]
    rw [e₃, Functor.map_comp, reassoc_of% e₄]
  triangle n m := by
    change ((B.functor.map (ψ n (𝟙_ A)).inv).app m ≫ (B.balancing n (I.obj (𝟙_ A)) m).hom ≫
      (B.functor.obj n).map (φ (𝟙_ A) m).hom) ≫ (B.functor.obj n).map (λₗ m).hom =
        (B.functor.map (ρᵣ n).hom).app m
    have e : (φ (𝟙_ A) m).hom ≫ (λₗ m).hom = η I ⊵ₗ m ≫ (λₗ m).hom := by
      rw [← hφ.unitality m, ← MonoidalLeftAction.comp_actionHomLeft_assoc]
      simp
    have e' : (ψ n (𝟙_ A)).inv ≫ n ⊴ᵣ η I ≫ (ρᵣ n).hom = (ρᵣ n).hom := by
      rw [Iso.inv_comp_eq, ← cancel_epi (n ⊴ᵣ ε I), hψ.unitality,
        ← MonoidalRightAction.actionHomRight_comp_assoc]
      simp
    simp only [Category.assoc, ← Functor.map_comp]
    rw [e, Functor.map_comp, ← B.balancing_naturality_middle_assoc, B.triangle]
    simp only [← NatTrans.comp_app, ← Functor.map_comp]
    rw [e']

/-- A balanced functor over `D` respects the loops. -/
theorem respectsLoops_restrictBalanced (B : BalancedFunctor k D N M L) :
    RespectsLoops E Λ (restrictBalanced hψ hφ B) := by
  intro n a m
  have e : (E n a).hom ≫ (ψ n a).inv = (ψ n a).inv ≫ n ⊴ᵣ ν.hom.app a := by
    rw [Iso.eq_inv_comp, ← reassoc_of% hψ.loop, Iso.hom_inv_id, Category.comp_id]
  change (B.functor.map (E n a).hom).app m ≫ (B.functor.map (ψ n a).inv).app m ≫
    (B.balancing n (I.obj a) m).hom ≫ (B.functor.obj n).map (φ a m).hom =
      ((B.functor.map (ψ n a).inv).app m ≫ (B.balancing n (I.obj a) m).hom ≫
        (B.functor.obj n).map (φ a m).hom) ≫ (B.functor.obj n).map (Λ a m).hom
  rw [← NatTrans.comp_app_assoc, ← Functor.map_comp, e, Functor.map_comp, NatTrans.comp_app_assoc,
    B.balancing_naturality_middle_assoc]
  simp only [Category.assoc, ← Functor.map_comp, hφ.loop]

include hψ hφ in
/-- A functor that is balanced over `A` and respects the loops moves the discs of `D`. -/
theorem RespectsLoops.movesDiscs {B : BalancedFunctor k A N M L} (hB : RespectsLoops E Λ B) :
    MovesDiscs I ν B.functor fun n a m => (B.functor.mapIso (ψ n a)).app m ≪≫ B.balancing n a m ≪≫
      (B.functor.obj n).mapIso (φ a m).symm where
  naturality {n n' a a' m m'} f g h := by
    have e : (g ⊙ₗₘ h) ≫ (φ a' m').inv = (φ a m).inv ≫ (I.map g ⊙ₗₘ h) := by
      rw [Iso.comp_inv_eq, Category.assoc, hφ.naturality, Iso.inv_hom_id_assoc]
    change (B.functor.map (f ⊙ᵣₘ I.map g)).app m ≫ (B.functor.obj (n' ⊙ᵣ I.obj a')).map h ≫
      (B.functor.map (ψ n' a').hom).app m' ≫ (B.balancing n' a' m').hom ≫
        (B.functor.obj n').map (φ a' m').inv =
      ((B.functor.map (ψ n a).hom).app m ≫ (B.balancing n a m).hom ≫
        (B.functor.obj n).map (φ a m).inv) ≫ (B.functor.map f).app (I.obj a ⊙ₗ m) ≫
          (B.functor.obj n').map (I.map g ⊙ₗₘ h)
    rw [NatTrans.naturality_assoc, ← NatTrans.comp_app_assoc, ← Functor.map_comp, hψ.naturality,
      Functor.map_comp, NatTrans.comp_app_assoc, reassoc_of% B.balancing_naturality f g h,
      ← Functor.map_comp, e, Functor.map_comp]
    simp only [Category.assoc]
    rw [← NatTrans.naturality_assoc]
  pentagon n a b m := by
    change (B.functor.map (αᵣ n (I.obj a) (I.obj b)).hom).app m ≫
      ((B.functor.map (ψ (n ⊙ᵣ I.obj a) b).hom).app m ≫ (B.balancing (n ⊙ᵣ I.obj a) b m).hom ≫
        (B.functor.obj (n ⊙ᵣ I.obj a)).map (φ b m).inv) ≫
        (B.functor.map (ψ n a).hom).app (I.obj b ⊙ₗ m) ≫ (B.balancing n a (I.obj b ⊙ₗ m)).hom ≫
          (B.functor.obj n).map (φ a (I.obj b ⊙ₗ m)).inv =
      (B.functor.map (n ⊴ᵣ μ I a b)).app m ≫ ((B.functor.map (ψ n (a ⊗ b)).hom).app m ≫
        (B.balancing n (a ⊗ b) m).hom ≫ (B.functor.obj n).map (φ (a ⊗ b) m).inv) ≫
          (B.functor.obj n).map (δ I a b ⊵ₗ m ≫ (αₗ (I.obj a) (I.obj b) m).hom)
    have e₁ : (αᵣ n (I.obj a) (I.obj b)).hom ≫ (ψ (n ⊙ᵣ I.obj a) b).hom ≫ (ψ n a).hom ⊵ᵣ b =
        n ⊴ᵣ μ I a b ≫ (ψ n (a ⊗ b)).hom ≫ (αᵣ n a b).hom := by
      have h := hψ.naturality (ψ n a).hom (𝟙 b)
      simp only [CategoryTheory.Functor.map_id, MonoidalRightAction.actionHom_id] at h
      rw [hψ.associativity, h]
    have e₂ : (αₗ a b m).hom ≫ a ⊴ₗ (φ b m).inv ≫ (φ a (I.obj b ⊙ₗ m)).inv =
        (φ (a ⊗ b) m).inv ≫ δ I a b ⊵ₗ m ≫ (αₗ (I.obj a) (I.obj b) m).hom := by
      have h := hφ.naturality (𝟙 a) (φ b m).inv
      simp only [CategoryTheory.Functor.map_id, MonoidalLeftAction.id_actionHom] at h
      have h' : a ⊴ₗ (φ b m).inv ≫ (φ a (I.obj b ⊙ₗ m)).inv =
          (φ a (b ⊙ₗ m)).inv ≫ I.obj a ⊴ₗ (φ b m).inv := by
        rw [Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]
      have h'' := hφ.associativity a b m
      rw [h', ← cancel_mono (I.obj a ⊴ₗ (φ b m).hom), ← cancel_mono (φ a (b ⊙ₗ m)).hom,
        ← cancel_epi (φ (a ⊗ b) m).hom, ← cancel_epi (μ I a b ⊵ₗ m)]
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
      rw [← h'', ← MonoidalLeftAction.comp_actionHomLeft_assoc]
      simp
    have e₃ : (B.functor.map (αᵣ n (I.obj a) (I.obj b)).hom).app m ≫
        (B.functor.map (ψ (n ⊙ᵣ I.obj a) b).hom).app m ≫ (B.functor.map ((ψ n a).hom ⊵ᵣ b)).app m =
          (B.functor.map (n ⊴ᵣ μ I a b)).app m ≫ (B.functor.map (ψ n (a ⊗ b)).hom).app m ≫
            (B.functor.map (αᵣ n a b).hom).app m := by
      simp only [← NatTrans.comp_app, ← Functor.map_comp, e₁]
    simp only [Category.assoc]
    rw [NatTrans.naturality_assoc, reassoc_of% B.balancing_naturality_right,
      ← B.balancing_naturality_left_assoc, reassoc_of% e₃, reassoc_of% B.pentagon]
    simp only [← Functor.map_comp, e₂]
  triangle n m := by
    change (B.functor.map (n ⊴ᵣ ε I)).app m ≫ ((B.functor.map (ψ n (𝟙_ A)).hom).app m ≫
      (B.balancing n (𝟙_ A) m).hom ≫ (B.functor.obj n).map (φ (𝟙_ A) m).inv) ≫
        (B.functor.obj n).map (η I ⊵ₗ m ≫ (λₗ m).hom) = (B.functor.map (ρᵣ n).hom).app m
    have e : (φ (𝟙_ A) m).inv ≫ η I ⊵ₗ m ≫ (λₗ m).hom = (λₗ m).hom := by
      rw [Iso.inv_comp_eq, ← cancel_epi (ε I ⊵ₗ m), hφ.unitality,
        ← MonoidalLeftAction.comp_actionHomLeft_assoc]
      simp
    simp only [Category.assoc, ← Functor.map_comp]
    rw [e, B.triangle]
    simp only [← NatTrans.comp_app, ← Functor.map_comp]
    rw [hψ.unitality]
  loop n a m := by
    have e : (φ a m).inv ≫ ν.hom.app a ⊵ₗ m = (Λ a m).hom ≫ (φ a m).inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, ← hφ.loop, Category.assoc, Iso.hom_inv_id,
        Category.comp_id]
    change (B.functor.map (n ⊴ᵣ ν.hom.app a)).app m ≫ (B.functor.map (ψ n a).hom).app m ≫
      (B.balancing n a m).hom ≫ (B.functor.obj n).map (φ a m).inv =
        ((B.functor.map (ψ n a).hom).app m ≫ (B.balancing n a m).hom ≫
          (B.functor.obj n).map (φ a m).inv) ≫ (B.functor.obj n).map (ν.hom.app a ⊵ₗ m)
    rw [← NatTrans.comp_app_assoc, ← Functor.map_comp, hψ.loop, Functor.map_comp,
      NatTrans.comp_app_assoc, reassoc_of% hB n a m]
    simp only [Category.assoc, ← Functor.map_comp, e]

end Supplements

end
