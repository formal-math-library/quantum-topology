import Canon.Other.Proofs.HigherCategory.TensorMorita.Composition
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.BimoduleRestriction

/-!
# Balanced functors restricted along monoidal functors

A balanced functor compatible with outer actions is one over any monoidal categories mapping to
the three that act.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace Canon

universe w v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ v₉ u₁ u₂ u₃ u₄ u₅ u₆ u₇ u₈ u₉

variable {k : Type w} [CommRing k]
  {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A] [Preadditive A] [Linear k A]
  {B₀ : Type u₂} [Category.{v₂} B₀] [MonoidalCategory B₀] [Preadditive B₀] [Linear k B₀]
  {E₀ : Type u₃} [Category.{v₃} E₀] [MonoidalCategory E₀] [Preadditive E₀] [Linear k E₀]
  {C : Type u₄} [Category.{v₄} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  {D : Type u₅} [Category.{v₅} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
  {E : Type u₆} [Category.{v₆} E] [MonoidalCategory E] [Preadditive E] [Linear k E]
  {M : Type u₇} [Category.{v₇} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleCategory k C D M]
  {N : Type u₈} [Category.{v₈} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction D N] [MonoidalRightAction E N] [BimoduleCategory k D E N]
  {P : Type u₉} [Category.{v₉} P] [Preadditive P] [Linear k P]
  [MonoidalLeftAction C P] [MonoidalRightAction E P] [BimoduleCategory k C E P]
  (J : A ⥤ C) [J.Monoidal] (K : B₀ ⥤ D) [K.Monoidal] (L : E₀ ⥤ E) [L.Monoidal]

/-- A balanced functor with the monoidal category in the middle restricted along a monoidal
functor. -/
def BalancedFunctor.restrict (B : BalancedFunctor k D M N P) :
    letI := restrictRightAction K M
    letI := restrictLeftAction K N
    BalancedFunctor k B₀ M N P :=
  letI := restrictRightAction K M
  letI := restrictLeftAction K N
  { toFunctor := B.toFunctor
    rightExactLinear_left := B.rightExactLinear_left
    rightExactLinear_right := B.rightExactLinear_right
    balance := fun m b n ↦ B.balance m (K.obj b) n
    balance_naturality_left := fun f b n ↦ B.balance_naturality_left f (K.obj b) n
    balance_naturality_middle := fun m _ _ g n ↦ B.balance_naturality_middle m (K.map g) n
    balance_naturality_right := fun m b _ _ h ↦ B.balance_naturality_right m (K.obj b) h
    pentagon := fun m b b' n ↦ by
      change (B.balance m (K.obj (b ⊗ b')) n).hom ≫ (B.toFunctor.obj m).map
          (δ K b b' ⊵ₗ n ≫ (αₗ (K.obj b) (K.obj b') n).hom) =
        (B.toFunctor.map (m ⊴ᵣ δ K b b' ≫ (αᵣ m (K.obj b) (K.obj b')).hom)).app n ≫
          (B.balance (m ⊙ᵣ K.obj b) (K.obj b') n).hom ≫
            (B.balance m (K.obj b) (K.obj b' ⊙ₗ n)).hom
      rw [Functor.map_comp, ← reassoc_of% B.balance_naturality_middle m (δ K b b') n, B.pentagon,
        Functor.map_comp, NatTrans.comp_app, Category.assoc]
    triangle := fun m n ↦ by
      change (B.balance m (K.obj (𝟙_ B₀)) n).hom ≫ (B.toFunctor.obj m).map
          (η K ⊵ₗ n ≫ (λₗ n).hom) =
        (B.toFunctor.map (m ⊴ᵣ η K ≫ (ρᵣ m).hom)).app n
      rw [Functor.map_comp, ← reassoc_of% B.balance_naturality_middle m (η K) n, B.triangle,
        Functor.map_comp, NatTrans.comp_app] }

/-- A balanced functor compatible with outer actions restricted along monoidal functors. -/
def BimoduleBalancedFunctor.restrict (B : BimoduleBalancedFunctor k C D E M N P)
    (hJ : IsRightExactLinear k J) (hK : IsRightExactLinear k K) (hL : IsRightExactLinear k L) :
    letI := restrictLeftAction J M
    letI := restrictRightAction K M
    letI := restrictLeftAction K N
    letI := restrictRightAction L N
    letI := restrictLeftAction J P
    letI := restrictRightAction L P
    letI := BimoduleCategory.restrict (M := M) J K hJ hK
    letI := BimoduleCategory.restrict (M := N) K L hK hL
    letI := BimoduleCategory.restrict (M := P) J L hJ hL
    BimoduleBalancedFunctor k A B₀ E₀ M N P :=
  letI := restrictLeftAction J M
  letI := restrictRightAction K M
  letI := restrictLeftAction K N
  letI := restrictRightAction L N
  letI := restrictLeftAction J P
  letI := restrictRightAction L P
  letI := BimoduleCategory.restrict (M := M) J K hJ hK
  letI := BimoduleCategory.restrict (M := N) K L hK hL
  letI := BimoduleCategory.restrict (M := P) J L hJ hL
  { toBalancedFunctor := B.toBalancedFunctor.restrict K
    leftIso := fun a m n ↦ B.leftIso (J.obj a) m n
    rightIso := fun m n e ↦ B.rightIso m n (L.obj e)
    leftIso_naturality_left := fun f m n ↦ B.leftIso_naturality_left (J.map f) m n
    leftIso_naturality_middle := fun a _ _ g n ↦ B.leftIso_naturality_middle (J.obj a) g n
    leftIso_naturality_right := fun a m _ _ h ↦ B.leftIso_naturality_right (J.obj a) m h
    rightIso_naturality_left := fun g n e ↦ B.rightIso_naturality_left g n (L.obj e)
    rightIso_naturality_middle := fun m _ _ h e ↦ B.rightIso_naturality_middle m h (L.obj e)
    rightIso_naturality_right := fun m n _ _ f ↦ B.rightIso_naturality_right m n (L.map f)
    leftIso_assoc := fun a a' m n ↦ by
      change (B.leftIso (J.obj (a ⊗ a')) m n).hom ≫ (B.toFunctor.map
          (δ J a a' ⊵ₗ m ≫ (αₗ (J.obj a) (J.obj a') m).hom)).app n =
        (δ J a a' ⊵ₗ _ ≫ (αₗ (J.obj a) (J.obj a') _).hom) ≫
          J.obj a ⊴ₗ (B.leftIso (J.obj a') m n).hom ≫
            (B.leftIso (J.obj a) (J.obj a' ⊙ₗ m) n).hom
      rw [Functor.map_comp, NatTrans.comp_app,
        ← reassoc_of% B.leftIso_naturality_left (δ J a a') m n, B.leftIso_assoc, Category.assoc]
    leftIso_unit := fun m n ↦ by
      change (B.leftIso (J.obj (𝟙_ A)) m n).hom ≫
          (B.toFunctor.map (η J ⊵ₗ m ≫ (λₗ m).hom)).app n = η J ⊵ₗ _ ≫ (λₗ _).hom
      rw [Functor.map_comp, NatTrans.comp_app,
        ← reassoc_of% B.leftIso_naturality_left (η J) m n, B.leftIso_unit]
    rightIso_assoc := fun m n e e' ↦ by
      change (B.rightIso m n (L.obj (e ⊗ e'))).hom ≫ (B.toFunctor.obj m).map
          (n ⊴ᵣ δ L e e' ≫ (αᵣ n (L.obj e) (L.obj e')).hom) =
        (_ ⊴ᵣ δ L e e' ≫ (αᵣ _ (L.obj e) (L.obj e')).hom) ≫
          (B.rightIso m n (L.obj e)).hom ⊵ᵣ L.obj e' ≫
            (B.rightIso m (n ⊙ᵣ L.obj e) (L.obj e')).hom
      rw [Functor.map_comp, ← reassoc_of% B.rightIso_naturality_right m n (δ L e e'),
        B.rightIso_assoc, Category.assoc]
    rightIso_unit := fun m n ↦ by
      change (B.rightIso m n (L.obj (𝟙_ E₀))).hom ≫
          (B.toFunctor.obj m).map (n ⊴ᵣ η L ≫ (ρᵣ n).hom) = _ ⊴ᵣ η L ≫ (ρᵣ _).hom
      rw [Functor.map_comp, ← reassoc_of% B.rightIso_naturality_right m n (η L),
        B.rightIso_unit]
    leftIso_balance := fun a m b n ↦ B.leftIso_balance (J.obj a) m (K.obj b) n
    rightIso_balance := fun m b n e ↦ B.rightIso_balance m (K.obj b) n (L.obj e)
    leftIso_rightIso := fun a m n e ↦ B.leftIso_rightIso (J.obj a) m n (L.obj e) }

end Canon
