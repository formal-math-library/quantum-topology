import Canon.Other.Proofs.HigherCategory.TensorMorita.Bimodule
import Canon.Other.Proofs.Lemmas.Category.Linear.RestrictLeftLinear
import Canon.Other.Proofs.Lemmas.Category.RightExactLinear

/-!
# Bimodule categories restricted along monoidal functors

A bimodule category over two linear monoidal categories is one over any linear monoidal categories
mapping to them by right exact linear monoidal functors, and restriction is a functor on bimodule
functors.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.LaxRightLinear
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace Canon

universe w v₁ v₂ v₃ v₄ v₅ v₆ u₁ u₂ u₃ u₄ u₅ u₆

variable {k : Type w} [CommRing k]
  {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A] [Preadditive A] [Linear k A]
  {B : Type u₂} [Category.{v₂} B] [MonoidalCategory B] [Preadditive B] [Linear k B]
  {C : Type u₃} [Category.{v₃} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  {D : Type u₄} [Category.{v₄} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
  {M : Type u₅} [Category.{v₅} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleCategory k C D M]
  {N : Type u₆} [Category.{v₆} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction C N] [MonoidalRightAction D N] [BimoduleCategory k C D N]
  (J : A ⥤ C) [J.Monoidal] (K : B ⥤ D) [K.Monoidal]

/-- A bimodule category restricted along right exact linear monoidal functors. -/
@[instance_reducible]
def BimoduleCategory.restrict (hJ : IsRightExactLinear k J) (hK : IsRightExactLinear k K) :
    letI := restrictLeftAction J M
    letI := restrictRightAction K M
    BimoduleCategory k A B M :=
  letI := restrictLeftAction J M
  letI := restrictRightAction K M
  { left_actionLeft := fun a ↦ BimoduleCategory.left_actionLeft (D := D) (J.obj a)
    left_actionRight := fun m ↦ hJ.comp (BimoduleCategory.left_actionRight (D := D) m)
    right_actionRight := fun b ↦ BimoduleCategory.right_actionRight (C := C) (K.obj b)
    right_actionLeft := fun m ↦ hK.comp (BimoduleCategory.right_actionLeft (C := C) m)
    middle := fun a m b ↦ BimoduleCategory.middle k (J.obj a) m (K.obj b)
    middle_naturality_left := fun f m b ↦
      BimoduleCategory.middle_naturality_left (J.map f) m (K.obj b)
    middle_naturality := fun a _ _ g b ↦
      BimoduleCategory.middle_naturality (J.obj a) g (K.obj b)
    middle_naturality_right := fun a m _ _ h ↦
      BimoduleCategory.middle_naturality_right (J.obj a) m (K.map h)
    pentagon_left := fun a a' m b ↦ by
      change (BimoduleCategory.middle k (J.obj (a ⊗ a')) m (K.obj b)).hom ≫
          δ J a a' ⊵ₗ (m ⊙ᵣ K.obj b) ≫ (αₗ (J.obj a) (J.obj a') (m ⊙ᵣ K.obj b)).hom =
        (δ J a a' ⊵ₗ m ≫ (αₗ (J.obj a) (J.obj a') m).hom) ⊵ᵣ K.obj b ≫
          (BimoduleCategory.middle k (J.obj a) (J.obj a' ⊙ₗ m) (K.obj b)).hom ≫
            J.obj a ⊴ₗ (BimoduleCategory.middle k (J.obj a') m (K.obj b)).hom
      rw [← reassoc_of% BimoduleCategory.middle_naturality_left (k := k) (δ J a a') m (K.obj b),
        BimoduleCategory.pentagon_left, MonoidalRightAction.comp_actionHomLeft, Category.assoc]
    pentagon_right := fun a m b b' ↦ by
      change (BimoduleCategory.middle k (J.obj a) m (K.obj (b ⊗ b'))).hom ≫
          J.obj a ⊴ₗ (m ⊴ᵣ δ K b b' ≫ (αᵣ m (K.obj b) (K.obj b')).hom) =
        ((J.obj a ⊙ₗ m) ⊴ᵣ δ K b b' ≫ (αᵣ (J.obj a ⊙ₗ m) (K.obj b) (K.obj b')).hom) ≫
          (BimoduleCategory.middle k (J.obj a) m (K.obj b)).hom ⊵ᵣ K.obj b' ≫
            (BimoduleCategory.middle k (J.obj a) (m ⊙ᵣ K.obj b) (K.obj b')).hom
      rw [MonoidalLeftAction.actionHomRight_comp,
        ← reassoc_of% BimoduleCategory.middle_naturality_right (k := k) (J.obj a) m (δ K b b'),
        BimoduleCategory.pentagon_right, Category.assoc]
    triangle_left := fun m b ↦ by
      change (BimoduleCategory.middle k (J.obj (𝟙_ A)) m (K.obj b)).hom ≫
          η J ⊵ₗ (m ⊙ᵣ K.obj b) ≫ (λₗ (m ⊙ᵣ K.obj b)).hom =
        (η J ⊵ₗ m ≫ (λₗ m).hom) ⊵ᵣ K.obj b
      rw [← reassoc_of% BimoduleCategory.middle_naturality_left (k := k) (η J) m (K.obj b),
        BimoduleCategory.triangle_left, MonoidalRightAction.comp_actionHomLeft]
    triangle_right := fun a m ↦ by
      change (BimoduleCategory.middle k (J.obj a) m (K.obj (𝟙_ B))).hom ≫
          J.obj a ⊴ₗ (m ⊴ᵣ η K ≫ (ρᵣ m).hom) =
        (J.obj a ⊙ₗ m) ⊴ᵣ η K ≫ (ρᵣ (J.obj a ⊙ₗ m)).hom
      rw [MonoidalLeftAction.actionHomRight_comp,
        ← reassoc_of% BimoduleCategory.middle_naturality_right (k := k) (J.obj a) m (η K),
        BimoduleCategory.triangle_right] }

/-- Bimodule functors restricted along right exact linear monoidal functors, as a functor. -/
def BimoduleFunctor.restrict (hJ : IsRightExactLinear k J) (hK : IsRightExactLinear k K) :
    letI := restrictLeftAction J M
    letI := restrictRightAction K M
    letI := restrictLeftAction J N
    letI := restrictRightAction K N
    letI := BimoduleCategory.restrict (M := M) J K hJ hK
    letI := BimoduleCategory.restrict (M := N) J K hJ hK
    BimoduleFunctor k C D M N ⥤ BimoduleFunctor k A B M N :=
  letI := restrictLeftAction J M
  letI := restrictRightAction K M
  letI := restrictLeftAction J N
  letI := restrictRightAction K N
  letI := BimoduleCategory.restrict (M := M) J K hJ hK
  letI := BimoduleCategory.restrict (M := N) J K hJ hK
  { obj := fun F ↦
      { toFunctor := F.toFunctor
        rightExactLinear := F.rightExactLinear
        leftLinear := restrictLeftLinear J F.toFunctor
        rightLinear := restrictRightLinear K F.toFunctor
        μ_middle := fun a m b ↦ F.μ_middle (J.obj a) m (K.obj b) }
    map := fun η ↦
      { toNatTrans := η.toNatTrans
        left_comm := fun a m ↦ η.left_comm (J.obj a) m
        right_comm := fun m b ↦ η.right_comm m (K.obj b) } }

end Canon
