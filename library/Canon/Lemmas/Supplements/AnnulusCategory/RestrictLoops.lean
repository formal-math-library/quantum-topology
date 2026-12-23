/-
A module category over the tensor category of the annulus has loops.
-/
import Canon.Lemmas.Supplements.AnnulusCategory.Basic
import Canon.FurtherTheorems.AnnulusTensor

/-!
# Module categories over the category of the annulus have loops

The loops of a left module category over the tensor category `D` of the annulus obey the laws of a
module category over the annulus.

* `Supplements.RestrictsToLeft.isAnnulusModule`
-/

universe u

open CategoryTheory MonoidalCategory MonoidalLeftAction
open Functor.LaxMonoidal (μ ε)
open Functor.OplaxMonoidal (δ η)

noncomputable section

namespace Supplements

variable {A D N : Type*} [Category* A] [MonoidalCategory A] [Category* D] [MonoidalCategory D]
  [Category* N] {I : A ⥤ D} [I.Monoidal] {ν : I ≅ I}
  [MonoidalLeftAction D N] [MonoidalLeftAction A N] {Λ : ∀ (a : A) (n : N), a ⊙ₗ n ≅ a ⊙ₗ n}
  {φ : ∀ (a : A) (n : N), I.obj a ⊙ₗ n ≅ a ⊙ₗ n}

namespace RestrictsToLeft

variable (hφ : RestrictsToLeft I ν Λ φ)

/-- The comparison of the actions of two discs. -/
def pairIso (φ : ∀ (a : A) (n : N), I.obj a ⊙ₗ n ≅ a ⊙ₗ n) (a b : A) (n : N) :
    I.obj a ⊙ₗ I.obj b ⊙ₗ n ≅ a ⊙ₗ b ⊙ₗ n :=
  (actionLeft N (I.obj a)).mapIso (φ b n) ≪≫ φ a (b ⊙ₗ n)

include hφ

/-- The loop of the inner disc. -/
theorem inner_comp (a b : A) (n : N) : I.obj a ⊴ₗ (ν.hom.app b ⊵ₗ n) ≫ (pairIso φ a b n).hom =
    (pairIso φ a b n).hom ≫ a ⊴ₗ (Λ b n).hom := by
  have h := hφ.naturality (𝟙 a) (Λ b n).hom
  simp only [CategoryTheory.Functor.map_id, id_actionHom] at h
  change I.obj a ⊴ₗ (ν.hom.app b ⊵ₗ n) ≫ I.obj a ⊴ₗ (φ b n).hom ≫ (φ a (b ⊙ₗ n)).hom =
    (I.obj a ⊴ₗ (φ b n).hom ≫ (φ a (b ⊙ₗ n)).hom) ≫ a ⊴ₗ (Λ b n).hom
  rw [Category.assoc, ← h, ← actionHomRight_comp_assoc, ← actionHomRight_comp_assoc, hφ.loop]

/-- The loop of the outer disc. -/
theorem outer_comp (a b : A) (n : N) : ν.hom.app a ⊵ₗ (I.obj b ⊙ₗ n) ≫ (pairIso φ a b n).hom =
    (pairIso φ a b n).hom ≫ (Λ a (b ⊙ₗ n)).hom := by
  change ν.hom.app a ⊵ₗ (I.obj b ⊙ₗ n) ≫ I.obj a ⊴ₗ (φ b n).hom ≫ (φ a (b ⊙ₗ n)).hom =
    (I.obj a ⊴ₗ (φ b n).hom ≫ (φ a (b ⊙ₗ n)).hom) ≫ (Λ a (b ⊙ₗ n)).hom
  rw [Category.assoc, ← hφ.loop, action_exchange_assoc]

/-- The comparison of the actions of a tensor product of discs. -/
theorem tensor_comp (a b : A) (n : N) : μ I a b ⊵ₗ n ≫ (φ (a ⊗ b) n).hom ≫ (αₗ a b n).hom =
    (αₗ (I.obj a) (I.obj b) n).hom ≫ (pairIso φ a b n).hom :=
  hφ.associativity a b n

/-- The comparison of the actions of a tensor product of discs, divided into the two discs. -/
theorem hom_comp_assoc (a b : A) (n : N) : (φ (a ⊗ b) n).hom ≫ (αₗ a b n).hom =
    δ I a b ⊵ₗ n ≫ (αₗ (I.obj a) (I.obj b) n).hom ≫ (pairIso φ a b n).hom := by
  rw [← hφ.tensor_comp, ← comp_actionHomLeft_assoc]
  simp

/-- The comparison of the actions of two discs, put together. -/
theorem pairIso_comp_assoc_inv (a b : A) (n : N) : (pairIso φ a b n).hom ≫ (αₗ a b n).inv =
    (αₗ (I.obj a) (I.obj b) n).inv ≫ μ I a b ⊵ₗ n ≫ (φ (a ⊗ b) n).hom := by
  rw [Iso.comp_inv_eq, Category.assoc, Category.assoc, hφ.tensor_comp, Iso.inv_hom_id_assoc]

/-- The comparison is natural in the disc. -/
theorem map_comp {a b : A} (f : a ⟶ b) (n : N) :
    I.map f ⊵ₗ n ≫ (φ b n).hom = (φ a n).hom ≫ f ⊵ₗ n := by
  simpa using hφ.naturality f (𝟙 n)

/-- The loops of a left module category over the category of the annulus obey the laws of a module
category over the annulus. -/
theorem isAnnulusModule [BraidedCategory A] (hν : AnnulusTensor.IsAnnulusAutomorphism I ν) :
    IsAnnulusModule Λ where
  naturality {a b m n} f g := by
    have h {a b : A} {m n : N} (f : a ⟶ b) (g : m ⟶ n) := hφ.naturality f g
    rw [← cancel_epi (φ a m).hom, ← reassoc_of% h f g, ← hφ.loop, ← reassoc_of% hφ.loop, ← h,
      actionHom_def, Category.assoc, Category.assoc, action_exchange_assoc,
      ← comp_actionHomLeft_assoc, ← comp_actionHomLeft_assoc, ν.hom.naturality]
  id_tensor a b m := by
    have e : I.obj a ⊴ₗ (ν.hom.app b ⊵ₗ m) = (αₗ (I.obj a) (I.obj b) m).inv ≫
        (I.obj a ◁ ν.hom.app b) ⊵ₗ m ≫ (αₗ (I.obj a) (I.obj b) m).hom := by simp
    rw [← cancel_epi (pairIso φ a b m).hom, ← hφ.inner_comp, e, hν.id_tensor,
      reassoc_of% hφ.pairIso_comp_assoc_inv, ← reassoc_of% hφ.map_comp,
      reassoc_of% hφ.hom_comp_assoc, ← reassoc_of% hφ.outer_comp,
      reassoc_of% hφ.pairIso_comp_assoc_inv, ← reassoc_of% hφ.map_comp, hφ.hom_comp_assoc]
    simp
  tensor a b m := by
    have e : (ν.hom.app a ⊗ₘ ν.hom.app b) ⊵ₗ m ≫ (αₗ (I.obj a) (I.obj b) m).hom =
        (αₗ (I.obj a) (I.obj b) m).hom ≫ I.obj a ⊴ₗ (ν.hom.app b ⊵ₗ m) ≫
          ν.hom.app a ⊵ₗ (I.obj b ⊙ₗ m) := by
      simp [MonoidalCategory.tensorHom_def']
    rw [← cancel_epi (φ (a ⊗ b) m).hom, ← hφ.loop, hν.tensor, ← reassoc_of% hφ.map_comp,
      ← reassoc_of% hφ.map_comp, reassoc_of% hφ.hom_comp_assoc, ← reassoc_of% hφ.inner_comp,
      ← reassoc_of% hφ.outer_comp, hφ.pairIso_comp_assoc_inv, ← reassoc_of% e]
    simp

end RestrictsToLeft

end Supplements

end
