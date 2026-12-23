/-
The relative tensor product over the annulus, in the terms of the source.
-/
import Canon.Lemmas.Supplements.AnnulusCategory.Actions
import Canon.Lemmas.Supplements.AnnulusCategory.Comparison
import Canon.Lemmas.Supplements.AnnulusCategory.Existence

/-!
# Module categories over the annulus, in the terms of the source

The category `D` of the annulus exists, and its module categories are those over `A` with a loop
(`Supplements.isAnnulusModule_iff_exists_restrictsToLeft`).  The relative tensor product over the
annulus is the relative Deligne–Kelly product over `D`
(`Supplements.exists_isAnnulusTensorProduct_iff`).
-/

universe u

open CategoryTheory MonoidalCategory PrTensor TensorCat
open FactorizationHomology.Bridge (leftActionOfRight)
open scoped MonoidalLeftAction MonoidalRightAction

namespace Supplements

/-- **Module categories over the annulus.**  Let `D` be the tensor category of the annulus, with the
discs `I a` and the loop `ν`, and let `N` be a left module category over `A`.  The automorphisms `Λ`
make `N` a module category over the annulus exactly if `D` acts on `N` so that the discs `I a` act
as `a` does and the loop `ν` acts by `Λ`. -/
theorem isAnnulusModule_iff_exists_restrictsToLeft {k : Type u} [Field k] {A : Type (u + 1)}
    [Category.{u} A] [Preadditive A] [Linear k A] [MonoidalCategory A] [BraidedCategory A]
    {D : Type (u + 1)} [Category.{u} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    {I : A ⥤ D} [I.Monoidal] {ν : I ≅ I} (h : IsAnnulusCategory k I ν)
    {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N] [IsLocallyPresentable.{u} N]
    [MonoidalLeftAction A N] (hN : IsCocontinuousBilinear k (MonoidalLeftAction.curriedAction A N))
    {Λ : ∀ (a : A) (n : N), a ⊙ₗ n ≅ a ⊙ₗ n} :
    IsAnnulusModule Λ ↔
      ∃ (_ : MonoidalLeftAction D N) (φ : ∀ (a : A) (n : N), I.obj a ⊙ₗ n ≅ a ⊙ₗ n),
        IsCocontinuousBilinear k (MonoidalLeftAction.curriedAction D N) ∧
          RestrictsToLeft I ν Λ φ :=
  ⟨exists_restrictsToLeft h hN, fun ⟨_, _, _, hφ⟩ => hφ.isAnnulusModule h.toIsAnnulusAutomorphism⟩

attribute [local instance] leftActionOfRight

variable {k : Type u} [Field k] {A : Type (u + 1)} [Category.{u} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [BraidedCategory A]
  {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M] [IsLocallyPresentable.{u} M]
  [MonoidalRightAction A M]
  {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N] [IsLocallyPresentable.{u} N]
  [MonoidalRightAction A N]

/-- **Agreement with the source.**  Let `M` and `N` be module categories over the braided tensor
category `A`, with the loops `Γ` and `E`.  By Prop. 3.10 the tensor category `D` of the annulus acts
on `M` from the left, where loops act by the inverse of `Γ`, and on `N` from the right, where loops
act by `E`.  A functor `T` of two variables is the relative tensor product over the annulus exactly
if it is the relative Deligne–Kelly product of these module categories over `D`. -/
theorem exists_isAnnulusTensorProduct_iff (hA : IsPrTensor k A)
    (hM : IsCocontinuousBilinear k (MonoidalRightAction.curriedAction A M))
    (hN : IsCocontinuousBilinear k (MonoidalRightAction.curriedAction A N))
    {Γ : ∀ (m : M) (a : A), m ⊙ᵣ a ≅ m ⊙ᵣ a}
    (hΓ : IsAnnulusModule fun (a : A) (m : M) => (Γ m a).symm) (E : BraidedModuleCategory A N) :
    ∃ (D : Type (u + 1)) (_ : Category.{u} D) (_ : Preadditive D) (_ : Linear k D)
      (_ : MonoidalCategory D) (I : A ⥤ D) (_ : I.Monoidal) (ν : I ≅ I)
      (_ : MonoidalLeftAction D M) (_ : MonoidalRightAction D N)
      (φ : ∀ (a : A) (m : M), I.obj a ⊙ₗ m ≅ a ⊙ₗ m) (ψ : ∀ (n : N) (a : A), n ⊙ᵣ I.obj a ≅ n ⊙ᵣ a),
      IsAnnulusCategory k I ν ∧
      IsCocontinuousBilinear k (MonoidalLeftAction.curriedAction D M) ∧
      IsCocontinuousBilinear k (MonoidalRightAction.curriedAction D N) ∧
      RestrictsToLeft I ν (fun (a : A) (m : M) => (Γ m a).symm) φ ∧ RestrictsToRight I ν E.aut ψ ∧
      ∀ (Q : Type (u + 1)) [Category.{u} Q] [Preadditive Q] [Linear k Q] (T : M ⥤ N ⥤ Q),
        IsAnnulusTensorProduct k Γ E T ↔
          ∃ B : BalancedFunctor k D N M Q, B.functor = T.flip ∧
            IsRelativeDeligneKellyProduct k B := by
  obtain ⟨D, _, _, _, _, I, _, ν, h⟩ := exists_isAnnulusCategory k A hA
  obtain ⟨_, φ, hM', hφ⟩ := exists_restrictsToLeft h (N := M) hM hΓ
  obtain ⟨_, ψ, hN', hψ⟩ := exists_restrictsToRight h hN E
  exact ⟨D, _, _, _, _, I, _, ν, _, _, φ, ψ, h, hM', hN', hφ, hψ, fun Q _ _ _ T =>
    isAnnulusTensorProduct_iff_isRelativeDeligneKellyProduct hφ hψ h hM' hN'⟩

end Supplements
