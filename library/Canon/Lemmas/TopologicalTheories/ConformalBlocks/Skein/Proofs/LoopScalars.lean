/-
The scalars of loops around the simple objects of the skein category at level K.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Skein.Proofs.Category
import Canon.Lemmas.TensorCat.Conformed
import Canon.Lemmas.TensorCat.HigherGaussSum
import Canon.Lemmas.TensorCat.HomTrace
import Canon.Lemmas.TensorCat.RibbonScalarDim

/-!
# Loop scalars

A loop coloured `Y` around a simple object `X` acts by `s(X, Y) / d(X)`.  In the category of the
skein modular functor these scalars separate the labels: the S-matrix is invertible.

## Main results

* `TensorCat.IsPremodular.encircle_eq_smul`: the scalar.
* `TensorCat.IsPremodular.monodromy_between_pairings`: a pair inserted beside a strand, wound once
  round it and closed again acts by the scalar.
* `FarTopology.ConformalBlocks.Skein.exists_loopScalar_ne`: separation of the labels.
-/

open CategoryTheory MonoidalCategory

noncomputable section

universe w v u

namespace Pivotal

/-- A pair inserted beside a strand, wound once round it and closed again is the loop. -/
theorem monodromy_between_pairings {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] (Y Y' : C) [ExactPairing Y Y'] [ExactPairing Y' Y] (X Z : C) :
    X ◁ ((λ_ Z).inv ≫ η_ Y Y' ▷ Z ≫ (α_ Y Y' Z).hom) ≫ (α_ X Y (Y' ⊗ Z)).inv ≫
        monodromy X Y ▷ (Y' ⊗ Z) ≫ (α_ X Y (Y' ⊗ Z)).hom ≫
          X ◁ ((α_ Y Y' Z).inv ≫ ε_ Y' Y ▷ Z ≫ (λ_ Z).hom) =
      encircle Y Y' X ▷ Z := by
  simp only [encircle, rightPartialTrace]
  monoidal

end Pivotal

namespace TensorCat

/-- A loop coloured `Y` around a simple object `X` acts by `s(X, Y) / d(X)`. -/
theorem IsPremodular.encircle_eq_smul (k : Type w) [Field k] [IsAlgClosed k] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C]
    [RightRigidCategory C] [Fintype (SimpleClass C)] {θ : 𝟭 C ≅ 𝟭 C} (hC : IsPremodular k θ)
    (Y X : C) [Simple X] :
    @Pivotal.encircle C _ _ _ Y Yᘁ _ (twistedPairing θ Y) X =
      (endScalar k (sPairing θ X Y) / ribbonScalarDim k θ X) • 𝟙 X := by
  have := hC.1
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  obtain ⟨a, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  have := IsFusion.simple_unit k C
  let _ := twistedPairing θ Y
  obtain ⟨c, hc⟩ := exists_smul_id_eq (IsLocallyFinite.bijective_algebraMap_end k X)
    (Pivotal.encircle Y Yᘁ X)
  obtain ⟨d, hd⟩ := exists_smul_id_eq (IsLocallyFinite.bijective_algebraMap_end k (𝟙_ C))
    (ribbonDim θ X)
  have hunit : 𝟙 (𝟙_ C) ≠ 0 := id_nonzero _
  have h1 : endScalar k (sPairing θ X Y) = c * ribbonScalarDim k θ X := by
    rw [sPairing_eq_ribbonTrace_encircle hC.2.1, ← hc, ribbonTrace_smul]
    show endScalar k (c • ribbonDim θ X) = _
    rw [ribbonScalarDim, ← hd, smul_smul, endScalar_smul_id k hunit, endScalar_smul_id k hunit]
  rw [h1, mul_div_cancel_right₀ _ (ribbonScalarDim_ne_zero k θ X), hc]

/-- A pair `Y`, `Yᘁ` inserted beside a simple object `X`, wound once round it and closed again acts
by `s(X, Y) / d(X)`: the factor of pushing `Y` round `X`, read in the channel of the unit. -/
theorem IsPremodular.monodromy_between_pairings (k : Type w) [Field k] [IsAlgClosed k] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C]
    [RightRigidCategory C] [Fintype (SimpleClass C)] {θ : 𝟭 C ≅ 𝟭 C} (hC : IsPremodular k θ)
    (Y X Z : C) [Simple X] :
    let _ := twistedPairing θ Y
    X ◁ ((λ_ Z).inv ≫ η_ Y (Yᘁ : C) ▷ Z ≫ (α_ Y (Yᘁ : C) Z).hom) ≫
        (α_ X Y ((Yᘁ : C) ⊗ Z)).inv ≫ Pivotal.monodromy X Y ▷ ((Yᘁ : C) ⊗ Z) ≫
          (α_ X Y ((Yᘁ : C) ⊗ Z)).hom ≫
            X ◁ ((α_ Y (Yᘁ : C) Z).inv ≫ ε_ (Yᘁ : C) Y ▷ Z ≫ (λ_ Z).hom) =
      (endScalar k (sPairing θ X Y) / ribbonScalarDim k θ X) • 𝟙 (X ⊗ Z) := by
  intro _
  have := hC.1
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  rw [Pivotal.monodromy_between_pairings, hC.encircle_eq_smul k Y X,
    MonoidalLinear.smul_whiskerRight, id_whiskerRight]

end TensorCat

namespace FarTopology.ConformalBlocks.Skein

open Homfly

variable {N K : ℕ}

/-- **Loops separate the labels**: two labels round which the loops of all labels act by the same
scalars are equal. -/
theorem exists_loopScalar_ne (hN : 2 ≤ N) (hK : 1 ≤ K) {μ ν : LevelLabel hN K} (h : μ ≠ ν) :
    let θ := TensorCat.additiveTwist
      (SUNSkeinCategory.twist (k := ℂ) (N := N) (levelFraming N K) (levelParameter N K))
    let col := fun a : LevelLabel hN K => (TensorCat.additiveCompletion.embedding
      (SUNSkeinCategory ℂ N (levelFraming N K) (levelParameter N K))).obj
        (SUNSkeinCategory.young (levelFraming N K) (levelParameter N K) a.diagram)
    ∃ b : LevelLabel hN K,
      TensorCat.endScalar ℂ (TensorCat.sPairing θ (col μ) (col b)) /
          TensorCat.ribbonScalarDim ℂ θ (col μ) ≠
        TensorCat.endScalar ℂ (TensorCat.sPairing θ (col ν) (col b)) /
          TensorCat.ribbonScalarDim ℂ θ (col ν) := by
  intro θ col
  by_contra! hall
  obtain ⟨e, he⟩ := exists_simpleClassEquiv_level hN hK
  have hmod := isModular_level hN hK
  obtain ⟨_, -⟩ := hmod.2
  have := Fintype.ofFinite (TensorCat.SimpleClass (TensorCat.additiveCompletion
    (SUNSkeinCategory ℂ N (levelFraming N K) (levelParameter N K))))
  have := hmod.1.1
  refine h (e.injective (hmod.eq_of_sMatrix_div_eq ℂ fun i => ?_))
  obtain ⟨j⟩ := he (e.symm i)
  obtain ⟨iμ⟩ := he μ
  obtain ⟨iν⟩ := he ν
  rw [Equiv.apply_symm_apply] at j
  have hs : ∀ {a} (ia : (e a).out ≅ (col a)), TensorCat.sMatrix ℂ θ i (e a) =
      TensorCat.endScalar ℂ (TensorCat.sPairing θ (col a) (col (e.symm i))) := fun ia => by
    rw [TensorCat.sMatrix_symm]
    exact congrArg (TensorCat.endScalar ℂ) (TensorCat.sPairing_congr θ ia j)
  rw [hs iμ, hs iν, TensorCat.sMatrix_unit_left, TensorCat.sMatrix_unit_left,
    TensorCat.ribbonScalarDim_eq_of_iso ℂ θ iμ, TensorCat.ribbonScalarDim_eq_of_iso ℂ θ iν]
  exact hall (e.symm i)

end FarTopology.ConformalBlocks.Skein

end
