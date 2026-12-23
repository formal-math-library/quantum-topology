import Canon.Other.Proofs.Lemmas.Category.CentralAlgebra.Braided

/-!
# Absorbing the double braiding

For a commutative algebra `A` with a comultiplication `Δ` that is a map of bimodules, encircling
the first leg of `Δ` by `Z` gives an endomorphism of the free module on `Z` that absorbs the
double braiding with `A`. Its non-zero image is a local module.
-/

open CategoryTheory MonoidalCategory
open scoped MonObj

namespace Canon

universe v u

variable {Q : Type u} [Category.{v} Q] [MonoidalCategory Q] [BraidedCategory Q] {A : Q}
  [MonObj A] [IsCommMonObj A]

namespace FreeModule

open CentralAlgebra

/-- The double braiding of `Z` with `A`. -/
abbrev monodromy (Z A : Q) : Z ⊗ A ⟶ Z ⊗ A :=
  (β_ Z A).hom ≫ (β_ A Z).hom

omit [MonObj A] [IsCommMonObj A] in
/-- Going around the second of two factors is the same past either crossing. -/
theorem monodromy_exchange (Z Y W : Q) :
    (β_ Y Z).inv ▷ W ≫ (α_ Y Z W).hom ≫ Y ◁ monodromy Z W ≫ (α_ Y Z W).inv ≫
        (β_ Y Z).hom ▷ W =
      (α_ Z Y W).hom ≫ Z ◁ (β_ Y W).hom ≫ (α_ Z W Y).inv ≫ monodromy Z W ▷ Y ≫
        (α_ Z W Y).hom ≫ Z ◁ (β_ Y W).inv ≫ (α_ Z Y W).inv := by
  have h := BraidedCategory.braiding_naturality_right Y (monodromy Z W)
  rw [BraidedCategory.braiding_tensor_right_hom] at h
  rw [← cancel_epi ((β_ Y Z).hom ▷ W), ← cancel_mono ((α_ Z Y W).hom ≫ Z ◁ (β_ Y W).hom ≫
    (α_ Z W Y).inv), ← cancel_epi (α_ Y Z W).inv]
  simpa using h

variable (Δ : A ⟶ A ⊗ A)

/-- The endomorphism of the free module on `Z` encircling the first leg of `Δ`. -/
def localProjection (hr : μ[A] ≫ Δ = Δ ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A]) (Z : Q) :
    (⟨Z⟩ : FreeModule (centralOf A)) ⟶ ⟨Z⟩ :=
  average (A := centralOf A) Δ hr (monodromy Z A)

/-- The local projection absorbs the double braiding with `A`. -/
theorem absorbsMonodromy_localProjection (hl : μ[A] ≫ Δ = A ◁ Δ ≫ (α_ A A A).inv ≫ μ[A] ▷ A)
    (hr : μ[A] ≫ Δ = Δ ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A]) (Z : Q) :
    AbsorbsMonodromy (localProjection Δ hr Z) := by
  set d : 𝟙_ Q ⟶ A ⊗ A := η[A] ≫ Δ with hd
  set M := monodromy Z A with hM
  have hl' : Δ = (ρ_ A).inv ≫ A ◁ d ≫ (α_ A A A).inv ≫ μ[A] ▷ A := by
    rw [hd, MonoidalCategory.whiskerLeft_comp, Category.assoc, ← hl,
      reassoc_of% (MonObj.mul_one A)]
    simp
  have hr' : Δ = (λ_ A).inv ≫ d ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] := by
    rw [hd, comp_whiskerRight, Category.assoc, ← hr, reassoc_of% (MonObj.one_mul A)]
    simp
  have hc : (ρ_ A).inv ≫ A ◁ d ≫ (α_ A A A).inv ≫ (β_ A A).hom ▷ A ≫ (α_ A A A).hom ≫
      A ◁ μ[A] = Δ := by
    have n := BraidedCategory.braiding_naturality_right A d
    rw [BraidedCategory.braiding_tensor_right_hom, braiding_tensorUnit_right] at n
    calc _ = 𝟙 _ ⊗≫ A ◁ d ⊗≫ (β_ A A).hom ▷ A ⊗≫ A ◁ ((β_ A A).hom ≫ μ[A]) ⊗≫ 𝟙 _ := by
          rw [IsCommMonObj.mul_comm]; monoidal
      _ = (ρ_ A).inv ≫ (A ◁ d ≫ (α_ A A A).inv ≫ (β_ A A).hom ▷ A ≫ (α_ A A A).hom ≫
            A ◁ (β_ A A).hom ≫ (α_ A A A).inv) ≫ (α_ A A A).hom ≫ A ◁ μ[A] := by monoidal
      _ = _ := by rw [n, hr']; monoidal
  have key : (localProjection Δ hr Z).map = M ≫ (Z ◁ Δ ≫ (α_ Z A A).inv ≫ M ▷ A ≫
      (α_ Z A A).hom ≫ Z ◁ μ[A]) := by
    have hMμ : Z ◁ μ[A] ≫ M = monodromy Z (A ⊗ A) ≫ Z ◁ μ[A] := by
      simp only [M, monodromy, Category.assoc, BraidedCategory.braiding_naturality_right_assoc,
        BraidedCategory.braiding_naturality_left]
    have hMM : monodromy Z (A ⊗ A) = (α_ Z A A).inv ≫ M ▷ A ≫
        ((β_ A Z).inv ▷ A ≫ (α_ A Z A).hom ≫ A ◁ M ≫ (α_ A Z A).inv ≫ (β_ A Z).hom ▷ A) ≫
          (α_ Z A A).hom := by
      simp [M, monodromy, BraidedCategory.braiding_tensor_right_hom,
        BraidedCategory.braiding_tensor_left_hom]
    symm
    calc _ = 𝟙 _ ⊗≫ (M ≫ Z ◁ Δ) ⊗≫ M ▷ A ⊗≫ Z ◁ μ[A] ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (M ≫ Z ◁ ((ρ_ A).inv ≫ A ◁ d ≫ (α_ A A A).inv ≫ (β_ A A).hom ▷ A ≫
            (α_ A A A).hom)) ⊗≫ ((Z ⊗ A) ◁ μ[A] ≫ M ▷ A) ⊗≫ Z ◁ μ[A] ⊗≫ 𝟙 _ := by
          conv_lhs => rw [← hc]
          monoidal
      _ = 𝟙 _ ⊗≫ (M ▷ 𝟙_ Q ≫ (Z ⊗ A) ◁ d) ⊗≫ Z ◁ (β_ A A).hom ▷ A ⊗≫ M ▷ (A ⊗ A) ⊗≫
            Z ◁ (A ◁ μ[A] ≫ μ[A]) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ (Z ⊗ A) ◁ d ⊗≫ M ▷ A ▷ A ⊗≫ Z ◁ (β_ A A).hom ▷ A ⊗≫ M ▷ A ▷ A ⊗≫
            Z ◁ ((β_ A A).inv ≫ μ[A]) ▷ A ⊗≫ Z ◁ μ[A] ⊗≫ 𝟙 _ := by
          rw [IsCommMonObj.mul_comm', ← whisker_exchange, MonObj.mul_assoc_flip]; monoidal
      _ = 𝟙 _ ⊗≫ (Z ⊗ A) ◁ d ⊗≫ (M ▷ A ≫ ((α_ Z A A).hom ≫ Z ◁ (β_ A A).hom ≫
            (α_ Z A A).inv ≫ M ▷ A ≫ (α_ Z A A).hom ≫ Z ◁ (β_ A A).inv ≫
              (α_ Z A A).inv)) ▷ A ⊗≫ Z ◁ μ[A] ▷ A ⊗≫ Z ◁ μ[A] ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (Z ⊗ A) ◁ d ⊗≫ (monodromy Z (A ⊗ A) ≫ Z ◁ μ[A]) ▷ A ⊗≫ Z ◁ μ[A] ⊗≫ 𝟙 _ := by
          rw [hM, ← monodromy_exchange Z A A, hMM]; monoidal
      _ = 𝟙 _ ⊗≫ Z ◁ ((ρ_ A).inv ≫ A ◁ d ≫ (α_ A A A).inv ≫ μ[A] ▷ A) ⊗≫ M ▷ A ⊗≫
            Z ◁ μ[A] ⊗≫ 𝟙 _ := by
          rw [← hMμ]; monoidal
      _ = _ := by rw [← hl']; simp [localProjection, average]; monoidal
  change M ≫ (Z ◁ Δ ≫ (α_ Z A A).inv ≫ M ▷ A ≫ (α_ Z A A).hom ≫ Z ◁ μ[A]) = _
  exact key.symm

end FreeModule

end Canon
