import Canon.Lemmas.TensorCat.Unitarise.Twist
import Canon.Lemmas.TensorCat.VecG.Cohomologous
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Tensorators of graded vector spaces twisted by scalars

A 2-cocycle `ψ` of the abelian group `G` gives the identity functor of `Vec_G^ω` a second
monoidal structure, with the scalar `ψ a b` on `δ_a ⊗ δ_b`. For the lattice `ℤ × ℤ` two cocycles
are recorded: `exp (a₁ b₂)`, with positive values, and `(-1) ^ (a₁ b₂)`, with real values.

* `TensorCat.VecG.scalarTwist ψ h`: the twist.
* `TensorCat.VecG.expForm`, `TensorCat.VecG.signForm`: the two cocycles.
-/

noncomputable section

namespace TensorCat.VecG

open CategoryTheory MonoidalCategory groupCohomology

section Twist

variable {G : Type} [CommGroup G] {ω : mulCocycles₃ G ℂˣ}

variable (ψ : G → G → ℂˣ)
  (h : ∀ a b c, ω.1 a b c * ψ b c * ψ a (b * c) = ω.1 a b c * ψ a b * ψ (a * b) c)

/-- The automorphism `ψ a b` of `δ_a ⊗ δ_b`. -/
def scalarIso (X Y : VecG ℂ ω) : X ⊗ Y ≅ X ⊗ Y :=
  VecG.monoIso (Equiv.refl (X.ι × Y.ι)) (fun _ => rfl) (fun p => ψ (X.deg p.1) (Y.deg p.2))

/-- The entries of `scalarIso`. -/
theorem mat_scalarIso (X Y : VecG ℂ ω) (p q : X.ι × Y.ι) :
    VecG.mat (scalarIso ψ X Y).hom p q =
      if p = q then (ψ (X.deg p.1) (Y.deg p.2) : ℂ) else 0 := rfl

/-- The tensorator with the scalar `ψ a b` on `δ_a ⊗ δ_b`, for a 2-cocycle `ψ`. -/
def scalarTwist : TensorTwist (VecG ℂ ω) where
  iso := scalarIso ψ
  natural {X₁ X₂ Y₁ Y₂} f g := by
    apply VecG.hom_ext
    rintro ⟨i, j⟩ ⟨i', j'⟩
    refine ((VecG.mat_comp_apply _ _ _ _).trans
      ((Finset.sum_eq_single (a := ((i', j') : Y₁.ι × Y₂.ι)) ?_ (by simp)).trans ?_)).trans
      ((VecG.mat_comp_apply _ _ _ _).trans
        (Finset.sum_eq_single (a := ((i, j) : X₁.ι × X₂.ι)) ?_ (by simp))).symm
    · intro p _ hp
      exact mul_eq_zero_of_right _ ((mat_scalarIso ψ Y₁ Y₂ p (i', j')).trans (if_neg hp))
    · change VecG.mat f i i' * VecG.mat g j j' * VecG.mat (scalarIso ψ Y₁ Y₂).hom (i', j') (i', j')
        = VecG.mat (scalarIso ψ X₁ X₂).hom (i, j) (i, j) * (VecG.mat f i i' * VecG.mat g j j')
      rw [mat_scalarIso, mat_scalarIso, if_pos rfl, if_pos rfl]
      by_cases hi : X₁.deg i = Y₁.deg i'
      · by_cases hj : X₂.deg j = Y₂.deg j'
        · rw [hi, hj, mul_comm]
        · rw [VecG.mat_eq_zero g hj]; simp
      · rw [VecG.mat_eq_zero f hi]; simp
    · intro p _ hp
      exact mul_eq_zero_of_left ((mat_scalarIso ψ X₁ X₂ (i, j) p).trans (if_neg (Ne.symm hp))) _
  cocycle X Y Z := VecG.tensorator_associativity ψ h X Y Z

end Twist

/-- The trivial associator on the lattice. -/
abbrev Lattice : Type 1 :=
  VecG ℂ (1 : mulCocycles₃ (Multiplicative (ℤ × ℤ)) ℂˣ)

/-- The bicharacter `exp (a₁ b₂)` of the lattice. -/
def expForm (a b : Multiplicative (ℤ × ℤ)) : ℂˣ :=
  Units.mk0 (Real.exp ((a.toAdd.1 : ℝ) * b.toAdd.2) : ℂ)
    (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne')

/-- The bicharacter is a 2-cocycle. -/
theorem expForm_cocycle (a b c : Multiplicative (ℤ × ℤ)) :
    (1 : mulCocycles₃ (Multiplicative (ℤ × ℤ)) ℂˣ).1 a b c * expForm b c * expForm a (b * c) =
      (1 : mulCocycles₃ (Multiplicative (ℤ × ℤ)) ℂˣ).1 a b c * expForm a b * expForm (a * b) c := by
  apply Units.ext
  simp only [expForm, Units.val_mul, Units.val_mk0, mul_assoc, ← Complex.ofReal_mul,
    ← Real.exp_add, toAdd_mul, Prod.fst_add, Prod.snd_add, Int.cast_add]
  congr 3
  ring

/-- The bicharacter `(-1) ^ (a₁ b₂)` of the lattice. -/
def signForm (a b : Multiplicative (ℤ × ℤ)) : ℂˣ :=
  (-1) ^ (a.toAdd.1 * b.toAdd.2)

/-- The sign bicharacter is a 2-cocycle. -/
theorem signForm_cocycle (a b c : Multiplicative (ℤ × ℤ)) :
    (1 : mulCocycles₃ (Multiplicative (ℤ × ℤ)) ℂˣ).1 a b c * signForm b c * signForm a (b * c) =
      (1 : mulCocycles₃ (Multiplicative (ℤ × ℤ)) ℂˣ).1 a b c * signForm a b *
        signForm (a * b) c := by
  simp only [signForm, mul_assoc, ← zpow_add, toAdd_mul, Prod.fst_add, Prod.snd_add]
  congr 2
  ring

end TensorCat.VecG

end
