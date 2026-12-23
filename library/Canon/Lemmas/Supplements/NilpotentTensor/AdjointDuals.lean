import Canon.CategoryTheory.Monoidal.Fusion.FrobeniusPerron
import Canon.Lemmas.CategoryTheory.DualEquivalence
import Canon.Lemmas.TensorCat.DeligneProductPremodular
import Canon.Lemmas.TensorCat.SimpleDual

/-!
# The adjoint subcategory and left duals

The adjoint subcategory of a rigid category, which is closed under right duals, is closed under left
duals too.

## Main results

* `Supplements.NilpotentSeries.adjointSubcategory_leftDual`
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

universe v u

namespace Supplements.NilpotentSeries

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [RightRigidCategory C]
  [LeftRigidCategory C]

/-- The adjoint subcategory, which is closed under right duals, is closed under left duals too: it
contains `Y* ⊗ Y` for every simple object `Y`, as the right dual of `*Y ⊗ Y`, and the left dual of
`X ⊗ X*` is of this form. -/
theorem adjointSubcategory_leftDual {X : C} (hX : adjointSubcategory C X) :
    adjointSubcategory C (ᘁX) := by
  let _ : RigidCategory C := {}
  have := monoidalPreadditive_of_rigid (E := C)
  have hr : ∀ Z : C, ∃ Z' : C, Nonempty (ExactPairing Z Z') := fun Z => ⟨Zᘁ, ⟨inferInstance⟩⟩
  have hl : ∀ Z : C, ∃ Z' : C, Nonempty (ExactPairing Z' Z) := fun Z => ⟨ᘁZ, ⟨inferInstance⟩⟩
  intro P h1 ht hd hm he hb hs
  have hi : ∀ {Y Z : C}, (Y ≅ Z) → P Y → P Z := fun e => he e.hom
  let r (Y : C) : ExactPairing Y Yᘁ := (RightRigidCategory.rightDual Y).exact
  let l (Y : C) : ExactPairing (ᘁY) Y := (LeftRigidCategory.leftDual Y).exact
  refine (hX (fun X => P X ∧ P (ᘁX)) ?_ ?_ ?_ ?_ ?_ ?_ ?_).2
  · exact ⟨h1, hi (leftDualIso exactPairingUnit inferInstance) h1⟩
  · exact fun hY hZ => ⟨ht hY.1 hZ.1, hi (leftDualTensorIso _ _).symm (ht hZ.2 hY.2)⟩
  · exact fun {Y} hY => ⟨hd hY.1, hi (leftDualIso (r Y) (l Yᘁ)) hY.1⟩
  · intro Y Z f _ hZ
    have : Epi (ᘁf) := inferInstanceAs (Epi ((opLeftDual C).map f.op))
    exact ⟨hm f hZ.1, he (ᘁf) hZ.2⟩
  · intro Y Z f _ hY
    have : Mono (ᘁf) := inferInstanceAs (Mono ((opLeftDual C).map f.op))
    exact ⟨he f hY.1, hm (ᘁf) hY.2⟩
  · intro Y Z hY hZ
    refine ⟨hb hY.1 hZ.1, ?_⟩
    have h : biprod.lift (ᘁ(biprod.inl : Y ⟶ Y ⊞ Z)) (ᘁ(biprod.inr : Z ⟶ Y ⊞ Z)) ≫
        biprod.desc (ᘁ(biprod.fst : Y ⊞ Z ⟶ Y)) (ᘁ(biprod.snd : Y ⊞ Z ⟶ Z)) = 𝟙 _ := by
      have hadd (f g : Y ⊞ Z ⟶ Y ⊞ Z) : (ᘁ(f + g)) = (ᘁf) + (ᘁg) := by simp [leftAdjointMate]
      rw [biprod.lift_desc, ← comp_leftAdjointMate, ← comp_leftAdjointMate, ← hadd, biprod.total,
        leftAdjointMate_id]
    have := (SplitMono.mk _ h).mono
    exact hm (biprod.lift (ᘁ(biprod.inl : Y ⟶ Y ⊞ Z)) (ᘁ(biprod.inr : Z ⟶ Y ⊞ Z))) (hb hY.2 hZ.2)
  · intro Y hY
    refine ⟨hs Y hY, ?_⟩
    have key (A B : C) (p : ExactPairing A Y) (q : ExactPairing B A) : P (ᘁ(Y ⊗ Yᘁ)) := by
      have hA : Simple A := simple_of_simple_rightDual A Y hr hl
      have hB : Simple B := simple_of_simple_rightDual B A hr hl
      have h2 : P (B ⊗ A) := hi (whiskerLeftIso B (rightDualIso (r B) q)) (hs B hB)
      have h3 : P (Y ⊗ A) :=
        hi (rightDualTensorIso B A ≪≫ (rightDualIso (r A) p ⊗ᵢ rightDualIso (r B) q)) (hd h2)
      have h4 (Z : C) (s : ExactPairing Y Z) : P (ᘁ(Y ⊗ Z)) :=
        hi (leftDualTensorIso Y Z ≪≫ (leftDualIso (l Z) s ⊗ᵢ leftDualIso (l Y) p)).symm h3
      exact h4 Yᘁ (r Y)
    exact key (ᘁY) (ᘁ(ᘁY)) (l _) (l _)

end Supplements.NilpotentSeries
