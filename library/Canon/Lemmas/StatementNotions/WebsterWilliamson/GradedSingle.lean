import Canon.StatementNotions.WebsterWilliamson.GradedComplex
import Mathlib.Algebra.Homology.Single

/-!
# Filtrations with one step

## Main results

* `WebsterWilliamson.isGradedComplex_single`: an object is its own graded piece, in every position.
-/

open CategoryTheory Limits Pretriangulated ZeroObject

noncomputable section

namespace WebsterWilliamson

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- An object is its own graded piece, in every position. -/
theorem isGradedComplex_single (F : C) (a : ℤ) :
    IsGradedComplex F ((HomologicalComplex.single C (ComplexShape.up ℤ) a).obj (F⟦a⟧)) := by
  set K := (HomologicalComplex.single C (ComplexShape.up ℤ) a).obj (F⟦a⟧)
  let T (p : ℤ) : C := if p ≤ a then F else 0
  have hT (p : ℤ) (hp : a < p) : IsZero (T p) := by
    simp only [T, if_neg hp.not_ge]
    exact isZero_zero C
  have hK (p : ℤ) (hp : p ≠ a) : IsZero ((K.X p)⟦-p⟧) :=
    (shiftFunctor C (-p)).map_isZero (HomologicalComplex.isZero_single_obj_X _ _ _ _ hp)
  have h (p : ℤ) : ∃ (i : T (p + 1) ⟶ T p) (g : T p ⟶ (K.X p)⟦-p⟧)
      (δ : (K.X p)⟦-p⟧ ⟶ (T (p + 1))⟦(1 : ℤ)⟧), Triangle.mk i g δ ∈ distTriang C := by
    obtain hp | rfl := ne_or_eq p a
    · have : T (p + 1) = T p := if_congr (by lia) rfl rfl
      exact ⟨eqToHom this, 0, 0, (Triangle.distinguished_iff_of_isZero₃ _ (hK p hp)).2
        (inferInstanceAs (IsIso (eqToHom this)))⟩
    · let e : T p ≅ (K.X p)⟦-p⟧ := eqToIso (if_pos le_rfl) ≪≫
        (shiftFunctorCompIsoId C p (-p) (add_neg_cancel p)).symm.app F ≪≫
          (shiftFunctor C (-p)).mapIso (HomologicalComplex.singleObjXSelf _ _ _).symm
      exact ⟨0, e.hom, 0, (Triangle.distinguished_iff_of_isZero₁ _ (hT _ (lt_add_one p))).2
        (inferInstanceAs (IsIso e.hom))⟩
  choose i g δ h using h
  refine ⟨T, i, g, δ, h, fun p ↦ ?_, a, a + 1, fun p hp ↦
    HomologicalComplex.isZero_single_obj_X _ _ _ _ hp.ne, fun p hp ↦ hT p (by lia),
    ⟨eqToIso (if_pos le_rfl)⟩⟩
  obtain hp | rfl := ne_or_eq p a
  · exact (hK p hp).eq_of_src _ _
  · exact ((shiftFunctor C (1 : ℤ)).map_isZero (hK (p + 1) (by lia))).eq_of_tgt _ _

end WebsterWilliamson
