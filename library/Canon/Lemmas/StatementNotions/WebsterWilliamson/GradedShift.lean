import Canon.StatementNotions.WebsterWilliamson.GradedComplex
import Mathlib.CategoryTheory.Triangulated.TriangleShift

/-!
# Graded pieces of a shifted object

## Main results

* `WebsterWilliamson.IsGradedComplex.shift`: the graded pieces of a filtration of a shifted object
  are the shifted graded pieces.
-/

open CategoryTheory Limits Pretriangulated

noncomputable section

namespace WebsterWilliamson

variable {C : Type*} [Category* C]

/-- The shifts commute with the decomposition of a shift into two. -/
theorem shiftFunctorComm_comp_shiftFunctorAdd' [HasShift C ℤ] (d : ℤ) {m n : ℤ} (h : m + 1 = n)
    (X : C) : (shiftFunctorComm C d n).hom.app X ≫
      ((shiftFunctorAdd' C m 1 n h).hom.app X)⟦d⟧' ≫ (shiftFunctorComm C 1 d).hom.app (X⟦m⟧) ≫
        ((shiftFunctorComm C d m).inv.app X)⟦(1 : ℤ)⟧' =
      (shiftFunctorAdd' C m 1 n h).hom.app (X⟦d⟧) := by
  subst h
  have := shiftFunctorComm_hom_app_comp_shift_shiftFunctorAdd_hom_app d m 1 X
  rw [shiftFunctorAdd'_eq_shiftFunctorAdd, reassoc_of% this, ← shiftFunctorComm_symm C d 1]
  simp [← Functor.map_comp]

variable [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- The graded pieces of a shifted object. -/
theorem IsGradedComplex.shift {F : C} {K : CochainComplex C ℤ} (h : IsGradedComplex F K) (d : ℤ) :
    IsGradedComplex (F⟦d⟧)
      (((shiftFunctor C d).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) := by
  obtain ⟨T, i, g, δ, h₁, h₂, a, b, ha, hb, ⟨e⟩⟩ := h
  refine ⟨fun p ↦ (T p)⟦d⟧, fun p ↦ d.negOnePow • (shiftFunctor C d).map (i p),
    fun p ↦ (g p)⟦d⟧' ≫ (shiftFunctorComm C d (-p)).inv.app (K.X p),
    fun p ↦ (shiftFunctorComm C d (-p)).hom.app (K.X p) ≫ (δ p)⟦d⟧' ≫
      (shiftFunctorComm C 1 d).hom.app (T (p + 1)), fun p ↦ ?_, fun p ↦ ?_, a, b,
    fun p hp ↦ (shiftFunctor C d).map_isZero (ha p hp),
    fun p hp ↦ (shiftFunctor C d).map_isZero (hb p hp), ⟨(shiftFunctor C d).mapIso e⟩⟩
  · let γ := (shiftFunctorComm C d (-p)).app (K.X p)
    let ε : (K.X p)⟦-p⟧⟦d⟧ ≅ (K.X p)⟦-p⟧⟦d⟧ :=
      ⟨d.negOnePow • 𝟙 _, d.negOnePow • 𝟙 _, by simp [smul_smul], by simp [smul_smul]⟩
    refine isomorphic_distinguished _ (Triangle.shift_distinguished _ (h₁ p) d) _
      (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (γ ≪≫ ε) ?_ ?_ ?_)
    · change (d.negOnePow • (shiftFunctor C d).map (i p)) ≫ 𝟙 _ =
        𝟙 _ ≫ (d.negOnePow • (shiftFunctor C d).map (i p))
      simp
    · change ((g p)⟦d⟧' ≫ γ.inv) ≫ γ.hom ≫ (d.negOnePow • 𝟙 _) =
        𝟙 _ ≫ (d.negOnePow • (shiftFunctor C d).map (g p))
      simp
    · change (γ.hom ≫ (δ p)⟦d⟧' ≫ (shiftFunctorComm C 1 d).hom.app (T (p + 1))) ≫
        (shiftFunctor C 1).map (𝟙 _) = (γ.hom ≫ (d.negOnePow • 𝟙 _)) ≫
          (d.negOnePow • (δ p)⟦d⟧' ≫ (shiftFunctorComm C 1 d).hom.app (T (p + 1)))
      simp [smul_smul]
  · have h₃ := (shiftFunctorComm C 1 d).hom.naturality (g (p + 1))
    have h₄ := (shiftFunctorComm C d (-p)).hom.naturality (K.d p (p + 1))
    dsimp at h₃ h₄
    change ((shiftFunctorComm C d (-p)).hom.app (K.X p) ≫ (shiftFunctor C d).map (δ p) ≫
        (shiftFunctorComm C 1 d).hom.app (T (p + 1))) ≫ (shiftFunctor C 1).map
        ((shiftFunctor C d).map (g (p + 1)) ≫
          (shiftFunctorComm C d (-(p + 1))).inv.app (K.X (p + 1))) =
      (shiftFunctor C (-p)).map ((shiftFunctor C d).map (K.d p (p + 1))) ≫
        (shiftFunctorAdd' C (-(p + 1)) 1 (-p) _).hom.app ((K.X (p + 1))⟦d⟧)
    rw [Functor.map_comp, Category.assoc, Category.assoc, ← reassoc_of% h₃,
      ← Functor.map_comp_assoc, h₂, Functor.map_comp_assoc, ← reassoc_of% h₄,
      shiftFunctorComm_comp_shiftFunctorAdd']

end WebsterWilliamson
