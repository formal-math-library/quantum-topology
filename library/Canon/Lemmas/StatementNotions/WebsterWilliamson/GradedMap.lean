import Canon.StatementNotions.WebsterWilliamson.GradedComplex
import Mathlib.CategoryTheory.Triangulated.Functor

/-!
# Complexes of graded pieces under triangulated functors

A triangulated functor takes a filtration of an object to a filtration of its value, and the complex
of the graded pieces to the complex of their values.
-/

open CategoryTheory Limits Pretriangulated

noncomputable section

namespace WebsterWilliamson

variable {C D : Type*} [Category* C] [Category* D] [HasShift C ℤ] [HasShift D ℤ]

/-- The comparison of a functor with shifts, for a sum of two shifts. -/
theorem map_shiftFunctorAdd'_hom_app (G : C ⥤ D) [G.CommShift ℤ] {a b c : ℤ} (h : a + b = c)
    (X : C) : (G.commShiftIso c).inv.app X ≫ G.map ((shiftFunctorAdd' C a b c h).hom.app X) ≫
      (G.commShiftIso b).hom.app (X⟦a⟧) ≫ ((G.commShiftIso a).hom.app X)⟦b⟧' =
        (shiftFunctorAdd' D a b c h).hom.app (G.obj X) := by
  have e := congr(($(G.commShiftIso_add' h)).hom.app X)
  rw [Functor.CommShift.isoAdd'_hom_app] at e
  have e' := congr($e ≫ (shiftFunctorAdd' D a b c h).hom.app (G.obj X))
  simp only [Category.assoc, Iso.inv_hom_id_app] at e'
  rw [← cancel_epi ((G.commShiftIso c).hom.app X), Iso.hom_inv_id_app_assoc]
  exact (e'.trans (by simp)).symm

variable [Preadditive C] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [Preadditive D] [HasZeroObject D] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D]

/-- A triangulated functor takes complexes of graded pieces to complexes of graded pieces. -/
theorem IsGradedComplex.map {F : C} {K : CochainComplex C ℤ} (h : IsGradedComplex F K) (G : C ⥤ D)
    [G.CommShift ℤ] [G.IsTriangulated] :
    IsGradedComplex (G.obj F) ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) := by
  obtain ⟨T, i, g, δ, h₁, h₂, a, b, ha, hb, ⟨e⟩⟩ := h
  let γ (n : ℤ) := G.commShiftIso n
  refine ⟨fun p ↦ G.obj (T p), fun p ↦ G.map (i p), fun p ↦ G.map (g p) ≫ (γ (-p)).hom.app (K.X p),
    fun p ↦ (γ (-p)).inv.app (K.X p) ≫ G.map (δ p) ≫ (γ 1).hom.app (T (p + 1)), fun p ↦ ?_,
    fun p ↦ ?_, a, b, fun p hp ↦ G.map_isZero (ha p hp), fun p hp ↦ G.map_isZero (hb p hp),
    ⟨G.mapIso e⟩⟩
  · refine isomorphic_distinguished _ (G.map_distinguished _ (h₁ p)) _
      (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) ((γ (-p)).symm.app _) ?_ ?_ ?_)
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · exact (Category.assoc _ _ _).trans ((congrArg (G.map (g p) ≫ ·)
        ((γ (-p)).hom_inv_id_app _)).trans ((Category.comp_id _).trans (Category.id_comp _).symm))
    · exact (congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _)
  · have h₃ := (γ 1).hom.naturality (g (p + 1))
    have h₄ := (γ (-p)).inv.naturality (K.d p (p + 1))
    dsimp at h₃ h₄
    change ((γ (-p)).inv.app (K.X p) ≫ G.map (δ p) ≫ (γ 1).hom.app (T (p + 1))) ≫
        (shiftFunctor D 1).map (G.map (g (p + 1)) ≫ (γ (-(p + 1))).hom.app (K.X (p + 1))) =
      (shiftFunctor D (-p)).map (G.map (K.d p (p + 1))) ≫
        (shiftFunctorAdd' D (-(p + 1)) 1 (-p) _).hom.app (G.obj (K.X (p + 1)))
    rw [Functor.map_comp, Category.assoc, Category.assoc, ← reassoc_of% h₃,
      ← Functor.map_comp_assoc, h₂, Functor.map_comp_assoc, ← reassoc_of% h₄,
      map_shiftFunctorAdd'_hom_app]

end WebsterWilliamson
