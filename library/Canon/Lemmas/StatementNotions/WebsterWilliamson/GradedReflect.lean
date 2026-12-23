import Canon.Lemmas.StatementNotions.WebsterWilliamson.GradedMap
import Mathlib.Algebra.Homology.FullSubcategory
import Mathlib.CategoryTheory.Triangulated.Subcategory

/-!
# Complexes of graded pieces in triangulated subcategories

An object of a triangulated subcategory whose graded pieces lie in the subcategory has the same
filtration there.

## Main results

* `WebsterWilliamson.IsGradedComplex.of_map`: fully faithful triangulated functors.
* `WebsterWilliamson.IsGradedComplex.liftObjectProperty`: triangulated subcategories.
-/

open CategoryTheory Limits Pretriangulated

noncomputable section

namespace WebsterWilliamson

variable {C D : Type*} [Category* C] [Category* D] [HasShift C ℤ] [HasShift D ℤ] [Preadditive C]
  [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Preadditive D]
  [HasZeroObject D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- A fully faithful triangulated functor reflects complexes of graded pieces. -/
theorem IsGradedComplex.of_map {F : C} {K : CochainComplex C ℤ} (G : C ⥤ D) [G.CommShift ℤ]
    [G.IsTriangulated] [G.Full] [G.Faithful]
    (h : IsGradedComplex (G.obj F) ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) :
    IsGradedComplex F K := by
  obtain ⟨T, i, (g : ∀ p, T p ⟶ (G.obj (K.X p))⟦-p⟧),
    (δ : ∀ p, (G.obj (K.X p))⟦-p⟧ ⟶ (T (p + 1))⟦(1 : ℤ)⟧), h₁, h₂, a, b, ha, hb, ⟨e⟩⟩ := h
  let γ (n : ℤ) := G.commShiftIso n
  have key (p : ℤ) : G.essImage (T p) := by
    obtain h | h := le_total b p
    · exact G.essImage.prop_of_isZero (hb p h)
    · induction p, h using Int.leInductionDown with
      | base => exact G.essImage.prop_of_isZero (hb b le_rfl)
      | pred p _ hp =>
        exact G.essImage.ext_of_isTriangulatedClosed₂ _ (h₁ (p - 1))
          (show G.essImage (T (p - 1 + 1)) by rwa [sub_add_cancel]) ⟨_, ⟨(γ (-(p - 1))).app _⟩⟩
  choose T' hT' using key
  let u (p : ℤ) : G.obj (T' p) ≅ T p := (hT' p).some
  choose i' hi using fun p ↦ G.map_surjective ((u (p + 1)).hom ≫ i p ≫ (u p).inv)
  choose g' hg using fun p ↦ G.map_surjective ((u p).hom ≫ g p ≫ (γ (-p)).inv.app (K.X p))
  choose δ' hδ using fun p ↦ G.map_surjective ((γ (-p)).hom.app (K.X p) ≫ δ p ≫
    (u (p + 1)).inv⟦(1 : ℤ)⟧' ≫ (γ 1).inv.app (T' (p + 1)))
  have h₀ {X : C} (hX : IsZero (G.obj X)) : IsZero X :=
    (IsZero.iff_id_eq_zero X).2 (G.map_injective (hX.eq_of_src _ _))
  refine ⟨T', i', g', δ', fun p ↦ ?_, fun p ↦ G.map_injective ?_, a, b, fun p hp ↦ h₀ (ha p hp),
    fun p hp ↦ h₀ ((hb p hp).of_iso (u p)), ⟨G.preimageIso (u a ≪≫ e)⟩⟩
  · rw [← G.map_distinguished_iff]
    refine isomorphic_distinguished _ (h₁ p) _
      (Triangle.isoMk _ _ (u (p + 1)) (u p) ((γ (-p)).app _) ?_ ?_ ?_)
    · change G.map (i' p) ≫ (u p).hom = (u (p + 1)).hom ≫ i p
      simp [hi]
    · change G.map (g' p) ≫ (γ (-p)).hom.app _ = (u p).hom ≫ g p
      simp [hg]
    · change (G.map (δ' p) ≫ (γ 1).hom.app _) ≫ (u (p + 1)).hom⟦(1 : ℤ)⟧' =
        (γ (-p)).hom.app _ ≫ δ p
      simp [hδ, ← Functor.map_comp]
  · have h₃ := (γ 1).inv.naturality (g' (p + 1))
    have h₄ := (γ (-p)).hom.naturality (K.d p (p + 1))
    have h₅ := map_shiftFunctorAdd'_hom_app G (show -(p + 1) + 1 = -p by lia) (K.X (p + 1))
    have h₆ : δ p ≫ (g (p + 1))⟦(1 : ℤ)⟧' = (G.map (K.d p (p + 1)))⟦-p⟧' ≫
      (shiftFunctorAdd' D (-(p + 1)) 1 (-p) (by lia)).hom.app (G.obj (K.X (p + 1))) := h₂ p
    have h₇ : (u (p + 1)).inv⟦(1 : ℤ)⟧' ≫ (u (p + 1)).hom⟦(1 : ℤ)⟧' = 𝟙 _ := by
      simp [← Functor.map_comp]
    have h₈ : ((γ (-(p + 1))).hom.app (K.X (p + 1)))⟦(1 : ℤ)⟧' ≫
        ((γ (-(p + 1))).inv.app (K.X (p + 1)))⟦(1 : ℤ)⟧' = 𝟙 _ := by
      rw [← Functor.map_comp, Iso.hom_inv_id_app]
      exact CategoryTheory.Functor.map_id _ _
    dsimp at h₃ h₄ h₈
    rw [Functor.map_comp, Functor.map_comp, hδ, Category.assoc, Category.assoc, Category.assoc,
      ← h₃, hg]
    simp only [Functor.map_comp, Category.assoc]
    rw [reassoc_of% h₇, reassoc_of% h₆, ← h₅, ← reassoc_of% h₄]
    simp only [Category.assoc]
    rw [reassoc_of% h₈]
    simp [γ]

/-- An object of a triangulated subcategory has a complex of graded pieces there, if the pieces lie
in the subcategory. -/
theorem IsGradedComplex.liftObjectProperty {F : C} {K : CochainComplex C ℤ}
    (h : IsGradedComplex F K) {P : ObjectProperty C} [P.IsTriangulated] (hF : P F)
    (hK : ∀ p, P (K.X p)) :
    IsGradedComplex (⟨F, hF⟩ : P.FullSubcategory) (K.liftObjectProperty P hK) :=
  .of_map P.ι h

end WebsterWilliamson
