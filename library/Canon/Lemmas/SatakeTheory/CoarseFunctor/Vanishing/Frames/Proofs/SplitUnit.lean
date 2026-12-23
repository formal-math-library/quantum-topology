import Canon.Lemmas.LanglandsSpectral.RK1.DerivedPointClass.Proofs.ColourEquivalence
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.EvaluationFibresAffine
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.LinearSheaves
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.PointShifts

/-!
# Maps from the unit of a contractible prestack

Sheaves on the point over a field are complexes of vector spaces, so every non-zero map from the
unit splits.  The same holds for prestacks that are contractible over all algebras.

## Main results

* `CategoryTheory.Pretriangulated.isSplitMono_of_forall_isSplitEpi`
* `SatakeTheory.CoarseFunctor.isSplitMono_of_isPointwiseEquivalence`
-/

universe u

open CategoryTheory Limits MonoidalCategory InfinityCat DerivedGeometry DerivedGeometry.Prestack
  LanglandsSpectral.RankOne Pretriangulated

noncomputable section

/-- If all non-zero maps to the shift of an object split, so do all non-zero maps from it. -/
theorem CategoryTheory.Pretriangulated.isSplitMono_of_forall_isSplitEpi {C : Type*} [Category* C]
    [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C] {U V : C} (h : ∀ {Z : C} {y : Z ⟶ U⟦(1 : ℤ)⟧}, y ≠ 0 → IsSplitEpi y)
    {f : U ⟶ V} (hf : f ≠ 0) : IsSplitMono f := by
  obtain ⟨Z, g, δ, hT⟩ := distinguished_cocone_triangle f
  have hδ : δ = 0 := by
    by_contra hδ
    have := h hδ
    refine hf ((shiftFunctor C (1 : ℤ)).map_injective ?_)
    rw [← cancel_epi δ, Functor.map_zero, comp_zero]
    exact comp_distTriang_mor_zero₃₁ _ hT
  have : Mono f := (Triangle.mor₃_eq_zero_iff_mono₁ _ hT).1 hδ
  exact isSplitMono_of_mono f

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k]

/-- **Non-zero maps from the structure sheaf of the point split.** -/
theorem isSplitMono_point {V : StableHomotopy (isStableCategory_qcoh (point k))}
    {f : unitObject (point k) ⟶ V} (hf : f ≠ 0) : IsSplitMono f := by
  have h {Z : StableHomotopy (isStableCategory_qcoh (point k))}
      {y : Z ⟶ (unitObject (point k))⟦(1 : ℤ)⟧} (hy : y ≠ 0) : IsSplitEpi y :=
    Tori.isSplitEpi_shift_point (n := 1) (v := Z) (y := y) hy
  exact isSplitMono_of_forall_isSplitEpi h hf

attribute [local instance] preadditiveColours

/-- **Non-zero maps from the unit of a contractible prestack split.** -/
theorem isSplitMono_of_isPointwiseEquivalence [SSet.Quasicategory (DGAlgebra k)]
    {hm : IsCoCartesianFamily (moduleFamilyProj k)} {P : Prestack k}
    (hP : IsPointwiseEquivalence (toPoint P)) {N : ColoursQCoh hm P} {f : 𝟙_ _ ⟶ N} (hf : f ≠ 0) :
    IsSplitMono f := by
  have : (pullbackColourMap hm (toPoint P)).IsEquivalence :=
    isEquivalence_pullbackColourMap hm _
      (LanglandsSpectral.isEquivalence_points_of_isPointwiseEquivalence hP)
  let G := toColours hm (point k) ⋙ pullbackColourMap hm (toPoint P)
  obtain ⟨i⟩ := nonempty_toColours_unitObject_iso hm (point k)
  let i' : G.obj (unitObject (point k)) ≅ 𝟙_ _ :=
    (pullbackColourMap hm (toPoint P)).mapIso i ≪≫
      (Functor.Monoidal.εIso (pullbackColourMap hm (toPoint P))).symm
  let j := G.objObjPreimageIso N
  obtain ⟨g, hg⟩ := G.map_surjective (i'.hom ≫ f ≫ j.inv)
  have := isSplitMono_point (f := g) fun h => hf (by
    rw [h, G.map_zero] at hg
    rw [← cancel_epi i'.hom, ← cancel_mono j.inv, comp_zero, zero_comp, Category.assoc, hg])
  have h : f = i'.inv ≫ G.map g ≫ j.hom := by simp [hg]
  rw [h]
  infer_instance

end SatakeTheory.CoarseFunctor

end
