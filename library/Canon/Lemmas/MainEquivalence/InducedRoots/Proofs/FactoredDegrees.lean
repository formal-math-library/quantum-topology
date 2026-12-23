import Canon.Lemmas.MainEquivalence.Hecke.Proofs.FactoredValues
import Canon.Lemmas.MainEquivalence.HighestParts.DegreeTransformations
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.GroupLetters

/-!
# Values of representations of one degree with their factors

Representations with degrees have values with factors from the point.  On those of one degree the
factor is constant.

## Main results

* `MainEquivalence.factoredDegreeIso`: the values of representations of one degree.
* `MainEquivalence.nonempty_iso_factoredValues`: isomorphisms to their inverse images.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra DerivedGeometry Opposite InfinityCat
  MonoidalCategory LanglandsStatement LanglandsSpectral LanglandsTheory SSet SatakeTheory
  SatakeTheory.MainEquivalence SatakeTheory.CoarseFunctor ClassicalLanglands SatakeTheory.Tori
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (toPoint point isStableCategory_qcoh)
open LanglandsTheory.RanTuples (Labels)

namespace MainEquivalence

/-- Crystals have the same inverse images along composites. -/
theorem hoPull_deRhamMap_comp {k : Type u} [Field k] [CharZero k] {P Y Z : ClassicalPrestack k}
    (f : P.toBasedCategory ⥤ᵇ Y.toBasedCategory) (g : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory) :
    hoPull (deRhamMap (f.comp g)) = hoPull (deRhamMap g) ⋙ hoPull (deRhamMap f) :=
  (congrArg hoPull (deRhamMap_comp_eq f g).symm).trans ((congrArg (StableHomotopy.map _ _)
    (Prestack.underlyingPullback_comp _ _)).trans (StableHomotopy.map_comp _ _))

variable {k A : Type u} [Field k] [CharZero k] [CommRing A] [HopfAlgebra k A]
  {ψ : A →ₐc[k] AddMonoidAlgebra k ℤ} {X : Over (Spec (CommRingCat.of k))} {B : Prestack k}
  (V : (levelRepresentations ψ).FullSubcategoryᵒᵖ ⥤ sheafColours B)
  (J : Discrete ℕ ⥤ sheafColours (point k)) (w : ℕ)

/-- The values of representations of one degree, with their factors. -/
def factoredDegreeIso : (degreeInclusion (boundedRepresentations ψ) w).op ⋙
      LabelWord.factoredValues X (ofBounded ψ) (representationDegree ψ) V J ≅
    (degreeInclusion _ w ⋙ ofBounded ψ).op ⋙ V ⋙
      colourPullback (entryValue X B (⟨0⟩ : Labels.{u} 0)) ⋙
        tensorRight ((colourPullback (toPoint _)).obj (J.obj ⟨w⟩)) :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun f => by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    refine Eq.trans ?_ (tensorHom_id _ _)
    exact congrArg (_ ⊗ₘ ·) ((congrArg (colourPullback _).map (J.map_id _)).trans
      (CategoryTheory.Functor.map_id _ _))

variable {V J w} {𝒞 𝒜 ℬ : Type*} [Category* 𝒞] [Category* 𝒜] [Category* ℬ]
  {E : (levelRepresentations ψ).FullSubcategory ⥤ 𝒞} {V' : 𝒞ᵒᵖ ⥤ 𝒜} {c : 𝒜 ⥤ ℬ}
  {P Y Z : ClassicalPrestack k} {f : P.toBasedCategory ⥤ᵇ Y.toBasedCategory}
  {g : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory}
  {K' : ℬ ⥤ StableHomotopy (isStableCategory_qcoh Y.deRham)}
  {K : sheafColours (spreadPrestack X B (Labels.{u} 0)) ⥤
    StableHomotopy (isStableCategory_qcoh Z.deRham)}

/-- Isomorphisms to values of representations of one degree, with a factor, are isomorphisms to the
values with all factors. -/
theorem nonempty_iso_factoredValues
    (h : Nonempty ((degreeInclusion (boundedRepresentations ψ) w ⋙ ofBounded ψ).op ⋙
        (E.op ⋙ V') ⋙ c ⋙ K' ⋙ hoPull (deRhamMap f) ≅
      (degreeInclusion _ w ⋙ ofBounded ψ).op ⋙ V ⋙
        colourPullback (entryValue X B (⟨0⟩ : Labels.{u} 0)) ⋙
          tensorRight ((colourPullback (toPoint _)).obj (J.obj ⟨w⟩)) ⋙ K ⋙
            hoPull (deRhamMap (f.comp g)))) :
    Nonempty ((degreeInclusion (boundedRepresentations ψ) w ⋙ ofBounded ψ ⋙ E).op ⋙
        (V' ⋙ c) ⋙ K' ⋙ hoPull (deRhamMap f) ≅
      (degreeInclusion _ w).op ⋙
        LabelWord.factoredValues X (ofBounded ψ) (representationDegree ψ) V J ⋙
          (K ⋙ hoPull (deRhamMap g)) ⋙ hoPull (deRhamMap f)) := by
  rw [hoPull_deRhamMap_comp] at h
  exact h.map fun e => e ≪≫ (Functor.isoWhiskerRight (factoredDegreeIso V J w)
    ((K ⋙ hoPull (deRhamMap g)) ⋙ hoPull (deRhamMap f))).symm

end MainEquivalence

end
