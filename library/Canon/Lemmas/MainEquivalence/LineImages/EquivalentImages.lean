import Canon.Lemmas.MainEquivalence.LineImages.HasDirectImage

/-!
# Direct images along equivalences

## Main results

* `CategoryTheory.ObjectProperty.HasDirectImage.comap`: a direct image of a part is one in equivalent
  categories.
-/

open CategoryTheory Functor

namespace CategoryTheory.ObjectProperty.HasDirectImage

variable {P Y B P' Y' B' : Type*} [Category* P] [Category* Y] [Category* B] [Category* P']
  [Category* Y'] [Category* B'] {A : ObjectProperty P} {z : P ⥤ Y} {q : B ⥤ P} {R : Y ⥤ B}

/-- **Direct images along equivalences.** -/
theorem comap (h : A.HasDirectImage z q R) {K : P' ⥤ P} [K.IsEquivalence] {U : Y' ⥤ Y}
    {T : B' ⥤ B} [T.IsEquivalence] {z' : P' ⥤ Y'} {q' : B' ⥤ P'} {R' : Y' ⥤ B'}
    (ez : z' ⋙ U ≅ K ⋙ z) (eq : q' ⋙ K ≅ T ⋙ q) (eR : U ⋙ R ≅ R' ⋙ T) :
    (A.inverseImage K).HasDirectImage z' q' R' := by
  obtain ⟨η, hη⟩ := h.exists_natTrans (M := (A.inverseImage K).ι ⋙ K) fun F => F.property
  let e : K ⋙ z ⋙ R ≅ (z' ⋙ R') ⋙ T := isoWhiskerRight ez.symm R ≪≫ isoWhiskerLeft z' eR
  let θ := η ≫ whiskerLeft (A.inverseImage K).ι
    (whiskerRight e.hom q ≫ whiskerLeft (z' ⋙ R') eq.inv)
  refine ⟨{ app M := K.preimage (θ.app M), naturality M N f := K.map_injective ?_ }, fun M => ?_⟩
  · have := θ.naturality f
    simpa using this
  · rw [← IsUniversalArrowTo.map_equivalence_iff eq, K.map_preimage]
    have := (IsUniversalArrowTo.postcomp_iff (e.hom.app M.obj) _).2 (hη M)
    simpa [θ] using this

end CategoryTheory.ObjectProperty.HasDirectImage
