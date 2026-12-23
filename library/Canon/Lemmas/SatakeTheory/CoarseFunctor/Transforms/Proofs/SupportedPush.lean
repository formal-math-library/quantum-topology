import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.ModifiedCrystals
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.SchemePoints
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.ClopenCrystals

/-!
# Crystals supported on a closed part are direct images

A crystal on the product of a prestack with a scheme that vanishes off a closed subscheme is the
direct image of its restriction to this subscheme.

## Main results

* `SatakeTheory.Transforms.isPushed_of_isZero`
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack LanglandsTheory.Kashiwara
open AlgebraicGeometry (Spec Scheme IsClosedImmersion IsImmersion IsSeparated LocallyOfFiniteType
  QuasiCompact)
open CategoryTheory.Limits (IsZero)

namespace SatakeTheory.Transforms

variable {k : Type u} [Field k] [CharZero k] {Γ D : Over (Spec (.of k))}
  {E E' E'' Z : ClassicalPrestack k} {s : E.toBasedCategory ⥤ᵇ Z.toBasedCategory}
  {t : E.toBasedCategory ⥤ᵇ (schemePoints D).toBasedCategory}
  {s' : E'.toBasedCategory ⥤ᵇ Z.toBasedCategory}
  {t' : E'.toBasedCategory ⥤ᵇ (schemePoints Γ).toBasedCategory}
  {A : Type u} [CommRing A] [Algebra k A]

/-- **Kashiwara's theorem for products**: a crystal that vanishes off a closed part is the direct
image of its restriction. -/
theorem isPushed_of_isZero (hE : IsProduct s t) (hE' : IsProduct s' t') (i : Γ ⟶ D)
    [IsClosedImmersion i.left] [IsSeparated D.hom] [LocallyOfFiniteType D.hom] [QuasiCompact D.hom]
    {f : E'.toBasedCategory ⥤ᵇ E.toBasedCategory} (hf : f.comp s = s')
    (hf' : f.comp t = t'.comp (schemeMap i)) {U : D.left.Opens}
    (hU : (U : Set D.left) = (Set.range i.left)ᶜ)
    {t'' : E''.toBasedCategory ⥤ᵇ (schemePoints (openPart U)).toBasedCategory}
    {j : E''.toBasedCategory ⥤ᵇ E.toBasedCategory} (hE'' : IsProduct (j.comp s) t'')
    (hj : j.comp t = t''.comp (schemeMap (openPartι U))) {P : Crystals E}
    (hP : IsZero ((Crystals.pull j).obj P)) (π : A →ₐ[k] End P) :
    IsPushed f (mapAction (Crystals.pull f) π) π := by
  have : IsImmersion (openPartι U).left := inferInstanceAs (IsImmersion U.ι)
  have : Mono i := Over.mono_of_mono_left _
  have h := hE.isCartesian hE' hf hf'
  have h₁ : Set.range i.left = (U : Set D.left)ᶜ := by rw [hU, compl_compl]
  have h₂ : Set.range (openPartι U).left = (U : Set D.left) := Scheme.Opens.range_ι U
  have hcut : CutOut E (Set.range f.obj) (Set.range j.obj) :=
    (cutOut_pointsLandingIn t U.isOpen).congr (fun b hb => h₁ ▸ (h.mem_range_iff b hb).symm)
      fun b hb => h₂ ▸ ((hE.isCartesian hE'' rfl hj).mem_range_iff b hb).symm
  have hff := h.bijective_map (LanglandsTheory.bijective_map_ofFunctorMap _
    fun _ _ _ => (cancel_mono i).1)
  refine ⟨𝟙 _, fun V => ?_, fun a => (Category.comp_id _).trans (Category.id_comp _).symm⟩
  simp only [Category.id_comp]
  exact bijective_colourPullback_of_forall_isZero (φ := deRhamMap f) (ψ := deRhamMap j)
    (fun _ _ => OneLabel.bijective_crystalPullback_of_cutOut hcut hff) hP V

end SatakeTheory.Transforms
