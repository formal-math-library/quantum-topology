import Canon.Lemmas.MainEquivalence.FiniteAction.Proofs.ConnectiveAffine
import Canon.Lemmas.MainEquivalence.HorizontalSections.Proofs.RestrictedFunctions
import Canon.Lemmas.MainEquivalence.HorizontalSections.Proofs.SliceSections

/-!
# Functions that come from a slice of the product with the Ran space

Let `X` be a connected smooth proper curve over an algebraically closed field and `Y` a prestack
over `L` whose functions are the homology, over the Ran space of `X`, of the functions on a prestack
`Z` over `L × Ran X`, by restriction.  Over affine prestacks the functions on `Y` are those of the
slice of `Z` over a point of the curve, restricted to `Y`.

## Main results

* `MainEquivalence.exists_pullScalar_eq_of_ranSlice`: functions come from a slice.
-/

universe u

open CategoryTheory Category Limits AlgebraicGeometry Opposite Simplicial MonoidalCategory
open SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral
open SatakeTheory SatakeTheory.CoarseFunctor LanglandsSpectral.RankOne
open SatakeTheory.MainEquivalence (IsDirectImage exists_iso_of_isConnective isConnective pullImage
  restrictImage)

noncomputable section

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hm : IsCoCartesianFamily (moduleFamilyProj k)) {L Y Z S T : Prestack k} {π : Y ⟶ L}

/-- Identifications of pullbacks along a square. -/
theorem comp_hom_comp_inv {s : S ⟶ L} {y : T ⟶ Y} {p : T ⟶ S} (w : y ≫ π = p ≫ s) {l : T ⟶ L}
    (h₁ : p ≫ s = l) (h₂ : y ≫ π = l) (B : ColoursQCoh hm L) :
    ((colourPullbacks hm).comp h₁).hom.app B ≫ ((colourPullbacks hm).comp h₂).inv.app B =
      eqToHom (colourPullback_obj_eq w B).symm := by
  obtain ⟨e₁, h₁⟩ := isStrict_colourPullbacks hm h₁ B
  obtain ⟨e₂, h₂⟩ := exists_inv_app_eq (isStrict_colourPullbacks hm h₂ B)
  rw [h₁, h₂]
  exact eqToHom_trans e₁ e₂

/-- If a covector presents a direct image of the unit, its values at restricted vectors are all
functions. -/
theorem exists_restrictVector_comp_restrictCovector {B : ColoursQCoh hm L}
    {δ : (pullbackColourMap hm π).obj B ⟶ 𝟙_ _} {s : S ⟶ L} {y : T ⟶ Y} {p : T ⟶ S}
    (w : y ≫ π = p ≫ s) (hδ : IsDirectImage p (pullImage w δ)) {l : T ⟶ L} (h₁ : p ≫ s = l)
    (h₂ : y ≫ π = l) (g : End (𝟙_ (ColoursQCoh hm T))) :
    ∃ b : 𝟙_ (ColoursQCoh hm S) ⟶ (pullbackColourMap hm s).obj B,
      restrictVector (colourPullbacks hm) h₁ b ≫ restrictCovector (colourPullbacks hm) h₂ δ =
        g := by
  obtain ⟨b, hb⟩ := (hδ (𝟙_ _)).2 (Functor.OplaxMonoidal.η (pullbackColourMap hm p) ≫ g ≫
    Functor.LaxMonoidal.ε (pullbackColourMap hm y))
  exact ⟨b, restrictVector_comp_restrictCovector_of_eq (colourPullbacks hm) h₁ h₂
    (comp_hom_comp_inv hm w h₁ h₂ B) hb⟩

/-- The restriction of functions in terms of covectors. -/
theorem map_comp_restrictCovector_eq {Y' S' : Prestack k} {p : S' ⟶ L} {p' : Y' ⟶ Y} {g : Y' ⟶ S'}
    (w : p' ≫ π = g ≫ p) {r : Z ⟶ S'} {c : Y' ⟶ Z} (hc : c ≫ r = g) {B : ColoursQCoh hm S'}
    {C : ColoursQCoh hm L} {η : B ⟶ (pullbackColourMap hm p).obj C}
    {ε : (pullbackColourMap hm r).obj B ⟶ 𝟙_ _} {δ : (pullbackColourMap hm π).obj C ⟶ 𝟙_ _}
    (H : (pullbackColourMap hm g).map η ≫ pullImage w δ ≫
        Functor.OplaxMonoidal.η (pullbackColourMap hm p') =
      restrictImage hc ε ≫ Functor.OplaxMonoidal.η (pullbackColourMap hm c)) {m : Y' ⟶ L}
    (w₁ : g ≫ p = m) (w₂ : p' ≫ π = m) :
    ((colourPullbacks hm).map g).map η ≫ ((colourPullbacks hm).comp w₁).hom.app C ≫
      restrictCovector (colourPullbacks hm) w₂ δ = restrictCovector (colourPullbacks hm) hc ε := by
  obtain ⟨e, he⟩ := exists_inv_app_eq (isStrict_colourPullbacks hm hc B)
  exact map_comp_restrictCovector_of_eq (colourPullbacks hm) w₁ w₂ hc
    (comp_hom_comp_inv hm w w₁ w₂ C) he H

variable [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  [SmoothOfRelativeDimension 1 X.hom] [ConnectedSpace X.left]

/-- **Functions come from a slice.**  Let `Y` be a prestack over `L` whose functions are the
homology of those of `Z` over `L × Ran X`, by restriction.  Over an affine prestack `S` the
functions on `Y` are pullbacks of functions on the slice of `Z` over a point of the curve. -/
theorem exists_pullScalar_eq_of_ranSlice {E : Prestack k} {r : Z ⟶ prod L (ranSpace X)}
    {c : prod Y (ranSpace X) ⟶ Z} (hc : c ≫ r = ranChange X π)
    {F : ColoursQCoh hm (prod L (ranSpace X))} (hF : isConnective hm _ F) {B : ColoursQCoh hm L}
    {η : F ⟶ (pullbackColourMap hm (ranBase X L)).obj B}
    (hη : (pullbackColourMap hm (ranBase X L)).IsUniversalArrowTo η)
    {ε : (pullbackColourMap hm r).obj F ⟶ 𝟙_ _} {δ : (pullbackColourMap hm π).obj B ⟶ 𝟙_ _}
    (H : (pullbackColourMap hm (ranChange X π)).map η ≫ pullImage (ranChange_fst X π).symm δ ≫
        Functor.OplaxMonoidal.η (pullbackColourMap hm (ranBase X Y)) =
      restrictImage hc ε ≫ Functor.OplaxMonoidal.η (pullbackColourMap hm c))
    {w : (dgPoints S : SSet.{u + 1}) _⦋0⦌} (hw : IsStronglyInitial w) {s : S ⟶ L} {y : T ⟶ Y}
    {p : T ⟶ S} (hyp : y ≫ π = p ≫ s) (hδ : IsDirectImage p (pullImage hyp δ))
    (z : point k ⟶ tuplesDeRham X PUnit.{u + 1}) {e : E ⟶ S} {κ : E ⟶ Z}
    (hκ : κ ≫ r = e ≫ ranSlice S z ≫ ranChange X s) {v : T ⟶ E} (hv : v ≫ e = p)
    (hv' : v ≫ κ = (y ≫ ranSlice Y z) ≫ c) (g : End (𝟙_ (ColoursQCoh hm T))) :
    ∃ g' : End (𝟙_ (ColoursQCoh hm E)), pullScalar (colourPullbacks hm) v g' = g := by
  obtain ⟨M, hM, ⟨i⟩⟩ := exists_iso_of_isConnective hF
  obtain ⟨b, rfl⟩ := exists_restrictVector_comp_restrictCovector hm hyp hδ rfl hyp g
  have hσ' : (ranSlice S z ≫ ranChange X s) ≫ prod.fst L (ranSpace X) = s := by
    rw [Category.assoc, ranChange_fst, ← Category.assoc, Prestack.prod.lift_fst, Category.id_comp]
  obtain ⟨a, rfl⟩ := exists_vector_ranSlice hm hw s hM i hη z rfl hσ' b
  refine ⟨_, pullScalar_restrict (colourPullbacks hm) (ranChange_fst X π) rfl hc
    (map_comp_restrictCovector_eq hm (ranChange_fst X π).symm hc H (ranChange_fst X π) rfl) hσ' rfl
    hκ (τ := y ≫ ranSlice Y z) ?_ hv' hv rfl hyp a⟩
  rw [Category.assoc, Prestack.prod.lift_fst, Category.comp_id]

end MainEquivalence

end
