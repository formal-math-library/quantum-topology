import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.LinePointFibre
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.RationalSliceZeros

/-!
# Retractions onto a slice from an automorphism over the parameters

An automorphism `e` of the product of `X` with the parameters, over the parameters, gives at a
rational point a retraction of the product onto its slice: move by `e`, project to `X`, and move
back by the value of `e` at the point.  A map that depends on the parameters only through `e`
commutes with these retractions and its value at the point.  With the projection to the parameters
the retraction is again a product, and on holonomic modules its slice image is that of the
projection.

## Main definitions

* `LanglandsSatake.sliceRetraction`: the retraction.

## Main results

* `LanglandsSatake.rationalSlice_sliceRetraction`: it is a retraction.
* `LanglandsSatake.prod_map_sliceRetraction`: the square.
* `LanglandsSatake.exists_isPullback_sliceRetraction_line`: the product with the line.
* `LanglandsSatake.nonempty_sliceImage_sliceRetraction_iso`: the slice images.
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory Limits DerivedGeometry DerivedCategory ClassicalLanglands
  ClassicalLanglands.ProperComparison SatakePackage.ClassicalLanglands.ProperComparison
  LanglandsStatement

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

variable {k : Type u} [Field k] {R : Type u} [CommRing R] [Algebra k R]

section

variable {X : Over (Spec (CommRingCat.of k))} (e : X ⨯ baseOver k R ≅ X ⨯ baseOver k R)
  (φ : R →ₐ[k] k)

/-- **The retraction onto the slice at `φ`** from an automorphism over the parameters. -/
def sliceRetraction : X ⨯ baseOver k R ⟶ X :=
  e.hom ≫ prod.fst ≫ rationalSlice φ X ≫ e.inv ≫ prod.fst

variable (he : e.hom ≫ prod.snd = prod.snd)

include he in
theorem inv_snd_of_hom_snd : e.inv ≫ prod.snd = prod.snd := by
  rw [Iso.inv_comp_eq, he]

include he in
/-- The values of the automorphism at the point are inverse. -/
theorem sliceValue_inv_hom :
    (rationalSlice φ X ≫ e.inv ≫ prod.fst) ≫ rationalSlice φ X ≫ e.hom ≫ prod.fst = 𝟙 X := by
  rw [← Category.assoc (rationalSlice φ X ≫ e.inv ≫ prod.fst),
    ← rationalSlice_comp_eq φ e.inv (inv_snd_of_hom_snd e he)]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  exact prod.lift_fst _ _

include he in
/-- **It is a retraction.** -/
theorem rationalSlice_sliceRetraction : rationalSlice φ X ≫ sliceRetraction e φ = 𝟙 X := by
  rw [sliceRetraction, ← Category.assoc, rationalSlice_comp_eq φ e.hom he]
  simp only [Category.assoc]
  have h := rationalSlice_comp_eq φ e.hom he
  rw [show rationalSlice φ X ≫ prod.fst ≫ rationalSlice φ X ≫ e.inv ≫ prod.fst =
    rationalSlice φ X ≫ e.inv ≫ prod.fst from by
      rw [← Category.assoc (rationalSlice φ X) prod.fst, rationalSlice, prod.lift_fst,
        Category.id_comp]]
  simp only [← Category.assoc] at h ⊢
  rw [← h]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  exact prod.lift_fst _ _

include he in
/-- **A map depending on the parameters through the automorphism** commutes with the retraction
and its value at the point. -/
theorem prod_map_sliceRetraction {Y Z : Over (Spec (CommRingCat.of k))}
    (g : (X ⨯ baseOver k R) ⨯ Y ⟶ Z) (m : X ⨯ Y ⟶ Z)
    (hg : g = prod.map (e.hom ≫ prod.fst) (𝟙 Y) ≫ m) :
    prod.map (sliceRetraction e φ) (𝟙 Y) ≫ prod.map (rationalSlice φ X) (𝟙 Y) ≫ g = g := by
  subst hg
  simp only [← Category.assoc, prod.map_map, Category.comp_id]
  congr 2
  simp only [sliceRetraction, Category.assoc]
  exact congrArg (fun f => e.hom ≫ prod.fst ≫ f) (sliceValue_inv_hom e φ he) |>.trans
    (by rw [Category.comp_id])

include he in
/-- The retraction and the parameters form an automorphism of the product. -/
theorem exists_iso_sliceRetraction :
    ∃ E : X ⨯ baseOver k R ≅ X ⨯ baseOver k R,
      E.hom ≫ prod.fst = sliceRetraction e φ ∧ E.hom ≫ prod.snd = prod.snd := by
  let u : X ≅ X :=
    ⟨rationalSlice φ X ≫ e.inv ≫ prod.fst, rationalSlice φ X ≫ e.hom ≫ prod.fst,
      sliceValue_inv_hom e φ he, by
        simpa using sliceValue_inv_hom e.symm φ (inv_snd_of_hom_snd e he)⟩
  refine ⟨e ≪≫ prod.mapIso u (Iso.refl _), ?_, ?_⟩
  · simp [sliceRetraction, u]
  · simp [u, he]

end

variable [Algebra.Smooth k R] {X : SmoothVariety k}
  (e : X.obj ⨯ baseOver k R ≅ X.obj ⨯ baseOver k R) (φ : R →ₐ[k] k)
  (he : e.hom ≫ prod.snd = prod.snd)

/-- The retraction as a map of varieties. -/
abbrev sliceRetractionMap : prodVariety X (parameterVariety k R) ⟶ X :=
  ObjectProperty.homMk (sliceRetraction e φ)

include he in
/-- **With the parameters the retraction is a product.** -/
theorem isPullback_sliceRetraction :
    IsPullback (toSchemeHom (sliceRetractionMap e φ))
      (toSchemeHom (prodVarietySnd X (parameterVariety k R))) (toSchemeHom (toPoint X))
      (toSchemeHom (toPoint (parameterVariety k R))) := by
  obtain ⟨E, h₁, h₂⟩ := exists_iso_sliceRetraction e φ he
  exact (isPullback_prodVariety X (parameterVariety k R)).of_iso ((Over.forget _).mapIso E).symm
    (Iso.refl _) (Iso.refl _) (Iso.refl _)
    ((Category.comp_id _).trans (congrArg (fun f => f.left)
      ((Iso.eq_inv_comp E).2 h₁)))
    ((Category.comp_id _).trans (congrArg (fun f => f.left)
      ((Iso.eq_inv_comp E).2 h₂)))
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- **With the line the retraction is a product.** -/
theorem exists_isPullback_sliceRetraction_line [Algebra.Smooth k (Polynomial k)]
    (e : X.obj ⨯ baseOver k (Polynomial k) ≅ X.obj ⨯ baseOver k (Polynomial k))
    (φ : Polynomial k →ₐ[k] k) (he : e.hom ≫ prod.snd = prod.snd) :
    ∃ q : prodVariety X (parameterVariety k (Polynomial k)) ⟶ affineLineVariety,
      IsPullback (toSchemeHom q) (toSchemeHom (sliceRetractionMap e φ))
        (toSchemeHom (toPoint affineLineVariety)) (toSchemeHom (toPoint X)) := by
  obtain ⟨q, hq⟩ := exists_isPullback_polynomialLine X
  obtain ⟨E, h₁, -⟩ := exists_iso_sliceRetraction e φ he
  let E' : prodVariety X (parameterVariety k (Polynomial k)) ≅
      prodVariety X (parameterVariety k (Polynomial k)) := (smoothSeparated k).isoMk E
  refine ⟨E'.hom ≫ q, hq.of_iso ((Over.forget _).mapIso E).symm (Iso.refl _) (Iso.refl _)
    (Iso.refl _) ?_ ?_ ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)⟩
  · exact (Category.comp_id _).trans (((Over.forget _).mapIso E).inv_hom_id_assoc _).symm
  · exact (Category.comp_id _).trans (congrArg (fun f => f.left) ((Iso.eq_inv_comp E).2 h₁))

variable [CharZero k] [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

omit [Algebra.Smooth k R] in
omit [CharZero k] in
/-- The inverse image of a module, the map and the module given on an equal space. -/
private theorem nonempty_shriekPullback_iso_of_heq {T Y Y' : Over (Spec (CommRingCat.of k))}
    [Smooth T.hom] [QuasiCompact T.hom] {_ : Smooth Y.hom} {_ : Smooth Y'.hom} (hY : Y = Y')
    {f : T ⟶ Y} {f' : T ⟶ Y'} (hf : HEq f f')
    {K : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    {K' : SheafOfModules.{u} (differentialOperatorSheaf Y')} (hK : HEq K K')
    {A : DerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf T))}
    (e : (shriekPullback f).obj ((singleFunctor _ 0).obj K) ≅ A) :
    Nonempty ((shriekPullback f').obj ((singleFunctor _ 0).obj K') ≅ A) := by
  subst hY
  cases hf
  cases hK
  exact ⟨e⟩

variable [IsAlgClosed k] {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P)

attribute [local instance] SheafOfModules.hasExt

include I he in
/-- **On holonomic modules the slice image along the retraction is that along the projection.** -/
theorem nonempty_sliceImage_sliceRetraction_iso {r : R} (h0 : φ r = 0)
    (huniq : ∀ φ' : R →ₐ[k] k, φ' r = 0 → φ' = φ)
    (hd : SmoothOfRelativeDimension 1 (baseOver k R).hom)
    [Smooth X.obj.hom] [Smooth (X.obj ⨯ baseOver k R).hom]
    {M : SheafOfModules.{u} (differentialOperatorSheaf X.obj)} (hM : IsHolonomicDModule M) :
    Nonempty ((sliceImage (sliceRetraction e φ) (parameterFunction X.obj r)).obj M ≅
      (sliceImage (prod.fst : X.obj ⨯ baseOver k R ⟶ _) (parameterFunction X.obj r)).obj M) := by
  let i : X ⟶ prodVariety X (parameterVariety k R) :=
    ObjectProperty.homMk (rationalSlice φ X.obj)
  have hip : i ≫ sliceRetractionMap e φ = 𝟙 X :=
    ObjectProperty.hom_ext _ (rationalSlice_sliceRetraction e φ he)
  have : SmoothOfRelativeDimension 1 (toSchemeHom (sliceRetractionMap e φ)) :=
    (smoothOfRelativeDimension_isStableUnderBaseChange (n := 1)).of_isPullback
      (isPullback_sliceRetraction e φ he).flip hd
  have : SmoothOfRelativeDimension 1 (sliceRetraction e φ).left := this
  have : Smooth (sliceRetraction e φ).left := SmoothOfRelativeDimension.smooth 1 _
  have hK : IsHolonomicDModule ((modulePullback (sliceRetraction e φ)).obj M) :=
    isHolonomicDModule_transferPullback _ hM
  obtain ⟨a⟩ := nonempty_holPull_section_iso I i (sliceRetractionMap e φ) hip 1
    (holonomicComplexes_single _ hM)
  obtain ⟨a'⟩ := nonempty_shriekPullback_iso_of_heq (Y' := X.obj ⨯ baseOver k R) (by exact rfl)
    (f' := rationalSlice φ X.obj) (by exact HEq.rfl)
    (K' := (modulePullback (sliceRetraction e φ)).obj M) (by exact HEq.rfl) a
  exact nonempty_cutTarget_iso_sliceImage_rationalSlice φ I h0 huniq hd X hK a'

end SatakePackage.LanglandsSatake

end
