import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.CompositeCoefficient
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.SupportedTwists
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.ImageValues
import Canon.Lemmas.MainEquivalence.UniversalPoints.Proofs.ChartPush

/-!
# Coefficients of crystals on a section

Let a crystal on `E` be supported on the image of a section of `q : E → V`. Its coefficient along a
universal point over a point of `V`, for a function `χ`, is that of its direct image on `V` for the
restriction of `χ` to the section.

## Main result

* `SatakeTheory.MainEquivalence.nonempty_coefficient_iso_of_support`: the two coefficients.
-/

noncomputable section

universe u

open CategoryTheory Limits DerivedGeometry DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open SatakeTheory.OneLabel (ZeroOver)
open SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- The complex at a point of a crystal that vanishes off the zeros of an ideal. -/
theorem supportedComplexes_chartComplex {E : ClassicalPrestack k} {w : E.obj}
    [Algebra.Smooth k (E.p.obj w)] {I : Ideal (E.p.obj w)} {O : Set E.obj}
    (hO : ∀ (v : E.obj) (g : w ⟶ v), I.map (E.p.map g).hom = ⊤ → v ∈ O)
    {N : StableHomotopy (isStableCategory_qcoh E.deRham)} (hN : ZeroOver O N) :
    supportedComplexes (k := k) I ((chartComplex w).obj N) := by
  intro a ha
  obtain ⟨v, m, hv⟩ := E.exists_isLocalization_away w a
  let := (E.p.map m).hom.toRingHom.toAlgebra
  have : IsScalarTower k (E.p.obj w) (E.p.obj v) :=
    IsScalarTower.of_algebraMap_eq fun c => ((E.p.map m).hom.commutes c).symm
  have : Algebra.Smooth (E.p.obj w) (E.p.obj v) := .of_isLocalization_Away a
  have : Algebra.Smooth (E.p.obj w) (Localization.Away a) := .of_isLocalization_Away a
  have : Algebra.Smooth k (E.p.obj v) := .comp k (E.p.obj w) _
  have : Algebra.Smooth k (Localization.Away a) := .comp k (E.p.obj w) _
  have hu : IsUnit ((E.p.map m).hom a) := IsLocalization.Away.algebraMap_isUnit a
  have h₀ : IsZero ((chartComplex v).obj N) := by
    refine (toComplex v).map_isZero (isZero_chartRestriction_of_zeroOver hN fun b g => ?_)
    refine hO b (m ≫ g) (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ ha) ?_)
    rw [Functor.map_comp]
    exact hu.map (E.p.map g).hom
  let e : E.p.obj v →ₐ[E.p.obj w] Localization.Away a := IsLocalization.liftAlgHom
    (M := .powers a) (f := Algebra.ofId _ _) fun y => IsLocalization.map_units _ y
  have he : (e.restrictScalars k).comp (E.p.map m).hom =
      IsScalarTower.toAlgHom k (E.p.obj w) (Localization.Away a) :=
    AlgHom.ext fun x => e.commutes x
  obtain ⟨i⟩ := nonempty_chartComplex_iso (w := w) m
  rw [← he]
  exact ((derivedPullback (e.restrictScalars k)).map_isZero (h₀.of_iso (i.app N))).of_iso
    ((derivedPullbackComp _ _).symm.app _)

variable {V E : ClassicalPrestack k} {q : E.toBasedCategory ⥤ᵇ V.toBasedCategory}
  (hq : HasUniversalPoints q) {R : StableHomotopy (isStableCategory_qcoh E.deRham) ⥤
    StableHomotopy (isStableCategory_qcoh V.deRham)} (adj : pullbackCrystals q ⊣ R)

include hq adj in
/-- **The coefficient of a crystal on a section.** -/
theorem nonempty_coefficient_iso_of_support {v : V.obj} [Algebra.Smooth k (V.p.obj v)]
    {b : StructuredArrow v q.toFunctor} (hb : IsInitial b) [Algebra.Smooth k (E.p.obj b.right)]
    {y : E.obj} [Algebra.Smooth k (E.p.obj y)] (t : b.right ⟶ y)
    (ht : Function.Surjective (E.p.map t).hom) {O : Set E.obj}
    (hO : ∀ (w : E.obj) (g : b.right ⟶ w),
      (RingHom.ker (E.p.map t).hom).map (E.p.map g).hom = ⊤ → w ∈ O)
    {χ : E.p.obj b.right} {χ₀ : V.p.obj v}
    (hχ : (E.p.map t).hom χ = (E.p.map t).hom ((algebraMapOver b).hom χ₀))
    {S : Type u} [CommRing S] [Algebra k S] [Algebra.Smooth k S] (f : S →ₐ[k] V.p.obj v) :
    Nonempty ((show ObjectProperty (StableHomotopy (isStableCategory_qcoh E.deRham)) from
        ZeroOver O).ι ⋙ coefficient b.right ((algebraMapOver b).hom.comp f) χ ≅
      (show ObjectProperty (StableHomotopy (isStableCategory_qcoh E.deRham)) from
        ZeroOver O).ι ⋙ R ⋙ coefficient v f χ₀) := by
  let 𝒵 : ObjectProperty (StableHomotopy (isStableCategory_qcoh E.deRham)) := ZeroOver O
  let g := (algebraMapOver b).hom
  obtain ⟨i₁⟩ := nonempty_exponentialTwist_iso_of_support (k := k) ht (ψ := χ - g χ₀)
    ((map_sub _ _ _).trans (sub_eq_zero.2 hχ))
  obtain ⟨i₂⟩ := nonempty_coefficient_comp_iso f g χ₀
  obtain ⟨i₃⟩ := nonempty_comp_chartComplex_iso hq adj hb
  let P := 𝒵.ι ⋙ chartComplex b.right
  let L := (supportedComplexes (k := k) (RingHom.ker (E.p.map t).hom)).lift P fun N =>
    supportedComplexes_chartComplex hO N.property
  let i₄ : P ⋙ exponentialTwist (χ - g χ₀) ≅ P := Functor.isoWhiskerLeft L i₁
  let i₅ : P ⋙ exponentialTwist χ ≅ P ⋙ exponentialTwist (g χ₀) :=
    Functor.isoWhiskerLeft P (eqToIso (congrArg exponentialTwist (sub_add_cancel χ (g χ₀)).symm) ≪≫
      (exponentialTwistAdd _ _).symm) ≪≫ Functor.isoWhiskerRight i₄ (exponentialTwist (g χ₀))
  exact ⟨Functor.isoWhiskerRight i₅ (directImage (g.comp f)) ≪≫ Functor.isoWhiskerLeft 𝒵.ι
    (i₂ ≪≫ Functor.isoWhiskerRight i₃.symm (exponentialTwist χ₀ ⋙ directImage f))⟩

end SatakeTheory.MainEquivalence

end
