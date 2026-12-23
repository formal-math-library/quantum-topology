import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.InverseCoefficients
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.UniversalChart
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.ExchangedImages
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.InverseColours

/-!
# Complexes of direct images at smooth points

Let `e` be a map of prestacks in groupoids and `x` a point whose image is universal among the points
under `g`.  Then the complex at `g` of a direct image along `e`, that is, of a value of the right
adjoint of pullback, is the direct image of the complex at `x`.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_rightAdjoint_colourComplex_iso`
-/

noncomputable section

universe u

open CategoryTheory Opposite LanglandsSpectral
open DerivedGeometry (ClassicalPrestack differentialOperators quasicategory_dgAlgebra)
open DerivedGeometry.ClassicalPrestack (deRhamMap elementsProj isPullback_points_deRhamMap)
open DerivedGeometry.Prestack (HasPointwisePushforward isStableCategory_qcoh)
open SatakeTheory.CoarseFunctor.Joint

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X Y : ClassicalPrestack k}

/-- Sheaves on a prestack with a universal point are complexes. -/
theorem isEquivalence_colourComplex {x : X.obj} [Algebra.Smooth k (X.p.obj x)]
    (hx : ∀ y, Nonempty (Unique (x ⟶ y))) : (colourComplex x).IsEquivalence := by
  let c : StableHomotopy (isStableCategory_qcoh X.deRham) ⥤ sheafColours X.deRham :=
    toSheafColours _
  have : c.IsEquivalence := isEquivalence_toSheafColours _
  have := isEquivalence_chartComplex hx
  exact inferInstanceAs (c.inv ⋙ chartComplex x).IsEquivalence

variable {e : X.toBasedCategory ⥤ᵇ Y.toBasedCategory} {x : X.obj} {y : Y.obj}
  [Algebra.Smooth k (X.p.obj x)] [Algebra.Smooth k (Y.p.obj y)]

/-- Between prestacks with universal points, pullback has a right adjoint, the direct image. -/
theorem exists_rightAdjoint_of_universal (hx : ∀ z, Nonempty (Unique (x ⟶ z)))
    (hy : ∀ z, Nonempty (Unique (y ⟶ z))) (m : y ⟶ e.obj x) (φ : Y.p.obj y ⟶ X.p.obj x)
    [hφ : Y.p.IsHomLift φ m] : ∃ T, Nonempty (colourPullback (deRhamMap e) ⊣ T) ∧
      Nonempty (T ⋙ colourComplex y ≅ colourComplex x ⋙ directImage φ.hom) := by
  have := isEquivalence_colourComplex hx
  have := isEquivalence_colourComplex hy
  let G := (colourComplex x).asEquivalence
  let H := (colourComplex y).asEquivalence
  obtain ⟨i⟩ := nonempty_colourPullback_colourComplex_iso e m (φ := φ)
  exact ⟨(colourComplex x ⋙ directImage φ.hom) ⋙ H.inverse,
    ⟨((H.toAdjunction.comp (directImageAdjunction φ.hom)).comp G.symm.toAdjunction).ofNatIsoLeft
      (Functor.isoWhiskerRight i.symm G.inverse ≪≫ Functor.isoWhiskerLeft _ G.unitIso.symm)⟩,
    ⟨Functor.isoWhiskerLeft (colourComplex x ⋙ directImage φ.hom) H.counitIso⟩⟩

variable (he : SSet.leftFibrations (DerivedGeometry.Prestack.Hom.points (deRhamMap e)))
  (hP : HasPointwisePushforward (deRhamMap e))
  {T : sheafColours X.deRham ⥤ sheafColours Y.deRham} (hT : colourPullback (deRhamMap e) ⊣ T)

include he hP hT

/-- **The complex of a direct image** at a smooth point. -/
theorem nonempty_rightAdjoint_colourComplex_iso (m : y ⟶ e.obj x) (φ : Y.p.obj y ⟶ X.p.obj x)
    [hφ : Y.p.IsHomLift φ m] (hm : ∀ z (h : y ⟶ e.obj z), ∃! χ : x ⟶ z, m ≫ e.map χ = h) :
    Nonempty (T ⋙ colourComplex y ≅ colourComplex x ⋙ directImage φ.hom) := by
  let s : (sliceBase y).obj := (⟨y, 𝟙 y⟩ : (coyoneda.obj (op y)).Elements)
  let t : (sliceTotal e y).obj := (⟨x, m⟩ : (e.toFunctor ⋙ coyoneda.obj (op y)).Elements)
  have : Algebra.Smooth k ((sliceBase y).p.obj s) := inferInstanceAs (Algebra.Smooth k (Y.p.obj y))
  have : Algebra.Smooth k ((sliceTotal e y).p.obj t) :=
    inferInstanceAs (Algebra.Smooth k (X.p.obj x))
  let φ' : (sliceBase y).p.obj s ⟶ (sliceTotal e y).p.obj t := φ
  let m' : s ⟶ (sliceMap e y).obj t := ⟨m, Category.id_comp m⟩
  have : (sliceBase y).p.IsHomLift φ' m' := IsHomLift.of_fac' _ _ _ rfl (e.w_obj x)
    (IsHomLift.fac' Y.p φ m)
  have := quasicategory_dgAlgebra k
  obtain ⟨T₀, ⟨hT₀⟩, ⟨i⟩⟩ := exists_rightAdjoint_of_universal (e := sliceMap e y) (x := t) (y := s)
    (fun z => by
      obtain ⟨χ, hχ, h⟩ := hm z.1 z.2
      exact ⟨⟨⟨⟨χ, hχ⟩⟩, fun f => Subtype.ext (h f.1 f.2)⟩⟩)
    (fun z => ⟨⟨⟨⟨z.2, Category.id_comp _⟩⟩, fun f =>
      Subtype.ext ((Category.id_comp _).symm.trans f.2)⟩⟩) m' φ'
  obtain ⟨j⟩ := nonempty_rightAdjoint_comp_colourPullback_iso he hP
    (isPullback_points_deRhamMap (isPullback_pointsMap_sliceMap e y).flip
      (deRhamMap_sliceMap_comp e y).symm) hT hT₀
  obtain ⟨a⟩ := nonempty_colourPullback_colourComplex_iso
    (elementsProj Y (coyoneda.obj (op y))) (x := s) (y := y) (𝟙 y) (φ := 𝟙 _)
    (hφ := IsHomLift.id rfl)
  obtain ⟨b⟩ := nonempty_colourPullback_colourComplex_iso
    (elementsProj X (e.toFunctor ⋙ coyoneda.obj (op y))) (x := t) (y := x) (𝟙 x) (φ := 𝟙 _)
    (hφ := IsHomLift.id rfl)
  obtain ⟨c⟩ := (isInverseImageAlong_derivedPullback (AlgHom.id k (X.p.obj x))).nonempty_id_iso
  obtain ⟨d⟩ := (isInverseImageAlong_derivedPullback (AlgHom.id k (Y.p.obj y))).nonempty_id_iso
  exact ⟨Functor.isoWhiskerLeft (T ⋙ colourComplex y) d.symm ≪≫ Functor.isoWhiskerLeft T a.symm ≪≫
    Functor.isoWhiskerRight j (colourComplex s) ≪≫ Functor.isoWhiskerLeft (colourPullback _) i ≪≫
      Functor.isoWhiskerRight (b ≪≫ Functor.isoWhiskerLeft (colourComplex x) c) (directImage φ.hom)⟩

end SatakeTheory.MainEquivalence

end
