import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.TwistedDirectImage
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.OpenCover
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.SmoothFibresPush
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.ImageComplexes
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.AdditiveSheaves

/-!
# Coefficients and maps from inverse images

Inverse images of sheaves along a map with smooth fibres have a right adjoint, whose complexes at
smooth points are direct images.  So if the coefficients at a point see the maps from a sheaf, then
the coefficients at the universal point over it see the maps from its inverse image.

## Main results

* `SatakeTheory.MainEquivalence.exists_rightAdjoint_of_hasSmoothFibres`
* `SatakeTheory.MainEquivalence.comp_eq_zero_of_hasSmoothFibres`
-/

noncomputable section

universe u

open CategoryTheory LanglandsSpectral SatakeTheory.CoarseFunctor
open DerivedGeometry (ClassicalPrestack differentialOperators quasicategory_dgAlgebra)
open DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (HasPointwisePushforward isStableCategory_qcoh)
open SatakeTheory.CoarseFunctor.Joint

namespace SatakeTheory.MainEquivalence

attribute [local instance] additiveColours

variable {k : Type u} [Field k] [CharZero k] {W V : ClassicalPrestack k}
  {θ : W.toBasedCategory ⥤ᵇ V.toBasedCategory} (hθ : SSet.leftFibrations (pointsMap θ))
  (h : HasSmoothFibres θ)

include hθ h

/-- Inverse images of sheaves along maps with smooth fibres have a right adjoint. -/
theorem exists_rightAdjoint_of_hasSmoothFibres [SSet.Quasicategory (DerivedGeometry.DGAlgebra k)] :
    HasPointwisePushforward (deRhamMap θ) ∧ ∃ T, Nonempty (colourPullback (deRhamMap θ) ⊣ T) := by
  have h₁ := DerivedGeometry.Prestack.leftFibrations_dgPointsMap _
    (leftFibrations_points_deRhamMap _ hθ)
  have h₂ := hasCompactUnits_of_hasSmoothFibres hθ h
  refine ⟨(exists_pushforward_of_hasCompactUnits _ h₁ h₂).1, ?_⟩
  obtain ⟨R, ⟨a⟩, -⟩ := exists_rightAdjoint_of_hasCompactUnits _ h₁ h₂
  have := isEquivalence_toSheafColours W.deRham
  have := isEquivalence_toSheafColours V.deRham
  let A := (toSheafColours W.deRham).asEquivalence
  let B := (toSheafColours V.deRham).asEquivalence
  exact ⟨_, ⟨(B.symm.toAdjunction.comp (a.comp A.toAdjunction)).ofNatIsoLeft
    (Functor.isoWhiskerLeft B.inverse (toSheafColoursIso (deRhamMap θ)) ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight B.counitIso _ ≪≫
        Functor.leftUnitor _)⟩⟩

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))] {x : W.obj} {y : V.obj}
  [Algebra.Smooth k (W.p.obj x)] [Algebra.Smooth k (V.p.obj y)] (m : y ⟶ θ.obj x)
  (φ : V.p.obj y ⟶ W.p.obj x) [hφ : V.p.IsHomLift φ m]
  (hm : ∀ z (h : y ⟶ θ.obj z), ∃! χ : x ⟶ z, m ≫ θ.map χ = h)

include hm

/-- **Coefficients see the maps from an inverse image** if coefficients see those from the sheaf. -/
theorem comp_eq_zero_of_hasSmoothFibres {S₀ S : CommAlgCat.{u} k} [Algebra.Smooth k S₀]
    [Algebra.Smooth k S] {f₀ : S₀ ⟶ V.p.obj y} {g : S₀ ⟶ S} {f : S ⟶ W.p.obj x}
    (hf : f₀ ≫ φ = g ≫ f) {ψ : V.p.obj y} {Y : sheafColours V.deRham}
    (hY : ∀ {N N' : sheafColours V.deRham} (a : Y ⟶ N) (r : N ⟶ N'),
      (colourCoefficient y f₀ ψ).map r = 0 → a ≫ r = 0)
    {N N' : sheafColours W.deRham} (a : (colourPullback (deRhamMap θ)).obj Y ⟶ N) (r : N ⟶ N')
    (hr : (colourCoefficient x f (φ.hom ψ)).map r = 0) : a ≫ r = 0 := by
  have := quasicategory_dgAlgebra k
  obtain ⟨hP, T, ⟨adj⟩⟩ := exists_rightAdjoint_of_hasSmoothFibres hθ h
  obtain ⟨i⟩ := nonempty_rightAdjoint_colourComplex_iso (leftFibrations_points_deRhamMap _ hθ) hP
    adj m φ hm
  obtain ⟨j⟩ := nonempty_exponentialTwist_directImage φ.hom ψ
  let c : directImage (φ.hom.comp f₀.hom) ≅ directImage (f.hom.comp g.hom) :=
    eqToIso (congrArg directImage (congrArg CommAlgCat.Hom.hom hf))
  let e : T ⋙ colourCoefficient y f₀ ψ ≅ colourCoefficient x f (φ.hom ψ) ⋙ directImage g.hom :=
    Functor.isoWhiskerRight i (exponentialTwist ψ ⋙ directImage f₀.hom) ≪≫
      Functor.isoWhiskerLeft (colourComplex x) (Functor.isoWhiskerRight j.symm (directImage _) ≪≫
        Functor.isoWhiskerLeft (exponentialTwist (φ.hom ψ)) ((directImageComp f₀.hom φ.hom).symm ≪≫
          c ≪≫ directImageComp g.hom f.hom))
  have h₁ : (colourCoefficient y f₀ ψ).map (T.map r) = 0 := by
    have h := e.hom.naturality r
    rw [Functor.comp_map, Functor.comp_map, hr, Functor.map_zero, Limits.comp_zero] at h
    exact (cancel_mono (e.hom.app N')).1 (h.trans Limits.zero_comp.symm)
  have h₂ := hY (adj.homEquiv _ _ a) (T.map r) h₁
  rw [← adj.homEquiv_naturality_right] at h₂
  have := additive_colourPullback (deRhamMap θ)
  have h₃ : a ≫ r = (adj.homEquiv _ _).symm 0 := (Equiv.eq_symm_apply _).2 h₂
  rw [h₃, adj.homEquiv_counit, Functor.map_zero, Limits.zero_comp]

end SatakeTheory.MainEquivalence
