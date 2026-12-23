import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.FreeAtlas
import Canon.Lemmas.MainEquivalence.LineImages.Proofs.TowerCharts
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.ImageComplexes
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.ShiftedSheaves

/-!
# Direct images of inverse images along affine spaces

At smooth points functors of sheaves are functors of modules over the operators.  So over an affine
scheme the direct image of an inverse image along an affine space is a shift.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_towerImage_pullback_iso`
-/

noncomputable section

universe u

open CategoryTheory LanglandsSpectral SatakeTheory.CoarseFunctor.Joint
open DerivedGeometry (ClassicalPrestack differentialOperators)
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (isStableCategory_qcoh)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X Y : ClassicalPrestack k}
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

section Complexes

variable {x : X.obj} {y : Y.obj} [Algebra.Smooth k (X.p.obj x)] [Algebra.Smooth k (Y.p.obj y)]

/-- Direct images at smooth points, as complexes of sheaves. -/
theorem IsDirectImageAt.nonempty_colourComplex_iso
    {T : sheafColours Y.deRham ⥤ sheafColours X.deRham} {φ : X.p.obj x →ₐ[k] Y.p.obj y} {d : ℤ}
    (h : IsDirectImageAt T x y φ d) :
    Nonempty (T ⋙ colourComplex x ≅ colourComplex y ⋙ directImage φ ⋙ shiftFunctor _ d) := by
  obtain ⟨G, ⟨i⟩, ⟨j⟩⟩ := h
  let L : StableHomotopy (isStableCategory_qcoh Y.deRham) ⥤ sheafColours Y.deRham :=
    toSheafColours _
  let L' : StableHomotopy (isStableCategory_qcoh X.deRham) ⥤ sheafColours X.deRham :=
    toSheafColours _
  have : L.IsEquivalence := isEquivalence_toSheafColours _
  have : L'.IsEquivalence := isEquivalence_toSheafColours _
  obtain ⟨l⟩ := Functor.nonempty_square_inv (L := L) (L' := L') i
  exact ⟨Functor.isoWhiskerRight l (chartComplex x) ≪≫ Functor.isoWhiskerLeft _ j⟩

end Complexes

/-- **Direct images of inverse images along affine spaces** over an affine scheme are shifts. -/
theorem nonempty_towerImage_pullback_iso {x : X.obj} [Algebra.Smooth k (X.p.obj x)]
    (hx : ∀ y, Nonempty (Unique (x ⟶ y))) (d : ℕ) :
    Nonempty (colourPullback (deRhamMap (affineTowerProj X d)) ⋙ towerImage X d ≅
      colourShift X.deRham (2 * d)) := by
  obtain ⟨z, f, φ, hz, hφ, hb, h⟩ := exists_isDirectImageAt_towerImage x d
  obtain ⟨_, _⟩ := hb.full_faithful_derivedPullback
  obtain ⟨i⟩ := h.nonempty_colourComplex_iso
  obtain ⟨j⟩ := nonempty_colourPullback_colourComplex_iso (affineTowerProj X d) f (φ := φ)
  obtain ⟨l⟩ := nonempty_colourShift_complex x (2 * d)
  have := isEquivalence_colourComplex hx
  exact ⟨Functor.fullyFaithfulCancelRight (colourComplex x)
    (Functor.isoWhiskerLeft (colourPullback (deRhamMap (affineTowerProj X d))) i ≪≫
      Functor.isoWhiskerRight j (directImage φ.hom ⋙ shiftFunctor _ (2 * d : ℤ)) ≪≫
        Functor.isoWhiskerLeft (colourComplex x) (Functor.isoWhiskerRight
          (asIso (directImageAdjunction φ.hom).unit).symm (shiftFunctor _ (2 * d : ℤ))) ≪≫ l.symm)⟩

end SatakeTheory.MainEquivalence

end
