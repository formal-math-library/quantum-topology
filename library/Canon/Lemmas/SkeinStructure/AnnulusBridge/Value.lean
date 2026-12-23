/-
The element of the skein of a plane region given by a family of bands.
-/
import Canon.Lemmas.SkeinStructure.AnnulusBridge.BandClass
import Canon.Homfly.SkeinPushMap

/-!
# Bands in the skein of a plane region

A family of bands over `F` gives an element of the framed Homfly skein of `F`; relations between
such elements are read off from framed curves which show a picture in an oriented cube.

## Main definitions and results

* `SkeinStructure.BandBridge.bandValue F v z b h`: the element.
* `SkeinStructure.BandBridge.bandValue_eq_mk`: it is the class of any framed curves of its class.
-/

noncomputable section

namespace SkeinStructure.BandBridge

open Homfly

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {R : Type*} [CommRing R] {F : Set ℂ} {v : Rˣ} {z : R} {m n : ℕ}

/-- The element of the skein of an isotopy class of framed curves. -/
def classValue (F : Set ℂ) (v : Rˣ) (z : R)
    (q : Quot (FramedCurves.Isotopic (IsSurfaceTangle F ∅ ∅))) : ClosedSkein F 1 v z :=
  ClosedSkein.proj F 1 v z (Finsupp.single q 1)

/-- The element of the skein of `F` of a family of bands over `F`. -/
def bandValue (F : Set ℂ) (v : Rˣ) (z : R) (b : Fin n → ℝ × ℝ → R3) (h : IsBandsIn F b) :
    ClosedSkein F 1 v z :=
  classValue F v z (bandClass F b h)

/-- Bands of one class give one element. -/
theorem bandValue_congr {b : Fin n → ℝ × ℝ → R3} {b' : Fin m → ℝ × ℝ → R3} {h : IsBandsIn F b}
    {h' : IsBandsIn F b'} (e : bandClass F b h = bandClass F b' h') :
    bandValue F v z b h = bandValue F v z b' h' :=
  congrArg (classValue F v z) e

/-- The element of the bands is the class of any framed curves which give their class. -/
theorem bandValue_eq_mk {b : Fin n → ℝ × ℝ → R3} {h : IsBandsIn F b}
    {γ f : Fin m → ℝ → R3} {hc : IsCurvesIn F γ f} (e : bandClass F b h = curveClass F γ f hc) :
    bandValue F v z b h = ClosedSkein.mk 1 v z ⟨closedCurves γ f, hc.isSurfaceTangle⟩ :=
  congrArg (classValue F v z) e

end SkeinStructure.BandBridge
