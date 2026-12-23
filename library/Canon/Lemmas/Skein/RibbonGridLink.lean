/-
The covering of the thickened torus by space, and framed links as tangles without ends.
-/
import Canon.Lemmas.Skein.TorusFrameCover
import Canon.Lemmas.Skein.VerticalTangle
import Canon.Skein.Algebra

/-!
# Links in the thickened torus and tangles without ends

Space covers the thickened torus `S¹ × S¹ × ℝ`, with the integer vectors of height zero as deck
transformations.  A framed link in a thickened surface is a stated tangle without ends.

## Main definitions

* `Skein.RibbonGrid.torusCover`: the covering of the thickened torus.
* `Skein.RibbonCurl.ofLink`: a framed link as a tangle without ends.

## Main results

* `Skein.RibbonGrid.isLatticeCover_torusCover`, `Skein.RibbonGrid.preserves_torusCover`: the
  covering is a smooth immersion whose fibres are the cosets of the lattice, and it preserves the
  orientation.
* `Skein.RibbonCurl.class_ofLink_eq`: isotopic links give the same class of tangles.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

namespace RibbonGrid

/-! ### The thickened torus -/

/-- The covering of the thickened torus by `ℝ³` in the standard frame: the point `p` goes to the
point with angles `2π p 0` and `2π p 1` at height `p 2`. -/
def torusCover : EuclideanSpace ℝ (Fin 3) → (Circle × Circle) × ℝ :=
  frameCover (((1 : ℤ) : ℝ), ((0 : ℤ) : ℝ)) (((0 : ℤ) : ℝ), ((1 : ℤ) : ℝ))

/-- The standard covering of the thickened torus is a smooth immersion whose fibres are the
cosets of the lattice `ℤ² × 0`. -/
theorem isLatticeCover_torusCover :
    IsLatticeCover (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) torusCover gridLattice :=
  isLatticeCover_frameCover_int (by norm_num)

/-- The standard covering of the thickened torus preserves orientation. -/
theorem preserves_torusCover :
    (Manifold.Orientation.euclidean 3).Preserves (thickenedOrientation Surface.torusOrientation)
      torusCover :=
  preserves_frameCover_int (by norm_num)

/-- The standard covering of the thickened torus, in terms of the exponential map of the
circle. -/
theorem torusCover_apply (q : EuclideanSpace ℝ (Fin 3)) :
    torusCover q =
      ((Circle.exp (2 * Real.pi * q 0), Circle.exp (2 * Real.pi * q 1)), q 2) := by
  rw [torusCover, frameCover_apply]
  simp

end RibbonGrid

/-! ## The upright curl of the thickened plane -/

namespace RibbonCurl

section Link

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

variable (X : Set S) (L : Type*)

/-- A framed link of the thickened surface `S × ℝ`, seen as a stated boundary tangle without
ends. -/
def ofLink (K : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) : StatedTangle I X L :=
  ⟨((K : Set (S × ℝ)), fun _ => ∅), by
    obtain ⟨n, b, hb, hK⟩ := K.exists_bands
    have hK' : (K : Set (S × ℝ)) = bandSet b := hK
    exact ⟨n, 0, b, fun j => j.elim0, fun j => j.elim0, isTangleParam_of_isBandFamily hb _,
      hK'.trans (bandSystemSet_fin_zero_right _ _).symm,
      funext fun l => (bandEnds_fin_zero _ _ l).symm⟩⟩

/-- Framed links joined by an isotopy of bands give isotopic tangles. -/
theorem isotopic_ofLink_of_bandIsotopic {K K' : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    (h : K.BandIsotopic K') : (ofLink X L K).IsotopicB (ofLink X L K') := by
  obtain ⟨n, F, hF, hfam, h0, h1⟩ := h
  refine ⟨n, 0, F, fun _ j => j.elim0, fun j => j.elim0, ⟨hF, fun j => j.elim0⟩,
    fun u hu => isTangleParam_of_isBandFamily (hfam u hu) _, ?_, ?_⟩
  · refine Prod.ext ?_ (funext fun l => (bandEnds_fin_zero _ _ l).symm)
    exact h0.trans (bandSystemSet_fin_zero_right _ _).symm
  · refine Prod.ext ?_ (funext fun l => (bandEnds_fin_zero _ _ l).symm)
    exact h1.trans (bandSystemSet_fin_zero_right _ _).symm

/-- Isotopic framed links give the same isotopy class of tangles. -/
theorem class_ofLink_eq {K K' : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)} (h : K.IsotopicB K') :
    (Quot.mk _ (ofLink X L K) : StatedTangle.Class I X L) = Quot.mk _ (ofLink X L K') := by
  induction h with
  | rel K K' h => exact Quot.sound (isotopic_ofLink_of_bandIsotopic X L h)
  | refl K => rfl
  | symm K K' _ ih => exact ih.symm
  | trans K K' K'' _ _ ih ih' => exact ih.trans ih'

end Link

end RibbonCurl

end Skein
