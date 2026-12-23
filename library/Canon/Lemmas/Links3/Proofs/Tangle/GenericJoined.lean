/-
Isotopies of plane diagrams that keep track of parametrisations, and isotopies of plane diagrams.
-/
import Canon.Lemmas.Tangle.CarrierInvariance
import Canon.Lemmas.Tangle.LocalChange
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Isotopies of plane diagrams

An isotopy of plane diagrams compares the images of two tangles; the proofs also use a version that
compares them as parametrised curves.  Two tangles in one box have isotopic diagrams exactly when
the first is joined in the second sense to a tangle with the image of the second.

## Main results

* `Published3.Links.diagramIsotopic_iff_exists_genericJoined`: the two relations.
* `Published3.Links.diagramIsotopic_of_genericJoined`: the parametrised relation is finer.
-/

open Set TangleB

namespace Published3.Links

variable {k l : ℕ} {T T' : TangleB k l}

/-- Tangles that are joined through tangles in generic position, with their parametrisations, have
isotopic plane diagrams. -/
theorem diagramIsotopic_of_genericJoined (h : GenericJoined T T') : DiagramIsotopic T T' := by
  obtain ⟨F, hF, hE, hg, h0, h1⟩ := h
  have hρ : ∀ u, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  refine ⟨h0.width_eq.trans ((hF.width_eq 0 1).trans h1.width_eq),
    h0.height_eq.trans ((hF.height_eq 0 1).trans h1.height_eq),
    fun u => F (Real.smoothTransition u), hF.comp Real.smoothTransition.contDiff, hE.comp _,
    fun u => hg _ (hρ u), ?_⟩
  simp only [Real.smoothTransition.zero, Real.smoothTransition.one]
  exact ⟨h0.width_eq.symm, h0.height_eq.symm, h0.carrier_eq.symm, h1.carrier_eq⟩

/-- **Isotopies of plane diagrams.**  Two tangles have isotopic plane diagrams exactly when the
first is joined, through tangles in generic position and with its parametrisation, to a tangle in
the box of the second that has the same image as the second. -/
theorem diagramIsotopic_iff_exists_genericJoined :
    DiagramIsotopic T T' ↔ ∃ D : TangleB k l, D.width = T'.width ∧ D.height = T'.height ∧
      D.carrier = T'.carrier ∧ GenericJoined T D := by
  constructor
  · rintro ⟨hw, hh, F, hF, hE, hg, hw0, hh0, hc0, hc1⟩
    obtain ⟨s, r, hre⟩ := exists_isReparam_reverse_of_carrier_eq hw0.symm hh0.symm hc0.symm
    obtain ⟨s', r', h'⟩ := hre.exists_reverse s r
    rw [reverse_reverse] at h'
    exact ⟨(F 1).reverse s' r', (hF.width_eq 1 0).trans (hw0.trans hw),
      (hF.height_eq 1 0).trans (hh0.trans hh), (carrier_reverse _ _ _).trans hc1,
      fun u => (F u).reverse s' r', hF.reverse s' r', hE.reverse s' r',
      fun u _ => hasGenericProjection_reverse s' r' (hg u), h', IsReparam.refl _⟩
  · rintro ⟨D, hw, hh, hc, h⟩
    obtain ⟨hw', hh', F, hF, hE, hg, hw0, hh0, hc0, hc1⟩ := diagramIsotopic_of_genericJoined h
    exact ⟨hw'.trans hw, hh'.trans hh, F, hF, hE, hg, hw0, hh0, hc0, hc1.trans hc⟩

end Published3.Links
