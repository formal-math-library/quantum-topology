/-
Curves near a stable curve are model curves of a normalised cover.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Charts.RecognitionBase
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Recognition.Main

/-!
# Recognising the curves near a stable curve

The curves nearly within a stable curve in the coordinates of a normalised cover with many poles
carry functions near the cover, so they are model curves of small parameters, by maps near the
given ones off small discs at the marks.  The classes of the model curves of small parameters
therefore fill a neighbourhood of the class of the curve.

## Main results

* `StableMappingClass.Moduli.CoverDiscs.Normalises.eventually_recognised`
* `StableMappingClass.Moduli.CoverDiscs.Normalises.exists_recognition`
* `StableMappingClass.Moduli.CoverDiscs.Normalises.mk_curve_mem_nhds`
-/

open Set Function Metric Filter Topology Module

noncomputable section

namespace StableMappingClass.Moduli.CoverDiscs

variable {g n : ℕ} {C : StableNodalCurve g n} {F : CoverDiscs C} {f : C.carrier → ℂ}
  {P : Finset C.carrier} {r : ℂ} (hF : F.Normalises f P r) (hf0 : ∀ p ∈ P, f p = 0)
  (hmany : ∀ x, 2 * finrank ℂ (RiemannSurface.holomorphicOneForms C.carrier) + 1 + 2 * C.nodes ≤
    ((P : Set C.carrier) ∩ connectedComponent x).ncard)
include hF hf0 hmany

section

variable {O : Set (C.carrier × C.carrier)} (hO : IsOpen O) (hdiag : ∀ x, (x, x) ∈ O)
  {U : Set (Param F.crit C.nodes n)} (hU : U ∈ 𝓝 0) {η : ℝ} (hη : 0 < η)
include hO hdiag hU hη

/-- **Curves approximating the curve are eventually recognised** as model curves, with a function
with poles at the images of those of the cover, by maps near the given ones. -/
theorem Normalises.eventually_recognised {α : Type*} {l : Filter α}
    {D : α → StableNodalCurve g n} {h : ∀ a, C.carrier → (D a).carrier}
    (H : IsApproximation C F.siteCoord l D h) :
    ∀ᶠ a in l, ∃ w ∈ U, ∃ (hw : ‖w‖ < 1 / 8)
      (e : RiemannSurface.Biholomorph (F.curve w ⟨f, P, r, hF⟩ hw).carrier (D a).carrier),
      IsNodalIso (F.curve w ⟨f, P, r, hF⟩ hw) (D a) e ∧
      (∃ G ∈ polarFunctions (D a).node (fun p : P => h a p),
        ∀ x, G (e.toEquiv x) = F.coverFun f r w hw x) ∧
      ∀ x : F.core, (∀ i, (x : C.carrier) ∉ F.openDisc (.inr i) η) →
        ∃ y, ((x : C.carrier), y) ∈ O ∧ h a y = e.toEquiv (F.ofCore w hw x) := by
  have := C.compactSpace
  obtain ⟨G, hG, hconv⟩ := hF.exists_polarFunction_tendsto hf0 hmany H
  obtain ⟨hz, ρ, ε, hρ, hε, hD⟩ := H
  have hlim : IsCurveLimit l C.node (fun a => (D a).node) h (range F.siteCentre) := by
    rw [F.siteCentre_eq_specialPoint]
    exact isCurveLimit_of_isNearlyWithinBy hz hρ hε hD
  rw [← F.siteCentre_eq_specialPoint] at hconv
  filter_upwards [hF.eventually_exists_nodalIso hf0 hρ hD hlim isPoleFamily_comp hG hconv hO
    hdiag hU hη] with a ha
  obtain ⟨w, hw, hw', e, he, hGe, hy⟩ := ha
  exact ⟨w, hw, hw', e, he, ⟨G a, hG a, hGe⟩, hy⟩

/-- **Recognition by a threshold**: for some radius and bound every curve nearly within is
recognised. -/
theorem Normalises.exists_recognition :
    ∃ ρ ∈ Ioo (0 : ℝ) 1, ∃ ε > (0 : ℝ), ∀ (D : StableNodalCurve g n)
      (h : C.carrier → D.carrier), IsNearlyWithinBy F.siteCoord ρ ε D h →
      ∃ w ∈ U, ∃ (hw : ‖w‖ < 1 / 8)
        (e : RiemannSurface.Biholomorph (F.curve w ⟨f, P, r, hF⟩ hw).carrier D.carrier),
        IsNodalIso (F.curve w ⟨f, P, r, hF⟩ hw) D e ∧
        (∃ G ∈ polarFunctions D.node (fun p : P => h p),
          ∀ x, G (e.toEquiv x) = F.coverFun f r w hw x) ∧
        ∀ x : F.core, (∀ i, (x : C.carrier) ∉ F.openDisc (.inr i) η) →
          ∃ y, ((x : C.carrier), y) ∈ O ∧ h y = e.toEquiv (F.ofCore w hw x) :=
  exists_threshold F.isCoordinateSystem_specialPoint fun _ _ H =>
    hF.eventually_recognised hf0 hmany hO hdiag hU hη H

end

/-- **The model curves of small parameters fill a neighbourhood** of the class of the curve. -/
theorem Normalises.mk_curve_mem_nhds {U : Set (Param F.crit C.nodes n)} (hU : U ∈ 𝓝 0) :
    {x | ∃ w ∈ U, ∃ hw : ‖w‖ < 1 / 8,
      StableNodalCurve.Moduli.mk (F.curve w ⟨f, P, r, hF⟩ hw) = x} ∈
        𝓝 (StableNodalCurve.Moduli.mk C) := by
  obtain ⟨ρ, hρ, ε, hε, hrec⟩ :=
    hF.exists_recognition hf0 hmany isOpen_univ (fun _ => mem_univ _) hU one_pos
  refine mem_nhds_mk_of_isNearlyWithin F.isCoordinateSystem_specialPoint hρ.1 hρ.2.le hε
    fun D hD => ?_
  obtain ⟨h, hh⟩ := hD
  obtain ⟨w, hwU, hw, e, he, -⟩ := hrec D h hh
  exact ⟨w, hwU, hw, mk_eq_mk_iff.2 ⟨e, he⟩⟩

end StableMappingClass.Moduli.CoverDiscs
