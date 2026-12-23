/-
The almost complex structures along a rectangle, read in its frame.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.NeckLaw.SettledEnds
import Canon.Lemmas.Links5.Proofs.RegularRectangle.ChartFrame
import Canon.Lemmas.Links5.Proofs.RegularRectangle.HeightEnds
import Canon.Lemmas.Links5.Proofs.TurnedRectangle.Limits

/-!
# The structures along a rectangle in its frame

Read in a frame the structures of a smooth family are smooth on the rectangle, and when the family
is a path of structures near each vertex they have limits at the four ends.

## Main results

* `Links5.contDiffOn_frameStructure`: the structures are smooth.
* `Links5.exists_endLimit_frameStructure`: **the limits** at the four ends.
-/

open Set HeegaardFloer
open FloerAnalysis hiding rectangleStrip
open HeegaardFloer.PathCoefficients (coefficients)
open FloerAnalysis.Orientation (EndLimit endRegion)
open FarFloer.ContactIndependence (frameStructure)
open FarFloer.Signs (IsFramedOn)
open Published5 (rectangleStrip vertexPoint vertexRep IsRectangleFrame IsSmoothOverRectangles)
open scoped Manifold ContDiff

noncomputable section

namespace Links5

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {r : StripRep d X} {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {h : ℝ} {p : ℝ × ℝ} {z : X}

/-- The structures in the frame are their coefficients in a chart, conjugated by the frame read
there. -/
theorem frameStructure_eq_coefficients {S : Set (ℝ × ℝ)} (hr : IsFramedOn r S) (hp : p ∈ S)
    (hz : r.map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source) :
    frameStructure r K p = Ring.inverse (r.frameInChart z p) *
      coefficients (fun _ => K (stripPoint p)) z (0, extChartAt 𝓘(ℝ, Fin d → ℂ) z (r.map p)) *
        r.frameInChart z p := by
  have hu := Orientation.frameInChart_inverse (hr.1 p hp) hz
  suffices h : r.frameInChart z p * frameStructure r K p =
      coefficients (fun _ => K (stripPoint p)) z (0, extChartAt 𝓘(ℝ, Fin d → ℂ) z (r.map p)) *
        r.frameInChart z p by
    rw [mul_assoc, ← h, ← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]
  refine ContinuousLinearMap.ext fun v => ?_
  have h1 := hr.frame_coframe hp (K (stripPoint p) (r.map p) (r.frame p v))
  refine (congrArg (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (extChartAt 𝓘(ℝ, Fin d → ℂ) z)
    (r.map p)) h1).trans ?_
  exact MapChart.coefficients_apply_mfderiv (fun _ => K (stripPoint p)) z 0 hz (r.frame p v)

variable {H : Set ℝ} {J : ℝ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}

/-- The structures at the points of a rectangle are smooth in a chart. -/
theorem contDiffWithinAt_coefficients (hJ : IsSmoothOverRectangles H J) (hH : h ∈ H)
    (hr : IsFramedOn r (rectangleStrip h)) (hp : p ∈ rectangleStrip h)
    (hz : r.map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source) :
    ContDiffWithinAt ℝ ∞ (fun q => coefficients (fun _ => J h (stripPoint q)) z
      (0, extChartAt 𝓘(ℝ, Fin d → ℂ) z (r.map q))) (rectangleStrip h) p := by
  refine ContDiffWithinAt.comp_of_preimage_mem_nhdsWithin p
    (f := fun q => ((h, q), extChartAt 𝓘(ℝ, Fin d → ℂ) z (r.map q)))
    (contDiffOn_coefficients_family (J := fun a : ℝ × ℝ × ℝ => J a.1 (stripPoint a.2))
      hJ.contMDiffOn_strip z _ ⟨⟨hH, hp⟩, (extChartAt 𝓘(ℝ, Fin d → ℂ) z).map_source hz⟩)
    ((contDiffWithinAt_const.prodMk contDiffWithinAt_id).prodMk
      (Published5.contDiffWithinAt_chart_map hr hp hz)) ?_
  filter_upwards [(FarFloer.Signs.contDiffWithinAt_frameInChart hr hp hz).2, self_mem_nhdsWithin]
    with q hq hqs
  exact ⟨⟨hH, hqs⟩, (extChartAt 𝓘(ℝ, Fin d → ℂ) z).map_source hq⟩

/-- **The structures in the frame are smooth.** -/
theorem contDiffOn_frameStructure (hJ : IsSmoothOverRectangles H J) (hH : h ∈ H)
    (hr : IsFramedOn r (rectangleStrip h)) :
    ContDiffOn ℝ ∞ (frameStructure r (J h)) (rectangleStrip h) := by
  intro p hp
  have hz : r.map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map p)).source := mem_extChartAt_source _
  obtain ⟨hf, hev⟩ := FarFloer.Signs.contDiffWithinAt_frameInChart hr hp hz
  obtain ⟨e, he⟩ := Orientation.frameInChart_inverse (hr.1 p hp) hz
  have hi : ContDiffWithinAt ℝ ∞ (fun q => Ring.inverse (r.frameInChart (r.map p) q))
      (rectangleStrip h) p :=
    (he ▸ contDiffAt_ringInverse ℝ e : ContDiffAt ℝ ∞ Ring.inverse
      (r.frameInChart (r.map p) p)).comp_contDiffWithinAt p hf
  refine ((hi.mul (contDiffWithinAt_coefficients hJ hH hr hp hz)).mul hf).congr_of_eventuallyEq ?_
    (frameStructure_eq_coefficients hr hp hz)
  filter_upwards [hev, self_mem_nhdsWithin] with q hq hqs
  exact frameStructure_eq_coefficients hr hqs hq

/-- **A limit of the structures in the frame**, in coordinates in which the frame has an end and
the family is a path of structures. -/
theorem exists_endLimit_frameStructure_comp {e : ℝ × ℝ → ℝ × ℝ} {σ : ℤˣ} {N : ℝ}
    {r' : StripRep d X} (hr : IsFramedOn r (rectangleStrip h)) (hK : SettlesAt K e σ)
    (he : ∀ q ∈ endRegion σ N, e q ∈ rectangleStrip h) (hr' : IsFramedOn r' (endRegion σ N))
    (hz : r'.HasEnd z σ) (hm : r'.map = r.map ∘ e) (hf : r'.frame = r.frame ∘ e) :
    ∃ a, EndLimit (frameStructure r K ∘ e) a σ := by
  obtain ⟨l, R, hl, hR, hmap, hF⟩ := exists_frameLimits hr' hz
  obtain ⟨J, a, T, hJ, ha, hT⟩ := hK
  have hm' : ∀ q, r'.map q = r.map (e q) := congrFun hm
  have hF' : ∀ q, r'.frameInChart z q = r.frameInChart z (e q) := fun q => by
    rw [Orientation.frameInChart_eq, Orientation.frameInChart_eq, hm, hf]
    rfl
  simp only [hm'] at hmap hR
  refine ⟨_, (FloerTheory.RectangleSigns.endLimit_family_chart (r := r) (e := e) hJ ha
    (fun q hq ht => ⟨(hT q hq ht).1, (hT q hq ht).2.2⟩) hmap hF hl).congr
      (T₀ := max R (N + 1)) fun q hq ht => ?_⟩
  rw [hF']
  exact frameStructure_eq_coefficients hr (he q ⟨hq, show N < _ by
    linarith [(le_max_right _ _).trans ht]⟩) (hR q hq ((le_max_left _ _).trans ht))

/-- **The limits of the structures in the frame** at the four ends. -/
theorem exists_endLimit_frameStructure {Tα Tβ Tγ Tδ : Set X} {x y v w : X}
    {u : C(Metric.closedBall (0 : ℂ) 1, X)} (hh : 0 < h)
    (hr : IsRectangleFrame r K h Tα Tβ Tγ Tδ x y v w u) (hK : SettlesAtEnds K h) (j : Fin 4) :
    ∃ a, EndLimit (frameStructure r K ∘ endPoint h j) a (-1) := by
  have hfr := hr.isFramedOn
  obtain ⟨e₁, e₂, e₃, e₄⟩ := hr.hasEnd
  have hstrip : ∀ {σ : ℤˣ} {z : X}, SettlesAt K id σ → r.HasEnd z σ →
      ∃ a, EndLimit (frameStructure r K) a σ := fun {σ z} hs hz =>
    have hmem := Published5.endRegion_subset_rectangleStrip (h := h) σ
    exists_endLimit_frameStructure_comp (e := id) (N := |h|) hfr hs (fun q hq => hmem hq)
      ⟨fun p hp => hfr.1 p (hmem hp), hfr.2.mono (prod_mono hmem Subset.rfl)⟩ hz rfl rfl
  have hvertex : ∀ {c : ℝ} {z : X}, c = 0 ∨ c = h → (vertexRep r K c).HasEnd z (-1) →
      ∃ a, EndLimit (frameStructure r K ∘ puncturePoint c) a (-1) := fun {c z} hc hz => by
    obtain ⟨N, hN, hN'⟩ := exists_isFramedOn_vertexRep hh hfr hc K
    rw [← vertexPoint_eq_puncturePoint]
    exact exists_endLimit_frameStructure_comp hfr (hK.2.2 c (by simpa using hc))
      (fun q hq => (hN q hq).2) hN' hz rfl rfl
  fin_cases j
  · exact hstrip hK.1 e₁
  · exact hvertex (Or.inl rfl) e₂
  · exact hvertex (Or.inr rfl) e₃
  · obtain ⟨a, ha⟩ := hstrip hK.2.1 e₄
    exact ⟨_, endLimit_comp_turn ha⟩

end Links5

end
