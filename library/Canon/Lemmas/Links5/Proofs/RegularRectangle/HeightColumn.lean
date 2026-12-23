/-
The derivative in the height of the equation of rectangles in a chart family.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.TriangleRep
import Canon.Lemmas.FloerAnalysis.TRI.RectangleBandChange
import Canon.Lemmas.Published5.RegularRectangle.HeightCutoff

/-!
# The column of the height

In a chart family the equation of the rectangles of nearby heights has a derivative in the height.
At the section of a holomorphic rectangle it is the derivative of the equation in the height, read
in the frame of the fibre derivatives.

## Main results

* `Links5.hasDerivAt_bandExpr`: the derivative of the expression at a point.
* `Links5.heightDerivative_triangleRep`: the derivative of the equation for a section.
* `Links5.fderiv_rectangleEquation_height`: the column.
-/

open Set MeasureTheory HeegaardFloer
open FloerAnalysis hiding triangleStrip
open FarFloer.ContactIndependence FarFloer.Signs
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace Links5

/-- The derivative of the expression for a differentiable family of endomorphisms. -/
theorem hasDerivAt_expr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : ℝ → E →L[ℝ] E}
    {K' L M : E →L[ℝ] E} (hK : HasDerivAt K K' 0) (c : ℝ) {a b s t : E}
    (h0 : a + M (K 0 (L b)) + M (s + K 0 t) = 0) :
    HasDerivAt (fun δ => a + M (K δ (L b)) + (M (s + K δ t) + (δ * c) • M s) + (δ * c) • a)
      (M (((-c) • K 0 + K') (t + L b))) 0 := by
  have h1 : ∀ v : E, HasDerivAt (fun δ => M (K δ v)) (M (K' v)) 0 := fun v =>
    M.hasFDerivAt.comp_hasDerivAt 0 ((hK.clm_apply (hasDerivAt_const 0 v)).congr_deriv (by simp))
  have h2 : ∀ v : E, HasDerivAt (fun δ : ℝ => (δ * c) • v) (c • v) 0 := fun v => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const c).smul_const v
  simp only [map_add] at h0 ⊢
  refine ((((h1 (L b)).const_add a).add (((h1 t).const_add (M s)).add (h2 (M s)))).add
    (h2 a)).congr_deriv ?_
  simp only [add_apply, smul_apply, map_add, map_smul]
  linear_combination (norm := module) c • h0

/-- The derivative of the stored expression in the last parameter. -/
theorem fderiv_bandExpr_height {d : ℕ} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {C : Finset ℝ} {U : Set (P × ℝ)} {ρ R : ℝ} {a : TR.LeadCoeff d (P × ℝ)}
    {b : TR.ZeroCoeff d (P × ℝ)} {u : ℝ → ℝ} (hab : Punctured.IsPuncturedCoeff C U ρ R a b) {c : P}
    (hU : (c, 0) ∈ U) {q : ℝ × ℝ} (hq : q ∈ Punctured.puncturedStrip C) {j : TR.Jet d}
    (hj : j.1 ∈ Metric.ball 0 ρ) {v : Fin d → ℂ}
    (h : HasDerivAt (fun δ => bandExpr u a b q ((c, δ), j)) v 0) :
    fderiv ℝ (bandExpr u a (Punctured.scaledZero C b) q)
        ((c, 0), Punctured.scaleJet (Punctured.scale C q) j) ((0, 1), 0) =
      Punctured.scale C q • v := by
  have h1 : HasDerivAt (fun δ : ℝ => ((c, δ), Punctured.scaleJet (Punctured.scale C q) j))
      (((0 : P), (1 : ℝ)), (0 : TR.Jet d)) 0 :=
    ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _)).prodMk (hasDerivAt_const _ _)
  have h2 := (hasFDerivAt_bandExpr (w := u) hab hq
    (z := ((c, 0), Punctured.scaleJet (Punctured.scale C q) j)) hU hj).1.hasFDerivAt
  have h3 := h2.comp_hasDerivAt (0 : ℝ) h1
  exact h3.unique ((h.const_smul _).congr_of_eventuallyEq
    (.of_forall fun δ => bandExpr_scaleJet q (c, δ) j))

section Point

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {J : ℝ × ℂ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ]
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x} {h : ℝ} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {q : ℝ × ℝ}
  {w a b : Fin d → ℂ} {P : Type} [NormedAddCommGroup P]

/-- **The derivative in the height at a point.**  At a solution of the equation in the chart, the
expression of the rectangles of nearby heights has the derivative of the equation in the height. -/
theorem hasDerivAt_bandExpr (hJ : Published5.IsSmoothOverRectangles (Ioi 0) fun t z => J (t, z))
    (hh : 0 < h) (hq : q ∈ Published5.rectangleStrip h)
    (h0 : a + GLUB.chartA Φ (fun _ => J (h, stripPoint q)) (q, w) b +
      GLUB.chartB Φ (fun _ => J (h, stripPoint q)) (q, w) = 0) :
    HasDerivAt (fun δ : ℝ => bandExpr (deriv (rectangleBandWeight h))
        (rectangleLead h Φ fun _ : P => J) (rectangleZero h Φ fun _ : P => J) q ((0, δ), (w, a, b)))
      ((GLUB.fibreDeriv Φ (q, w)).inverse
        (((-deriv (rectangleBandWeight h) q.2) •
            (show (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) from J (h, stripPoint q) (Φ (q, w))) +
          fderivWithin (F := (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) ℝ
            (fun a : ℝ × ℝ × ℝ => J (a.1, stripPoint a.2) (Φ (q, w)))
            (Published5.rectangleStrips (Ioi 0)) (h, q) (1, 0, rectangleBandWeight h q.2))
          (GLUB.baseDeriv Φ (q, w) (0, 1) + GLUB.fibreDeriv Φ (q, w) b))) 0 := by
  obtain ⟨K, hK⟩ : ∃ K : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ), ∀ δ, K δ =
      J (h + δ, stripPoint (q.1, q.2 + δ * rectangleBandWeight h q.2)) (Φ (q, w)) :=
    ⟨_, fun _ => rfl⟩
  have hK0 : K 0 = J (h, stripPoint q) (Φ (q, w)) := by
    rw [hK, zero_mul, add_zero, add_zero]
  have hd := hJ.hasDerivAt (Ioi_mem_nhds hh) (Φ (q, w)) hq (rectangleBandWeight h q.2)
  rw [← funext hK] at hd
  refine ((hasDerivAt_expr hd (deriv (rectangleBandWeight h) q.2) (L := GLUB.fibreDeriv Φ (q, w))
    (M := (GLUB.fibreDeriv Φ (q, w)).inverse) (a := a) (b := b)
    (s := GLUB.baseDeriv Φ (q, w) (1, 0)) (t := GLUB.baseDeriv Φ (q, w) (0, 1)) ?_).congr_deriv
      ?_).congr_of_eventuallyEq (.of_forall fun δ => ?_)
  · rw [hK0]
    exact h0
  · rw [hK0]
  · simp only [hK, bandExpr, TR.jetExpr, rectangleLead, rectangleZero, rectanglePoint, bandPoint,
      trianglePoint, Orientation.stripPoint_eq_stripMap, GLUB.chartA, GLUB.chartB, GLUB.flatPath]
    exact congrArg₂ _ (congrArg₂ _ rfl (congrArg₂ _ rfl (congrArg _ (congrArg _ (add_zero _))))) rfl

/-- The derivative of the equation in the height for the representative of a section. -/
theorem heightDerivative_triangleRep
    (hJ : Published5.IsSmoothOverRectangles (Ioi 0) fun t z => J (t, z)) (hh : 0 < h)
    (hq : q ∈ openStrip) {f : ℝ × ℝ → Fin d → ℂ} (hf : DifferentiableAt ℝ f q)
    (hΦ : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ (q, f q)) (χ : ℝ → ℝ) :
    Published5.heightDerivative (triangleRep Φ (fun z => J (h, z)) f) (fun t z => J (t, z)) h χ q =
      (triangleWeight (q - (0, h)) * triangleWeight q) • (GLUB.fibreDeriv Φ (q, f q)).inverse
        (((-deriv χ q.2) •
            (show (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) from J (h, stripPoint q) (Φ (q, f q))) +
          fderivWithin (F := (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) ℝ
            (fun a : ℝ × ℝ × ℝ => J (a.1, stripPoint a.2) (Φ (q, f q)))
            (Published5.rectangleStrips (Ioi 0)) (h, q) (1, 0, χ q.2))
          (GLUB.baseDeriv Φ (q, f q) (0, 1) +
            GLUB.fibreDeriv Φ (q, f q) (fderiv ℝ f q (0, 1)))) := by
  have hm : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) (fun p => Φ (p, f p)) q :=
    hΦ.comp q (differentiableAt_id.prodMk hf).mdifferentiableAt
  have hv : fderivWithin ℝ (fun p => extChartAt 𝓘(ℝ, Fin d → ℂ) (Φ (q, f q)) (Φ (p, f p))) strip
      q = GLUB.flatDeriv (fun p => Φ (p, f p)) q := by
    rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (isOpen_openStrip.mem_nhds hq)
      TR.openStrip_subset_strip), GLUB.flatDeriv, hm.mfderiv, ModelWithCorners.range_eq_univ,
      fderivWithin_univ]
    rfl
  rw [Published5.heightDerivative_eq hJ (Ioi_mem_nhds hh) _
    (Published5.mem_rectangleStrip_of_mem_interior hq),
    ← GLUB.mfderiv_chart_section hΦ hf, ← hv]
  rfl

end Point

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {J : RectangleFields S d} {h : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {hC : IsSpaced ({0, h} : Finset ℝ)}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d} {ρ R : ℝ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {U : Set (EuclideanSpace ℝ (Fin 0) × ℝ)}
  {ξ : Punctured.PuncturedSections d hC p}

/-- **The column of the height.**  The derivative in the height of the equation of rectangles in a
chart family is, at the section of a holomorphic rectangle, the class of the derivative of the
equation in the height. -/
theorem fderiv_rectangleEquation_height (hh : 0 < h) (hp : 2 < p) (hp' : p ≠ ⊤) (hV : IsOpen V)
    (hΦ : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞ Φ V)
    (hmem : Published5.rectangleStrip h ×ˢ Metric.ball 0 ρ ⊆ V)
    (hJ : Published5.IsSmoothOverRectangles (Ioi 0) fun t z => J (t, z))
    (hab : Punctured.IsPuncturedCoeff ({0, h} : Finset ℝ) U ρ R
      (rectangleLead h Φ fun _ : EuclideanSpace ℝ (Fin 0) => J)
      (rectangleZero h Φ fun _ : EuclideanSpace ℝ (Fin 0) => J)) (hU : (0, 0) ∈ U)
    (hξ : ∃ r < ρ, ∀ q, ‖Punctured.rep ξ q‖ ≤ r)
    (hf : ContDiffOn ℝ ∞ (Punctured.rep ξ) (Published5.rectangleStrip h))
    (heq : ∀ q ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), fderiv ℝ (Punctured.rep ξ) q (1, 0) +
      GLUB.chartA Φ (fun _ => J (h, stripPoint q)) (q, Punctured.rep ξ q)
        (fderiv ℝ (Punctured.rep ξ) q (0, 1)) +
      GLUB.chartB Φ (fun _ => J (h, stripPoint q)) (q, Punctured.rep ξ q) = 0) :
    fderiv ℝ (rectangleEquation h Φ fun _ : EuclideanSpace ℝ (Fin 0) => J) ((0, 0), ξ) ((0, 1), 0)
      =ᵐ[puncturedMeasure ({0, h} : Finset ℝ)] fun q =>
        (Punctured.scale ({0, h} : Finset ℝ) q / (triangleWeight (q - (0, h)) * triangleWeight q)) •
          Published5.heightDerivative (triangleRep Φ (fun z => J (h, z)) (Punctured.rep ξ))
            (fun t z => J (t, z)) h (rectangleBandWeight h) q := by
  have hsub : openStrip ⊆ Published5.rectangleStrip h := fun q hq =>
    Published5.mem_rectangleStrip_of_mem_interior hq
  filter_upwards [(fderiv_rectangleEquation_ae (J := fun _ : EuclideanSpace ℝ (Fin 0) => J) hp hp'
      hh hab hU hξ).2 (0, 1) 0, Punctured.jet_ae_eq_fderiv ξ ((hf.mono hsub).of_le (by simp)),
    Lp.coeFn_zero (TR.Jet d) p (puncturedMeasure ({0, h} : Finset ℝ)),
    Punctured.ae_mem_interior ({0, h} : Finset ℝ)] with q h1 h2 h3 hq
  rw [Punctured.interior_strip_eq_openStrip] at hq
  obtain ⟨r, hr, hle⟩ := hξ
  have hb := mem_ball_zero_iff.2 ((hle q).trans_lt hr)
  have hqV : (q, Punctured.rep ξ q) ∈ V := hmem ⟨hsub hq, hb⟩
  have hw : triangleWeight (q - (0, h)) * triangleWeight q ≠ 0 := mul_ne_zero
    (triangleWeight_pos fun e => (hsub hq).2 (Or.inr (sub_eq_zero.1 e))).ne'
    (triangleWeight_pos fun e => (hsub hq).2 (Or.inl e)).ne'
  have h4 : ((0 : Punctured.PuncturedSections d hC p) :
    Lp (TR.Jet d) p (puncturedMeasure ({0, h} : Finset ℝ))) q = 0 := h3
  rw [h1, h2, h4, heightDerivative_triangleRep hJ hh hq (((hf.mono hsub).contDiffAt
      (isOpen_openStrip.mem_nhds hq)).differentiableAt (by simp))
    ((hΦ.contMDiffAt (hV.mem_nhds hqV)).mdifferentiableAt (by simp)), smul_smul,
    div_mul_cancel₀ _ hw]
  exact fderiv_bandExpr_height hab hU (Punctured.openStrip_subset_puncturedStrip hq)
    (j := (_, _, _)) hb (hasDerivAt_bandExpr hJ hh (hsub hq) (heq q hq))

end Links5

end
