/-
The derivative in the height of the equation of a rectangle, at the four ends.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.GluedRepresentatives
import Canon.Lemmas.FloerTheory.RectangleSigns.Rotation.OverTriangle
import Canon.Lemmas.FloerAnalysis.TRI.RectangleVertexParameter
import Canon.Lemmas.Links5.Proofs.RectangleClass
import Canon.Lemmas.Published5.RegularRectangle.HeightCutoff

/-!
# The derivative in the height is a good right-hand side

Near each vertex of the rectangle a family with moved coordinates is a path, read at an abscissa
that depends on the height only through a parameter.  In the coordinates of the end this parameter
is the height's translation times an exponential that tends to zero, so the derivative of the
structures in the height tends to zero there with all derivatives.  The other factors of the
derivative of the equation, the frame and the velocity times the weight, have limits.

## Main definitions

* `Links5.heightStructure`: the structures of the heights near a given one, read on its rectangle.

## Main results

* `Links5.endLimit_deriv_movedPath`: the derivative in the height of a path with such a parameter.
* `Links5.exists_vertexParameter`: a family with moved coordinates at the two middle vertices.
* `Links5.heightDerivative_mem_rectangleTargets`: **the derivative of the equation in the height is
  a good right-hand side.**
-/

open Set Filter HeegaardFloer
open FloerAnalysis hiding rectangleStrip vertexPoint
open HeegaardFloer.PathCoefficients (coefficients)
open FloerAnalysis.Orientation (EndLimit endRegion endLimit_of_convergesAtEnd chartDeriv)
open FarFloer.ContactIndependence (triangleWeight cornerPoint cornerDerivative)
open FarFloer.Signs (IsFramedOn)
open Published5 (rectangleStrip vertexPoint vertexRep heightDerivative rectangleTargets)
open scoped Manifold ContDiff Topology Real Pointwise

noncomputable section

namespace Links5

/-- The derivative at zero in a real parameter of a smooth family is smooth. -/
theorem contDiffWithinAt_deriv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → ℝ → F} {s : Set E} {x : E}
    (hf : ContDiffWithinAt ℝ ∞ (Function.uncurry f) (s ×ˢ univ) (x, 0)) (hx : x ∈ s) :
    ContDiffWithinAt ℝ ∞ (fun y => deriv (f y) 0) s x := by
  have h := ContDiffWithinAt.fderivWithin_apply (m := ∞) (g := fun _ => (0 : ℝ))
    (k := fun _ => (1 : ℝ)) hf contDiffWithinAt_const contDiffWithinAt_const uniqueDiffOn_univ
    le_rfl hx fun _ _ => mem_univ _
  simpa only [fderivWithin_univ, fderiv_apply_one_eq_deriv] using h

/-- Maps conjugate by an invertible map have conjugate derivatives. -/
theorem deriv_conj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {D : E →L[ℝ] E}
    (hD : IsUnit D) {A C : ℝ → E →L[ℝ] E} (h : ∀ τ, D.comp (A τ) = (C τ).comp D) (t : ℝ) :
    D.comp (deriv A t) = (deriv C t).comp D := by
  obtain ⟨u, rfl⟩ := hD
  set e : E ≃L[ℝ] E := ContinuousLinearEquiv.ofUnit u
  have hC : C = e.arrowCongr e ∘ A := funext fun τ => ContinuousLinearMap.ext fun w => by
    have := DFunLike.congr_fun (h τ) (e.symm w)
    exact ((congrArg (C τ) (e.apply_symm_apply w)).symm.trans this.symm)
  rw [hC, ← fderiv_apply_one_eq_deriv, ← fderiv_apply_one_eq_deriv,
    ContinuousLinearEquiv.comp_fderiv]
  refine ContinuousLinearMap.ext fun w => ?_
  exact congrArg (fun x => e (fderiv ℝ A t 1 x)) (e.symm_apply_apply w).symm

section General

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {J : ℝ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {h : ℝ} {χ : ℝ → ℝ} {r : StripRep d X}
  {p : ℝ × ℝ} {z : X}

/-- The structures of height `h + τ`, read on the rectangle of height `h`. -/
def heightStructure (J : ℝ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) (h : ℝ) (χ : ℝ → ℝ)
    (p : ℝ × ℝ) (τ : ℝ) (x : X) :
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x :=
  (1 + τ * deriv χ p.2)⁻¹ • J (h + τ) (stripPoint (p.1, p.2 + τ * χ p.2)) x

/-- Where the cut-off is constant they are those at the moved point. -/
theorem heightStructure_eq {b : ℝ} (h0 : χ p.2 = b) (h1 : deriv χ p.2 = 0) (τ : ℝ) :
    heightStructure J h χ p τ = J (h + τ) (stripPoint (p.1, p.2 + τ * b)) := by
  funext x
  rw [heightStructure, h0, h1, mul_zero, add_zero, inv_one, one_smul]

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- The structures in a chart are conjugate to the structures. -/
theorem chartDeriv_comp_heightStructure (hz : r.map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source)
    (τ : ℝ) :
    (chartDeriv z (r.map p)).comp
        (heightStructure J h χ p τ (r.map p) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) =
      (coefficients (fun _ => heightStructure J h χ p τ) z
        (0, extChartAt 𝓘(ℝ, Fin d → ℂ) z (r.map p))).comp (chartDeriv z (r.map p)) :=
  ContinuousLinearMap.ext fun v =>
    MapChart.coefficients_apply_mfderiv (fun _ => heightStructure J h χ p τ) z 0 hz v

/-- The derivative of the equation in the height through the derivative of the structures in a
chart. -/
theorem heightDerivative_eq_deriv (hr : IsFramedOn r (rectangleStrip h))
    (hp : p ∈ rectangleStrip h) (hz : r.map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source) :
    heightDerivative r J h χ p = (triangleWeight (p - (0, h)) * triangleWeight p) •
      Ring.inverse (r.frameInChart z p) (deriv (fun τ => coefficients
          (fun _ => heightStructure J h χ p τ) z (0, extChartAt 𝓘(ℝ, Fin d → ℂ) z (r.map p))) 0
        (fderivWithin ℝ (fun q => extChartAt 𝓘(ℝ, Fin d → ℂ) z (r.map q)) strip p (0, 1))) := by
  rw [heightDerivative, if_pos hp, FarFloer.Signs.coframe_eq_inverse hr hp hz,
    Orientation.trivializationAt_snd_eq hz, Published5.fderivWithin_chart_map hr
      (Published5.rectangleStrip_mem_nhdsWithin hp) hp hp.1 hz,
    ← Published5.mapVelocity_eq hr (Published5.rectangleStrip_mem_nhdsWithin hp) hp hp.1]
  congr 2
  exact DFunLike.congr_fun (deriv_conj (Orientation.isUnit_chartDeriv hz)
    (fun τ => chartDeriv_comp_heightStructure (J := J) (h := h) (χ := χ) hz τ) 0) _

/-- The derivative of the equation in the height is smooth off the vertices. -/
theorem contDiffOn_heightDerivative {H : Set ℝ} (hr : IsFramedOn r (rectangleStrip h))
    (hJ : Published5.IsSmoothOverRectangles H J) (hH : H ∈ 𝓝 h) (hχ : ContDiff ℝ ∞ χ) :
    ContDiffOn ℝ ∞ (heightDerivative r J h χ) (rectangleStrip h) := by
  intro p hp
  have hz : r.map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map p)).source := mem_extChartAt_source _
  obtain ⟨hf, hev⟩ := FarFloer.Signs.contDiffWithinAt_frameInChart hr hp hz
  obtain ⟨e, he⟩ := Orientation.frameInChart_inverse (hr.1 p hp) hz
  have hi : ContDiffWithinAt ℝ ∞ (fun q => Ring.inverse (r.frameInChart (r.map p) q))
      (rectangleStrip h) p :=
    (he ▸ contDiffAt_ringInverse ℝ e : ContDiffAt ℝ ∞ Ring.inverse
      (r.frameInChart (r.map p) p)).comp_contDiffWithinAt p hf
  have hm := Published5.contDiffWithinAt_chart_map hr hp hz
  have hms := hm.mono_of_mem_nhdsWithin (Published5.rectangleStrip_mem_nhdsWithin hp)
  have hd := ((hms.fderivWithin_right (m := ∞) Orientation.uniqueDiffOn_strip (by simp) hp.1).mono
    (show rectangleStrip h ⊆ strip from sdiff_subset)).clm_apply
      (contDiffWithinAt_const (c := ((0, 1) : ℝ × ℝ)))
  have hJc := contDiffOn_coefficients_family (J := fun a : ℝ × ℝ × ℝ => J a.1 (stripPoint a.2))
    hJ.contMDiffOn_strip (r.map p)
  have hs : ContDiffWithinAt ℝ ∞ (Function.uncurry fun q τ => coefficients
      (fun _ => heightStructure J h χ q τ) (r.map p)
        (0, extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map p) (r.map q))) (rectangleStrip h ×ˢ univ) (p, 0) := by
    have h1 : ContDiffWithinAt ℝ ∞ (fun a : (ℝ × ℝ) × ℝ => (1 + a.2 * deriv χ a.1.2)⁻¹)
        (rectangleStrip h ×ˢ univ) (p, 0) :=
      ((contDiff_const.add (contDiff_snd.mul ((hχ.iterate_deriv 1).comp
        (contDiff_snd.comp contDiff_fst)))).contDiffAt.inv (by simp)).contDiffWithinAt
    set γ : (ℝ × ℝ) × ℝ → ℝ × ℝ × ℝ := fun a => (h + a.2, a.1.1, a.1.2 + a.2 * χ a.1.2) with hγ
    have hγs : ContDiff ℝ ∞ γ := (contDiff_const.add contDiff_snd).prodMk
      ((contDiff_fst.comp contDiff_fst).prodMk ((contDiff_snd.comp contDiff_fst).add
        (contDiff_snd.mul (hχ.comp (contDiff_snd.comp contDiff_fst)))))
    have hγ0 : γ (p, 0) = (h, p) := by simp [hγ]
    have hms' : ContDiffWithinAt ℝ ∞ (fun a : (ℝ × ℝ) × ℝ =>
        extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map p) (r.map a.1)) (rectangleStrip h ×ˢ univ) (p, 0) :=
      ContDiffWithinAt.comp (g := fun q => extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map p) (r.map q))
        (p, (0 : ℝ)) hm contDiffWithinAt_fst fun a ha => ha.1
    have hc : ∀ a : (ℝ × ℝ) × ℝ, coefficients (fun _ => heightStructure J h χ a.1 a.2) (r.map p)
        (0, extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map p) (r.map a.1)) = (1 + a.2 * deriv χ a.1.2)⁻¹ •
          coefficients (fun _ => J (γ a).1 (stripPoint (γ a).2)) (r.map p)
            (0, extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map p) (r.map a.1)) := fun a =>
      ContinuousLinearMap.ext fun v => map_smul (_ : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) _ _
    refine (h1.smul (ContDiffWithinAt.comp_of_preimage_mem_nhdsWithin (p, (0 : ℝ))
      (f := fun a => (γ a, extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map p) (r.map a.1)))
      (hJc _ ⟨hγ0 ▸ ⟨mem_of_mem_nhds hH, hp⟩, mem_extChartAt_target _⟩)
      (hγs.contDiffAt.contDiffWithinAt.prodMk hms') ?_)).congr (fun a _ => hc a) (hc _)
    have hγc := hγs.continuous.continuousWithinAt (s := rectangleStrip h ×ˢ univ) (x := (p, 0))
    have h0 := hp.2
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at h0
    have h2 : (γ (p, 0)).2 ≠ (0, 0) := by rw [hγ0]; exact h0.1
    have h3 : (γ (p, 0)).2 - (0, (γ (p, 0)).1) ≠ 0 := by rw [hγ0]; exact sub_ne_zero.2 h0.2
    filter_upwards [self_mem_nhdsWithin,
      hγc.fst.eventually_mem (hγ0.symm ▸ hH : H ∈ 𝓝 (γ (p, 0)).1), hγc.snd.eventually_ne h2,
      (hγc.snd.sub (continuousWithinAt_const.prodMk hγc.fst)).eventually_ne h3,
      hms'.continuousWithinAt.eventually_mem ((isOpen_extChartAt_target _).mem_nhds
        (mem_extChartAt_target _))] with a ha h1 h2 h3 h4
    exact ⟨⟨h1, ⟨ha.1.1.1, mem_univ _⟩, fun e => e.elim h2 fun e => h3 (sub_eq_zero.2 e)⟩, h4⟩
  have hp' := hp.2
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hp'
  have hw : ContDiffWithinAt ℝ ∞ (fun q : ℝ × ℝ => triangleWeight (q - (0, h)) * triangleWeight q)
      (rectangleStrip h) p :=
    (((FarFloer.Signs.contDiffAt_triangleWeight (sub_ne_zero.2 hp'.2)).comp p
      (f := fun q : ℝ × ℝ => q - (0, h)) (contDiff_id.sub contDiff_const).contDiffAt).mul
        (FarFloer.Signs.contDiffAt_triangleWeight hp'.1)).contDiffWithinAt
  refine (hw.smul (hi.clm_apply ((contDiffWithinAt_deriv hs hp).clm_apply
    hd))).congr_of_eventuallyEq ?_ (heightDerivative_eq_deriv hr hp hz)
  filter_upwards [hev, self_mem_nhdsWithin] with q hq hqs using heightDerivative_eq_deriv hr hqs hq

/-- The exponential of the distance from time zero tends to zero at the ends. -/
theorem endLimit_exp_neg_abs (σ : ℤˣ) :
    EndLimit (fun q : ℝ × ℝ => Real.exp (-(π * |q.2|))) (fun _ => 0) σ := by
  have hc : ∀ c : ℝ, ContDiff ℝ ∞ fun a : ℝ × ℂ =>
      (Complex.exp ((c * a.1 : ℝ) * Complex.I) * a.2).re :=
    fun c => Complex.reCLM.contDiff.comp (((Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul contDiff_fst)).mul contDiff_const).cexp.mul contDiff_snd)
  have key : ∀ a b : ℝ, (Complex.exp ((-a : ℝ) * Complex.I) *
      ((Real.exp b : ℂ) * Complex.exp ((a : ℝ) * Complex.I))).re = Real.exp b := fun a b => by
    rw [mul_left_comm, ← Complex.exp_add]
    simp [-Complex.ofReal_exp]
  rcases Int.units_eq_one_or σ with rfl | rfl
  · refine ((FarFloer.Signs.endLimit_halfPlanePoint.comp isOpen_univ (hc (-π)).contDiffOn
      fun _ _ => mem_univ _).congr (T₀ := 0) fun q _ ht => ?_).congr_limit fun _ _ => by simp
    rw [FarFloer.ContactIndependence.halfPlanePoint_re_im, neg_mul, key,
      abs_of_nonneg (by simpa using ht)]
  · refine ((FarFloer.Signs.endLimit_inv_halfPlanePoint.comp isOpen_univ (hc π).contDiffOn
      fun _ _ => mem_univ _).congr (T₀ := 0) fun q _ ht => ?_).congr_limit fun _ _ => by simp
    have := key (-(π * q.1)) (π * q.2)
    rw [neg_neg] at this
    rw [FarFloer.Signs.inv_halfPlanePoint, this, abs_of_nonpos (by simpa using ht), mul_neg,
      neg_neg]

/-- **The derivative in the height of a path with a small parameter** tends to zero at an end. -/
theorem endLimit_deriv_movedPath (lower : Bool) {Jp : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    (hJp : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) Jp) {s : ℝ → ℝ} (hs : ContDiffAt ℝ ∞ s h)
    {σ : ℤˣ} {f : ℝ × ℝ → Fin d → ℂ}
    (hf : EndLimit f (fun _ => extChartAt 𝓘(ℝ, Fin d → ℂ) z z) σ) :
    EndLimit (fun q => deriv (fun τ => coefficients (movedPath lower Jp
      (s (h + τ) * Real.exp (-(π * |q.2|)))) z (q.1, f q)) 0) (fun _ => 0) σ := by
  set V : Set (ℝ × (ℝ × (Fin d → ℂ))) := {a | s h * a.2.1 ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) ∧
    a.2.2 ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).target}
  have hV : IsOpen V := (isOpen_Ioo.preimage (by fun_prop)).inter
    ((isOpen_extChartAt_target z).preimage (by fun_prop))
  refine (((endLimit_exp_neg_abs σ).prodMk hf).comp (Φ := fun a : ℝ × (ℝ × (Fin d → ℂ)) =>
    deriv (fun τ => coefficients (movedPath lower Jp (s (h + τ) * a.2.1)) z (a.1, a.2.2)) 0) hV
    (fun a ha => contDiffWithinAt_deriv (f := fun (a : ℝ × (ℝ × (Fin d → ℂ))) τ =>
      coefficients (movedPath lower Jp (s (h + τ) * a.2.1)) z (a.1, a.2.2)) ?_ ha)
    fun s' _ => ⟨by norm_num, mem_extChartAt_target z⟩).congr_limit fun s' _ => by simp
  have hg : ContDiffAt ℝ ∞ (fun b : (ℝ × (ℝ × (Fin d → ℂ))) × ℝ =>
      (s (h + b.2) * b.1.2.1, (b.1.1, b.1.2.2))) (a, 0) := by
    have : ContDiffAt ℝ ∞ (fun b : (ℝ × (ℝ × (Fin d → ℂ))) × ℝ => s (h + b.2)) (a, 0) :=
      ContDiffAt.comp (g := s) (f := fun b : (ℝ × (ℝ × (Fin d → ℂ))) × ℝ => h + b.2) (a, 0)
        (by simpa using hs) (by fun_prop)
    exact (this.mul (by fun_prop)).prodMk (by fun_prop)
  have hmem : ∀ᶠ b in 𝓝[(Icc (0 : ℝ) 1 ×ˢ univ ∩ V) ×ˢ univ] (a, (0 : ℝ)),
      (s (h + b.2) * b.1.2.1, (b.1.1, b.1.2.2)) ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) ×ˢ
        (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).target) := by
    have h1 := hg.continuousAt.fst.eventually_mem (s := Ioo (-(1 / 2) : ℝ) (1 / 2))
      (isOpen_Ioo.mem_nhds (by simpa only [add_zero] using ha.2.1))
    filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin] with b hb hb'
    exact ⟨hb, hb'.1.1.1, hb'.1.2.2⟩
  exact ContDiffWithinAt.comp_of_preimage_mem_nhdsWithin (a, (0 : ℝ))
    (f := fun b : (ℝ × (ℝ × (Fin d → ℂ))) × ℝ => (s (h + b.2) * b.1.2.1, (b.1.1, b.1.2.2)))
    (contDiffOn_coefficients_movedPath lower hJp z _ (hmem.self_of_nhdsWithin ⟨ha, mem_univ _⟩))
    hg.contDiffWithinAt hmem

/-- The limits of the map and of the frame at an end of a representative framed there. -/
theorem exists_frameLimits {σ : ℤˣ} {N : ℝ} (hr : IsFramedOn r (endRegion σ N))
    (he : r.HasEnd z σ) :
    ∃ (l : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (R : ℝ), (∀ s ∈ Icc (0 : ℝ) 1, IsUnit (l s)) ∧
      (∀ p ∈ strip, R ≤ ((σ : ℤ) : ℝ) * p.2 →
        r.map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source) ∧
      EndLimit (fun p => extChartAt 𝓘(ℝ, Fin d → ℂ) z (r.map p))
        (fun _ => extChartAt 𝓘(ℝ, Fin d → ℂ) z z) σ ∧ EndLimit (r.frameInChart z) l σ := by
  obtain ⟨l, l', hll, hl, ⟨R, hR⟩, hm, hf, -⟩ := he
  have hmem : ∀ p ∈ endRegion σ (max N R), p ∈ endRegion σ N ∧
      r.map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source := fun p hp => by
    have h : max N R < ((σ : ℤ) : ℝ) * p.2 := hp.2
    simp only [max_lt_iff] at h
    exact ⟨⟨hp.1, h.1⟩, hR p hp.1 h.2.le⟩
  exact ⟨l, R, fun s hs => ⟨⟨l s, l' s, (hll s hs).1, (hll s hs).2⟩, rfl⟩, hR,
    endLimit_of_convergesAtEnd (R := max N R) (fun p hp =>
      (FloerTheory.RectangleSigns.contDiffWithinAt_chart_map_of_isFramedOn hr (hmem p hp).1
        (hmem p hp).2).mono fun q hq => (hmem q hq).1) contDiffOn_const hm,
    endLimit_of_convergesAtEnd (R := max N R) (fun p hp =>
      ((FarFloer.Signs.contDiffWithinAt_frameInChart hr (hmem p hp).1 (hmem p hp).2).1).mono
        fun q hq => (hmem q hq).1) hl hf⟩

/-- **The derivative of the equation in the height at an end** tends to zero when the structures
are there a path with a small parameter. -/
theorem convergesAtEnd_heightDerivative (hr : IsFramedOn r (rectangleStrip h))
    {e : ℝ × ℝ → ℝ × ℝ} {σ : ℤˣ} {T : ℝ} (he : ∀ q ∈ strip, T ≤ ((σ : ℤ) : ℝ) * q.2 →
      e q ∈ rectangleStrip h ∧ r.map (e q) ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source)
    {l : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hl : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (l s))
    (hF : EndLimit (fun q => r.frameInChart z (e q)) l σ)
    (hf : EndLimit (fun q => extChartAt 𝓘(ℝ, Fin d → ℂ) z (r.map (e q)))
      (fun _ => extChartAt 𝓘(ℝ, Fin d → ℂ) z z) σ)
    {v : ℝ → Fin d → ℂ}
    (hv : EndLimit (fun q => (triangleWeight (e q - (0, h)) * triangleWeight (e q)) •
      fderivWithin ℝ (fun q => extChartAt 𝓘(ℝ, Fin d → ℂ) z (r.map q)) strip (e q) (0, 1)) v σ)
    {lower : Bool} {Jp : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    (hJp : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) Jp) {s : ℝ → ℝ} (hs : ContDiffAt ℝ ∞ s h)
    (hpath : ∀ q ∈ strip, T ≤ ((σ : ℤ) : ℝ) * q.2 → ∀ᶠ τ in 𝓝 (0 : ℝ),
      heightStructure J h χ (e q) τ =
        movedPath lower Jp (s (h + τ) * Real.exp (-(π * |q.2|))) q.1) :
    ConvergesAtEnd (heightDerivative r J h χ ∘ e) (fun _ => 0) σ := by
  have h1 := ((hF.inverse hl).prodMk
    ((endLimit_deriv_movedPath lower hJp hs hf).prodMk hv)).comp_contDiff
      (Φ := fun a : ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) ×
        ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) × (Fin d → ℂ) => a.1 (a.2.1 a.2.2))
      (contDiff_fst.clm_apply (contDiff_snd.fst.clm_apply contDiff_snd.snd))
  refine ((h1.congr (T₀ := T) fun q hq ht => ?_).congr_limit fun s _ => ?_).convergesAtEnd
  · have hc : deriv (fun τ => coefficients (fun _ => heightStructure J h χ (e q) τ) z
          (0, extChartAt 𝓘(ℝ, Fin d → ℂ) z (r.map (e q)))) 0 =
        deriv (fun τ => coefficients (movedPath lower Jp (s (h + τ) * Real.exp (-(π * |q.2|)))) z
          (q.1, extChartAt 𝓘(ℝ, Fin d → ℂ) z (r.map (e q)))) 0 :=
      Filter.EventuallyEq.deriv_eq ((hpath q hq ht).mono fun τ hτ => congrArg
        (fun K : ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x =>
          coefficients (fun _ => K) z (0, extChartAt 𝓘(ℝ, Fin d → ℂ) z (r.map (e q)))) hτ)
    rw [Function.comp_apply, heightDerivative_eq_deriv hr (he q hq ht).1 (he q hq ht).2, hc,
      map_smul, map_smul]
  · simp

/-- The weighted derivative in the time has a limit at the ends of the strip. -/
theorem exists_endLimit_weighted {f : ℝ × ℝ → Fin d → ℂ} {l : ℝ → Fin d → ℂ} {σ : ℤˣ}
    (hf : EndLimit f l σ) (h : ℝ) : ∃ v, EndLimit (fun q =>
      (triangleWeight (q - (0, h)) * triangleWeight q) • fderivWithin ℝ f strip q (0, 1)) v σ := by
  have h1 := (FarFloer.Signs.endLimit_triangleWeight (1 * σ)).1.comp_near (σ := σ) (η := 1)
    (EndLimit.const 0 σ) (v := (0, -h)) (Φ := fun q => q - (0, h)) (T₀ := 0)
    (fun s hs => by simpa using hs) fun q hq _ => ⟨by simp [sub_eq_add_neg], by
      simpa [strip] using hq⟩
  exact ⟨_, (h1.prodMk ((FarFloer.Signs.endLimit_triangleWeight σ).1.prodMk
    (hf.fderivWithin_apply (0, 1)))).comp_contDiff
      (Φ := fun a : ℝ × ℝ × (Fin d → ℂ) => (a.1 * a.2.1) • a.2.2) (by fun_prop)⟩

/-- The strip is invariant under translations in time. -/
theorem vadd_strip (c : ℝ) : ((0, c) : ℝ × ℝ) +ᵥ strip = strip := by
  ext p
  simp [mem_vadd_set_iff_neg_vadd_mem, strip]

/-- The weighted derivative in the time has a limit at the middle vertices. -/
theorem exists_endLimit_weighted_vertex (hh : 0 < h) {c : ℝ} (hc : c = 0 ∨ c = h)
    {f : ℝ × ℝ → Fin d → ℂ} {l : ℝ → Fin d → ℂ} {T : ℝ}
    (hd : ∀ q ∈ strip, T ≤ (((-1 : ℤˣ) : ℤ) : ℝ) * q.2 →
      DifferentiableWithinAt ℝ f strip (vertexPoint c q))
    (hf : EndLimit (fun q => f (vertexPoint c q)) l (-1)) : ∃ v, EndLimit (fun q =>
      (triangleWeight (vertexPoint c q - (0, h)) * triangleWeight (vertexPoint c q)) •
        fderivWithin ℝ f strip (vertexPoint c q) (0, 1)) v (-1) := by
  obtain ⟨k, -, hk, -⟩ := FarFloer.Signs.exists_endLimit_cornerFactor
  obtain ⟨b, hb0, hb⟩ : ∃ b : ℝ, b ≠ 0 ∧ ∀ q,
      triangleWeight (vertexPoint c q - (0, h)) * triangleWeight (vertexPoint c q) =
        triangleWeight (cornerPoint q + (0, b)) * triangleWeight (cornerPoint q) := by
    rcases hc with rfl | rfl
    · refine ⟨-h, neg_ne_zero.2 hh.ne', fun q => ?_⟩
      rw [vertexPoint, show ((0 : ℝ), (0 : ℝ)) = 0 from rfl, add_zero, sub_eq_add_neg]
      simp
    · exact ⟨c, hh.ne', fun q => by rw [vertexPoint, add_sub_cancel_right, mul_comm]⟩
  have hw := FarFloer.Signs.endLimit_cornerPoint.comp
    (Φ := fun a : ℝ × (ℝ × ℝ) => triangleWeight (a.2 + (0, b))) (V := {a | a.2 + (0, b) ≠ 0})
    (isOpen_ne_fun (by fun_prop) continuous_const)
    (fun a ha => ((FarFloer.Signs.contDiffAt_triangleWeight ha.2).comp a
      (f := fun a : ℝ × (ℝ × ℝ) => a.2 + (0, b)) (by fun_prop)).contDiffWithinAt)
    fun _ _ => by simp [hb0]
  refine ⟨_, ((hw.prodMk (hk.prodMk ((hf.fderivWithin_apply (1, 0)).prodMk
    (hf.fderivWithin_apply (0, 1))))).comp_contDiff
      (Φ := fun a : ℝ × ℂ × (Fin d → ℂ) × (Fin d → ℂ) =>
        a.1 • (a.2.1.re • a.2.2.2 - a.2.1.im • a.2.2.1)) ?_).congr (T₀ := max T 1)
          fun q hq ht => ?_⟩
  · have h1 : ContDiff ℝ ∞ fun a : ℝ × ℂ × (Fin d → ℂ) × (Fin d → ℂ) => a.2.1.re :=
      Complex.reCLM.contDiff.comp contDiff_snd.fst
    have h2 : ContDiff ℝ ∞ fun a : ℝ × ℂ × (Fin d → ℂ) × (Fin d → ℂ) => a.2.1.im :=
      Complex.imCLM.contDiff.comp contDiff_snd.fst
    fun_prop
  have hq0 : q.2 < 0 := by
    have := (le_max_right T 1).trans ht
    simp at this
    linarith
  have hder : ∀ v : ℝ × ℝ, fderivWithin ℝ (fun q => f (vertexPoint c q)) strip q v =
      ((cornerDerivative q).re * v.1 - (cornerDerivative q).im * v.2) •
          fderivWithin ℝ f strip (vertexPoint c q) (1, 0) +
        ((cornerDerivative q).re * v.2 + (cornerDerivative q).im * v.1) •
          fderivWithin ℝ f strip (vertexPoint c q) (0, 1) := fun v => by
    have h1 := FarFloer.Signs.fderivWithin_comp_cornerPoint (f := fun p => f (p + (0, c))) hq hq0
      (by rw [differentiableWithinAt_comp_add_right, vadd_strip]
          exact hd q hq ((le_max_left T 1).trans ht)) v
    rwa [fderivWithin_comp_add_right, vadd_strip] at h1
  have hm := div_mul_cancel₀ (triangleWeight (cornerPoint q) : ℂ)
    (FarFloer.Signs.cornerDerivative_ne_zero hq0)
  have hre := congrArg Complex.re hm
  have him := congrArg Complex.im hm
  rw [Complex.mul_re, Complex.ofReal_re] at hre
  rw [Complex.mul_im, Complex.ofReal_im] at him
  rw [hb, mul_smul, hder, hder]
  congr 1
  generalize (triangleWeight (cornerPoint q) : ℂ) / cornerDerivative q = m at hre him ⊢
  linear_combination (norm := module) him • fderivWithin ℝ f strip (vertexPoint c q) (1, 0) -
    hre • fderivWithin ℝ f strip (vertexPoint c q) (0, 1)

/-- The representative read at a middle vertex has a frame deep in the end. -/
theorem exists_isFramedOn_vertexRep (hh : 0 < h) (hr : IsFramedOn r (rectangleStrip h)) {c : ℝ}
    (hc : c = 0 ∨ c = h) (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) :
    ∃ N : ℝ, (∀ q ∈ endRegion (-1) N, q.2 < 0 ∧ vertexPoint c q ∈ rectangleStrip h) ∧
      IsFramedOn (vertexRep r K c) (endRegion (-1) N) := by
  obtain ⟨N, -, hN⟩ := Published5.exists_vertexPoint_mem hh
  have hN' : ∀ q ∈ endRegion (-1) N, q.2 < 0 ∧ vertexPoint c q ∈ rectangleStrip h := fun q hq =>
    ⟨(hN q hq).1, hc.elim (fun e => e ▸ (hN q hq).2.1) fun e => e ▸ (hN q hq).2.2⟩
  exact ⟨N, hN', Published5.isFramedOn_vertexRep hr hN'⟩

/-- The derivative of the equation in the height tends to zero at an end of the strip. -/
theorem convergesAtEnd_heightDerivative_strip (hh : 0 < h) (hr : IsFramedOn r (rectangleStrip h))
    {σ : ℤˣ} (he : r.HasEnd z σ) {lower : Bool} {Jp : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    (hJp : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) Jp) {s : ℝ → ℝ} (hs : ContDiffAt ℝ ∞ s h) {T : ℝ}
    (hpath : ∀ q ∈ strip, T ≤ ((σ : ℤ) : ℝ) * q.2 → ∀ᶠ τ in 𝓝 (0 : ℝ),
      heightStructure J h χ q τ =
        movedPath lower Jp (s (h + τ) * Real.exp (-(π * |q.2|))) q.1) :
    ConvergesAtEnd (heightDerivative r J h χ) (fun _ => 0) σ := by
  have hmem : endRegion σ h ⊆ rectangleStrip h := by
    simpa only [abs_of_pos hh] using Published5.endRegion_subset_rectangleStrip (h := h) σ
  obtain ⟨l, R, hl, hR, hf, hF⟩ := exists_frameLimits (N := h)
    ⟨fun p hp => hr.1 p (hmem hp), hr.2.mono (prod_mono hmem Subset.rfl)⟩ he
  obtain ⟨v, hv⟩ := exists_endLimit_weighted hf h
  refine convergesAtEnd_heightDerivative hr (e := id) (T := max T (max R (h + 1)))
    (fun q hq ht => ?_) hl hF hf hv hJp hs fun q hq ht => hpath q hq ((le_max_left _ _).trans ht)
  simp only [max_le_iff] at ht
  exact ⟨hmem ⟨hq, show h < ((σ : ℤ) : ℝ) * q.2 by linarith⟩, hR q hq ht.2.1⟩

/-- The derivative of the equation in the height tends to zero at a middle vertex. -/
theorem convergesAtEnd_heightDerivative_vertex (hh : 0 < h) (hr : IsFramedOn r (rectangleStrip h))
    {c : ℝ} (hc : c = 0 ∨ c = h) {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
    (he : (vertexRep r K c).HasEnd z (-1)) {lower : Bool}
    {Jp : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} (hJp : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) Jp)
    {s : ℝ → ℝ} (hs : ContDiffAt ℝ ∞ s h) {T : ℝ}
    (hpath : ∀ q ∈ strip, T ≤ (((-1 : ℤˣ) : ℤ) : ℝ) * q.2 → ∀ᶠ τ in 𝓝 (0 : ℝ),
      heightStructure J h χ (vertexPoint c q) τ =
        movedPath lower Jp (s (h + τ) * Real.exp (-(π * |q.2|))) q.1) :
    ConvergesAtEnd (heightDerivative r J h χ ∘ vertexPoint c) (fun _ => 0) (-1) := by
  obtain ⟨N, hN, hrN⟩ := exists_isFramedOn_vertexRep hh hr hc K
  obtain ⟨l, R, hl, hR, hf, hF⟩ := exists_frameLimits hrN he
  have hmem : ∀ q ∈ strip, max R (N + 1) ≤ (((-1 : ℤˣ) : ℤ) : ℝ) * q.2 →
      vertexPoint c q ∈ rectangleStrip h ∧
        r.map (vertexPoint c q) ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source := fun q hq ht => by
    rw [max_le_iff] at ht
    exact ⟨(hN q ⟨hq, show N < (((-1 : ℤˣ) : ℤ) : ℝ) * q.2 by linarith⟩).2, hR q hq ht.1⟩
  obtain ⟨v, hv⟩ := exists_endLimit_weighted_vertex hh hc
    (f := fun q => extChartAt 𝓘(ℝ, Fin d → ℂ) z (r.map q)) (fun q hq ht =>
      ((Published5.contDiffWithinAt_chart_map hr (hmem q hq ht).1
        (hmem q hq ht).2).mono_of_mem_nhdsWithin (Published5.rectangleStrip_mem_nhdsWithin
          (hmem q hq ht).1)).differentiableWithinAt (by simp)) hf
  exact convergesAtEnd_heightDerivative hr (T := max T (max R (N + 1)))
    (fun q hq ht => hmem q hq ((le_max_right _ _).trans ht)) hl
    (hF.congr (T₀ := 0) fun q _ _ => by
      rw [Orientation.frameInChart_eq, Orientation.frameInChart_eq]
      rfl) hf hv hJp hs
    fun q hq ht => hpath q hq ((le_max_left _ _).trans ht)

end General

/-- The point of the disk of a point of an end at a middle vertex. -/
theorem stripPoint_vertexPoint {q : ℝ × ℝ} (hq : q ∈ strip) (h0 : q.2 < 0) (c : ℝ) :
    stripPoint (vertexPoint c q) = vertexChart c 0 (q.1 + q.2 * Complex.I) := by
  have hc := (FarFloer.Signs.cornerPoint_mem hq h0).1.1.1
  have h1 := stripMap_add_mul_I c (w := (cornerPoint q).1 + (cornerPoint q).2 * Complex.I)
    (by simpa using hc.1) (by simpa using hc.2)
  rw [vertexChart_zero, discChart, ← Orientation.stripPoint_eq_stripMap,
    ← FarFloer.Signs.stripPoint_eq_of_halfPlanePoint
      (FarFloer.ContactIndependence.add_one_ne_zero h0)
      (FarFloer.ContactIndependence.halfPlanePoint_cornerPoint h0),
    Orientation.stripPoint_eq_stripMap, Orientation.stripPoint_eq_stripMap]
  refine Eq.trans ?_ h1
  congr 1
  simp [vertexPoint]
  ring

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {P : Fin 4 → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
  {σ : Fin 4 → ℝ → ℝ}
  {J : ℝ × ℂ → ∀ q : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) q} {h : ℝ}

/-- **A family with moved coordinates deep at a middle vertex.** Near a positive height it is there
the path of the vertex moved by `σ e^{-π|t|}`. -/
theorem exists_vertexParameter (hJ : IsMovedRectangleFamily V g P σ J) (hh : 0 < h) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ h', |h' - h| ≤ h / 2 → ∀ q ∈ strip, q.2 < -M →
      J (h', stripPoint (vertexPoint 0 q)) =
        movedPath true (P 1) (σ 1 h' * Real.exp (-(π * |q.2|))) q.1 ∧
      J (h', stripPoint (vertexPoint h' q)) =
        movedPath true (P 2) (σ 2 h' * Real.exp (-(π * |q.2|))) q.1 := by
  obtain ⟨ε, hε, hcor⟩ := hJ.corners (h / 2) (3 * h / 2) (half_pos hh)
  obtain ⟨M₁, hM₁⟩ := exists_dist_vertexChart_lt (3 * h / 2) hε
  obtain ⟨M₂, hM₂, hτ⟩ := exists_vertexTime (half_pos hh) 0
  refine ⟨max M₁ M₂, hM₂.trans (le_max_right _ _), fun h' hh' q hq hdeep => ?_⟩
  have hK : h' ∈ Icc (h / 2) (3 * h / 2) :=
    ⟨by linarith [(abs_le.1 hh').1], by linarith [(abs_le.1 hh').2]⟩
  have hpos : 0 < h' := (half_pos hh).trans_le hK.1
  have hd₁ : q.2 < -M₁ := hdeep.trans_le (neg_le_neg (le_max_left _ _))
  have hd₂ : q.2 < -M₂ := hdeep.trans_le (neg_le_neg (le_max_right _ _))
  have h0 : q.2 < 0 := hd₂.trans_le (neg_nonpos.2 hM₂)
  have hre : ((q.1 : ℂ) + q.2 * Complex.I).re ∈ Icc (0 : ℝ) 1 := by simpa using hq.1
  have key : ∀ c, (c = 0 ∨ c = h') → ∀ k, rectangleCorner h' k = (heightPoint c : ℂ) →
      (∀ z, movedAbscissa σ h' k z = vertexCoordinate (σ k h') (Complex.I * stripShift (-c) z)) →
      J (h', stripPoint (vertexPoint c q)) =
        movedPath true (P k) (σ k h' * Real.exp (-(π * |q.2|))) q.1 := by
    intro c hc k hk hkm
    rw [stripPoint_vertexPoint hq h0]
    have hdist := hM₁ c 0 (by
      rcases hc with rfl | rfl
      · rw [abs_zero]; positivity
      · rw [abs_of_pos hpos]; exact hK.2) (by rw [abs_zero]; positivity) _ hre (by simpa using hd₁)
    rw [hcor h' hK k _ (vertexChart_mem_rectangleDomain hpos hc (hτ h' hK.1 0 (by simp)) hq hd₂)
      (by rwa [hk, ← dist_eq_norm]), hkm]
    show P k _ = P k _
    congr 1
    rw [abs_of_neg h0, mul_neg, neg_neg]
    show _ = movedPathAbscissa _ _
    rw [← vertexCoordinate_stripMap _ hq.1, vertexCoordinate, vertexCoordinate,
      halfPlanePoint_vertexChart c 0 hre,
      halfPlanePoint_stripMap (exp_pi_I_mul_add_I_ne_zero hre.1 hre.2)]
    simp
  exact ⟨key 0 (Or.inl rfl) 1 coe_heightPoint_zero.symm fun z => by
      rw [neg_zero, stripShift_zero]; rfl, key h' (Or.inr rfl) 2 rfl fun z => rfl⟩

variable {χ : ℝ → ℝ}

/-- Deep in the two ends of the strip the structures are the paths there. -/
theorem exists_heightStructure_strip (hJ : IsMovedRectangleFamily V g P σ J) (hh : 0 < h)
    (hχ : HasCompactSupport χ) (lower : Bool) : ∃ T : ℝ, ∀ q ∈ strip,
      T ≤ (((bif lower then -1 else 1 : ℤˣ) : ℤ) : ℝ) * q.2 → ∀ᶠ τ in 𝓝 (0 : ℝ),
        heightStructure (fun h z => J (h, z)) h χ q τ =
          movedPath lower (P (bif lower then 0 else 3))
            (σ (bif lower then 0 else 3) (h + τ) * Real.exp (-(π * |q.2|))) q.1 := by
  obtain ⟨η, hη, M, hM, L, H⟩ := hJ.exists_endParameter hh lower
  obtain ⟨R, hR⟩ := hχ.isCompact.isBounded.subset_closedBall 0
  refine ⟨max M R + 1, fun q hq ht => ?_⟩
  have habs : max M R < |q.2| ∧ (bif lower then q.2 < -M else M < q.2) := by
    cases lower
    · simp only [cond_false, Units.val_one, Int.cast_one, one_mul] at ht ⊢
      exact ⟨by linarith [le_abs_self q.2], by linarith [le_max_left M R]⟩
    · simp only [cond_true, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul,
        one_mul] at ht ⊢
      exact ⟨by linarith [neg_le_abs q.2], by linarith [le_max_left M R]⟩
  have hsupp : q.2 ∉ tsupport χ := fun hm => by
    have := hR hm
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at this
    linarith [habs.1, le_max_right M R]
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hη] with τ hτ
  refine (heightStructure_eq (image_eq_zero_of_notMem_tsupport hsupp)
    (Function.notMem_support.1 fun hm => hsupp (support_deriv_subset hm)) τ).trans ?_
  rw [mul_zero, add_zero, ← ((H (h + τ) (by simpa using (mem_ball_zero_iff.1 hτ).le)).2.2 q hq
    habs.2).2, Orientation.stripPoint_eq_stripMap]
  rfl

/-- Deep at the two middle vertices the structures are the paths there. -/
theorem exists_heightStructure_vertex (hJ : IsMovedRectangleFamily V g P σ J) (hh : 0 < h)
    {k : Fin 4} {c b : ℝ} (hk : k = 1 ∧ c = 0 ∧ b = 0 ∨ k = 2 ∧ c = h ∧ b = 1)
    (hχ : χ =ᶠ[𝓝 c] fun _ => b) : ∃ T : ℝ, ∀ q ∈ strip,
      T ≤ (((-1 : ℤˣ) : ℤ) : ℝ) * q.2 → ∀ᶠ τ in 𝓝 (0 : ℝ),
        heightStructure (fun h z => J (h, z)) h χ (vertexPoint c q) τ =
          movedPath true (P k) (σ k (h + τ) * Real.exp (-(π * |q.2|))) q.1 := by
  obtain ⟨M, hM, H⟩ := exists_vertexParameter hJ hh
  obtain ⟨ε, hε, hc⟩ := Metric.eventually_nhds_iff.1 (hχ.and hχ.deriv)
  obtain ⟨T, hT⟩ := FarFloer.Signs.exists_forall_norm_le_of_endLimit
    FarFloer.Signs.endLimit_cornerPoint (half_pos hε)
  refine ⟨max T (M + 1), fun q hq ht => ?_⟩
  have hn := (norm_snd_le _).trans (hT q hq ((le_max_left _ _).trans ht))
  obtain ⟨h0, h1⟩ := @hc (vertexPoint c q).2 (by
    rw [dist_eq_norm]
    simp only [vertexPoint, Prod.snd_add, add_sub_cancel_right]
    linarith)
  have hM' : q.2 < -M := by
    have := (le_max_right T _).trans ht
    simp at this
    linarith
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) (half_pos hh)] with τ hτ
  refine (heightStructure_eq h0 (h1.trans (deriv_const _ _)) τ).trans ?_
  rw [show ((vertexPoint c q).1, (vertexPoint c q).2 + τ * b) = vertexPoint (c + τ * b) q from
    Prod.ext (by simp [vertexPoint]) (by simp [vertexPoint, add_assoc])]
  have hτ' := H (h + τ) (by simpa using mem_closedBall_zero_iff.1 hτ) q hq hM'
  rcases hk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · rw [mul_zero, add_zero]
    exact hτ'.1
  · rw [mul_one]
    exact hτ'.2

variable {Tα Tβ Tγ Tδ : Set (SymmetricProductSpace S d)} {x y v w : SymmetricProductSpace S d}
  {u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}

/-- A family with moved coordinates is smooth over the rectangles of all heights. -/
theorem isSmoothOverRectangles_of_moved (hJ : IsMovedRectangleFamily V g P σ J) :
    Published5.IsSmoothOverRectangles (Ioi 0) fun h z => J (h, z) := by
  refine hJ.smooth.mono (prod_mono (fun a ha => ⟨ha.1, mem_closedBall_zero_iff.2 ha.2.1, ?_⟩)
    Subset.rfl)
  rw [rectangleCorners, coe_heightPoint_zero, ← fourthVertex_eq]
  exact ha.2.2

/-- **The derivative of the equation in the height is a good right-hand side.** -/
theorem heightDerivative_mem_rectangleTargets (hJ : IsMovedRectangleFamily V g P σ J)
    (hP : ∀ k, IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (P k)) (hh : 0 < h)
    {r : StripRep d (SymmetricProductSpace S d)}
    (hr : Published5.IsRectangleFrame r (fun z => J (h, z)) h Tα Tβ Tγ Tδ x y v w u)
    (hχ : Published5.IsVertexCutoff h χ) :
    heightDerivative r (fun h z => J (h, z)) h χ ∈ rectangleTargets d h := by
  obtain ⟨hχs, hχc, hχ0, hχ1⟩ := hχ
  have hfr := hr.isFramedOn
  have hs : ∀ k, ContDiffAt ℝ ∞ (σ k) h := fun k =>
    (hJ.shift_smooth k).contDiffAt (Ioi_mem_nhds hh)
  obtain ⟨T₀, hT₀⟩ := exists_heightStructure_strip hJ hh hχc true
  obtain ⟨T₁, hT₁⟩ := exists_heightStructure_vertex hJ hh (Or.inl ⟨rfl, rfl, rfl⟩) hχ0
  obtain ⟨T₂, hT₂⟩ := exists_heightStructure_vertex hJ hh (Or.inr ⟨rfl, rfl, rfl⟩) hχ1
  obtain ⟨T₃, hT₃⟩ := exists_heightStructure_strip hJ hh hχc false
  exact ⟨fun p hp => if_neg hp, contDiffOn_heightDerivative hfr (isSmoothOverRectangles_of_moved hJ)
      (Ioi_mem_nhds hh) hχs,
    convergesAtEnd_heightDerivative_strip hh hfr hr.hasEnd.1 (hP 0) (hs 0) hT₀,
    convergesAtEnd_heightDerivative_strip hh hfr hr.hasEnd.2.2.2 (hP 3) (hs 3) hT₃,
    convergesAtEnd_heightDerivative_vertex hh hfr (Or.inl rfl) hr.hasEnd.2.1 (hP 1) (hs 1) hT₁,
    convergesAtEnd_heightDerivative_vertex hh hfr (Or.inr rfl) hr.hasEnd.2.2.1 (hP 2) (hs 2) hT₂⟩

end Links5
