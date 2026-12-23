/-
The derivative of the equation of rectangles in the height and its cut-off.
-/
import Canon.Lemmas.FloerAnalysis.Naturality.TransverseCrossing
import Canon.Lemmas.FloerAnalysis.REG.MapChart
import Canon.Lemmas.FloerAnalysis.Stab.ScaledPath
import Canon.Lemmas.FloerAnalysis.TR.PathFamily
import Canon.Lemmas.FloerAnalysis.TRI.FamilyCoefficients
import Canon.Lemmas.FloerAnalysis.TRI.RectangleOfStrip
import Canon.Lemmas.Published5.RegularRectangle.Frames

/-!
# The cut-off of the height

The height of a rectangle is varied with a cut-off of the time.  For two cut-offs the derivatives of
the equation in the height differ by a value of the linearised operator: at the difference of the
cut-offs times the velocity of the rectangle.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer FloerAnalysis
open FarFloer.ContactIndependence FarFloer.Signs

noncomputable section

namespace Published5

variable {d : ℕ} {h : ℝ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {H : Set ℝ} {J : ℝ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}

/-- At a fixed point of the manifold a smooth family is a smooth function of the height and of the
point of the strip. -/
theorem IsSmoothOverRectangles.contDiffOn_apply (hJ : IsSmoothOverRectangles H J) (x : X) :
    ContDiffOn (F := (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) ℝ ∞
      (fun a : ℝ × ℝ × ℝ => J a.1 (stripPoint a.2) x) (rectangleStrips H) := by
  have h1 := (contDiffOn_coefficients_family
    (J := fun a : ℝ × ℝ × ℝ => J a.1 (stripPoint a.2)) hJ.contMDiffOn_strip x).comp
    (f := fun a => (a, extChartAt 𝓘(ℝ, Fin d → ℂ) x x)) (contDiffOn_id.prodMk contDiffOn_const)
    fun a ha => ⟨ha, mem_extChartAt_target x⟩
  exact h1.congr fun a _ =>
    (PathCoefficients.coefficients_self (fun _ => J a.1 (stripPoint a.2)) 0 x).symm

/-- The derivative of a smooth family in the height, while the point moves with the speed `c`. -/
theorem IsSmoothOverRectangles.hasDerivAt (hJ : IsSmoothOverRectangles H J) (hH : H ∈ 𝓝 h) (x : X)
    {p : ℝ × ℝ} (hp : p ∈ rectangleStrip h) (c : ℝ) :
    HasDerivAt (F := (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
      (fun τ => J (h + τ) (stripPoint (p.1, p.2 + τ * c)) x)
      (fderivWithin (F := (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) ℝ
        (fun a : ℝ × ℝ × ℝ => J a.1 (stripPoint a.2) x) (rectangleStrips H) (h, p) (1, 0, c))
      0 := by
  set γ : ℝ → ℝ × ℝ × ℝ := fun τ => (h + τ, p.1, p.2 + τ * c) with hγ
  have hγ' : HasDerivAt γ (1, 0, c) 0 :=
    ((hasDerivAt_id (0 : ℝ)).const_add h).prodMk ((hasDerivAt_const _ _).prodMk (by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const c).const_add p.2))
  have hγ0 : γ 0 = (h, p) := by simp [hγ]
  have hc : ContinuousAt γ 0 := hγ'.continuousAt
  have hmem : γ ⁻¹' rectangleStrips H ∈ 𝓝 0 := by
    have h1 : ∀ᶠ τ in 𝓝 (0 : ℝ), (γ τ).1 ∈ H :=
      hc.fst.eventually_mem (by rw [hγ0]; exact hH)
    have h2 : ∀ᶠ τ in 𝓝 (0 : ℝ), (γ τ).2 ≠ (0, 0) :=
      hc.snd.eventually_ne (by rw [hγ0]; exact fun e => hp.2 (Or.inl e))
    have h3 : ∀ᶠ τ in 𝓝 (0 : ℝ), (γ τ).2 - (0, (γ τ).1) ≠ 0 :=
      (hc.snd.sub (continuousAt_const.prodMk hc.fst)).eventually_ne (by
        show (γ 0).2 - (0, (γ 0).1) ≠ 0
        rw [hγ0]
        exact fun e => hp.2 (Or.inr (sub_eq_zero.1 e)))
    filter_upwards [h1, h2, h3] with τ h1 h2 h3
    exact ⟨h1, ⟨hp.1.1, mem_univ _⟩, fun e => e.elim h2 fun e => h3 (sub_eq_zero.2 e)⟩
  have hd := ((hJ.contDiffOn_apply x).differentiableOn (by simp) (h, p)
    ⟨mem_of_mem_nhds hH, hp⟩).hasFDerivWithinAt
  rw [← hγ0] at hd ⊢
  exact (hd.comp_hasDerivWithinAt (0 : ℝ) hγ'.hasDerivWithinAt fun τ hτ => hτ).hasDerivAt hmem

/-- The value of the derivative of the equation in the height. -/
theorem heightDerivative_eq (hJ : IsSmoothOverRectangles H J) (hH : H ∈ 𝓝 h) (r : StripRep d X)
    {p : ℝ × ℝ} (hp : p ∈ rectangleStrip h) (χ : ℝ → ℝ) :
    heightDerivative r J h χ p = (triangleWeight (p - (0, h)) * triangleWeight p) • r.coframe p
      (((-deriv χ p.2) • (show (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) from J h (stripPoint p) (r.map p)) +
        fderivWithin (F := (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) ℝ
          (fun a : ℝ × ℝ × ℝ => J a.1 (stripPoint a.2) (r.map p)) (rectangleStrips H) (h, p)
          (1, 0, χ p.2))
        (fderivWithin ℝ (fun p' => extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map p) (r.map p')) strip p
          (0, 1))) := by
  have h1 : HasDerivAt (fun τ : ℝ => (1 + τ * deriv χ p.2)⁻¹) (-deriv χ p.2) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (deriv χ p.2)).const_add 1).fun_inv (by simp)
  have h2 := h1.smul (hJ.hasDerivAt hH (r.map p) hp (χ p.2))
  rw [heightDerivative, if_pos hp]
  refine congrArg (fun L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) => (triangleWeight (p - (0, h)) *
    triangleWeight p) • r.coframe p (L _)) (h2.deriv.trans ?_)
  simp only [zero_mul, add_zero, inv_one, one_smul, Prod.mk.eta]
  exact add_comm (G := (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) _ _

/-! ### The velocity -/

variable {r : StripRep d X} {S : Set (ℝ × ℝ)}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The velocity `∂u/∂t` of the map of a representative, in the chart at each point. -/
def mapVelocity (r : StripRep d X) (p : ℝ × ℝ) : Fin d → ℂ :=
  fderivWithin ℝ (fun q => extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map p) (r.map q)) strip p (0, 1)

/-- The map of a frame is smooth. -/
theorem contMDiffOn_map (hr : IsFramedOn r S) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ r.map S := fun p hp => by
  have h2 : ContMDiffWithinAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞
      (fun a : (ℝ × ℝ) × (Fin d → ℂ) => r.map a.1) (S ×ˢ univ) (p, 0) :=
    (Bundle.contMDiff_proj (TangentSpace 𝓘(ℝ, Fin d → ℂ))).contMDiffAt.comp_contMDiffWithinAt
      (p, 0) (hr.2 (p, 0) ⟨hp, mem_univ _⟩)
  exact h2.comp (f := fun q => (q, (0 : Fin d → ℂ))) p
    (contDiffWithinAt_id.prodMk contDiffWithinAt_const).contMDiffWithinAt
    fun q hq => ⟨hq, mem_univ _⟩

/-- The derivative of the map read in a chart is the one of the chart at that of the map. -/
theorem fderivWithin_chart_map (hr : IsFramedOn r S) {p : ℝ × ℝ} (hS : S ∈ 𝓝[strip] p) (hp : p ∈ S)
    (hps : p ∈ strip) {z : X} (hz : r.map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source) (w : ℝ × ℝ) :
    fderivWithin ℝ (fun q => extChartAt 𝓘(ℝ, Fin d → ℂ) z (r.map q)) strip p w =
      (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (extChartAt 𝓘(ℝ, Fin d → ℂ) z) (r.map p) :
        (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
        (mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) r.map strip p w) := by
  have : IsManifold 𝓘(ℝ, Fin d → ℂ) 1 X := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  rw [← mfderivWithin_eq_fderivWithin]
  exact DFunLike.congr_fun (mfderiv_comp_mfderivWithin p
    (mdifferentiableAt_extChartAt (by rwa [← extChartAt_source 𝓘(ℝ, Fin d → ℂ)]))
    (((contMDiffOn_map hr p hp).mdifferentiableWithinAt (by simp)).mono_of_mem_nhdsWithin hS)
    (Orientation.uniqueDiffOn_strip p hps).uniqueMDiffWithinAt) w

/-- The velocity is the derivative of the map. -/
theorem mapVelocity_eq (hr : IsFramedOn r S) {p : ℝ × ℝ} (hS : S ∈ 𝓝[strip] p) (hp : p ∈ S)
    (hps : p ∈ strip) :
    mapVelocity r p = mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) r.map strip p (0, 1) := by
  rw [mapVelocity, fderivWithin_chart_map hr hS hp hps (mem_extChartAt_source _),
    mfderiv_extChartAt_self]
  rfl

/-- The map of a frame is smooth in charts. -/
theorem contDiffWithinAt_chart_map (hr : IsFramedOn r S) {p : ℝ × ℝ} (hp : p ∈ S) {z : X}
    (hz : r.map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source) :
    ContDiffWithinAt ℝ ∞ (fun q => extChartAt 𝓘(ℝ, Fin d → ℂ) z (r.map q)) S p :=
  contMDiffWithinAt_iff_contDiffWithinAt.1 (ContMDiffAt.comp_contMDiffWithinAt
    (g := extChartAt 𝓘(ℝ, Fin d → ℂ) z) p
    (contMDiffAt_extChartAt' (by rwa [← extChartAt_source 𝓘(ℝ, Fin d → ℂ)]))
    (contMDiffOn_map hr p hp))

/-- **The velocity read in the frame is smooth.** -/
theorem contDiffOn_coframe_mapVelocity (hr : IsFramedOn r S) (hS : ∀ p ∈ S, p ∈ strip ∧
    S ∈ 𝓝[strip] p) : ContDiffOn ℝ ∞ (fun p => r.coframe p (mapVelocity r p)) S := by
  intro p hp
  set z := r.map p with hz
  have hzs : r.map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source := mem_extChartAt_source z
  obtain ⟨hfic, hev⟩ := contDiffWithinAt_frameInChart hr hp hzs
  obtain ⟨u, hu⟩ := Orientation.frameInChart_inverse (hr.1 p hp) hzs
  have hi : ContDiffWithinAt ℝ ∞ (fun q => Ring.inverse (r.frameInChart z q)) S p :=
    (hu ▸ contDiffAt_ringInverse ℝ u : ContDiffAt ℝ ∞ Ring.inverse (r.frameInChart z p))
      |>.comp_contDiffWithinAt p hfic
  have hd : ContDiffWithinAt ℝ ∞ (fun q => fderivWithin ℝ
      (fun q => extChartAt 𝓘(ℝ, Fin d → ℂ) z (r.map q)) strip q (0, 1)) S p :=
    ((((contDiffWithinAt_chart_map hr hp hzs).mono_of_mem_nhdsWithin (hS p hp).2).fderivWithin_right
      Orientation.uniqueDiffOn_strip (by simp) (hS p hp).1).clm_apply
        contDiffWithinAt_const).mono fun q hq => (hS q hq).1
  have key : ∀ q ∈ S, r.map q ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source →
      r.coframe q (mapVelocity r q) = Ring.inverse (r.frameInChart z q) (fderivWithin ℝ
        (fun q => extChartAt 𝓘(ℝ, Fin d → ℂ) z (r.map q)) strip q (0, 1)) := fun q hq hqs => by
    rw [coframe_eq_inverse hr hq hqs, Orientation.trivializationAt_snd_eq hqs]
    rw [mapVelocity_eq hr (hS q hq).2 hq (hS q hq).1,
      fderivWithin_chart_map hr (hS q hq).2 hq (hS q hq).1 hqs]
  refine (hi.clm_apply hd).congr_of_eventuallyEq ?_ (key p hp hzs)
  filter_upwards [hev, self_mem_nhdsWithin] with q hq hqs
  exact key q hqs hq

/-- Where an edge lies in a subset of the manifold the velocity is a tangent vector of it. -/
theorem mapVelocity_mem_tangentVectors (hr : IsFramedOn r S) {T : Set X} {a t ε : ℝ} (hε : 0 < ε)
    (ha : a ∈ Icc (0 : ℝ) 1) (hS : S ∈ 𝓝[strip] (a, t))
    (h : ∀ t', |t' - t| ≤ ε → (a, t') ∈ S ∧ r.map (a, t') ∈ T) :
    mapVelocity r (a, t) ∈ tangentVectors T (r.map (a, t)) := by
  set γ : ℝ → ℝ × ℝ := fun τ => (a, t + ε * Real.sin (ε⁻¹ * τ)) with hγ
  have hγs : ContDiff ℝ ∞ γ := contDiff_const.prodMk (contDiff_const.add
    (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))))
  have hγm : ∀ τ, γ τ ∈ S ∧ r.map (γ τ) ∈ T := fun τ => h _ (by
    rw [add_sub_cancel_left, abs_mul, abs_of_pos hε]
    exact mul_le_of_le_one_right hε.le (Real.abs_sin_le_one _))
  have hγ0 : γ 0 = (a, t) := by simp [hγ]
  have hγ' : HasFDerivAt γ ((ContinuousLinearMap.toSpanSingleton ℝ ((0 : ℝ), (1 : ℝ)))) 0 := by
    have h1 := ((Real.hasDerivAt_sin (ε⁻¹ * 0)).comp (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).const_mul ε⁻¹)).const_mul ε
    have h2 : HasDerivAt γ (0, 1) 0 := (hasDerivAt_const _ _).prodMk (by
      simpa [Function.comp_def, hε.ne'] using h1.const_add t)
    exact h2.hasFDerivAt
  refine ⟨fun τ => r.map (γ τ), ?_, ?_, congrArg r.map hγ0, ?_⟩
  · exact (contMDiffOn_map hr).comp_contMDiff hγs.contMDiff fun τ => (hγm τ).1
  · rintro _ ⟨τ, rfl⟩
    exact (hγm τ).2
  · have hf : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) r.map strip (γ 0) := by
      rw [hγ0]
      exact ((contMDiffOn_map hr _ (hγ0 ▸ (hγm 0).1)).mdifferentiableWithinAt
        (by simp)).mono_of_mem_nhdsWithin hS
    have h1 := mfderivWithin_comp (s := univ) (0 : ℝ) hf
      hγ'.differentiableAt.mdifferentiableAt.mdifferentiableWithinAt
      (fun τ _ => (⟨ha, mem_univ _⟩ : γ τ ∈ strip)) (uniqueMDiffWithinAt_univ _)
    rw [mfderivWithin_univ, mfderivWithin_univ, mfderiv_eq_fderiv, hγ'.fderiv] at h1
    have key : ∀ q, q = (a, t) →
        (show Fin d → ℂ from mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) r.map strip q
          ((1 : ℝ) • ((0 : ℝ), (1 : ℝ)))) = mapVelocity r (a, t) := by
      rintro _ rfl
      rw [mapVelocity_eq hr hS (hγ0 ▸ (hγm 0).1) ⟨ha, mem_univ _⟩, one_smul]
    exact (DFunLike.congr_fun h1 (1 : ℝ)).trans (key _ hγ0)

variable {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {Tα Tβ Tγ Tδ : Set X} {x y v w : X}
  {u : C(Metric.closedBall (0 : ℂ) 1, X)}

/-- The edges of the rectangle lie in the four subsets. -/
theorem IsRectangleFrame.map_mem (hr : IsRectangleFrame r K h Tα Tβ Tγ Tδ x y v w u)
    (hu : IsWhitneyRectangle h Tα Tβ Tγ Tδ x y v w u) (t : ℝ) : r.map (1, t) ∈ Tα ∧
      (t < 0 → r.map (0, t) ∈ Tβ) ∧ (0 < t → t < h → r.map (0, t) ∈ Tγ) ∧
      (h < t → r.map (0, t) ∈ Tδ) := by
  obtain ⟨hh, -, ha, hb⟩ := hu
  have him : ∀ t : ℝ, (stripPoint (0, t)).im = Real.tanh (Real.pi * t) := fun t => by
    rw [Orientation.stripPoint_eq_stripMap, ← im_stripMap_mul_I]
    simp
  have hmono : ∀ a b : ℝ, a ≤ b → Real.tanh (Real.pi * a) ≤ Real.tanh (Real.pi * b) :=
    fun a b hab => strictMono_tanh.monotone (mul_le_mul_of_nonneg_left hab Real.pi_pos.le)
  have h0 : ‖stripPoint (0, t)‖ = 1 ∧ (stripPoint (0, t)).re ≤ 0 := by
    rw [Orientation.stripPoint_eq_stripMap]
    exact ⟨norm_stripMap_of_re_eq_zero (by simp), (re_stripMap_neg_of_re_eq_zero (by simp)).le⟩
  have h1 : ‖stripPoint (1, t)‖ = 1 ∧ 0 ≤ (stripPoint (1, t)).re := by
    rw [Orientation.stripPoint_eq_stripMap]
    exact ⟨norm_stripMap_of_re_eq_one (by simp), (re_stripMap_pos_of_re_eq_one (by simp)).le⟩
  have hext : ∀ q (hq : ‖stripPoint q‖ = 1), diskExtension u (stripPoint q) =
      u ⟨stripPoint q, by simp [hq]⟩ := fun q hq => by
    rw [diskExtension, dif_pos (by simp [hq])]
  have hmap : t ≠ 0 → t ≠ h → r.map (0, t) = u ⟨stripPoint (0, t), by simp [h0.1]⟩ :=
    fun e e' => (hr.map_eq _ ⟨⟨left_mem_Icc.2 zero_le_one, mem_univ _⟩, by
      rintro (e'' | e'') <;> simp at e'' <;> contradiction⟩).trans (hext _ h0.1)
  have hb' := hb ⟨stripPoint (0, t), by simp [h0.1]⟩ h0.1 h0.2
  refine ⟨?_, fun ht => ?_, fun ht ht' => ?_, fun ht => ?_⟩
  · rw [hr.map_eq _ ⟨⟨right_mem_Icc.2 zero_le_one, mem_univ _⟩, by
      rintro (e | e) <;> simp [Prod.ext_iff] at e⟩, hext _ h1.1]
    exact ha _ h1.1 h1.2
  · rw [hmap ht.ne (by linarith)]
    exact hb'.1 (by simpa [him] using hmono t 0 ht.le)
  · rw [hmap ht.ne' ht'.ne]
    exact hb'.2.1 (by simpa [him] using hmono 0 t ht.le) (by
      simpa [fourthVertex, him] using hmono t h ht'.le)
  · rw [hmap (hh.trans ht).ne' ht.ne']
    exact hb'.2.2 (by simpa [fourthVertex, him] using hmono h t ht.le)

/-- On the edges the velocity is real in the frame. -/
theorem IsRectangleFrame.coframe_mapVelocity_mem (hr : IsRectangleFrame r K h Tα Tβ Tγ Tδ x y v w u)
    (hu : IsWhitneyRectangle h Tα Tβ Tγ Tδ x y v w u) {p : ℝ × ℝ} (hp : p ∈ rectangleStrip h)
    (he : p.1 = 0 ∨ p.1 = 1) : r.coframe p (mapVelocity r p) ∈ realVectors d := by
  have key : ∀ (a t : ℝ) (T : Set X) (l m : ℝ), (a, t) ∈ rectangleStrip h → t ∈ Ioo l m →
      (∀ t' ∈ Ioo l m, (a, t') ∈ rectangleStrip h ∧ r.map (a, t') ∈ T) →
      r.frame (a, t) '' realVectors d = tangentVectors T (r.map (a, t)) →
      r.coframe (a, t) (mapVelocity r (a, t)) ∈ realVectors d := by
    intro a t T l m hat ht hT himg
    set ε := min (t - l) (m - t) / 2
    have hε : 0 < ε := half_pos (lt_min (sub_pos.2 ht.1) (sub_pos.2 ht.2))
    have h1 : ε < t - l := (half_lt_self (lt_min (sub_pos.2 ht.1) (sub_pos.2 ht.2))).trans_le
      (min_le_left _ _)
    have h2 : ε < m - t := (half_lt_self (lt_min (sub_pos.2 ht.1) (sub_pos.2 ht.2))).trans_le
      (min_le_right _ _)
    have hmem := mapVelocity_mem_tangentVectors hr.isFramedOn hε hat.1.1
      (rectangleStrip_mem_nhdsWithin hat) (T := T) fun t' ht' => hT t' (by
        constructor <;> linarith [abs_le.1 ht'])
    rw [← himg] at hmem
    obtain ⟨w, hw, e⟩ := hmem
    rwa [← e, hr.isFramedOn.coframe_frame hat]
  obtain ⟨hh, -⟩ := id hu
  have hm := fun t => hr.map_mem hu t
  have himg := hr.image_realVectors
  have h0 : ∀ t : ℝ, t ≠ 0 → t ≠ h → ((0 : ℝ), t) ∈ rectangleStrip h := fun t e e' =>
    ⟨⟨left_mem_Icc.2 zero_le_one, mem_univ _⟩, by
      rintro (e'' | e'') <;> simp at e'' <;> contradiction⟩
  obtain ⟨a, t⟩ := p
  rcases he with rfl | rfl
  · rcases lt_trichotomy t 0 with h1 | rfl | h1
    · exact key 0 t Tβ (t - 1) 0 hp ⟨by linarith, h1⟩ (fun t' ht' =>
        ⟨h0 t' ht'.2.ne (by linarith [ht'.2]), (hm t').2.1 ht'.2⟩) ((himg t).2.1 h1)
    · exact absurd (Or.inl rfl) hp.2
    rcases lt_trichotomy t h with h2 | rfl | h2
    · exact key 0 t Tγ 0 h hp ⟨h1, h2⟩ (fun t' ht' => ⟨h0 t' ht'.1.ne' ht'.2.ne,
        (hm t').2.2.1 ht'.1 ht'.2⟩) ((himg t).2.2.1 h1 h2)
    · exact absurd (Or.inr rfl) hp.2
    · exact key 0 t Tδ h (t + 1) hp ⟨h2, by linarith⟩ (fun t' ht' =>
        ⟨h0 t' (hh.trans ht'.1).ne' ht'.1.ne', (hm t').2.2.2 ht'.1⟩) ((himg t).2.2.2 h2)
  · exact key 1 t Tα (t - 1) (t + 1) hp ⟨by linarith, by linarith⟩ (fun t' _ =>
      ⟨⟨⟨right_mem_Icc.2 zero_le_one, mem_univ _⟩, by
        rintro (e | e) <;> simp [Prod.ext_iff] at e⟩, (hm t').1⟩) (himg t).1

/-- **A multiple of the velocity is an admitted unknown**, when the factor is a function of the time
with compact support off the vertices. -/
theorem IsRectangleFrame.indicator_mem (hr : IsRectangleFrame r K h Tα Tβ Tγ Tδ x y v w u)
    (hu : IsWhitneyRectangle h Tα Tβ Tγ Tδ x y v w u) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) (h0 : g =ᶠ[𝓝 0] 0) (h1 : g =ᶠ[𝓝 h] 0) :
    (rectangleStrip h).indicator (fun p => g p.2 • r.coframe p (mapVelocity r p)) ∈
      rectangleSections d h := by
  set ξ := (rectangleStrip h).indicator fun p => g p.2 • r.coframe p (mapVelocity r p) with hξ
  have hz : ∀ p : ℝ × ℝ, g p.2 = 0 → ξ p = 0 := fun p hp => by
    by_cases hps : p ∈ rectangleStrip h
    · simp [hξ, indicator_of_mem hps, hp]
    · simp [hξ, indicator_of_notMem hps]
  obtain ⟨R, hR⟩ : ∃ R, ∀ t, R < |t| → g t = 0 := by
    obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall (0 : ℝ)
    refine ⟨R, fun t ht => image_eq_zero_of_notMem_tsupport fun h' => ?_⟩
    have := hR h'
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at this
    linarith
  have hend : ∀ σ : ℤˣ, ConvergesAtEnd ξ (fun _ => 0) σ := fun σ =>
    convergesAtEnd_zero_of_eventually (R := R) fun p _ hp => hz p (hR _ (hp.trans_le (by
      rcases Int.units_eq_one_or σ with rfl | rfl
      · simpa using le_abs_self p.2
      · simpa using neg_le_abs p.2)))
  have hvertex : ∀ h' : ℝ, g =ᶠ[𝓝 h'] 0 →
      ConvergesAtEnd (ξ ∘ vertexPoint h') (fun _ => 0) (-1) := by
    intro h' hg'
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hg'
    obtain ⟨R', hR'⟩ := exists_forall_norm_cornerPoint_lt hε
    refine convergesAtEnd_zero_of_eventually (R := R') fun q _ hq => hz _ (hball ?_)
    have hq' : q.2 ≤ -R' := by
      simp at hq
      linarith
    rw [vertexPoint, Prod.snd_add, Real.dist_eq, add_sub_cancel_right]
    exact (norm_snd_le _).trans_lt (hR' q hq')
  refine ⟨⟨fun p hp => indicator_of_notMem hp _, ?_, hend _, hend _, hvertex 0 h0, hvertex h h1⟩,
    fun t => ?_⟩
  · exact ((hg.comp contDiff_snd).contDiffOn.smul (contDiffOn_coframe_mapVelocity hr.isFramedOn
      fun p hp => ⟨hp.1, rectangleStrip_mem_nhdsWithin hp⟩)).congr fun p hp => indicator_of_mem hp _
  · have key : ∀ p : ℝ × ℝ, p.1 = 0 ∨ p.1 = 1 → ξ p ∈ realVectors d := fun p hp => by
      by_cases hps : p ∈ rectangleStrip h
      · rw [hξ, indicator_of_mem hps]
        intro k
        simp [hr.coframe_mapVelocity_mem hu hps hp k]
      · rw [hξ, indicator_of_notMem hps]
        exact fun _ => rfl
    exact ⟨key _ (Or.inl rfl), key _ (Or.inr rfl)⟩

/-! ### The equation -/

/-- A solution of `∂U/∂s + Φ(·, U) ∂U/∂t = 0` has, times a function `g` of the time, the value
`g' Φ ∂U/∂t - g (∂Φ/∂t) ∂U/∂t` of the linearised equation at its velocity. -/
theorem linearisation_velocity {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : ℝ × ℝ → E} {Φ : (ℝ × ℝ) × E → E →L[ℝ] E} {p : ℝ × ℝ} {g : ℝ → ℝ}
    (hU : ContDiffAt ℝ 2 U p) (hΦ : DifferentiableAt ℝ Φ (p, U p)) (hg : DifferentiableAt ℝ g p.2)
    (heq : ∀ᶠ q in 𝓝 p, fderiv ℝ U q (1, 0) + Φ (q, U q) (fderiv ℝ U q (0, 1)) = 0) :
    fderiv ℝ (fun q => g q.2 • fderiv ℝ U q (0, 1)) p (1, 0) +
        Φ (p, U p) (fderiv ℝ (fun q => g q.2 • fderiv ℝ U q (0, 1)) p (0, 1)) +
        fderiv ℝ Φ (p, U p) (0, g p.2 • fderiv ℝ U p (0, 1)) (fderiv ℝ U p (0, 1)) =
      deriv g p.2 • Φ (p, U p) (fderiv ℝ U p (0, 1)) -
        g p.2 • fderiv ℝ Φ (p, U p) ((0, 1), 0) (fderiv ℝ U p (0, 1)) := by
  have hU1 : HasFDerivAt U (fderiv ℝ U p) p := (hU.differentiableAt (by simp)).hasFDerivAt
  have hD : HasFDerivAt (fderiv ℝ U) (fderiv ℝ (fderiv ℝ U) p) p :=
    ((hU.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  set D2 := fderiv ℝ (fderiv ℝ U) p
  have hDv : ∀ v : ℝ × ℝ, HasFDerivAt (fun q => fderiv ℝ U q v) (D2.flip v) p := fun v =>
    (hD.clm_apply (hasFDerivAt_const v p)).congr_fderiv (ContinuousLinearMap.ext fun w => by simp)
  have hsymm : D2 (1, 0) (0, 1) = D2 (0, 1) (1, 0) :=
    (hU.isSymmSndFDerivAt (by simp)).eq _ _
  have hΦU : HasFDerivAt (fun q => Φ (q, U q))
      ((fderiv ℝ Φ (p, U p)).comp ((ContinuousLinearMap.id ℝ _).prod (fderiv ℝ U p))) p :=
    hΦ.hasFDerivAt.comp p ((hasFDerivAt_id p).prodMk hU1)
  have hF := ((hDv (1, 0)).add (hΦU.clm_apply (hDv (0, 1)))).unique
    ((hasFDerivAt_const (0 : E) p).congr_of_eventuallyEq heq)
  have hF' := congrArg (fun L : ℝ × ℝ →L[ℝ] E => L (0, 1)) hF
  simp at hF'
  have hgv : HasFDerivAt (fun q : ℝ × ℝ => g q.2 • fderiv ℝ U q (0, 1)) _ p :=
    ((hg.hasDerivAt.hasFDerivAt.comp p hasFDerivAt_snd)).smul (hDv (0, 1))
  rw [hgv.fderiv]
  simp
  set V := fderiv ℝ U p (0, 1)
  set L := fderiv ℝ Φ (p, U p)
  have h1 : L ((0, 1), V) = L ((0, 1), 0) + L (0, V) := by rw [← map_add]; simp
  have h2 : L (0, g p.2 • V) = g p.2 • L (0, V) := by
    have h := L.map_smul (g p.2) (0, V)
    rwa [Prod.smul_mk, smul_zero] at h
  rw [h1, add_apply] at hF'
  rw [h2, smul_apply, hsymm]
  linear_combination (norm := module) g p.2 • hF'

variable {φ : RectangleClass Tα Tβ Tγ Tδ x y v w}

/-- The equation of a holomorphic rectangle in the coordinates of the strip and in a chart. -/
theorem fderiv_chart_map_equation (hr : IsRectangleFrame r (J h) h Tα Tβ Tγ Tδ x y v w u)
    (hu : (h, u) ∈ rectangleModuli 𝓘(ℝ, Fin d → ℂ) J φ)
    (hsq : ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ (q : X) (w : TangentSpace 𝓘(ℝ, Fin d → ℂ) q),
      J h z q (J h z q w) = -w) {p : ℝ × ℝ} (hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) {z : X}
    (hz : r.map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source) :
    fderiv ℝ (fun q => extChartAt 𝓘(ℝ, Fin d → ℂ) z (r.map q)) p (1, 0) +
      PathCoefficients.coefficients (fun _ => J h (stripPoint p)) z
        (0, extChartAt 𝓘(ℝ, Fin d → ℂ) z (r.map p))
        (fderiv ℝ (fun q => extChartAt 𝓘(ℝ, Fin d → ℂ) z (r.map q)) p (0, 1)) = 0 := by
  have : IsManifold 𝓘(ℝ, Fin d → ℂ) 1 X := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  obtain ⟨-, -, hs, heq⟩ := hu
  set f := stripForm u with hf
  have hfe : ∀ q, f q = diskExtension u (stripPoint q) := fun q => by
    rw [hf, stripForm, Orientation.stripPoint_eq_stripMap]
  have hev : r.map =ᶠ[𝓝 p] f := by
    filter_upwards [(isOpen_Ioo.prod isOpen_univ).mem_nhds hp] with q hq
    rw [hr.map_eq q (mem_rectangleStrip_of_mem_interior hq), hfe]
  have hev' : (fun q => extChartAt 𝓘(ℝ, Fin d → ℂ) z (r.map q)) =ᶠ[𝓝 p]
      extChartAt 𝓘(ℝ, Fin d → ℂ) z ∘ f := hev.mono fun q hq => congrArg _ hq
  rw [hev'.fderiv_eq, hev.self_of_nhds]
  rw [hev.self_of_nhds] at hz
  have hfd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) f p :=
    ((StripDisc.contMDiffOn_stripForm hs).contMDiffAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds hp)).mdifferentiableAt (by simp)
  refine StripDisc.fderiv_comp_equation hfd
    (mdifferentiableAt_extChartAt (by rwa [← extChartAt_source 𝓘(ℝ, Fin d → ℂ)]))
    (B := J h (stripPoint p) (f p))
    (fun v => MapChart.coefficients_apply_mfderiv (fun _ => J h (stripPoint p)) z 0 hz v) ?_
  set w : ℂ := Complex.equivRealProdCLM.symm p with hw
  have hwI : w.re ∈ Ioo (0 : ℝ) 1 := by simpa [hw, Complex.equivRealProdCLM_symm_apply] using hp.1
  have hE := exp_pi_I_mul_add_I_ne_zero hwI.1.le hwI.2.le
  have hball : stripMap w ∈ Metric.ball (0 : ℂ) 1 := StripDisc.stripMap_mem_ball hwI
  have hpw : stripPoint p = stripMap w := by
    rw [Orientation.stripPoint_eq_stripMap, hw, Complex.equivRealProdCLM_symm_apply]
  have hd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension u) (stripMap w) :=
    (hs.contMDiffAt (Metric.isOpen_ball.mem_nhds hball)).mdifferentiableAt (by simp)
  have hg := hasDerivAt_stripMap hE
  have hI := mfderiv_comp_I_eq (hsq _ hball _) hd hg (heq _ hball)
  have hder : ∀ v : ℝ × ℝ, mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) f p v =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension u ∘ stripMap) w
        (Complex.equivRealProdCLM.symm v) := by
    intro v
    have hfun : f = (diskExtension u ∘ stripMap) ∘ Complex.equivRealProdCLM.symm :=
      funext fun q => by simp [hf, StripDisc.stripForm_eq]
    rw [hfun, mfderiv_comp p (hd.comp w (hg.differentiableAt.restrictScalars ℝ).mdifferentiableAt)
      Complex.equivRealProdCLM.symm.differentiableAt.mdifferentiableAt,
      mfderiv_eq_fderiv, ContinuousLinearEquiv.fderiv]
    rfl
  have h10 : Complex.equivRealProdCLM.symm ((1 : ℝ), (0 : ℝ)) = (1 : ℂ) := by
    simp [Complex.equivRealProdCLM_symm_apply]
  have h01 : Complex.equivRealProdCLM.symm ((0 : ℝ), (1 : ℝ)) = Complex.I := by
    simp [Complex.equivRealProdCLM_symm_apply]
  rw [hder, hder, h10, h01, hI, hfe, hpw]
  exact (congrArg₂ (· + ·) rfl (hsq _ hball _ _)).trans (add_neg_cancel _)

/-- The linearised equation at a multiple of the velocity, the factor being a function of the time,
at an inner point. -/
theorem frame_triangleOperator_mapVelocity (hJ : IsSmoothOverRectangles H J) (hH : h ∈ H)
    (hr : IsRectangleFrame r (J h) h Tα Tβ Tγ Tδ x y v w u)
    (hu : (h, u) ∈ rectangleModuli 𝓘(ℝ, Fin d → ℂ) J φ)
    (hsq : ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ (q : X) (w : TangentSpace 𝓘(ℝ, Fin d → ℂ) q),
      J h z q (J h z q w) = -w) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {ξ : ℝ × ℝ → Fin d → ℂ}
    (hξ : ∀ q ∈ rectangleStrip h, ξ q = g q.2 • r.coframe q (mapVelocity r q)) {p : ℝ × ℝ}
    (hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :
    r.frame p (triangleOperator r (J h) ξ p) = triangleWeight p •
      (deriv g p.2 • (show Fin d → ℂ from J h (stripPoint p) (r.map p) (mapVelocity r p)) -
        g p.2 • fderivWithin (F := (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) ℝ
          (fun q => J h (stripPoint q) (r.map p)) strip p (0, 1) (mapVelocity r p)) := by
  have hO : Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ∈ 𝓝 p := (isOpen_Ioo.prod isOpen_univ).mem_nhds hp
  have hS : rectangleStrip h ∈ 𝓝 p := Filter.mem_of_superset hO fun q hq =>
    mem_rectangleStrip_of_mem_interior hq
  have hstrip : ∀ q ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), strip ∈ 𝓝 q := fun q hq =>
    Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds hq) fun q hq =>
      (mem_rectangleStrip_of_mem_interior (h := h) hq).1
  have hps := mem_of_mem_nhds hS
  set x₀ := r.map p with hx₀
  set U : ℝ × ℝ → Fin d → ℂ := fun q => extChartAt 𝓘(ℝ, Fin d → ℂ) x₀ (r.map q) with hU
  set Φ : (ℝ × ℝ) × (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun a =>
    PathCoefficients.coefficients (fun _ => J h (stripPoint a.1)) x₀ (0, a.2) with hΦ
  have hΦs : DifferentiableAt ℝ Φ (p, U p) := by
    have h1 := contDiffOn_coefficients_family (J := fun q : ℝ × ℝ => J h (stripPoint q))
      (D := rectangleStrip h) (hJ.contMDiffOn_strip.comp
        (((contMDiffOn_const (c := h)).prodMk_space contMDiffOn_fst).prodMk contMDiffOn_snd)
        fun a ha => ⟨⟨hH, ha.1⟩, mem_univ _⟩) x₀
    exact (h1.contDiffAt (prod_mem_nhds hS ((isOpen_extChartAt_target x₀).mem_nhds
      (mem_extChartAt_target x₀)))).differentiableAt (by simp)
  have hUs : ContDiffAt ℝ 2 U p := by
    exact_mod_cast contDiffAt_infty.1 ((contDiffWithinAt_chart_map hr.isFramedOn hps
      (mem_extChartAt_source x₀)).contDiffAt hS) 2
  have hsrc : ∀ᶠ q in 𝓝 p, r.map q ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).source :=
    ((hr.isFramedOn.continuousOn_map p hps).continuousAt hS).eventually_mem
      ((isOpen_extChartAt_source x₀).mem_nhds (mem_extChartAt_source x₀))
  have heq : ∀ᶠ q in 𝓝 p, fderiv ℝ U q (1, 0) + Φ (q, U q) (fderiv ℝ U q (0, 1)) = 0 := by
    filter_upwards [hO, hsrc] with q hq hqs
    exact fderiv_chart_map_equation hr hu hsq hq hqs
  have hV : ∀ q ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      r.map q ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).source →
        (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀) (r.map q) :
          (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (mapVelocity r q) = fderiv ℝ U q (0, 1) := by
    intro q hq hqs
    have hq' := mem_rectangleStrip_of_mem_interior (h := h) hq
    rw [mapVelocity_eq hr.isFramedOn (rectangleStrip_mem_nhdsWithin hq') hq' hq'.1,
      ← fderivWithin_chart_map hr.isFramedOn (rectangleStrip_mem_nhdsWithin hq') hq' hq'.1 hqs,
      fderivWithin_of_mem_nhds (hstrip q hq)]
  have hVp : mapVelocity r p = fderiv ℝ U p (0, 1) := by
    rw [mapVelocity, fderivWithin_of_mem_nhds (hstrip p hp)]
  have hfr : ∀ q ∈ rectangleStrip h, r.frame q (ξ q) = g q.2 • mapVelocity r q := fun q hq => by
    rw [hξ q hq, map_smul, hr.isFramedOn.frame_coframe hq]
  have hW : (fun q => r.frameInChart x₀ q (ξ q)) =ᶠ[𝓝 p] fun q => g q.2 • fderiv ℝ U q (0, 1) := by
    filter_upwards [hO, hsrc] with q hq hqs
    set L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
      (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀) (r.map q)
    have hL : L (mapVelocity r q) = fderiv ℝ U q (0, 1) := hV q hq hqs
    show L (r.frame q (ξ q)) = _
    rw [hfr q (mem_rectangleStrip_of_mem_interior hq), map_smul, hL]
  have hξs : ContDiffOn ℝ ∞ ξ (rectangleStrip h) :=
    ((hg.comp contDiff_snd).contDiffOn.smul (contDiffOn_coframe_mapVelocity hr.isFramedOn
      fun p hp => ⟨hp.1, rectangleStrip_mem_nhdsWithin hp⟩)).congr hξ
  have key := linearisation_velocity hUs hΦs (hg.differentiable (by simp) p.2) heq
  have hop := frame_triangleOperator_of_contDiffOn hr.isLinearization hp hS hξs
  have hself : Φ (p, U p) = J h (stripPoint p) x₀ := PathCoefficients.coefficients_self _ 0 x₀
  have hΦe : ∀ w : Fin d → ℂ, fderiv ℝ (fun e => familyInChart 𝓘(ℝ, Fin d → ℂ) (J h) x₀
      (stripPoint p, e)) (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀ x₀) w = fderiv ℝ Φ (p, U p) (0, w) := by
    intro w
    have h1 : (fun e => familyInChart 𝓘(ℝ, Fin d → ℂ) (J h) x₀ (stripPoint p, e)) =
        fun e => Φ (p, e) := funext fun e =>
      congrFun (pathInChart_eq_coefficients (fun _ => J h (stripPoint p)) x₀) (0, e)
    rw [h1]
    have h2 := hΦs.hasFDerivAt.comp (U p)
      ((hasFDerivAt_const p (U p)).prodMk (hasFDerivAt_id (U p)))
    exact DFunLike.congr_fun h2.fderiv w
  have hΦt : fderivWithin (F := (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) ℝ
      (fun q => J h (stripPoint q) x₀) strip p (0, 1) = fderiv ℝ Φ (p, U p) ((0, 1), 0) := by
    set G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun q => J h (stripPoint q) x₀
    have h1 : G = fun q => Φ (q, U p) := funext fun q =>
      (PathCoefficients.coefficients_self (fun _ => J h (stripPoint q)) 0 x₀).symm
    have h2 := HasFDerivAt.comp (g := Φ) (f := fun q => (q, U p)) p hΦs.hasFDerivAt
      ((hasFDerivAt_id p).prodMk (hasFDerivAt_const (U p) p))
    show fderivWithin ℝ G strip p (0, 1) = _
    rw [fderivWithin_of_mem_nhds (hstrip p hp), h1]
    exact DFunLike.congr_fun h2.fderiv (0, 1)
  rw [hop, hW.fderiv_eq, hΦe, hfr p hps, hVp, hΦt]
  rw [hself] at key
  exact congrArg (triangleWeight p • ·) key

/-! ### The derivative in the time -/

/-- The derivative of the family of the rectangles of height `h` in the time. -/
def familyVelocity (J : ℝ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) (h : ℝ) (p : ℝ × ℝ) (q : X) :
    TangentSpace 𝓘(ℝ, Fin d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) q :=
  fderivWithin (F := (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) ℝ (fun p' => J h (stripPoint p') q) strip p
    (0, 1)

theorem uniqueDiffOn_rectangleStrip : UniqueDiffOn ℝ (rectangleStrip h) :=
  Orientation.uniqueDiffOn_strip.inter
    (toFinite {((0 : ℝ), (0 : ℝ)), (0, h)}).isClosed.isOpen_compl

/-- The derivative of a smooth family in the time is a smooth family. -/
theorem IsSmoothOverRectangles.contMDiffOn_familyVelocity (hJ : IsSmoothOverRectangles H J)
    (hH : h ∈ H) : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, Fin d → ℂ).tangent) 𝓘(ℝ, Fin d → ℂ).tangent ∞
      (fun a : (ℝ × ℝ) × TangentBundle 𝓘(ℝ, Fin d → ℂ) X =>
        (⟨a.2.1, familyVelocity J h a.1 a.2.1 a.2.2⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X))
      (rectangleStrip h ×ˢ univ) := by
  refine Scaling.contMDiffOn_of_coefficients_param fun x₀ => ?_
  set T := (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target
  set P : (ℝ × ℝ) × (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun a =>
    PathCoefficients.coefficients (fun _ => J h (stripPoint a.1)) x₀ (0, a.2) with hP
  have hPs : ContDiffOn ℝ ∞ P (rectangleStrip h ×ˢ T) :=
    contDiffOn_coefficients_family (J := fun q : ℝ × ℝ => J h (stripPoint q))
      (D := rectangleStrip h) (hJ.contMDiffOn_strip.comp
        (((contMDiffOn_const (c := h)).prodMk_space contMDiffOn_fst).prodMk contMDiffOn_snd)
        fun a ha => ⟨⟨hH, ha.1⟩, mem_univ _⟩) x₀
  have hu : UniqueDiffOn ℝ (rectangleStrip h ×ˢ T) :=
    uniqueDiffOn_rectangleStrip.prod (isOpen_extChartAt_target x₀).uniqueDiffOn
  refine ((hPs.fderivWithin hu (m := ∞) (by simp)).clm_apply
    (contDiffOn_const (c := ((0, 1), 0)))).congr fun a ha => ?_
  obtain ⟨p, e⟩ := a
  set y := (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm e
  set G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun q => J h (stripPoint q) y
  set L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
    mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀) y
  set M : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
    mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm e
  have hG : HasFDerivWithinAt G (fderivWithin ℝ G strip p) (rectangleStrip h) p := by
    have h1 : DifferentiableWithinAt ℝ G (rectangleStrip h) p :=
      ((hJ.contDiffOn_apply y).comp (contDiffOn_const.prodMk contDiffOn_id)
        (fun q hq => ⟨hH, hq⟩)).differentiableOn (by simp) p ha.1
    exact (h1.mono_of_mem_nhdsWithin (rectangleStrip_mem_nhdsWithin ha.1)).hasFDerivWithinAt.mono
      sdiff_subset
  have h1 := HasFDerivWithinAt.comp (g := P) (f := fun q => (q, e)) (t := rectangleStrip h ×ˢ T) p
    (hPs.differentiableOn (by simp) (p, e) ha).hasFDerivWithinAt
    ((hasFDerivWithinAt_id p (rectangleStrip h)).prodMk (hasFDerivWithinAt_const e p _))
    fun q hq => ⟨hq, ha.2⟩
  have h2 := (hasFDerivWithinAt_const L p (rectangleStrip h)).clm_comp
    (hG.clm_comp (hasFDerivWithinAt_const M p _))
  have h3 := DFunLike.congr_fun ((uniqueDiffOn_rectangleStrip p ha.1).eq h2 h1) (0, 1)
  simp at h3
  exact h3

/-- For two cut-offs `χ`, `χ'` the derivatives in the height differ by
`(χ' - χ)' J ∂u/∂t - (χ' - χ) (∂J/∂t) ∂u/∂t`. -/
theorem heightDerivative_sub (hJ : IsSmoothOverRectangles H J) (hH : H ∈ 𝓝 h)
    (hr : IsFramedOn r (rectangleStrip h)) {χ χ' : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχ' : ContDiff ℝ ∞ χ') {p : ℝ × ℝ} (hp : p ∈ rectangleStrip h) :
    heightDerivative r J h χ p - heightDerivative r J h χ' p =
      (triangleWeight (p - (0, h)) * triangleWeight p) •
        (deriv (χ' - χ) p.2 • r.coframe p (J h (stripPoint p) (r.map p)
            (r.frame p (r.coframe p (mapVelocity r p)))) -
          (χ' - χ) p.2 • r.coframe p (familyVelocity J h p (r.map p)
            (r.frame p (r.coframe p (mapVelocity r p))))) := by
  set L := fderivWithin (F := (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) ℝ
    (fun a : ℝ × ℝ × ℝ => J a.1 (stripPoint a.2) (r.map p)) (rectangleStrips H) (h, p) with hL
  have hd := ((hJ.contDiffOn_apply (r.map p)).differentiableOn (by simp) (h, p)
    ⟨mem_of_mem_nhds hH, hp⟩).hasFDerivWithinAt
  have h1 := HasFDerivWithinAt.comp (f := fun q : ℝ × ℝ => (h, q)) (t := rectangleStrips H) p hd
    ((hasFDerivWithinAt_const h p _).prodMk (hasFDerivWithinAt_id p (rectangleStrip h)))
    fun q hq => ⟨mem_of_mem_nhds hH, hq⟩
  have h2 := (h1.mono_of_mem_nhdsWithin (rectangleStrip_mem_nhdsWithin hp)).fderivWithin
    (Orientation.uniqueDiffOn_strip p hp.1)
  have h3 : familyVelocity J h p (r.map p) = L (0, 0, 1) := DFunLike.congr_fun h2 (0, 1)
  have h4 : ∀ c : ℝ, L (1, 0, c) = L (1, 0, 0) + c • L (0, 0, 1) := fun c => by
    rw [← map_smul, ← map_add]
    simp
  set K : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := J h (stripPoint p) (r.map p)
  set V : Fin d → ℂ := mapVelocity r p
  have h5 : ∀ χ : ℝ → ℝ, heightDerivative r J h χ p = (triangleWeight (p - (0, h)) *
      triangleWeight p) • r.coframe p
        ((-deriv χ p.2) • K V + L (1, 0, 0) V + χ p.2 • L (0, 0, 1) V) := fun χ => by
    refine (heightDerivative_eq hJ hH r hp χ).trans (congrArg _ (congrArg _ ?_))
    show (-deriv χ p.2) • K V + L (1, 0, χ p.2) V = _
    rw [h4, add_apply, smul_apply, add_assoc]
  have h6 : deriv (χ' - χ) p.2 = deriv χ' p.2 - deriv χ p.2 :=
    deriv_sub (hχ'.differentiable (by simp) _) (hχ.differentiable (by simp) _)
  have h7 : ∀ (C : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (k a b : Fin d → ℂ) (W m m' n n' : ℝ),
      W • C (-m • k + a + n • b) - W • C (-m' • k + a + n' • b) =
        W • ((m' - m) • C k - (n' - n) • C b) := fun C k a b W m m' n n' => by
    simp only [map_add, map_smul]
    module
  rw [h5, h5, hr.frame_coframe hp, h3, h6]
  exact h7 _ _ _ _ _ _ _ _ _

/-- The velocity times a function of the time is smooth on the rectangle. -/
theorem contDiffOn_indicator_mapVelocity (hr : IsFramedOn r (rectangleStrip h)) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) : ContDiffOn ℝ ∞
      ((rectangleStrip h).indicator fun p => g p.2 • r.coframe p (mapVelocity r p))
      (rectangleStrip h) :=
  ((hg.comp contDiff_snd).contDiffOn.smul (contDiffOn_coframe_mapVelocity hr fun _ hp =>
    ⟨hp.1, rectangleStrip_mem_nhdsWithin hp⟩)).congr fun _ hp => indicator_of_mem hp _

/-- **The velocity of a rectangle** times a function of the time: the linearised operator carries it
to the difference of the derivatives of the equation in the height for two functions. -/
theorem rectangleOperator_mapVelocity (hJ : IsSmoothOverRectangles H J) (hH : H ∈ 𝓝 h)
    (hr : IsRectangleFrame r (J h) h Tα Tβ Tγ Tδ x y v w u)
    (hu : (h, u) ∈ rectangleModuli 𝓘(ℝ, Fin d → ℂ) J φ)
    (hsq : ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ (q : X) (w : TangentSpace 𝓘(ℝ, Fin d → ℂ) q),
      J h z q (J h z q w) = -w) {χ χ' : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχ' : ContDiff ℝ ∞ χ') :
    rectangleOperator r (J h) h ((rectangleStrip h).indicator fun p =>
        (χ' - χ) p.2 • r.coframe p (mapVelocity r p)) =
      heightDerivative r J h χ - heightDerivative r J h χ' := by
  have hh := mem_of_mem_nhds hH
  have hg : ContDiff ℝ ∞ (χ' - χ) := hχ'.sub hχ
  have hdg : Continuous (deriv (χ' - χ)) := hg.continuous_deriv (by simp)
  set ξ := (rectangleStrip h).indicator fun p => (χ' - χ) p.2 • r.coframe p (mapVelocity r p)
    with hξ
  have hV := (contDiffOn_coframe_mapVelocity hr.isFramedOn fun p hp =>
    ⟨hp.1, rectangleStrip_mem_nhdsWithin hp⟩).continuousOn
  set a : ℝ × ℝ → Fin d → ℂ := fun p => r.coframe p (J h (stripPoint p) (r.map p)
    (r.frame p (r.coframe p (mapVelocity r p)))) with ha
  set b : ℝ × ℝ → Fin d → ℂ := fun p => r.coframe p (familyVelocity J h p (r.map p)
    (r.frame p (r.coframe p (mapVelocity r p)))) with hb
  have hca : ContinuousOn a (rectangleStrip h) :=
    continuousOn_coframe_apply hr.isFramedOn (A := fun q => J h (stripPoint q))
      (hJ.contMDiffOn_strip.continuousOn.comp
        ((continuousOn_const.prodMk continuousOn_fst).prodMk continuousOn_snd)
        fun a ha => ⟨⟨hh, ha.1⟩, mem_univ _⟩) hV
  have hcb : ContinuousOn b (rectangleStrip h) :=
    continuousOn_coframe_apply hr.isFramedOn (hJ.contMDiffOn_familyVelocity hh).continuousOn hV
  have hc : ContinuousOn (fun p => (triangleWeight (p - (0, h)) * triangleWeight p) •
      (deriv (χ' - χ) p.2 • a p - (χ' - χ) p.2 • b p)) (rectangleStrip h) :=
    ((continuous_triangleWeight.comp (continuous_id.sub continuous_const)).mul
      continuous_triangleWeight).continuousOn.smul (((hdg.comp continuous_snd).continuousOn.smul
        hca).sub ((hg.continuous.comp continuous_snd).continuousOn.smul hcb))
  have key := eqOn_rectangleStrip (continuousOn_rectangleOperator hJ hh hr.isFramedOn
    hr.contDiffOn_potential (contDiffOn_indicator_mapVelocity hr.isFramedOn hg)) hc fun p hp => by
      have hp' := mem_rectangleStrip_of_mem_interior (h := h) hp
      have h1 := congrArg (r.coframe p) (frame_triangleOperator_mapVelocity hJ hh hr hu hsq hg
        (ξ := ξ) (fun q hq => indicator_of_mem hq _) hp)
      rw [hr.isFramedOn.coframe_frame hp', map_smul, map_sub, map_smul, map_smul] at h1
      rw [rectangleOperator, h1, smul_smul]
      simp only [ha, hb, hr.isFramedOn.frame_coframe hp']
      rfl
  funext p
  by_cases hp : p ∈ rectangleStrip h
  · rw [key hp, Pi.sub_apply, heightDerivative_sub hJ hH hr.isFramedOn hχ hχ' hp]
  · simp [rectangleOperator_of_notMem hp, heightDerivative, if_neg hp]

/-- **The cut-off of the height does not matter**: for two cut-offs the derivatives of the equation
in the height differ by a value of the linearised operator. -/
theorem exists_rectangleOperator_eq_sub (hJ : IsSmoothOverRectangles H J) (hH : H ∈ 𝓝 h)
    (hr : IsRectangleFrame r (J h) h Tα Tβ Tγ Tδ x y v w u)
    (hu : (h, u) ∈ rectangleModuli 𝓘(ℝ, Fin d → ℂ) J φ)
    (hsq : ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ (q : X) (w : TangentSpace 𝓘(ℝ, Fin d → ℂ) q),
      J h z q (J h z q w) = -w) {χ χ' : ℝ → ℝ} (hχ : IsVertexCutoff h χ)
    (hχ' : IsVertexCutoff h χ') : ∃ ξ ∈ rectangleSections d h,
      rectangleOperator r (J h) h ξ = heightDerivative r J h χ - heightDerivative r J h χ' :=
  ⟨_, hr.indicator_mem hu.1 (g := χ' - χ) (hχ'.1.sub hχ.1) (hχ'.2.1.sub hχ.2.1)
    (by simpa using hχ'.2.2.1.sub hχ.2.2.1) (by simpa using hχ'.2.2.2.sub hχ.2.2.2),
    rectangleOperator_mapVelocity hJ hH hr hu hsq hχ.1 hχ'.1⟩

end Published5

end
