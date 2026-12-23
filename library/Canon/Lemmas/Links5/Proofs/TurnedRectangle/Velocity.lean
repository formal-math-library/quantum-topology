/-
The velocities of a rectangle and of the turned one.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.NeckLaw.CornerRate
import Canon.Lemmas.FloerTheory.RectangleSigns.Rotation.OverTriangle
import Canon.Lemmas.Links5.Proofs.TurnedRectangle.Operator
import Canon.Lemmas.Published5.RegularRectangle.HeightCutoff

/-!
# The velocity of a turned rectangle

The velocity of a rectangle, read at the turned points, is a derivative of the turned rectangle in a
direction that depends on the point.  Times the derivative of the dual height it differs from the
velocity of the turned rectangle by a derivative in a direction that is bounded in the coordinates
of the vertex `(0, 0)`, so the difference decays there.

## Main definitions

* `Links5.frameVelocity`: the derivative of a map in a direction, read in the frame.

## Main results

* `Links5.endLimit_frameVelocity`: the derivatives of a map decay at its ends.
* `Links5.turnedVelocity_mem`: the difference of the velocities is an admitted unknown.
-/

open Set Filter HeegaardFloer Published5
open FloerAnalysis hiding rectangleStrip rectangleStrip_eq RectangleClass rectangleModuli
  vertexPoint
open FloerAnalysis.Orientation (EndLimit endRegion endLimit_of_convergesAtEnd)
open FloerTheory.RectangleSigns
open FarFloer.Signs (IsFramedOn endLimit_inv_halfPlanePoint)
open FarFloer.ContactIndependence (cornerPoint cornerDerivative halfPlanePoint)
open Complex (equivRealProdCLM)
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace Links5

variable {k : ℝ}

/-! ### The cut-off at the turned points -/

/-- The point of the half plane is not the puncture. -/
theorem cornerExp_ne_one {p : ℝ × ℝ} (hp : p ∈ rectangleStrip k) :
    cornerExp k (equivRealProdCLM.symm p) ≠ 1 :=
  cornerExp_ne_one_of_mem (rectangleStrip_eq k ▸ hp) (by simp)

/-- The point of the half plane depends continuously on the point. -/
theorem continuous_cornerExp_prod (k : ℝ) :
    Continuous fun p : ℝ × ℝ => cornerExp k (equivRealProdCLM.symm p) := by
  unfold cornerExp
  fun_prop

/-- The time of a turned point. -/
theorem snd_turnPoint {p : ℝ × ℝ} (hp : p ∈ rectangleStrip k) : (turnPoint k p).2 =
    -Real.log ‖1 - (cornerExp k (equivRealProdCLM.symm p))⁻¹‖ / π := by
  have h := norm_cornerExp_prod 0 (turnPoint k p)
  rw [turnPoint, holoMap, ContinuousLinearEquiv.symm_apply_apply,
    cornerExp_zero_turnStrip (cornerExp_ne_one hp)] at h
  rw [h, Real.log_exp]
  field_simp
  simp [turnPoint, holoMap]

/-- A property of the points near a vertex holds deep in its end. -/
theorem exists_vertexPoint_of_eventually {h : ℝ} {P : ℝ × ℝ → Prop}
    (hP : ∀ᶠ p in 𝓝 ((0 : ℝ), h), P p) : ∃ R, ∀ q : ℝ × ℝ, q.2 ≤ -R → P (vertexPoint h q) := by
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 hP
  obtain ⟨R, hR⟩ := FarFloer.ContactIndependence.exists_forall_norm_cornerPoint_lt hε
  refine ⟨R, fun q hq => hb ?_⟩
  rw [vertexPoint, dist_eq_norm, add_sub_cancel_right]
  exact hR q hq

/-- A cut-off at the dual height is zero at the turned points far out and near `(0, k)`, and one
near `(0, 0)`. -/
theorem exists_cutoff_turnPoint (hk : 0 < k) {χ : ℝ → ℝ} (hχ : IsVertexCutoff (dualHeight k) χ) :
    (∃ R, ∀ p ∈ rectangleStrip k, R ≤ |p.2| → χ (turnPoint k p).2 = 0) ∧
      (∀ᶠ p in 𝓝 ((0 : ℝ), k), p ∈ rectangleStrip k → χ (turnPoint k p).2 = 0) ∧
      ∀ᶠ p in 𝓝 ((0 : ℝ), (0 : ℝ)), p ∈ rectangleStrip k → χ (turnPoint k p).2 = 1 := by
  obtain ⟨M, hM0, hM⟩ := hχ.2.1.exists_pos_le_norm
  have hfar : ∀ x : ℝ, π * M ≤ |Real.log x| → χ (-Real.log x / π) = 0 := fun x hx => hM _ (by
    rwa [Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos Real.pi_pos, le_div_iff₀' Real.pi_pos])
  have hc : Continuous fun p : ℝ × ℝ => ‖1 - (cornerExp k (equivRealProdCLM.symm p))⁻¹‖ :=
    (continuous_const.sub ((continuous_cornerExp_prod k).inv₀ fun _ => Complex.exp_ne_zero _)).norm
  refine ⟨?_, ?_, ?_⟩
  · have hc0 : ContinuousAt (fun w : ℂ => -Real.log ‖1 - w‖ / π) 0 :=
      ((ContinuousAt.log (by fun_prop) (by simp)).neg).div_const π
    have hχ0 : ∀ᶠ t in 𝓝 ((fun w : ℂ => -Real.log ‖1 - w‖ / π) 0), χ t = 0 := by
      have := hχ.2.2.1
      simpa [EventuallyEq] using this
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 (hc0.eventually hχ0)
    refine ⟨max (M + k + 1) (-Real.log ε / π + 1), fun p hp hR => ?_⟩
    rw [max_le_iff] at hR
    rw [snd_turnPoint hp]
    have hn : ‖(cornerExp k (equivRealProdCLM.symm p))⁻¹‖ = Real.exp (π * (p.2 - k)) := by
      rw [norm_inv, norm_cornerExp_prod, ← Real.exp_neg, neg_neg]
    rcases le_total 0 p.2 with h0 | h0
    · rw [abs_of_nonneg h0] at hR
      have h1 : Real.exp (π * M) * 2 ≤ Real.exp (π * (p.2 - k)) := by
        refine le_trans (mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ Real.exp π by
          linarith [Real.add_one_le_exp π, Real.pi_gt_three]) (Real.exp_pos _).le) ?_
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 (by nlinarith [Real.pi_pos, hR.1])
      have h2 := norm_sub_norm_le (cornerExp k (equivRealProdCLM.symm p))⁻¹ 1
      rw [hn, norm_one, norm_sub_rev] at h2
      have h3 : 1 ≤ Real.exp (π * M) := Real.one_le_exp (by positivity)
      have h4 := h2.trans' (show Real.exp (π * M) ≤ Real.exp (π * (p.2 - k)) - 1 by linarith)
      exact hfar _ (((Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le h4)).2 h4).trans
        (le_abs_self _))
    · rw [abs_of_nonpos h0] at hR
      refine hb ?_
      rw [dist_zero_right, hn, ← Real.lt_log_iff_exp_lt hε]
      have h1 := hR.2
      rw [← le_sub_iff_add_le, div_le_iff₀ Real.pi_pos] at h1
      nlinarith [Real.pi_pos]
  · have h0 : ‖1 - (cornerExp k (equivRealProdCLM.symm ((0 : ℝ), k)))⁻¹‖ = 0 := by
      simp [cornerExp, Complex.equivRealProdCLM_symm_apply]
    filter_upwards [hc.continuousAt.eventually_lt_const
      (h0.trans_lt (Real.exp_pos (-(π * M))))] with p hlt hp
    rw [snd_turnPoint hp]
    have hpos : 0 < ‖1 - (cornerExp k (equivRealProdCLM.symm p))⁻¹‖ :=
      norm_pos_iff.2 fun h => cornerExp_ne_one hp (inv_eq_one.1 (sub_eq_zero.1 h).symm)
    refine hfar _ (le_trans ?_ (neg_le_abs _))
    rw [le_neg]
    exact ((Real.log_lt_iff_lt_exp hpos).2 hlt).le
  · have hlt := exp_neg_pi_mul_lt_one hk
    have h0 : ‖1 - (cornerExp k (equivRealProdCLM.symm ((0 : ℝ), (0 : ℝ))))⁻¹‖ =
        Real.exp (-(π * dualHeight k)) := by
      have h1 : (cornerExp k (equivRealProdCLM.symm ((0 : ℝ), (0 : ℝ))))⁻¹ =
          ((Real.exp (-(π * k)) : ℝ) : ℂ) := by
        rw [cornerExp, ← Complex.exp_neg, Complex.ofReal_exp]
        congr 1
        simp [Complex.equivRealProdCLM_symm_apply]
        linear_combination (π * k : ℂ) * Complex.I_mul_I
      rw [h1, exp_neg_dualHeight hk, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
    have hχ1 : ∀ᶠ t in 𝓝 (-Real.log ‖1 - (cornerExp k
        (equivRealProdCLM.symm ((0 : ℝ), (0 : ℝ))))⁻¹‖ / π), χ t = 1 := by
      rw [h0, Real.log_exp, neg_neg, mul_div_cancel_left₀ _ Real.pi_ne_zero]
      exact hχ.2.2.2
    filter_upwards [((hc.continuousAt.log (h0 ▸ (Real.exp_pos _).ne')).neg.div_const π).eventually
      hχ1] with p hp hps
    rw [snd_turnPoint hps]
    exact hp

/-- The direction of the difference at the vertex `(0, 0)`, in its own coordinates: a multiple of
`1 - w⁻¹` for the point `w` of the half plane. -/
theorem one_sub_turnRate_mul (hk : 0 < k) {q : ℝ × ℝ} (hq : q.2 < 0) :
    1 - (turnRate k : ℂ) * (cornerExp k (equivRealProdCLM.symm (cornerPoint q)) - 1) =
      cornerDerivative q *
        ((turnRate k * Real.exp (π * k) : ℝ) * (1 - (halfPlanePoint q)⁻¹)) := by
  have h0 : halfPlanePoint q ≠ 0 := Complex.exp_ne_zero _
  have h1 := FarFloer.ContactIndependence.add_one_ne_zero hq
  have h2 := FarFloer.ContactIndependence.sub_one_ne_zero hq
  have he : (turnRate k : ℂ) * ((Real.exp (π * k) : ℂ) - 1) = 1 := by
    have : Real.exp (π * k) - 1 ≠ 0 := sub_ne_zero.2
      (Real.one_lt_exp_iff.2 (mul_pos Real.pi_pos hk)).ne'
    rw [turnRate]
    exact_mod_cast inv_mul_cancel₀ this
  rw [cornerExp_eq_mul, FloerTheory.RectangleSigns.cornerExp_zero, Complex.ofReal_mul,
    FarFloer.ContactIndependence.halfPlanePoint_cornerPoint hq, cornerDerivative,
    show halfPlanePoint q ^ 2 - 1 = (halfPlanePoint q - 1) * (halfPlanePoint q + 1) by ring]
  have key : ∀ c e z : ℂ, c * (e - 1) = 1 → 1 - c * (e * z - 1) = c * e * (1 - z) :=
    fun c e z h => by linear_combination -h
  rw [key _ _ _ he]
  field_simp
  ring

/-! ### The derivatives of a map in the frame -/

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {r r' : StripRep d X} {S : Set (ℝ × ℝ)}

/-- The derivative of the map of a representative in the direction `w`, read in the frame. -/
def frameVelocity (r : StripRep d X) (w p : ℝ × ℝ) : Fin d → ℂ :=
  r.coframe p
    (fderivWithin ℝ (fun q => extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map p) (r.map q)) strip p w)

/-- It is linear in the direction. -/
theorem frameVelocity_eq (r : StripRep d X) (w p : ℝ × ℝ) : frameVelocity r w p =
    w.1 • frameVelocity r (1, 0) p + w.2 • frameVelocity r (0, 1) p := by
  simp only [frameVelocity, ← map_smul, ← map_add]
  simp

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- The derivative of the map, read in a fixed chart. -/
theorem frameVelocity_eq_inverse (hr : IsFramedOn r S) {p : ℝ × ℝ} (hp : p ∈ S) (hps : p ∈ strip)
    (hS : S ∈ 𝓝[strip] p) {z : X} (hz : r.map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source)
    (w : ℝ × ℝ) : frameVelocity r w p = Ring.inverse (r.frameInChart z p)
      (fderivWithin ℝ (fun q => extChartAt 𝓘(ℝ, Fin d → ℂ) z (r.map q)) strip p w) := by
  rw [frameVelocity, FarFloer.Signs.coframe_eq_inverse hr hp hz,
    Orientation.trivializationAt_snd_eq hz, fderivWithin_chart_map hr hS hp hps hz,
    fderivWithin_chart_map hr hS hp hps (mem_extChartAt_source _), mfderiv_extChartAt_self]
  rfl

/-- **At an end the derivatives of the map decay.** -/
theorem endLimit_frameVelocity {σ : ℤˣ} {N : ℝ} {z : X} (hr : IsFramedOn r S)
    (hN : endRegion σ N ⊆ S) (h : r.HasEnd z σ) (w : ℝ × ℝ) :
    EndLimit (frameVelocity r w) (fun _ => 0) σ := by
  obtain ⟨l, l', hll, hl, ⟨R, hR⟩, hm, hf, -⟩ := h
  have hu : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (l s) := fun s hs =>
    ⟨⟨l s, l' s, (hll s hs).1, (hll s hs).2⟩, rfl⟩
  have hmem : ∀ p ∈ endRegion σ (max N R), p ∈ endRegion σ N ∧
      r.map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source := fun p hp => by
    have h : max N R < ((σ : ℤ) : ℝ) * p.2 := hp.2
    simp only [max_lt_iff] at h
    exact ⟨⟨hp.1, h.1⟩, hR p hp.1 h.2.le⟩
  have hm' := endLimit_of_convergesAtEnd (R := max N R) (fun p hp =>
    (contDiffWithinAt_chart_map hr (hN (hmem p hp).1) (hmem p hp).2).mono
      fun q hq => hN (hmem q hq).1) contDiffOn_const hm
  have hf' := endLimit_of_convergesAtEnd (R := max N R) (fun p hp =>
    ((FarFloer.Signs.contDiffWithinAt_frameInChart hr (hN (hmem p hp).1) (hmem p hp).2).1).mono
      fun q hq => hN (hmem q hq).1) hl hf
  have key := ((hf'.inverse hu).prodMk (hm'.fderivWithin_apply w)).comp_contDiff
    (Φ := fun a : ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) × (Fin d → ℂ) => a.1 a.2)
    (contDiff_fst.clm_apply contDiff_snd)
  refine (key.congr (T₀ := max N R + 1) fun p hps hpT => ?_).congr_limit fun s _ => ?_
  · have hp : p ∈ endRegion σ (max N R) := ⟨hps, by
      show max N R < _
      linarith⟩
    exact frameVelocity_eq_inverse hr (hN (hmem p hp).1) hps (mem_of_superset
      (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
        ((Orientation.isOpen_end σ N).mem_nhds (hmem p hp).1.2))) hN) (hmem p hp).2 w
  · simp

/-- **The chain rule.**  A representative read through a map `f` with the derivative `L`. -/
theorem frameVelocity_comp (hr : IsFramedOn r S) {f : ℝ × ℝ → ℝ × ℝ} {L : ℝ × ℝ →L[ℝ] ℝ × ℝ}
    {q : ℝ × ℝ} (hq : q ∈ strip) (hf : HasFDerivWithinAt f L strip q)
    (hfs : ∀ᶠ p in 𝓝[strip] q, f p ∈ strip) (hfq : f q ∈ S) (hS : S ∈ 𝓝[strip] (f q))
    (hm : r'.map = r.map ∘ f) (hc : r'.coframe q = r.coframe (f q)) (w : ℝ × ℝ) :
    frameVelocity r' w q = frameVelocity r (L w) (f q) := by
  have hd := (((contDiffWithinAt_chart_map hr hfq
    (mem_extChartAt_source (I := 𝓘(ℝ, Fin d → ℂ)) (r.map (f q)))).mono_of_mem_nhdsWithin
      hS).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have h := (hd.comp (s := strip ∩ f ⁻¹' strip) q (hf.mono inter_subset_left)
    fun p hp => hp.2).mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin hfs)
  rw [frameVelocity, frameVelocity, hc, hm]
  exact congrArg _ (DFunLike.congr_fun (h.fderivWithin (Orientation.uniqueDiffOn_strip q hq)) w)

/-- The velocity at a turned point is a derivative of the turned map. -/
theorem frameVelocity_turnPoint (hk : 0 < k) {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
    (hr : IsFramedOn r (rectangleStrip (dualHeight k))) {p : ℝ × ℝ} (hp : p ∈ rectangleStrip k) :
    frameVelocity r (0, 1) (turnPoint k p) = frameVelocity (turnedRep r K k)
      (planeMul (cornerExp k (equivRealProdCLM.symm p) - 1) (0, 1)) p := by
  have hm := mapsTo_turnPoint hk
  have h := inv_mul_cancel₀ (sub_ne_zero.2 (cornerExp_ne_one hp))
  rw [← turnDeriv_eq_inv (cornerExp_ne_one hp)] at h
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  rw [Complex.mul_re, Complex.one_re] at h1
  rw [Complex.mul_im, Complex.one_im] at h2
  rw [frameVelocity_comp hr hp.1 (hasFDerivWithinAt_turnPoint hp) (by
    filter_upwards [rectangleStrip_mem_nhdsWithin hp] with q hq
    exact (hm hq).1) (hm hp) (rectangleStrip_mem_nhdsWithin (hm hp)) rfl rfl]
  congr 1
  rw [planeMul_apply, planeMul_apply, Prod.mk.injEq]
  constructor <;> linarith

/-- **The difference of the velocities.**  Cut off so that they cancel at the vertex `(0, 0)`, the
velocities of a turned rectangle and of the given one at the turned points are an admitted
unknown. -/
theorem turnedVelocity_mem (hk : 0 < k) {K K' : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
    {Tα Tβ Tγ Tδ : Set X} {x y v w : X} {u u' : C(Metric.closedBall (0 : ℂ) 1, X)}
    (hu : IsWhitneyRectangle (dualHeight k) Tα Tβ Tγ Tδ x y v w u)
    (hr : IsRectangleFrame r K (dualHeight k) Tα Tβ Tγ Tδ x y v w u)
    (hu' : IsWhitneyRectangle k Tβ Tγ Tδ Tα y v w x u')
    (hr' : IsRectangleFrame (turnedRep r K k) K' k Tβ Tγ Tδ Tα y v w x u')
    {χ χ' : ℝ → ℝ} (hχ : IsVertexCutoff (dualHeight k) χ) (hχ' : IsVertexCutoff k χ') :
    (rectangleStrip k).indicator (fun p =>
      (1 - χ' p.2) • (turnedRep r K k).coframe p (mapVelocity (turnedRep r K k) p) -
        (turnRate k * χ (turnPoint k p).2) •
          r.coframe (turnPoint k p) (mapVelocity r (turnPoint k p))) ∈ rectangleSections d k := by
  set r' := turnedRep r K k
  set ζ := (rectangleStrip k).indicator fun p =>
    (1 - χ' p.2) • frameVelocity r' (0, 1) p -
      (turnRate k * χ (turnPoint k p).2) • frameVelocity r (0, 1) (turnPoint k p) with hζ
  show ζ ∈ rectangleSections d k
  have hm := mapsTo_turnPoint hk
  obtain ⟨⟨R, hR⟩, hχk, hχ0⟩ := exists_cutoff_turnPoint hk hχ
  obtain ⟨R', -, hR'⟩ := hχ'.2.1.exists_pos_le_norm
  have hend : ∀ (σ : ℤˣ) (z : X), r'.HasEnd z σ → ConvergesAtEnd ζ (fun _ => 0) σ := by
    intro σ z hz
    refine ((endLimit_frameVelocity hr'.isFramedOn (endRegion_subset_rectangleStrip σ) hz
      (0, 1)).congr (T₀ := max (max R R') (|k| + 1)) fun p hp hpT => ?_).convergesAtEnd
    have habs : ((σ : ℤ) : ℝ) * p.2 ≤ |p.2| := by
      rcases Int.units_eq_one_or σ with rfl | rfl
      · simpa using le_abs_self p.2
      · simpa using neg_le_abs p.2
    simp only [max_le_iff] at hpT
    have hps : p ∈ rectangleStrip k := endRegion_subset_rectangleStrip σ ⟨hp, by
      show |k| < _
      linarith⟩
    rw [hζ, indicator_of_mem hps, hR p hps (by linarith), hR' p.2 (hpT.1.2.trans habs)]
    simp
  have hvk : ConvergesAtEnd (ζ ∘ vertexPoint k) (fun _ => 0) (-1) := by
    have h : ∀ᶠ p in 𝓝 ((0 : ℝ), k), ζ p = 0 := by
      filter_upwards [hχk, continuousAt_snd.eventually hχ'.2.2.2] with p hp hp'
      by_cases hps : p ∈ rectangleStrip k
      · rw [hζ, indicator_of_mem hps, hp hps, hp']
        simp
      · exact indicator_of_notMem hps _
    obtain ⟨N, hN⟩ := exists_vertexPoint_of_eventually h
    refine FarFloer.ContactIndependence.convergesAtEnd_zero_of_eventually (R := N) fun q _ hq =>
      hN q ?_
    simp at hq
    linarith
  have hv0 : ConvergesAtEnd (ζ ∘ vertexPoint 0) (fun _ => 0) (-1) := by
    obtain ⟨N, -, hN⟩ := exists_vertexPoint_mem hk
    obtain ⟨N', hN'⟩ := exists_vertexPoint_of_eventually
      (hχ0.and (continuousAt_snd.eventually hχ'.2.2.1))
    have hfr := isFramedOn_vertexRep (K := K') hr'.isFramedOn fun q hq =>
      ⟨(hN q hq).1, (hN q hq).2.1⟩
    have hv := endLimit_frameVelocity hfr Subset.rfl hr'.hasEnd.2.1
    set c : ℝ := turnRate k * Real.exp (π * k)
    set μ : ℝ × ℝ → ℂ := fun q => c * (1 - (halfPlanePoint q)⁻¹) with hμ
    have hμc : ContDiff ℝ ∞ fun z : ℂ => (c : ℂ) * (1 - z) := by fun_prop
    have hμr : EndLimit (fun q => (μ q).re) (fun _ => c) (-1) :=
      (endLimit_inv_halfPlanePoint.comp_contDiff (Complex.reCLM.contDiff.comp hμc)).congr_limit
        fun _ _ => by simp
    have hμi : EndLimit (fun q => -(μ q).im) (fun _ => 0) (-1) :=
      (endLimit_inv_halfPlanePoint.comp_contDiff (Complex.imCLM.contDiff.comp hμc).neg).congr_limit
        fun _ _ => by simp
    refine ((((hμi.smul (hv (1, 0))).add (hμr.smul (hv (0, 1)))).congr_limit
      fun _ _ => (add_zero 0).symm).congr (T₀ := max N N' + 1) fun q hq hqT => ?_).convergesAtEnd
    have hqT' : max N N' + 1 ≤ -q.2 := by simpa using hqT
    obtain ⟨hq0, hp, -⟩ := hN q ⟨hq, by
      show N < _
      simp
      linarith [le_max_left N N']⟩
    obtain ⟨e, e'⟩ := hN' q (by linarith [le_max_right N N'])
    have hf : HasFDerivWithinAt (vertexPoint 0) (planeMul (cornerDerivative q)) strip q := by
      rw [vertexPoint_zero]
      exact ((FarFloer.Signs.hasFDerivAt_cornerPoint hq0).congr_fderiv
        (by ext <;> simp)).hasFDerivWithinAt
    have hfs : ∀ᶠ p in 𝓝[strip] q, vertexPoint 0 p ∈ strip := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (continuous_snd.continuousAt.eventually_lt_const hq0)] with p hps hp0
      rw [vertexPoint_zero]
      exact (FarFloer.Signs.cornerPoint_mem hps hp0).1.1
    have hc := frameVelocity_comp (r' := vertexRep r' K' 0) hr'.isFramedOn hq hf hfs hp
      (rectangleStrip_mem_nhdsWithin hp) rfl rfl
    have h : _ = cornerDerivative q * μ q := one_sub_turnRate_mul hk hq0
    rw [← vertexPoint_zero] at h
    rw [Function.comp_apply, hζ, indicator_of_mem hp, e hp, e', hc, hc,
      frameVelocity_turnPoint (K := K) hk hr.isFramedOn hp, frameVelocity_eq r' (planeMul _ _),
      frameVelocity_eq r' (planeMul _ (1, 0)), frameVelocity_eq r' (planeMul _ (0, 1))]
    generalize cornerExp k (equivRealProdCLM.symm (vertexPoint 0 q)) - 1 = E at h ⊢
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    rw [Complex.sub_re, Complex.re_ofReal_mul, Complex.mul_re, Complex.one_re] at h1
    rw [Complex.sub_im, Complex.im_ofReal_mul, Complex.mul_im, Complex.one_im] at h2
    simp only [planeMul_apply, Pi.zero_apply]
    linear_combination (norm := module) h1 • frameVelocity r' (0, 1) (vertexPoint 0 q) -
      h2 • frameVelocity r' (1, 0) (vertexPoint 0 q)
  refine ⟨⟨fun p hp => indicator_of_notMem hp _, ?_, hend _ _ hr'.hasEnd.1,
    hend _ _ hr'.hasEnd.2.2.2, hv0, hvk⟩, fun t => ?_⟩
  · have h1 := contDiffOn_coframe_mapVelocity hr'.isFramedOn fun p hp =>
      ⟨hp.1, rectangleStrip_mem_nhdsWithin hp⟩
    have h2 := contDiffOn_coframe_mapVelocity hr.isFramedOn fun p hp =>
      ⟨hp.1, rectangleStrip_mem_nhdsWithin hp⟩
    exact (((contDiff_const.sub (hχ'.1.comp contDiff_snd)).contDiffOn.smul h1).sub
      ((contDiffOn_const.mul (hχ.1.comp_contDiffOn (contDiffOn_turnPoint k).snd)).smul
        (h2.comp (contDiffOn_turnPoint k) hm))).congr fun p hp => indicator_of_mem hp _
  · have hreal : ∀ p : ℝ × ℝ, (p ∈ rectangleStrip k → (turnPoint k p).1 = 0 ∨
        (turnPoint k p).1 = 1) → p.1 = 0 ∨ p.1 = 1 → ζ p ∈ realVectors d := fun p hT he => by
      by_cases hp : p ∈ rectangleStrip k
      · have h1 := hr'.coframe_mapVelocity_mem hu' hp he
        have h2 := hr.coframe_mapVelocity_mem hu (hm hp) (hT hp)
        rw [hζ, indicator_of_mem hp]
        intro j
        have h1 : (frameVelocity r' (0, 1) p j).im = 0 := h1 j
        have h2 : (frameVelocity r (0, 1) (turnPoint k p) j).im = 0 := h2 j
        simp [h1, h2]
      · rw [hζ, indicator_of_notMem hp]
        exact fun _ => rfl
    obtain ⟨⟨h1, -⟩, h0⟩ := turnStrip_edges (t := t) hk
    refine ⟨hreal _ (fun hp => ?_) (Or.inl rfl), hreal _ (fun _ => Or.inl h1) (Or.inr rfl)⟩
    obtain ⟨ha, hb, hc⟩ := h0 (rectangleStrip_eq k ▸ hp)
    rcases lt_trichotomy t 0 with h | rfl | h
    · exact Or.inl (ha h).1
    · exact absurd (Or.inl rfl) hp.2
    rcases lt_trichotomy t k with h' | rfl | h'
    · exact Or.inl (hb h h').1
    · exact absurd (Or.inr rfl) hp.2
    · exact Or.inr (hc h')

end Links5

end
