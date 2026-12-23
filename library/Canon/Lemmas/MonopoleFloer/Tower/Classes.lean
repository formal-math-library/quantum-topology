/-
The critical classes of monopole Floer theory with a single reducible zero.
-/
import Canon.Lemmas.MonopoleFloer.Reducible.FiniteZeros
import Canon.Lemmas.MonopoleFloer.Reducible.Nondegenerate
import Canon.Lemmas.MonopoleFloer.Tower.Flat
import Canon.Lemmas.SeibergWitten.Cylinder.GluedConfiguration.SliceFixing.Minimiser

/-!
# The critical classes

If the gradient has one zero up to gauge, the critical points on the blow-up are the unit
eigenvectors of the Dirac operators of the flat connections.  They are non-degenerate, and their
classes are determined by the eigenvalues.

## Main results

* `MonopoleFloer.HasOneZero.isCriticalPoint_iff`: the critical points.
* `MonopoleFloer.HasOneZero.isNondegenerate`: they are non-degenerate.
* `MonopoleFloer.HasOneZero.eq_iff_rate_eq`: the eigenvalue determines the class.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory FurtherProofs.MonopoleKnot
open SeibergWitten (direction spinorSMul contMDiff_direction)

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} {a : Y → Fin 3 → ℝ}

/-- At a reducible pair the gradient is the curvature. -/
theorem HasOneZero.gradient_reducible (h : HasOneZero he u q a) {b : Y → Fin 3 → ℝ}
    (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b) :
    gradient he u q (b, 0) = (starCurvature he u b, 0) := by
  refine Prod.ext (funext fun y => funext fun k => ?_)
    (gradient_reducible_snd h.contMDiff_field h.field_ne_zero h.isTame hb)
  simp [gradient, h.map_reducible b hb, SeibergWitten.quadratic, SeibergWitten.spinorInner,
    spinorSMul]

/-- **The critical points** are the unit eigenvectors over the flat connections. -/
theorem HasOneZero.isCriticalPoint_iff (h : HasOneZero he u q a) {c : BlownUp Y} :
    IsCriticalPoint he u q c ↔ IsConfiguration e c ∧ c.radius = 0 ∧
      starCurvature he u c.form = 0 ∧
        reducibleDirac he u q c.form c.spinor = rate he u q c • c.spinor := by
  constructor
  · intro hc
    have hr : c.radius = 0 := by
      by_contra hr
      have hm := (FurtherProofs.MonopoleKnot.isCriticalPoint_iff hc.1 hr).1 hc
      exact hm.spinor_ne_zero (h.spinor_eq_zero _ hm.smooth hm.gradient_eq_zero)
    obtain ⟨b, r, φ⟩ := c
    obtain rfl : r = 0 := hr
    refine ⟨hc.1, rfl, ?_, hc.reducibleDirac_eq⟩
    have h1 : (gradient he u q (b, (0 : ℝ) • φ)).1 = 0 := congrArg Prod.fst hc.2
    rwa [zero_smul, h.gradient_reducible hc.1.1.1] at h1
  · obtain ⟨b, r, φ⟩ := c
    rintro ⟨hc, hr, hb, hφ⟩
    obtain rfl : r = 0 := hr
    refine ⟨hc, Prod.ext ?_ (Prod.ext (mul_zero _) ?_)⟩
    · show (gradient he u q (b, (0 : ℝ) • φ)).1 = 0
      rw [zero_smul, h.gradient_reducible hc.1.1]
      exact hb
    · funext y
      show spinorGradient he u q ⟨b, 0, φ⟩ y - _ = 0
      rw [spinorGradient_reducible]
      exact sub_eq_zero.2 (congrFun hφ y)

/-- **The critical points are non-degenerate.** -/
theorem HasOneZero.isNondegenerate [ConnectedSpace Y] (h : HasOneZero he u q a) {c : BlownUp Y}
    (hc : IsCriticalPoint he u q c) : IsNondegenerate he u q c := by
  obtain ⟨hconf, hr, hflat, hD⟩ := h.isCriticalPoint_iff.1 hc
  obtain ⟨b, r, φ⟩ := c
  obtain rfl : r = 0 := hr
  have hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b := hconf.1.1
  have hB := h.of_starCurvature_eq_zero hb hflat
  have hφ0 : φ ≠ 0 := spinor_ne_zero hconf
  refine (isNondegenerate_reducible_iff h.contMDiff_field h.field_ne_zero h.isTame hc).2
    ⟨fun d hd hd0 => ?_, (hB.hasSimpleSpectrum _ φ φ hconf.1.2 hconf.1.2 hφ0 hD hD).1,
      fun η hη hη' => (hB.hasSimpleSpectrum _ φ η hconf.1.2 hη hφ0 hD hη').2⟩
  have hsm : ∀ s : ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (b + s • d) := fun s =>
    hb.add ((s • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).contMDiff.comp hd)
  have hcurl : ∀ (s : ℝ) y k, starCurvature he u (b + s • d) y k =
      s * frameCurl he (fun i z => d z i) k y := fun s y k => by
    rw [starCurvature_add_smul hb hd, show starCurvature he u b = 0 from hflat]
    exact zero_add _
  have h0 : ∀ y k, frameCurl he (fun i z => d z i) k y = 0 := fun y k => by
    have h1 : HasDerivAt (fun s : ℝ => (gradient he u q ((b, 0) + s • ((d, 0) : Field Y))).1 y)
        (fun k => frameCurl he (fun i z => d z i) k y) 0 := by
      refine hasDerivAt_pi.2 fun k => ?_
      have h2 : ∀ s : ℝ, (gradient he u q ((b, 0) + s • ((d, 0) : Field Y))).1 y k =
          s * frameCurl he (fun i z => d z i) k y := fun s => by
        rw [Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero, h.gradient_reducible (hsm s)]
        exact hcurl s y k
      simp only [h2]
      exact hasDerivAt_mul_const _
    exact congrFun (h1.deriv.symm.trans (congrFun hd0 y)) k
  obtain ⟨f, hf, hdf⟩ := hB.exists_eq_sub (b + (1 : ℝ) • d) (hsm 1)
    (funext fun y => funext fun k => by rw [hcurl, h0, mul_zero]; rfl)
  refine ⟨f, hf, funext fun y => funext fun k => ?_⟩
  have := congrFun (congrFun hdf y) k
  simp only [one_smul, Pi.add_apply] at this
  linarith

/-- **The eigenvalue determines the critical class.** -/
theorem HasOneZero.eq_iff_rate_eq (h : HasOneZero he u q a) {A B : CriticalClass he u q}
    {c c' : BlownUp Y} (hA : A.IsRepresentedBy he u q c) (hB : B.IsRepresentedBy he u q c') :
    A = B ↔ rate he u q c = rate he u q c' := by
  have hu := h.contMDiff_field
  have hu0 := h.field_ne_zero
  have hn := contMDiff_direction he u hu hu0
  have hsq := fun y => SeibergWitten.direction_sq_add_sq_add_sq he u (hu0 y)
  obtain ⟨hc, rfl⟩ := hA
  obtain ⟨hc', rfl⟩ := hB
  have hE : Equivalence fun c c' : {c : BlownUp Y // IsCriticalPoint he u q c} =>
      AreGaugeEquivalent he u c.1 c'.1 := (equivalence_areGaugeEquivalent hu0).comap Subtype.val
  obtain ⟨hconf, hr, hflat, hD⟩ := h.isCriticalPoint_iff.1 hc
  obtain ⟨hconf', hr', hflat', hD'⟩ := h.isCriticalPoint_iff.1 hc'
  -- a gauge transform of the first point has the eigenvalue of the first point
  have hgauge : ∀ g ∈ gaugeGroup Y, reducibleDirac he u q (c.gauge (e := e) he u g).form
      (c.gauge (e := e) he u g).spinor = rate he u q c • (c.gauge (e := e) he u g).spinor :=
    fun g hg => by
      have h1 := reducibleDirac_gaugeField hu hu0 h.isTame hconf.1.1 hconf.1.2 hg
      rw [hD] at h1
      exact h1.trans (funext fun y => SeibergWitten.spinorSMul_smul _ _ _ _)
  constructor
  · intro hAB
    obtain ⟨g, hg, hcg⟩ := hE.eqvGen_iff.1 (Quot.eqvGen_exact hAB)
    have h1 := hgauge g hg
    rw [← show c' = c.gauge (e := e) he u g from hcg, hD'] at h1
    exact (smul_left_injective ℝ (spinor_ne_zero hconf') h1).symm
  · intro hrate
    obtain ⟨f, hf, hcf⟩ := (h.of_starCurvature_eq_zero hconf.1.1 hflat).exists_eq_sub _
      hconf'.1.1 hflat'
    obtain ⟨g, hg, hgf⟩ := exists_gaugeField_eq_sub (he := he) (u := u) c.form hf
    have hform : (c.gauge (e := e) he u g).form = c'.form := hgf.trans hcf.symm
    have hsm := contMDiff_spinorSMul hn hg.1 hconf.1.2
    have hnorm : ∀ y, ‖(c.gauge (e := e) he u g).spinor y‖ = ‖c.spinor y‖ := fun y =>
      SeibergWitten.norm_spinorSMul (hsq y) (hg.2 y) _
    have h1 := hgauge g hg
    rw [hform, hrate] at h1
    obtain ⟨-, z, hz⟩ := (h.of_starCurvature_eq_zero hconf'.1.1 hflat').hasSimpleSpectrum _ _ _ hsm
      hconf'.1.2 (fun h0 => spinor_ne_zero hconf (funext fun y => by
        rw [Pi.zero_apply, ← norm_eq_zero, ← hnorm]
        exact norm_eq_zero.2 (congrFun h0 y))) h1 hD'
    replace hz : c'.spinor = fun y => spinorSMul (direction he u y) z
      ((c.gauge (e := e) he u g).spinor y) := hz
    have hz1 : ‖z‖ = 1 := by
      have h2 := hconf'.2.2
      simp only [hz, SeibergWitten.Cylinder.norm_spinorSMul_eq (hsq _), hnorm, mul_pow] at h2
      rw [integral_const_mul, hconf.2.2, mul_one] at h2
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) two_ne_zero).1 h2
    refine Quot.sound ⟨fun y => g y * z, mul_mem_gaugeGroup hg (const_mem_gaugeGroup hz1), ?_⟩
    show c' = c.gauge (e := e) he u fun y => g y * z
    rw [← gauge_gauge_point hu0 (const_mem_gaugeGroup hz1) hg]
    refine BlownUp.ext (hform.symm.trans (funext fun y => funext fun k => ?_))
      (hr'.trans hr.symm) hz
    simp [BlownUp.gauge, gaugeField, FrameHodge.frameDeriv_constant]

end MonopoleFloer
