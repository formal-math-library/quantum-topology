/-
Peripheral loops of the once-punctured torus lift to closed loops of the plane.
-/
import Canon.Surface.PuncturedTorus
import Canon.Surface.Peripheral
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Peripheral loops of the punctured torus have closed lifts

A peripheral loop of the once-punctured torus bounds a once-punctured disc.  In the torus the
puncture fills the disc, so every loop that runs in a peripheral loop extends over a disc of the
torus, and its lifts to the plane along `(x, y) ↦ (Circle.exp x, Circle.exp y)` are closed
loops: a peripheral loop has no displacement in the lattice of the periods.

## Main results

* `Surface.lift_one_eq_lift_zero`: a loop of the circle which extends over a disc has closed
  lifts to the line.
* `Surface.IsPeripheralLoop.exists_nullHomotopy`: a loop in a peripheral loop of the punctured
  torus extends over a disc of the torus.
* `Surface.IsPeripheralLoop.lift_closed`: its lifts to the plane are closed.
-/

open Set Topology unitInterval

namespace Surface

/-- **A loop of the circle which extends over a disc has closed lifts.**  Let `H` be a map of
the square to the circle which is constant on the side `s = 0` and takes the same values on the
sides `t = 0` and `t = 1`.  Then every lift to the line of the loop `t ↦ H (1, t)` has the same
value at both ends. -/
theorem lift_one_eq_lift_zero (H : C(I × I, Circle)) (h0 : ∀ t, H (0, t) = H (0, 0))
    (h01 : ∀ s, H (s, 0) = H (s, 1)) {a : I → ℝ} (ha : Continuous a)
    (hlift : ∀ t, Circle.exp (a t) = H (1, t)) : a 1 = a 0 := by
  have cov := Circle.isCoveringMap_exp
  obtain ⟨e₀, he₀⟩ := Circle.exp_surjective (H (0, 0))
  have H_0 : ∀ t, H (0, t) = Circle.exp ((ContinuousMap.const I e₀) t) := fun t => by
    rw [h0 t, ContinuousMap.const_apply, he₀]
  obtain ⟨Hl, hHl⟩ : ∃ Hl, Hl = cov.liftHomotopy H (ContinuousMap.const I e₀) H_0 := ⟨_, rfl⟩
  have hlifts : ∀ p, Circle.exp (Hl p) = H p := fun p => by
    rw [hHl]
    exact congr_fun (cov.liftHomotopy_lifts H (ContinuousMap.const I e₀) H_0) p
  have hzero : ∀ t, Hl (0, t) = e₀ := fun t => by
    rw [hHl]
    exact cov.liftHomotopy_zero H _ H_0 t
  -- the two sides of the square have the same lift
  have hside : (fun s : I => Hl (s, 0)) = fun s : I => Hl (s, 1) :=
    cov.eq_of_comp_eq (Hl.continuous.comp (continuous_id.prodMk continuous_const))
      (Hl.continuous.comp (continuous_id.prodMk continuous_const))
      (funext fun s => by simp only [Function.comp_apply, hlifts, h01 s]) 0
      (by rw [hzero, hzero])
  -- the given lift differs from the lift of the last side by a period
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ((hlift 0).trans (hlifts (1, 0)).symm)
  have htop : (fun t : I => a t - m * (2 * Real.pi)) = fun t : I => Hl (1, t) :=
    cov.eq_of_comp_eq (ha.sub continuous_const)
      (Hl.continuous.comp (continuous_const.prodMk continuous_id))
      (funext fun t => by
        simp only [Function.comp_apply]
        rw [Circle.exp_sub, Circle.exp_int_mul_two_pi, div_one, hlift, hlifts]) 0
      (by rw [hm]; ring)
  have h1 := congr_fun htop 1
  have h2 := congr_fun htop 0
  have h3 := congr_fun hside 1
  linarith

/-- **A loop in a peripheral loop of the punctured torus extends over a disc of the torus.**
Let `C` be a peripheral loop of the once-punctured torus and `c` a loop of the torus which runs
in `C`.  Then there is a map `H` of the square to the torus which is the puncture on the side
`s = 0`, the loop `c` on the side `s = 1`, and takes the same values on the sides `t = 0` and
`t = 1`. -/
theorem IsPeripheralLoop.exists_nullHomotopy {C : Set puncturedTorus} (hC : IsPeripheralLoop C)
    {c : I → Circle × Circle} (hc : Continuous c) (hper : c 0 = c 1)
    (hmem : ∀ t, ∃ x ∈ C, (x : Circle × Circle) = c t) :
    ∃ H : C(I × I, Circle × Circle), (∀ t, H (0, t) = 1) ∧ (∀ s, H (s, 0) = H (s, 1)) ∧
      ∀ t, H (1, t) = c t := by
  classical
  obtain ⟨f, hf, hfC⟩ := hC
  -- the extension of the punctured disc over its centre
  obtain ⟨g, hg⟩ : ∃ g : ℂ → Circle × Circle, g = fun z =>
      if h : z ∈ Metric.closedBall (0 : ℂ) 1 \ {0} then (f ⟨z, h⟩ : Circle × Circle) else 1 :=
    ⟨_, rfl⟩
  have hg0 : g 0 = 1 := by
    rw [hg]
    exact dif_neg fun h => h.2 rfl
  have hgf : ∀ z : ↥(Metric.closedBall (0 : ℂ) 1 \ {0}), g z = f z := fun z => by
    rw [hg]
    simp only [z.2, dif_pos, Subtype.coe_eta]
  have hgcont : ContinuousOn g (Metric.closedBall 0 1) := by
    intro z hz
    by_cases hz0 : z = 0
    · -- near the centre the punctured disc leaves every compact set of the punctured torus
      subst hz0
      intro U hU
      rw [hg0] at hU
      obtain ⟨V, hVU, hVo, hV1⟩ := mem_nhds_iff.1 hU
      have hK : IsCompact (Subtype.val ⁻¹' Vᶜ : Set puncturedTorus) := by
        rw [Subtype.isCompact_iff, image_preimage_eq_of_subset
          fun x hx => ⟨⟨x, fun h : x = 1 => hx (h ▸ hV1)⟩, rfl⟩]
        exact hVo.isClosed_compl.isCompact
      have hK' : IsCompact (Subtype.val '' (f ⁻¹' (Subtype.val ⁻¹' Vᶜ)) : Set ℂ) :=
        (hf.isCompact_preimage hK).image continuous_subtype_val
      have h0K : (0 : ℂ) ∉ Subtype.val '' (f ⁻¹' (Subtype.val ⁻¹' Vᶜ)) := by
        rintro ⟨z, -, hz⟩
        exact z.2.2 hz
      have hev : ∀ᶠ z in 𝓝[Metric.closedBall (0 : ℂ) 1] 0,
          z ∉ Subtype.val '' (f ⁻¹' (Subtype.val ⁻¹' Vᶜ)) :=
        mem_nhdsWithin_of_mem_nhds (hK'.isClosed.isOpen_compl.mem_nhds h0K)
      rw [Filter.mem_map]
      refine Filter.mem_of_superset hev fun z hz => hVU ?_
      by_cases hzD : z ∈ Metric.closedBall (0 : ℂ) 1 \ {0}
      · have h1 := hgf ⟨z, hzD⟩
        by_contra hzV
        exact hz ⟨⟨z, hzD⟩, by simpa only [mem_preimage, mem_compl_iff, ← h1] using hzV, rfl⟩
      · have h1 : g z = 1 := by
          rw [hg]
          exact dif_neg hzD
        simp only [h1, hV1]
    · -- away from the centre the extension is the given embedding
      have hD : Metric.closedBall (0 : ℂ) 1 \ {0} ∈ 𝓝[Metric.closedBall (0 : ℂ) 1] z := by
        rw [sdiff_eq]
        exact inter_mem_nhdsWithin _ (isOpen_compl_singleton.mem_nhds hz0)
      have hgD : ContinuousOn g (Metric.closedBall (0 : ℂ) 1 \ {0}) := by
        rw [continuousOn_iff_continuous_domRestrict]
        exact (continuous_subtype_val.comp hf.continuous).congr fun z => (hgf z).symm
      exact (hgD z ⟨hz, hz0⟩).mono_of_mem_nhdsWithin hD
  -- the loop in the coordinate of the circle
  have hex : ∀ t, ∃ z : ↥(Metric.closedBall (0 : ℂ) 1 \ {0}),
      ‖(z : ℂ)‖ = 1 ∧ (f z : Circle × Circle) = c t := fun t => by
    obtain ⟨x, hx, hxc⟩ := hmem t
    rw [← hfC] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    exact ⟨z, hz, hxc⟩
  choose h hh1 hhc using hex
  have hhcont : Continuous h := by
    rw [hf.isEmbedding.continuous_iff, Topology.IsInducing.subtypeVal.continuous_iff]
    exact hc.congr fun t => (hhc t).symm
  have hh01 : h 0 = h 1 :=
    hf.injective (Subtype.val_injective ((hhc 0).trans (hper.trans (hhc 1).symm)))
  have hmem' : ∀ p : I × I, ((p.1 : ℝ) : ℂ) * (h p.2 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 :=
    fun p => by
      rw [mem_closedBall_zero_iff, norm_mul, hh1, mul_one, Complex.norm_real,
        Real.norm_of_nonneg p.1.2.1]
      exact p.1.2.2
  have hcontH : Continuous fun p : I × I => g (((p.1 : ℝ) : ℂ) * (h p.2 : ℂ)) :=
    hgcont.comp_continuous ((Complex.continuous_ofReal.comp
      (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_subtype_val.comp (hhcont.comp continuous_snd))) hmem'
  refine ⟨⟨_, hcontH⟩, fun t => ?_, fun s => ?_, fun t => ?_⟩
  · simp only [ContinuousMap.coe_mk, Icc.coe_zero, Complex.ofReal_zero, zero_mul, hg0]
  · simp only [ContinuousMap.coe_mk, hh01]
  · simp only [ContinuousMap.coe_mk, Icc.coe_one, Complex.ofReal_one, one_mul, hgf, hhc]

/-- **A peripheral loop of the punctured torus has closed lifts to the plane.**  Let `C` be a
peripheral loop of the once-punctured torus and `c` a loop of the torus which runs in `C`.  If
`t ↦ (a t, b t)` is a lift of `c` to the plane along the covering
`(x, y) ↦ (Circle.exp x, Circle.exp y)`, then it has the same value at both ends. -/
theorem IsPeripheralLoop.lift_closed {C : Set puncturedTorus} (hC : IsPeripheralLoop C)
    {c : ℝ → Circle × Circle} (hc : Continuous c) (hper : c 0 = c 1)
    (hmem : ∀ t, ∃ x ∈ C, (x : Circle × Circle) = c t) {a b : ℝ → ℝ} (ha : Continuous a)
    (hb : Continuous b) (hlift : ∀ t, c t = (Circle.exp (a t), Circle.exp (b t))) :
    a 1 = a 0 ∧ b 1 = b 0 := by
  obtain ⟨H, hH0, hH01, hH1⟩ := hC.exists_nullHomotopy (c := fun t : I => c t)
    (hc.comp continuous_subtype_val) hper fun t => hmem t
  constructor
  · refine lift_one_eq_lift_zero ((ContinuousMap.fst).comp H) (fun t => ?_) (fun s => ?_)
      (a := fun t : I => a t) (ha.comp continuous_subtype_val) fun t => ?_
    · simp only [ContinuousMap.comp_apply, hH0]
    · simp only [ContinuousMap.comp_apply, hH01 s]
    · simp only [ContinuousMap.comp_apply, hH1, hlift, ContinuousMap.fst_apply]
  · refine lift_one_eq_lift_zero ((ContinuousMap.snd).comp H) (fun t => ?_) (fun s => ?_)
      (a := fun t : I => b t) (hb.comp continuous_subtype_val) fun t => ?_
    · simp only [ContinuousMap.comp_apply, hH0]
    · simp only [ContinuousMap.comp_apply, hH01 s]
    · simp only [ContinuousMap.comp_apply, hH1, hlift, ContinuousMap.snd_apply]

end Surface
