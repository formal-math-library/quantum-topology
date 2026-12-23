/-
The derivative of a section of the basepoint bundle along variations of a point of the blow-up.
-/
import Canon.MonopoleFloer.Count
import Canon.Lemmas.SeibergWitten.GaugeGroup.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Derivatives of sections of the basepoint bundle

A section is smooth along finite-dimensional families, so its derivative at a point is additive
and homogeneous in the variation, and at a zero it vanishes on the infinitesimal gauge
transformations.  So a section cannot be transverse at a zero on a moduli space of dimension zero
or one.

## Main results

* `MonopoleFloer.isBasepointSection_direction_iff`: the sections over a three-manifold.
* `MonopoleFloer.IsBasepointSection.apply_gauge`: the action of the gauge group.
* `MonopoleFloer.IsBasepointSection.deriv_move_add_smul`: linearity.
* `MonopoleFloer.IsBasepointSection.deriv_move_gaugeDirection`: gauge directions at a zero.
* `MonopoleFloer.IsBasepointSection.not_isTransverseAt`: no transverse zero in dimension at
  most one.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory SeibergWitten

noncomputable section

namespace MonopoleFloer

/-- The function `sinc` is smooth. -/
theorem contDiff_real_sinc : ContDiff ℝ ∞ Real.sinc := by
  rw [Real.sinc_eq_dslope]
  refine contDiff_iff_contDiffAt.2 fun x => AnalyticAt.contDiffAt ?_
  rcases eq_or_ne x 0 with rfl | hx
  · obtain ⟨p, hp⟩ := Real.analyticAt_sin (x := 0)
    exact hp.has_fpower_series_dslope_fslope.analyticAt
  · refine ((((analyticAt_id).sub analyticAt_const).inv (by simpa using hx)).smul
      ((Real.analyticAt_sin).sub analyticAt_const)).congr
      (dslope_eventuallyEq_slope_of_ne _ hx).symm

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x) {p : Y} {σ : BlownUp Y → ℂ}

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The points moved by combinations of two smooth variations form a smooth family. -/
theorem isSmoothPointFamily_move {c : BlownUp Y} {v w : Tangent Y}
    (hc : IsSmoothField (c.form, c.spinor)) (hv : IsSmoothField (v.1, v.2.2))
    (hw : IsSmoothField (w.1, w.2.2)) :
    IsSmoothPointFamily fun x : Fin 2 → ℝ => c.move 1 (x 0 • v + x 1 • w) := by
  have hx : ∀ i, ContMDiff (𝓘(ℝ, Fin 2 → ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun q : (Fin 2 → ℝ) × Y => q.1 i := fun i =>
    (contDiff_apply ℝ ℝ i).contMDiff.comp contMDiff_fst
  have h1 : ContMDiff (𝓘(ℝ, Fin 2 → ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun _ : (Fin 2 → ℝ) × Y => (1 : ℝ) := contMDiff_const
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact (hc.1.comp contMDiff_snd).add (h1.smul
      (((hx 0).smul (hv.1.comp contMDiff_snd)).add ((hx 1).smul (hw.1.comp contMDiff_snd))))
  · exact (hc.2.comp contMDiff_snd).add (h1.smul
      (((hx 0).smul (hv.2.comp contMDiff_snd)).add ((hx 1).smul (hw.2.comp contMDiff_snd))))
  · exact contDiff_const.add (contDiff_const.mul
      (((contDiff_apply ℝ ℝ 0).mul contDiff_const).add
        ((contDiff_apply ℝ ℝ 1).mul contDiff_const)))

/-- Over a three-manifold with the spin-c structure of the field `u` a section is a function of the
points of the blow-up that the gauge group multiplies by its values at `p`. -/
theorem isBasepointSection_direction_iff :
    IsBasepointSection e (direction he u) p σ ↔
      (∀ (c : BlownUp Y) (g : Y → ℂ), g ∈ gaugeGroup Y → IsSmoothField (c.form, c.spinor) →
          σ (c.gauge (e := e) he u g) = g p * σ c) ∧
        ∀ (k : ℕ) (F : (Fin k → ℝ) → BlownUp Y), IsSmoothPointFamily F →
          ContDiff ℝ ∞ fun x => σ (F x) :=
  Iff.rfl

variable {he u} in
/-- A gauge transformation `g` multiplies the values of a section by `g p`. -/
theorem IsBasepointSection.apply_gauge (hσ : IsBasepointSection e (direction he u) p σ)
    {g : Y → ℂ} (hg : g ∈ gaugeGroup Y) {c : BlownUp Y} (hc : IsSmoothField (c.form, c.spinor)) :
    σ (c.gauge (e := e) he u g) = g p * σ c :=
  hσ.1 c g hg hc

/-- The derivative of a section at a point is linear in the variation. -/
theorem IsBasepointSection.deriv_move_add_smul (hσ : IsBasepointSection e (direction he u) p σ)
    {c : BlownUp Y} {v w : Tangent Y} (hc : IsSmoothField (c.form, c.spinor))
    (hv : IsSmoothField (v.1, v.2.2)) (hw : IsSmoothField (w.1, w.2.2)) (a b : ℝ) :
    deriv (fun s : ℝ => σ (c.move s (a • v + b • w))) 0 =
      a • deriv (fun s : ℝ => σ (c.move s v)) 0 + b • deriv (fun s : ℝ => σ (c.move s w)) 0 := by
  set Φ := fun x : Fin 2 → ℝ => σ (c.move 1 (x 0 • v + x 1 • w))
  have hΦ : ContDiff ℝ ∞ Φ := hσ.2 2 _ (isSmoothPointFamily_move hc hv hw)
  set L := fderiv ℝ Φ 0
  have key : ∀ a b : ℝ, deriv (fun s : ℝ => σ (c.move s (a • v + b • w))) 0 = L ![a, b] := by
    intro a b
    have hline : HasDerivAt (fun s : ℝ => s • ![a, b]) ![a, b] 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).smul_const ![a, b]
    have h := HasFDerivAt.comp_hasDerivAt (x := (0 : ℝ))
      (by simpa using (hΦ.differentiable (by simp) 0).hasFDerivAt : HasFDerivAt Φ L ((0 : ℝ) • ![a, b]))
      hline
    rw [← h.deriv]
    congr 1
    funext s
    refine congrArg σ (BlownUp.ext ?_ ?_ ?_)
    · simp [BlownUp.move, smul_add, smul_smul]
    · simp [BlownUp.move]
      ring
    · simp [BlownUp.move, smul_add, smul_smul]
  have e0 : deriv (fun s : ℝ => σ (c.move s v)) 0 = L ![1, 0] := by
    rw [← key]
    simp
  have e1 : deriv (fun s : ℝ => σ (c.move s w)) 0 = L ![0, 1] := by
    rw [← key]
    simp
  rw [key, e0, e1, ← map_smul, ← map_smul, ← map_add]
  congr 1
  funext i
  fin_cases i <;> simp

/-- The complex structure of a direction is linear in the scalar. -/
theorem spinorSMul_re_add_im (n : Fin 3 → ℝ) (z : ℂ) (ψ : ℍ[ℝ]) :
    spinorSMul n z ψ = z.re • ψ + z.im • spinorSMul n Complex.I ψ := by
  ext <;> simp [spinorSMul, imQ_re, imQ_imI, imQ_imJ, imQ_imK] <;> ring

/-- At a zero of a section its derivative vanishes on the infinitesimal gauge transformations. -/
theorem IsBasepointSection.deriv_move_gaugeDirection
    (hσ : IsBasepointSection e (direction he u) p σ)
    {c : BlownUp Y} {f : Y → ℝ} (hc : IsSmoothField (c.form, c.spinor))
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hd : IsSmoothField ((gaugeDirection (e := e) he u c f).1,
      (gaugeDirection (e := e) he u c f).2.2))
    (h0 : σ c = 0) :
    deriv (fun s : ℝ => σ (c.move s (gaugeDirection (e := e) he u c f))) 0 = 0 := by
  set v := gaugeDirection (e := e) he u c f
  let F : (Fin 2 → ℝ) → BlownUp Y := fun x => ⟨c.form + x 0 • v.1, c.radius,
    fun y => Real.cos (x 1 * f y) • c.spinor y + (x 0 * Real.sinc (x 1 * f y)) • v.2.2 y⟩
  have hx : ∀ i, ContMDiff (𝓘(ℝ, Fin 2 → ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun q : (Fin 2 → ℝ) × Y => q.1 i := fun i =>
    (contDiff_apply ℝ ℝ i).contMDiff.comp contMDiff_fst
  have harg := (hx 1).mul (hf.comp contMDiff_snd)
  have hF : IsSmoothPointFamily F :=
    ⟨⟨(hc.1.comp contMDiff_snd).add ((hx 0).smul (hd.1.comp contMDiff_snd)),
      ((Real.contDiff_cos.contMDiff.comp harg).smul (hc.2.comp contMDiff_snd)).add
        (((hx 0).mul (contDiff_real_sinc.contMDiff.comp harg)).smul
          (hd.2.comp contMDiff_snd))⟩, contDiff_const⟩
  have hΦ : ContDiff ℝ ∞ fun x => σ (F x) := hσ.2 2 F hF
  set L := fderiv ℝ (fun x => σ (F x)) 0
  have key : ∀ d : Fin 2 → ℝ, HasDerivAt (fun s : ℝ => σ (F (s • d))) (L d) 0 := fun d => by
    have hline : HasDerivAt (fun s : ℝ => s • d) d 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).smul_const d
    exact HasFDerivAt.comp_hasDerivAt (x := (0 : ℝ))
      (by simpa using (hΦ.differentiable (by simp) 0).hasFDerivAt :
        HasFDerivAt (fun x => σ (F x)) L ((0 : ℝ) • d)) hline
  have heven : L ![0, 1] = 0 := by
    have h1 := key ![0, 1]
    have h2 := key (-![0, 1])
    have e2 : (fun s : ℝ => σ (F (s • -![0, 1]))) = fun s : ℝ => σ (F (s • ![0, 1])) := by
      funext s
      simp [F, Real.cos_neg]
    rw [e2, map_neg] at h2
    exact CharZero.eq_neg_self_iff.1 (h1.unique h2)
  have hgauge : L ![1, 1] = 0 := by
    have hz : ∀ s : ℝ, σ (F (s • ![1, 1])) = 0 := fun s => by
      let g : Y → ℂ := fun y => Complex.exp (((s * f y : ℝ) : ℂ) * Complex.I)
      have hexp : ContDiff ℝ ∞ fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I) :=
        (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp
      have hg : g ∈ gaugeGroup Y :=
        ⟨hexp.comp_contMDiff (contMDiff_const.mul hf), fun x => Complex.norm_exp_ofReal_mul_I _⟩
      have e3 : F (s • ![1, 1]) = c.gauge (e := e) he u g := by
        refine BlownUp.ext (funext fun y => funext fun k => ?_) rfl (funext fun y => ?_)
        · have hm : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun z => s * f z) y :=
            mdifferentiableAt_const.mul (hf.mdifferentiableAt (by simp))
          simp only [BlownUp.gauge, gaugeField, g, F, v, gaugeDirection, BlownUp.form_mk]
          rw [frameDeriv_expI (e := e) hm, frameDeriv_fun_mul e k mdifferentiableAt_const
            (hf.mdifferentiableAt (by simp)), frameDeriv_fun_const]
          have hi : ∀ a : ℝ, ((Complex.exp (((s * f y : ℝ) : ℂ) * Complex.I))⁻¹ *
              (a • (Complex.I * Complex.exp (((s * f y : ℝ) : ℂ) * Complex.I)))).im = a := fun a => by
            rw [Complex.real_smul, mul_left_comm, mul_comm Complex.I, ← mul_assoc _ _ Complex.I,
              inv_mul_cancel₀ (Complex.exp_ne_zero _)]
            simp
          simp only [hi]
          simp
          ring
        · have hs : ∀ θ : ℝ, θ * Real.sinc θ = Real.sin θ := fun θ => by
            rcases eq_or_ne θ 0 with rfl | hθ
            · simp
            · rw [Real.sinc_of_ne_zero hθ]
              field_simp
          simp only [BlownUp.gauge, gaugeField, g, F, v, gaugeDirection, BlownUp.form_mk,
            BlownUp.spinor_mk]
          rw [spinorSMul_re_add_im _ (Complex.exp _), Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
            smul_smul]
          simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
            mul_one, ← hs (s * f y)]
          ring_nf
      rw [e3, hσ.apply_gauge hg hc, h0, mul_zero]
    exact (key ![1, 1]).unique (by simpa only [hz] using hasDerivAt_const (0 : ℝ) (0 : ℂ))
  have hv : L ![1, 0] = 0 := by
    have e4 : (![1, 0] : Fin 2 → ℝ) = ![1, 1] - ![0, 1] := by
      funext i
      fin_cases i <;> simp
    rw [e4, map_sub, hgauge, heven, sub_zero]
  have e5 : (fun s : ℝ => σ (c.move s v)) = fun s : ℝ => σ (F (s • ![1, 0])) := by
    funext s
    congr 1
    refine BlownUp.ext ?_ ?_ (funext fun y => ?_) <;>
      simp [F, BlownUp.move, v, gaugeDirection]
  rw [e5, (key ![1, 0]).deriv, hv]

variable [MeasurableSpace Y] [BorelSpace Y] (q : Field Y → Field Y)

/-- A section has no transverse zero on a moduli space of dimension zero or one. -/
theorem IsBasepointSection.not_isTransverseAt (hσ : IsBasepointSection e (direction he u) p σ)
    {T : Set (ℝ → Tangent Y)} {γ : ℝ → BlownUp Y} {k : ℕ}
    (hγ : IsSmoothField ((γ 0).form, (γ 0).spinor)) (hd : HasDimensionWithin he u q T γ k)
    (hk : k ≤ 1) (h0 : σ (γ 0) = 0) : ¬ IsTransverseAt he u q σ T γ := by
  intro ht
  obtain ⟨v, hv, hbasis⟩ := hd
  suffices h : ∃ z₀ : ℂ, ∀ z : ℂ, ∃ a : ℝ, z = a • z₀ by
    obtain ⟨z₀, hz⟩ := h
    obtain ⟨a, ha⟩ := hz 1
    obtain ⟨b, hb⟩ := hz Complex.I
    have ha1 := congrArg Complex.re ha
    have ha2 := congrArg Complex.im ha
    have hb1 := congrArg Complex.re hb
    have hb2 := congrArg Complex.im hb
    simp at ha1 ha2 hb1 hb2
    rcases ha2 with h | h
    · simp [h] at ha1
    · simp [h] at hb2
  have hzero : ∀ {f : Y → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f →
      IsSmoothField ((gaugeDirection (e := e) he u (γ 0) f).1,
        (gaugeDirection (e := e) he u (γ 0) f).2.2) →
      deriv (fun s : ℝ => σ ((γ 0).move s (gaugeDirection (e := e) he u (γ 0) f))) 0 = 0 :=
    fun hf h => hσ.deriv_move_gaugeDirection he u hγ hf h h0
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  · refine ⟨0, fun z => ⟨0, ?_⟩⟩
    obtain ⟨w, hwT, hw, hlin, rfl⟩ := ht z
    obtain ⟨x, f, hf, hx⟩ := (hbasis w hwT hw hlin).exists
    have e0 : w 0 = gaugeDirection (e := e) he u (γ 0) f := by simp [hx 0]
    rw [zero_smul, sectionDeriv, e0]
    exact hzero hf (e0 ▸ (hw.1.2 0).1)
  · refine ⟨sectionDeriv σ γ (v 0), fun z => ?_⟩
    obtain ⟨w, hwT, hw, hlin, rfl⟩ := ht z
    obtain ⟨x, f, hf, hx⟩ := (hbasis w hwT hw hlin).exists
    refine ⟨x 0, ?_⟩
    have hwv : IsSmoothField ((w 0).1, (w 0).2.2) := (hw.1.2 0).1
    have hvv : IsSmoothField ((v 0 0).1, (v 0 0).2.2) := ((hv 0).2.1.1.2 0).1
    have e0 : gaugeDirection (e := e) he u (γ 0) f = w 0 + (-(x 0)) • v 0 0 := by
      rw [hx 0, Fin.sum_univ_one, neg_smul]
      abel
    have hg : IsSmoothField ((gaugeDirection (e := e) he u (γ 0) f).1,
        (gaugeDirection (e := e) he u (γ 0) f).2.2) := by
      rw [e0]
      have h1 : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun _ : Y => -(x 0) := contMDiff_const
      exact ⟨hwv.1.add (h1.smul hvv.1), hwv.2.add (h1.smul hvv.2)⟩
    have h := hσ.deriv_move_add_smul he u hγ hvv hg (x 0) 1
    rw [one_smul, one_smul, hzero hf hg, add_zero] at h
    rw [sectionDeriv, sectionDeriv, ← h, hx 0, Fin.sum_univ_one]

end MonopoleFloer
