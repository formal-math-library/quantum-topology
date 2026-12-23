/-
Cylinders over the unit circle in `ℂ × ℝ`: a framed link with two components, and the height of
an immersed piece of the plane in a round cylinder.  The flat annulus around the unit circle.
-/
import Canon.Lemmas.Skein.CircleBand
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Two cylinders over the unit circle

In the thickened plane `ℂ × ℝ` the cylinders `S¹ × [-1, 1]` and `S¹ × [2, 4]` over the unit
circle are two disjoint embedded annuli: the unit circle at the heights `0` and `3`, each with
its vertical framing.  Together they are swept out by a family of two bands, which gives an
explicit framed link with two components for tests.

The file also proves the fact that tells the centre line of a band on a round cylinder from its
edges: a differentiable map of the plane into the cylinder `S¹ × ℝ` whose height has a local
maximum at a point has a derivative of rank at most one there.

## Main definitions and results

* `Skein.CircleBand.pair`: the two bands `(t, s) ↦ (exp (2πit), s)` and
  `(t, s) ↦ (exp (2πit), 3 + s)`.
* `Skein.CircleBand.isBandFamily_pair`: they form a band family.
* `Skein.CircleBand.bandSet_pair`: they sweep out the two cylinders.
* `Skein.CircleBand.not_injective_fderiv_of_isLocalMax_height`: a map of the plane into the
  round cylinder is not an immersion at a local maximum of its height.
* `Skein.CircleBand.flat`: the band `(s, t) ↦ (1 + t / 2) exp (2πis)` of the plane `ℂ`.
* `Skein.CircleBand.isBandFamily_flat`, `Skein.CircleBand.bandSet_flat`: it is a band family of
  the plane, and sweeps out the flat annulus `1 / 2 ≤ ‖z‖ ≤ 3 / 2` around the unit circle.
-/

open Set Filter Topology
open scoped Manifold ContDiff

namespace Skein.CircleBand

/-- The two vertical bands of half-height `1` over the unit circle at the heights `0` and
`3`. -/
noncomputable def pair (i : Fin 2) : ℝ × ℝ → ℂ × ℝ :=
  verticalBand curve (fun _ => 3 * (i : ℝ)) 1

/-- The values of the two bands. -/
theorem pair_apply (i : Fin 2) (t s : ℝ) : pair i (t, s) = (curve t, 3 * (i : ℝ) + s) := by
  simp [pair, verticalBand]

/-- The two bands over the unit circle form a band family: two disjoint embedded annuli in
`ℂ × ℝ`. -/
theorem isBandFamily_pair : IsBandFamily (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) pair := by
  refine isBandFamily_verticalBand_const (γ := fun _ : Fin 2 => curve)
    (m := fun i => 3 * (i : ℝ)) (r := fun _ => 1) (fun _ => one_pos)
    (fun _ => contMDiff_iff_contDiff.2 contDiff_curve) (fun _ => periodic_curve)
    (fun _ t => mfderiv_curve_ne_zero t) (fun _ t t' h => curve_eq_imp h)
    (fun i j hij _ => ?_) (fun _ t => BoundarylessManifold.isInteriorPoint)
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | norm_num

/-- The two bands sweep out the cylinders `S¹ × [-1, 1]` and `S¹ × [2, 4]`. -/
theorem bandSet_pair :
    bandSet pair = {x : ℂ × ℝ | ‖x.1‖ = 1 ∧ (|x.2| ≤ 1 ∨ |x.2 - 3| ≤ 1)} := by
  ext x
  simp only [bandSet, mem_ofPred_eq]
  constructor
  · rintro ⟨i, s, t, ht, rfl⟩
    rw [pair_apply]
    refine ⟨norm_curve s, ?_⟩
    fin_cases i
    · left
      simpa using ht
    · right
      simpa using ht
  · rintro ⟨h1, h2⟩
    have h3 : x.1 ∈ range curve := by
      rw [range_curve]
      exact h1
    obtain ⟨s, hs⟩ := h3
    rcases h2 with h2 | h2
    · exact ⟨0, s, x.2, h2, by rw [pair_apply]; exact Prod.ext hs (by simp)⟩
    · exact ⟨1, s, x.2 - 3, h2, by rw [pair_apply]; exact Prod.ext hs (by simp)⟩

/-- A differentiable map of the plane into the cylinder `S¹ × ℝ` in `ℂ × ℝ` whose height has a
local maximum at a point is not an immersion at that point: there its derivative takes values in
the line tangent to the horizontal circle. -/
theorem not_injective_fderiv_of_isLocalMax_height {f : ℝ × ℝ → ℂ × ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) (h1 : ∀ᶠ q in 𝓝 p, ‖(f q).1‖ = 1)
    (h2 : IsLocalMax (fun q => (f q).2) p) : ¬ Function.Injective (fderiv ℝ f p) := by
  intro hinj
  set D := fderiv ℝ f p with hD
  have hfd : HasFDerivAt f D p := hf.hasFDerivAt
  -- the height is critical
  have hsnd : ∀ v, (D v).2 = 0 := by
    have h := h2.hasFDerivAt_eq_zero hfd.snd
    intro v
    have := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L v) h
    simpa using this
  -- the squared distance to the axis is constant
  have hre : HasFDerivAt (fun q => (f q).1.re) (Complex.reCLM.comp ((ContinuousLinearMap.fst ℝ ℂ ℝ).comp D)) p :=
    Complex.reCLM.hasFDerivAt.comp p hfd.fst
  have him : HasFDerivAt (fun q => (f q).1.im) (Complex.imCLM.comp ((ContinuousLinearMap.fst ℝ ℂ ℝ).comp D)) p :=
    Complex.imCLM.hasFDerivAt.comp p hfd.fst
  have hsq := (hre.pow 2).add (him.pow 2)
  have hconst : (fun q => (f q).1.re ^ 2 + (f q).1.im ^ 2) =ᶠ[𝓝 p] fun _ => (1 : ℝ) := by
    filter_upwards [h1] with q hq
    have := Complex.sq_norm (f q).1
    rw [hq, Complex.normSq_apply] at this
    nlinarith [this]
  have hzero := hsq.unique ((hasFDerivAt_const (1 : ℝ) p).congr_of_eventuallyEq hconst)
  have horth : ∀ v, (f p).1.re * (D v).1.re + (f p).1.im * (D v).1.im = 0 := by
    intro v
    have := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L v) hzero
    simp at this
    linarith
  have hz : (f p).1.re ≠ 0 ∨ (f p).1.im ≠ 0 := by
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    have h0 : (f p).1 = 0 := Complex.ext hcon.1 hcon.2
    have := h1.self_of_nhds
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  set u := D (1, 0) with hu
  set w := D (0, 1) with hw
  have e1 := horth (1, 0)
  have e2 := horth (0, 1)
  rw [← hu] at e1
  rw [← hw] at e2
  have hdet : u.1.re * w.1.im - w.1.re * u.1.im = 0 := by
    have hx : (f p).1.re * (u.1.re * w.1.im - w.1.re * u.1.im) = 0 := by
      linear_combination w.1.im * e1 - u.1.im * e2
    have hy : (f p).1.im * (u.1.re * w.1.im - w.1.re * u.1.im) = 0 := by
      linear_combination u.1.re * e2 - w.1.re * e1
    rcases hz with hz | hz
    · exact (mul_eq_zero.1 hx).resolve_left hz
    · exact (mul_eq_zero.1 hy).resolve_left hz
  have hlin : ∀ a c : ℝ, D (a, c) = a • u + c • w := by
    intro a c
    have : ((a, c) : ℝ × ℝ) = a • ((1, 0) : ℝ × ℝ) + c • ((0, 1) : ℝ × ℝ) := by
      ext <;> simp
    rw [this, map_add, map_smul, map_smul]
  have hker : ∀ a c : ℝ, a • u + c • w = 0 → a = 0 ∧ c = 0 := by
    intro a c h
    have h0 : D (a, c) = D 0 := by rw [hlin, h, map_zero]
    have := hinj h0
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
  have hu2 : u.2 = 0 := hsnd (1, 0)
  have hw2 : w.2 = 0 := hsnd (0, 1)
  have k1 : w.1.re • u + (-u.1.re) • w = 0 := by
    refine Prod.ext (Complex.ext ?_ ?_) ?_
    · simp; ring
    · simp; linear_combination -hdet
    · simp [hu2, hw2]
  have k2 : w.1.im • u + (-u.1.im) • w = 0 := by
    refine Prod.ext (Complex.ext ?_ ?_) ?_
    · simp; linear_combination hdet
    · simp; ring
    · simp [hu2, hw2]
  have hure : u.1.re = 0 := by simpa using (hker _ _ k1).2
  have huim : u.1.im = 0 := by simpa using (hker _ _ k2).2
  have hu0 : u = 0 := Prod.ext (Complex.ext hure huim) hu2
  have : ((1, 0) : ℝ × ℝ) = 0 := hinj (by rw [← hu, hu0, map_zero])
  exact one_ne_zero (congrArg Prod.fst this)

/-! ### The flat annulus around the unit circle -/

/-- The flat round annulus around the unit circle of the plane `ℂ`: the point `(s, t)` goes to
the point of argument `2πs` and modulus `1 + t / 2`. -/
noncomputable def flat (p : ℝ × ℝ) : ℂ := ((1 + p.2 / 2 : ℝ) : ℂ) * curve p.1

/-- The centre line of the flat annulus is the unit circle. -/
theorem flat_zero (s : ℝ) : flat (s, 0) = curve s := by
  simp [flat]

/-- The modulus of a point of the flat annulus. -/
theorem norm_flat {s t : ℝ} (ht : |t| ≤ 1) : ‖flat (s, t)‖ = 1 + t / 2 := by
  have h : 0 ≤ 1 + t / 2 := by linarith [(abs_le.1 ht).1]
  rw [flat, norm_mul, norm_curve, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h]

/-- The derivative of the flat annulus. -/
theorem hasFDerivAt_flat (p : ℝ × ℝ) :
    HasFDerivAt flat
      ((((1 + p.2 / 2 : ℝ) : ℂ)) • (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
          (curve p.1 * (2 * Real.pi * Complex.I)) +
        curve p.1 • ((1 / 2 : ℝ) • Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))) p := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => ((1 + q.2 / 2 : ℝ) : ℂ))
      ((1 / 2 : ℝ) • Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
    have h2 : HasFDerivAt (fun q : ℝ × ℝ => (1 + q.2 / 2 : ℝ))
        ((1 / 2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
      have := ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).const_smul (1 / 2 : ℝ)).const_add 1
      refine this.congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)
      simp [div_eq_inv_mul]
    refine (Complex.ofRealCLM.hasFDerivAt.comp p h2).congr_fderiv ?_
    ext <;> simp
  have h4 : HasFDerivAt (fun q : ℝ × ℝ => curve q.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (curve p.1 * (2 * Real.pi * Complex.I))) p := by
    refine ((hasDerivAt_curve p.1).hasFDerivAt.comp p
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p))).congr_fderiv ?_
    ext <;> simp
  exact h1.mul h4

/-- The flat annulus is immersed along the strip `|t| ≤ 1`. -/
theorem injective_fderiv_flat {s t : ℝ} (ht : |t| ≤ 1) :
    Function.Injective (fderiv ℝ flat (s, t)) := by
  rw [(hasFDerivAt_flat (s, t)).fderiv]
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have hc : curve s ≠ 0 := by
    intro h
    have := norm_curve s
    rw [h, norm_zero] at this
    exact zero_ne_one this
  have hpos : 0 < 1 + t / 2 := by linarith [(abs_le.1 ht).1]
  have h1 : curve s * (((1 + t / 2 : ℝ) : ℂ) * ((v.1 : ℂ) * (2 * Real.pi * Complex.I)) +
      ((1 / 2 : ℝ) : ℂ) * (v.2 : ℂ)) = 0 := by
    have := hv
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_snd',
      Complex.ofRealCLM_apply, smul_eq_mul, Complex.real_smul] at this
    linear_combination this
  have h2 := (mul_eq_zero.1 h1).resolve_left hc
  have hre := congrArg Complex.re h2
  have him := congrArg Complex.im h2
  simp at hre him
  exact Prod.ext (him.resolve_left hpos.ne') hre

/-- The flat round annulus is a band family of the plane with one band. -/
theorem isBandFamily_flat : IsBandFamily 𝓘(ℝ, ℂ) (fun _ : Fin 1 => flat) := by
  refine ⟨fun _ => contMDiff_iff_contDiff.2 ?_, fun _ s t => ?_, fun _ s t ht => ?_,
    fun i j s t s' t' ht ht' h => ?_, fun _ _ _ _ => BoundarylessManifold.isInteriorPoint⟩
  · have h0 : ContDiff ℝ ∞ fun q : ℝ × ℝ => (1 + q.2 / 2 : ℝ) := by fun_prop
    have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => ((1 + q.2 / 2 : ℝ) : ℂ) :=
      Complex.ofRealCLM.contDiff.comp h0
    exact h1.mul (contDiff_curve.comp contDiff_fst)
  · simp only [flat]
    rw [periodic_curve s]
  · rw [mfderiv_eq_fderiv]
    exact injective_fderiv_flat ht
  · have h : flat (s, t) = flat (s', t') := h
    have hn : ‖flat (s, t)‖ = ‖flat (s', t')‖ := by rw [h]
    rw [norm_flat ht, norm_flat ht'] at hn
    have htt : t = t' := by linarith
    subst htt
    have hpos : (0 : ℝ) < 1 + t / 2 := by linarith [(abs_le.1 ht).1]
    have hne : ((1 + t / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hpos.ne'
    exact ⟨Subsingleton.elim i j, rfl, curve_eq_imp (mul_left_cancel₀ hne h)⟩

/-- The flat round annulus sweeps out the closed annulus `1 / 2 ≤ ‖z‖ ≤ 3 / 2`. -/
theorem bandSet_flat :
    bandSet (fun _ : Fin 1 => flat) = {z : ℂ | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 3 / 2} := by
  ext z
  constructor
  · rintro ⟨-, s, t, ht, rfl⟩
    rw [mem_ofPred_eq, norm_flat ht]
    constructor <;> linarith [(abs_le.1 ht).1, (abs_le.1 ht).2]
  · rintro ⟨h1, h2⟩
    have hr : (0 : ℝ) < ‖z‖ := by linarith
    have hz : (↑(‖z‖)⁻¹ : ℂ) * z ∈ range curve := by
      rw [range_curve, mem_ofPred_eq, norm_mul, Complex.norm_real, norm_inv, norm_norm,
        inv_mul_cancel₀ hr.ne']
    obtain ⟨s, hs⟩ := hz
    refine ⟨0, s, 2 * (‖z‖ - 1), abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩
    show flat (s, 2 * (‖z‖ - 1)) = z
    simp only [flat]
    rw [hs, ← mul_assoc, ← Complex.ofReal_mul]
    have : (1 + 2 * (‖z‖ - 1) / 2) * (‖z‖)⁻¹ = 1 := by
      field_simp
      ring
    rw [this, Complex.ofReal_one, one_mul]

end Skein.CircleBand
