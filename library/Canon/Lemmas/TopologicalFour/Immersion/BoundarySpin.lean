/-
An immersed half-plane whose collar turns about its edge, with a normal framing.
-/
import Canon.Lemmas.TopologicalFour.Immersion.PushProfile
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The spin of a surface round its boundary

Four-space is written `ℝ × ℝ × ℂ`, with coordinates `(s, ψ, z)`: the edge is the `s`-axis, a sheet
containing the edge is the plane `z = 0`, and the half-plane `(s, ρ) ↦ (s, 0, i ρ)` starts at the
edge, transversally to that sheet.  For an angle `φ s` the half-plane is changed so that near the
edge it is turned by `exp (i φ s)` in the coordinate `z`, while it is unchanged where
`exp (i φ s) = 1` and where `3 ≤ ρ`.  It stays immersed: for fixed `s` it is a curve of the space
of `(ψ, z)` whose velocity never points in the direction of negative `ψ`.  The smallest rotation
taking the `ψ`-axis to the velocity therefore gives a normal framing.  Near the edge it is the
turned framing rotated by the angle `- φ s`: with `φ` increasing by `2 π n`, this changes the
framing along the edge by `n` full turns.

## Main results

* `TopologicalFour.Immersion.bijective_fderiv_spinTube`: the changed half-plane is immersed and
  the tube frames it.
* `TopologicalFour.Immersion.exists_boundarySpin`: the spin with a given number of turns.
-/

open Set Function
open scoped ContDiff

noncomputable section

namespace TopologicalFour.Immersion

/-- The turn of `z` by the angle `φ s`. -/
def spinTurn (φ : ℝ → ℝ) (x : ℝ × ℝ × ℂ) : ℝ × ℝ × ℂ :=
  (x.1, x.2.1, Complex.exp (φ x.1 * Complex.I) * x.2.2)

/-- The standard tube of the half-plane: `((s, ρ), (t₁, t₂)) ↦ (s, - t₂, t₁ + i ρ)`. -/
def spinStandard (x : (ℝ × ℝ) × ℝ × ℝ) : ℝ × ℝ × ℂ := (x.1.1, -x.2.2, x.2.1 + x.1.2 * Complex.I)

/-- The rotation of the fibre by the angle `- θ`. -/
def fibreTurn (θ : ℝ) (t : ℝ × ℝ) : ℝ × ℝ :=
  (t.1 * Real.cos θ + t.2 * Real.sin θ, -(t.1 * Real.sin θ) + t.2 * Real.cos θ)

/-- The bump by which the curves are moved along `ψ`. -/
def spinBump (ρ : ℝ) : ℝ := profile (ρ - 2, 0)

/-- The derivative of the bump. -/
def spinBumpSlope (ρ : ℝ) : ℝ := profileSlope (ρ - 2, 0) * (ρ - 2)

/-- The weight of the turned direction in the velocity of the curves. -/
def spinWeight (ρ : ℝ) : ℝ :=
  1 - Real.smoothTransition (ρ - 1) - ρ * deriv Real.smoothTransition (ρ - 1)

/-- The changed half-plane. -/
def boundarySpin (φ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ × ℂ :=
  (p.1, (1 - Real.cos (φ p.1)) * spinBump p.2,
    p.2 * ((1 - Real.smoothTransition (p.2 - 1)) * (Complex.exp (φ p.1 * Complex.I) - 1) + 1) *
      Complex.I)

/-- The `ψ`-component of the velocity. -/
def spinRise (φ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ := (1 - Real.cos (φ p.1)) * spinBumpSlope p.2

/-- The `z`-component of the velocity. -/
def spinVelocity (φ : ℝ → ℝ) (p : ℝ × ℝ) : ℂ :=
  (spinWeight p.2 * (Complex.exp (φ p.1 * Complex.I) - 1) + 1) * Complex.I

/-- The length of the velocity. -/
def spinLength (φ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  √(spinRise φ p ^ 2 + Complex.normSq (spinVelocity φ p))

/-- The rotated vector `x` of the plane `z`, times a positive factor. -/
def spinNormal (φ : ℝ → ℝ) (x : ℂ) (p : ℝ × ℝ) : ℝ × ℝ × ℂ :=
  (0, -((x.re * (spinVelocity φ p).re + x.im * (spinVelocity φ p).im) *
      (spinLength φ p + spinRise φ p)),
    (spinLength φ p * (spinLength φ p + spinRise φ p)) • x -
      (x.re * (spinVelocity φ p).re + x.im * (spinVelocity φ p).im) • spinVelocity φ p)

/-- The tube of the changed half-plane. -/
def spinTube (φ : ℝ → ℝ) (x : (ℝ × ℝ) × ℝ × ℝ) : ℝ × ℝ × ℂ :=
  boundarySpin φ x.1 + x.2.1 • spinNormal φ 1 x.1 + x.2.2 • spinNormal φ Complex.I x.1

variable {φ : ℝ → ℝ}

/-- The bump has the stated derivative. -/
theorem hasDerivAt_spinBump (ρ : ℝ) : HasDerivAt spinBump (spinBumpSlope ρ) ρ := by
  refine ((hasFDerivAt_profile (ρ - 2, 0)).comp_hasDerivAt ρ
    (HasDerivAt.prodMk ((hasDerivAt_id ρ).sub_const 2) (hasDerivAt_const ρ (0 : ℝ)))).congr_deriv ?_
  simp [spinBumpSlope]

/-- The bump increases where the half-plane is turned back. -/
theorem spinBumpSlope_pos {ρ : ℝ} (h₁ : 1 < ρ) (h₂ : ρ < 2) : 0 < spinBumpSlope ρ :=
  mul_pos_of_neg_of_neg (profileSlope_neg (by nlinarith)) (by linarith)

/-- Away from `(1, 3)` the bump and its derivative vanish. -/
theorem spinBump_eq_zero {ρ : ℝ} (h : ρ ≤ 1 ∨ 3 ≤ ρ) :
    spinBump ρ = 0 ∧ spinBumpSlope ρ = 0 := by
  have h1 : 1 ≤ (ρ - 2) ^ 2 := by rcases h with h | h <;> nlinarith
  refine ⟨profile_eq_zero (by simpa using h1), ?_⟩
  have h2 : profileSlope (ρ - 2, 0) = 0 := profileSlope_eq_zero (by simpa using h1)
  simp [spinBumpSlope, h2]

/-- The bump is smooth. -/
theorem contDiff_spinBump : ContDiff ℝ ∞ spinBump :=
  contDiff_profile.comp ((contDiff_id.sub contDiff_const).prodMk contDiff_const)

/-- The derivative of the bump is smooth. -/
theorem contDiff_spinBumpSlope : ContDiff ℝ ∞ spinBumpSlope :=
  (contDiff_profileSlope.comp ((contDiff_id.sub contDiff_const).prodMk contDiff_const)).mul
    (contDiff_id.sub contDiff_const)

/-- The derivative of the transition is smooth. -/
theorem contDiff_deriv_smoothTransition : ContDiff ℝ ∞ (deriv Real.smoothTransition) :=
  (contDiff_infty_iff_deriv.1 Real.smoothTransition.contDiff).2

/-- Away from `(1, 2)` the weight is constant: one before, zero after. -/
theorem spinWeight_eq {ρ : ℝ} :
    (ρ ≤ 1 → spinWeight ρ = 1) ∧ (2 ≤ ρ → spinWeight ρ = 0) := by
  constructor <;> intro h
  · have hd : deriv Real.smoothTransition (ρ - 1) = 0 := IsLocalMin.deriv_eq_zero <|
      Filter.Eventually.of_forall (f := nhds _) fun x => by
        rw [Real.smoothTransition.zero_of_nonpos (show ρ - 1 ≤ 0 by linarith)]
        exact Real.smoothTransition.nonneg x
    simp [spinWeight, hd, Real.smoothTransition.zero_of_nonpos (show ρ - 1 ≤ 0 by linarith)]
  · have hd : deriv Real.smoothTransition (ρ - 1) = 0 := IsLocalMax.deriv_eq_zero <|
      Filter.Eventually.of_forall (f := nhds _) fun x => by
        rw [Real.smoothTransition.one_of_one_le (show 1 ≤ ρ - 1 by linarith)]
        exact Real.smoothTransition.le_one x
    simp [spinWeight, hd, Real.smoothTransition.one_of_one_le (show 1 ≤ ρ - 1 by linarith)]

/-- The velocity never points in the direction of negative `ψ`. -/
theorem spinVelocity_ne_zero_or (p : ℝ × ℝ) : spinVelocity φ p ≠ 0 ∨ 0 < spinRise φ p := by
  refine or_iff_not_imp_left.2 fun h => ?_
  rw [not_not, spinVelocity] at h
  have hre := congrArg Complex.im h
  have him := congrArg Complex.re h
  simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at hre him
  have hw : spinWeight p.2 ≠ 0 := fun e => by simp [e] at hre
  have hs : Real.sin (φ p.1) = 0 := him.resolve_left hw
  have hc : Real.cos (φ p.1) = -1 := by
    rcases Real.sin_eq_zero_iff_cos_eq.1 hs with e | e
    · simp [e] at hre
    · exact e
  rw [hc] at hre
  have hhalf : spinWeight p.2 = 1 / 2 := by linarith
  have h₁ : 1 < p.2 := lt_of_not_ge fun e => by norm_num [spinWeight_eq.1 e] at hhalf
  have h₂ : p.2 < 2 := lt_of_not_ge fun e => by norm_num [spinWeight_eq.2 e] at hhalf
  exact mul_pos (by linarith) (spinBumpSlope_pos h₁ h₂)

/-- The length of the velocity, squared. -/
theorem spinLength_sq (p : ℝ × ℝ) :
    spinLength φ p ^ 2 = spinRise φ p ^ 2 + Complex.normSq (spinVelocity φ p) :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (Complex.normSq_nonneg _))

/-- The velocity is nonzero, and its rotation from the `ψ`-axis is defined. -/
theorem spinLength_pos (p : ℝ × ℝ) :
    0 < spinLength φ p ∧ 0 < spinLength φ p + spinRise φ p := by
  have h0 : 0 ≤ spinLength φ p := Real.sqrt_nonneg _
  rcases spinVelocity_ne_zero_or (φ := φ) p with h | h
  · have h' : |spinRise φ p| < spinLength φ p := abs_lt_of_sq_lt_sq
      (by rw [spinLength_sq]; linarith [Complex.normSq_pos.2 h]) h0
    exact ⟨(abs_nonneg _).trans_lt h', by linarith [(abs_lt.1 h').1]⟩
  · exact ⟨Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg (pow_pos h 2) (Complex.normSq_nonneg _)),
      by linarith⟩

variable (hφ : ContDiff ℝ ∞ φ)
include hφ

/-- The turning factor is smooth. -/
theorem contDiff_spinFactor :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => Complex.exp (φ p.1 * Complex.I) :=
  ((Complex.ofRealCLM.contDiff.comp (hφ.comp contDiff_fst)).mul contDiff_const).cexp

/-- The changed half-plane is smooth. -/
theorem contDiff_boundarySpin : ContDiff ℝ ∞ (boundarySpin φ) := by
  have he := contDiff_spinFactor hφ
  have hc : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.cos (φ p.1) :=
    Real.contDiff_cos.comp (hφ.comp contDiff_fst)
  have hb := contDiff_spinBump.comp (contDiff_snd (E := ℝ) (F := ℝ))
  have hσ : ContDiff ℝ ∞ fun p : ℝ × ℝ => (Real.smoothTransition (p.2 - 1) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp
      (Real.smoothTransition.contDiff.comp (contDiff_snd.sub contDiff_const))
  have hr : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.2 : ℂ) :=
    Complex.ofRealCLM.contDiff.comp contDiff_snd
  exact contDiff_fst.prodMk (((contDiff_const.sub hc).mul hb).prodMk
    ((hr.mul (((contDiff_const.sub hσ).mul (he.sub contDiff_const)).add contDiff_const)).mul
      contDiff_const))

/-- The rotated vectors are smooth. -/
theorem contDiff_spinNormal (x : ℂ) : ContDiff ℝ ∞ (spinNormal φ x) := by
  have he := contDiff_spinFactor hφ
  have hw : ContDiff ℝ ∞ fun p : ℝ × ℝ => spinWeight p.2 := by
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => p.2 - 1 := contDiff_snd.sub contDiff_const
    exact (contDiff_const.sub (Real.smoothTransition.contDiff.comp h1)).sub
      (contDiff_snd.mul (contDiff_deriv_smoothTransition.comp h1))
  have hz : ContDiff ℝ ∞ (spinVelocity φ) :=
    (((Complex.ofRealCLM.contDiff.comp hw).mul (he.sub contDiff_const)).add contDiff_const).mul
      contDiff_const
  have hd : ContDiff ℝ ∞ (spinRise φ) :=
    (contDiff_const.sub (Real.contDiff_cos.comp (hφ.comp contDiff_fst))).mul
      (contDiff_spinBumpSlope.comp contDiff_snd)
  have hre : ContDiff ℝ ∞ fun p => (spinVelocity φ p).re := Complex.reCLM.contDiff.comp hz
  have him : ContDiff ℝ ∞ fun p => (spinVelocity φ p).im := Complex.imCLM.contDiff.comp hz
  have hn : ContDiff ℝ ∞ fun p => Complex.normSq (spinVelocity φ p) := by
    simp only [Complex.normSq_apply]
    exact (hre.mul hre).add (him.mul him)
  have hl : ContDiff ℝ ∞ (spinLength φ) := ((hd.pow 2).add hn).sqrt fun p => by
    have h := pow_pos (spinLength_pos (φ := φ) p).1 2
    rw [spinLength_sq] at h
    exact h.ne'
  have hi : ContDiff ℝ ∞ fun p => x.re * (spinVelocity φ p).re + x.im * (spinVelocity φ p).im :=
    (contDiff_const.mul hre).add (contDiff_const.mul him)
  exact contDiff_const.prodMk ((hi.mul (hl.add hd)).neg.prodMk
    (((hl.mul (hl.add hd)).smul contDiff_const).sub (hi.smul hz)))

/-- The tube is smooth. -/
theorem contDiff_spinTube : ContDiff ℝ ∞ (spinTube φ) :=
  (((contDiff_boundarySpin hφ).comp contDiff_fst).add
    ((contDiff_fst.comp contDiff_snd).smul ((contDiff_spinNormal hφ 1).comp contDiff_fst))).add
    ((contDiff_snd.comp contDiff_snd).smul
      ((contDiff_spinNormal hφ Complex.I).comp contDiff_fst))

/-- The velocity of the changed half-plane along `ρ`. -/
theorem fderiv_boundarySpin_snd (p : ℝ × ℝ) :
    fderiv ℝ (boundarySpin φ) p (0, 1) = (0, spinRise φ p, spinVelocity φ p) := by
  obtain ⟨s, ρ⟩ := p
  have hσ : HasDerivAt (fun r => (Real.smoothTransition (r - 1) : ℂ))
      ((deriv Real.smoothTransition (ρ - 1) : ℝ) : ℂ) ρ :=
    HasDerivAt.ofReal_comp (((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)
      (ρ - 1)).hasDerivAt.comp_sub_const ρ 1)
  have hid : HasDerivAt (fun r : ℝ => (r : ℂ)) 1 ρ := (hasDerivAt_id ρ).ofReal_comp
  have h1 := (hid.mul (((hσ.const_sub 1).mul_const
    (Complex.exp (φ s * Complex.I) - 1)).add_const 1)).mul_const Complex.I
  have h2 := HasDerivAt.prodMk (hasDerivAt_const ρ s)
    (HasDerivAt.prodMk ((hasDerivAt_spinBump ρ).const_mul (1 - Real.cos (φ s))) h1)
  have h3 := ((contDiff_boundarySpin hφ).differentiable (by simp) (s, ρ)).hasFDerivAt
    |>.comp_hasDerivAt ρ (HasDerivAt.prodMk (hasDerivAt_const ρ s) (hasDerivAt_id ρ))
  refine (h3.unique h2).trans ?_
  simp [spinRise, spinVelocity, spinWeight]
  ring

/-- The first coordinate of the changed half-plane has differential `fst`. -/
theorem fderiv_boundarySpin_fst (p v : ℝ × ℝ) :
    (fderiv ℝ (boundarySpin φ) p v).1 = v.1 := by
  have h := ((contDiff_boundarySpin hφ).differentiable (by simp) p).hasFDerivAt
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => q.1)
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℂ)).comp (fderiv ℝ (boundarySpin φ) p)) p :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := boundarySpin φ p)).comp p h
  exact DFunLike.congr_fun (h1.unique hasFDerivAt_fst) v

/-- **The changed half-plane is immersed and framed by the tube.** -/
theorem bijective_fderiv_spinTube (p : ℝ × ℝ) :
    Bijective (fderiv ℝ (spinTube φ) (p, 0)) := by
  have hh := ((contDiff_boundarySpin hφ).differentiable (by simp) p).hasFDerivAt.comp
    ((p, 0) : (ℝ × ℝ) × ℝ × ℝ) (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ × ℝ) (F := ℝ × ℝ) :
      HasFDerivAt Prod.fst _ ((p, 0) : (ℝ × ℝ) × ℝ × ℝ))
  have hn := fun x : ℂ => ((contDiff_spinNormal hφ x).differentiable (by simp) p).hasFDerivAt.comp
    ((p, 0) : (ℝ × ℝ) × ℝ × ℝ) (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ × ℝ) (F := ℝ × ℝ) :
      HasFDerivAt Prod.fst _ ((p, 0) : (ℝ × ℝ) × ℝ × ℝ))
  have ht : HasFDerivAt (fun q : (ℝ × ℝ) × ℝ × ℝ => q.2)
      (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)) ((p, 0) : (ℝ × ℝ) × ℝ × ℝ) :=
    hasFDerivAt_snd (𝕜 := ℝ)
  have hF : HasFDerivAt (spinTube φ) _ ((p, 0) : (ℝ × ℝ) × ℝ × ℝ) :=
    (hh.add (ht.fst.smul (hn 1))).add (ht.snd.smul (hn Complex.I))
  have hinj : Injective (fderiv ℝ (spinTube φ) (p, 0)) := by
    rw [hF.fderiv, injective_iff_map_eq_zero]
    rintro ⟨⟨a, b⟩, c, d⟩ hv
    obtain ⟨hL, hq⟩ := spinLength_pos (φ := φ) p
    have hL2 : spinLength φ p ^ 2 = spinRise φ p ^ 2 + Complex.normSq (spinVelocity φ p) :=
      spinLength_sq p
    have hsplit : fderiv ℝ (boundarySpin φ) p (a, b) =
        a • fderiv ℝ (boundarySpin φ) p (1, 0) + b • fderiv ℝ (boundarySpin φ) p (0, 1) := by
      rw [← map_smul, ← map_smul, ← map_add]
      simp
    simp [hsplit, spinNormal, Prod.ext_iff, fderiv_boundarySpin_fst hφ,
      fderiv_boundarySpin_snd hφ] at hv
    obtain ⟨rfl, h2, h3⟩ := hv
    have hre := congrArg Complex.re h3
    have him := congrArg Complex.im h3
    simp [Complex.normSq_apply] at h2 hre him hL2
    set w := spinRise φ p
    set L := spinLength φ p
    set u := (spinVelocity φ p).re
    set v := (spinVelocity φ p).im
    have hb : b = 0 := by
      have : b * L ^ 2 = 0 := by
        linear_combination w * h2 + u * hre + v * him +
          (b - c * u - d * v) * hL2
      exact (mul_eq_zero.1 this).resolve_right (pow_ne_zero 2 hL.ne')
    subst hb
    have hcd : c * u + d * v = 0 := by
      have : (c * u + d * v) * (L + w) = 0 := by linear_combination -h2
      exact (mul_eq_zero.1 this).resolve_right hq.ne'
    have hc : c * (L * (L + w)) = 0 := by linear_combination hre + u * hcd
    have hd : d * (L * (L + w)) = 0 := by linear_combination him + v * hcd
    have hne : L * (L + w) ≠ 0 := (mul_pos hL hq).ne'
    simp [(mul_eq_zero.1 hc).resolve_right hne, (mul_eq_zero.1 hd).resolve_right hne]
  refine ⟨hinj, ?_⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℝ (spinTube φ) (p, 0)).toLinearMap) (by simp)).1 hinj

omit hφ in
/-- Where the turn is trivial, and far from the edge, the tube is standard. -/
theorem spinTube_eq_standard {x : (ℝ × ℝ) × ℝ × ℝ}
    (h : Complex.exp (φ x.1.1 * Complex.I) = 1 ∨ 3 ≤ x.1.2) :
    spinTube φ x = spinStandard x := by
  obtain ⟨⟨s, ρ⟩, t₁, t₂⟩ := x
  have hh : boundarySpin φ (s, ρ) = (s, 0, ρ * Complex.I) ∧ spinRise φ (s, ρ) = 0 ∧
      spinVelocity φ (s, ρ) = Complex.I := by
    rcases h with h | h
    · have hc : Real.cos (φ s) = 1 := by
        simpa [Complex.exp_ofReal_mul_I_re] using congrArg Complex.re h
      simp [boundarySpin, spinRise, spinVelocity, h, hc]
    · simp only at h
      simp [boundarySpin, spinRise, spinVelocity, spinBump_eq_zero (Or.inr h),
        spinWeight_eq.2 (by linarith : 2 ≤ ρ),
        Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ ρ - 1)]
  obtain ⟨h1, h2, h3⟩ := hh
  ext <;> simp [spinTube, spinStandard, spinNormal, spinLength, h1, h2, h3, add_comm]

omit hφ in
/-- **Near the edge** the tube is the turned standard tube, with the fibre rotated by `- φ s`. -/
theorem spinTube_eq_turn {s ρ : ℝ} (t : ℝ × ℝ) (hρ : ρ ≤ 1) :
    spinTube φ ((s, ρ), t) = spinTurn φ (spinStandard ((s, ρ), fibreTurn (φ s) t)) := by
  have hz : spinVelocity φ (s, ρ) = Complex.exp (φ s * Complex.I) * Complex.I := by
    simp [spinVelocity, spinWeight_eq.1 hρ]
  have hw : spinRise φ (s, ρ) = 0 := by simp [spinRise, spinBump_eq_zero (Or.inl hρ)]
  have hl : spinLength φ (s, ρ) = 1 := by
    simp [spinLength, hz, hw, Complex.normSq_eq_norm_sq, Complex.norm_exp]
  have hh : boundarySpin φ (s, ρ) = (s, 0, ρ * Complex.exp (φ s * Complex.I) * Complex.I) := by
    simp [boundarySpin, spinBump_eq_zero (Or.inl hρ),
      Real.smoothTransition.zero_of_nonpos (by linarith : ρ - 1 ≤ 0)]
  simp only [spinTube, spinNormal, hh, hw, hl, hz]
  ext <;> simp [spinTurn, spinStandard, fibreTurn, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  · ring
  · rw [Complex.exp_mul_I]
    linear_combination
      ((Complex.sin (φ s)) ^ 2 * t.1 - Complex.sin (φ s) * Complex.cos (φ s) * t.2) * Complex.I_sq -
        (t.1 + t.2 * Complex.I) * Complex.sin_sq_add_cos_sq (φ s : ℂ)

omit hφ in
/-- **The spin with `n` turns.**  A framed immersed half-plane, standard outside
`[0, 1] × (-∞, 3]`, which near the edge is the standard one turned by an angle rising from `0` to
`2 π n`, the fibre being rotated back by the same angle. -/
theorem exists_boundarySpin (n : ℤ) :
    ∃ (φ : ℝ → ℝ) (F : (ℝ × ℝ) × ℝ × ℝ → ℝ × ℝ × ℂ), ContDiff ℝ ∞ φ ∧ ContDiff ℝ ∞ F ∧
      (∀ s ≤ 0, φ s = 0) ∧ (∀ s, 1 ≤ s → φ s = 2 * Real.pi * n) ∧
      (∀ p, Bijective (fderiv ℝ F (p, 0))) ∧
      (∀ x, x.1.1 ≤ 0 ∨ 1 ≤ x.1.1 ∨ 3 ≤ x.1.2 → F x = spinStandard x) ∧
      ∀ s ρ t, ρ ≤ 1 → F ((s, ρ), t) = spinTurn φ (spinStandard ((s, ρ), fibreTurn (φ s) t)) := by
  let φ : ℝ → ℝ := fun s => 2 * Real.pi * n * Real.smoothTransition s
  have hφ : ContDiff ℝ ∞ φ := contDiff_const.mul Real.smoothTransition.contDiff
  refine ⟨φ, spinTube φ, hφ, contDiff_spinTube hφ,
    fun s hs => by simp [φ, Real.smoothTransition.zero_of_nonpos hs],
    fun s hs => by simp [φ, Real.smoothTransition.one_of_one_le hs],
    bijective_fderiv_spinTube hφ, fun x hx => spinTube_eq_standard ?_,
    fun s ρ t hρ => spinTube_eq_turn t hρ⟩
  rcases hx with hx | hx | hx
  · exact Or.inl (by simp [φ, Real.smoothTransition.zero_of_nonpos hx])
  · refine Or.inl ?_
    simp only [φ, Real.smoothTransition.one_of_one_le hx, mul_one]
    push_cast
    convert Complex.exp_int_mul_two_pi_mul_I n using 2
    ring
  · exact Or.inr hx

end TopologicalFour.Immersion
