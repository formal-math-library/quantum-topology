import Canon.Models.PantsTrace.Cylinder
import Canon.Models.PantsTrace.Cylinder.Angle
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Geometry.Manifold.Instances.Icc

open Set Function Metric Topology Manifold PlaneCircles
open scoped Manifold ContDiff

noncomputable section

local notation "𝓑" n:max => ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "HM" => ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanHalfSpace 1)
local notation "t₀" => (Subtype.mk 0 (Iff.mpr left_mem_Icc zero_le_one) : Icc (0 : ℝ) 1)
local notation "t₁" => (Subtype.mk 1 (Iff.mpr right_mem_Icc zero_le_one) : Icc (0 : ℝ) 1)

namespace PantsTrace

/-- The clauses of the cylinder's angle `Φ θ t` (the polar angle of the point over
`(3, 0) + e^{iθ}` at time `t`): `2π`-equivariant, strictly increasing and jointly continuous,
`θ - π/2` at `t = 0` and `ψK` at `t = 1`, jointly smooth with `∂θ Φ > 0` off the corners at
`t = 1`. -/
structure PhiData where
  /-- The angle. -/
  Φ : ℝ → ℝ → ℝ
  /-- Equivariance under a full turn. -/
  periodic : ∀ θ t, Φ (θ + 2 * Real.pi) t = Φ θ t + 2 * Real.pi
  /-- Strictly increasing in `θ` for each time. -/
  strictMono : ∀ t ∈ Icc (0 : ℝ) 1, StrictMono fun θ => Φ θ t
  /-- Jointly continuous. -/
  continuous : Continuous fun p : ℝ × ℝ => Φ p.1 p.2
  /-- The incoming end. -/
  zero : ∀ θ, Φ θ 0 = θ - Real.pi / 2
  /-- The top edge. -/
  one : ∀ θ, Φ θ 1 = ψK θ
  /-- Jointly smooth off the corners at `t = 1`. -/
  contDiffAt : ∀ θ, ∀ t ∈ Icc (0 : ℝ) 1, (t < 1 ∨ θ ∉ cornerSet) →
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => Φ p.1 p.2) (θ, t)
  /-- `∂θ Φ > 0` off the corners at `t = 1`. -/
  deriv_pos : ∀ θ, ∀ t ∈ Icc (0 : ℝ) 1, (t < 1 ∨ θ ∉ cornerSet) →
    0 < deriv (fun θ' => Φ θ' t) θ

/-- The top edge in polar form. -/
theorem polarPt_top (θ : ℝ) : polarPt (ρK (ψK θ)) (ψK θ) = cylTopAmb (circPt θ) :=
  (cylTopAmb_polar θ).symm

/-- The range of the cylinder in polar form: `{r e^{iφ} | ρK φ ≤ r ≤ R}`. -/
theorem cylRange_polar : cylRange = {w | ∃ r φ, w = polarPt r φ ∧ ρK φ ≤ r ∧ r ≤ R} := by
  ext w
  constructor
  · intro hw
    obtain ⟨-, h1, h2⟩ := (mem_cylRange_iff 0 w).1 hw
    obtain ⟨c0, c1⟩ := polarAng_coords 0 w
    refine ⟨‖w‖, polarAng 0 w, ext2 ?_ ?_, h1, h2⟩
    · rw [polarPt, pt_zero]; exact c0
    · rw [polarPt, pt_one]; exact c1
  · rintro ⟨r, φ, rfl, h1, h2⟩
    exact (polar_mem_cylRange_iff (lt_of_lt_of_le (ρK_pos φ) h1)).2 ⟨h1, h2⟩

/-- The polar data of the cylinder from the angle, with the radial profile `ρS`. -/
def PhiData.polar (P : PhiData) : PolarData :=
  PolarData.ofAngle P.Φ P.periodic P.strictMono
    fun _ _ => P.continuous.comp (continuous_id.prodMk continuous_const)

/-- The cylinder is `2π`-periodic in `θ`. -/
theorem PolarData.cylθ_add_int (Q : PolarData) (θ t : ℝ) (k : ℤ) :
    Q.cylθ (θ + k * (2 * Real.pi)) t = Q.cylθ θ t := by
  have hsh := shift_int (f := fun θ => Q.Φ θ t) (Q.Φ_periodic · t) θ k
  beta_reduce at hsh
  simp only [PolarData.cylθ, PolarData.rad, polarPt]
  rw [hsh, Q.ρ_shift, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-- The angle of `q` about `(3, 0)`, lifted about `α`. -/
def liftAng (α : ℝ) (q : E2) : ℝ := polarAng α (pt (q 0 - 3) (q 1))

/-- On `Σ₁`, the lifted angle and `θOf` agree modulo `2π`. -/
theorem exists_liftAng_eq {q : E2} (hq : (q 0 - 3) ^ 2 + q 1 ^ 2 = 1) (α : ℝ) :
    ∃ k : ℤ, liftAng α q = θOf q + k * (2 * Real.pi) := by
  have hn : ‖pt (q 0 - 3) (q 1)‖ = 1 := by
    have h2 : ‖pt (q 0 - 3) (q 1)‖ ^ 2 = 1 ^ 2 := by
      rw [norm_sq_coords, pt_zero, pt_one, hq, one_pow]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 h2
  obtain ⟨c0, c1⟩ := polarAng_coords α (pt (q 0 - 3) (q 1))
  rw [hn, one_mul, pt_zero] at c0
  rw [hn, one_mul, pt_one] at c1
  have hc := circPt_θOf hq
  have h0 := congrArg (fun w : E2 => w 0) hc
  have h1 := congrArg (fun w : E2 => w 1) hc
  simp only [circPt, pt_zero, pt_one] at h0 h1
  have hp : polarPt 1 (θOf q) = polarPt 1 (liftAng α q) := by
    refine ext2 ?_ ?_
    · simp only [polarPt, pt_zero, one_mul, liftAng]; rw [← c0]; linarith
    · simp only [polarPt, pt_one, one_mul, liftAng]; rw [← c1, h1]
  obtain ⟨-, k, hk⟩ := polarPt_inj one_pos one_pos hp
  exact ⟨k, hk⟩

/-- The planar cylinder read through the lift about any `α`. -/
theorem PolarData.cylS1_eq_lift (Q : PolarData) (α : ℝ) (z : sigmaCircles 1 × Icc (0 : ℝ) 1) :
    Q.cylS1 z = Q.cylθ (liftAng α z.1.1) z.2.1 := by
  obtain ⟨k, hk⟩ := exists_liftAng_eq (circ1 z.1) α
  rw [hk, Q.cylθ_add_int]
  rfl

/-- The complex argument is smooth on the slit plane. -/
theorem contDiffAt_arg {z : ℂ} (h : z ∈ Complex.slitPlane) : ContDiffAt ℝ ∞ Complex.arg z := by
  have hl : ContDiffAt ℝ ∞ (fun w => (Complex.log w).im) z :=
    Complex.imCLM.contDiff.comp_contDiffAt z
      ((Complex.contDiffAt_log h (n := ∞)).restrict_scalars ℝ)
  refine hl.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => ?_)
  simp only [Complex.log_im]

/-- The lifted angle about `α` is smooth where the rotated point lies in the slit plane. -/
theorem contDiffAt_liftAng {α : ℝ} {q : E2} (h : 0 < (polarU α (pt (q 0 - 3) (q 1))).re) :
    ContDiffAt ℝ ∞ (liftAng α) q := by
  set c : ℂ := Complex.exp (-(α : ℂ) * Complex.I)
  have he : (fun q : E2 => polarU α (pt (q 0 - 3) (q 1))) =
      fun q => ((q 0 - 3 : ℝ) : ℂ) * c + ((q 1 : ℝ) : ℂ) * (Complex.I * c) := by
    funext q
    simp only [polarU, pt_zero, pt_one, c]
    apply Complex.ext <;> simp only [neg_mul, Complex.mul_re, Complex.mul_im, Complex.ofReal_sub,
      Complex.ofReal_ofNat, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.ofReal_re,
      Complex.re_ofNat, Complex.sub_im, Complex.ofReal_im, Complex.im_ofNat, sub_self, zero_mul,
      sub_zero, add_zero, Complex.I_re, Complex.I_im, one_mul, zero_sub, mul_neg, zero_add,
      neg_zero]
    ring
  have hu : ContDiff ℝ ∞ fun q : E2 => polarU α (pt (q 0 - 3) (q 1)) := by
    rw [he]
    have h0 : ContDiff ℝ ∞ fun q : E2 => ((q 0 - 3 : ℝ) : ℂ) :=
      Complex.ofRealCLM.contDiff.comp ((contDiff_c2 0).sub contDiff_const)
    have h1 : ContDiff ℝ ∞ fun q : E2 => ((q 1 : ℝ) : ℂ) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_c2 1)
    exact (h0.mul contDiff_const).add (h1.mul contDiff_const)
  have ha := (contDiffAt_arg (Or.inl h)).comp q hu.contDiffAt
  exact contDiffAt_const.add ha

/-- The lift about `θOf q` is smooth at `q ∈ Σ₁`, with value `θOf q`. -/
theorem liftAng_θOf {q : E2} (hq : (q 0 - 3) ^ 2 + q 1 ^ 2 = 1) :
    0 < (polarU (θOf q) (pt (q 0 - 3) (q 1))).re ∧ liftAng (θOf q) q = θOf q := by
  have hc := circPt_θOf hq
  have h0 := congrArg (fun w : E2 => w 0) hc
  have h1 := congrArg (fun w : E2 => w 1) hc
  simp only [circPt, pt_zero, pt_one] at h0 h1
  have e0 : q 0 - 3 = Real.cos (θOf q) := by linarith
  refine ⟨?_, ?_⟩
  · rw [polarU_re, pt_zero, pt_one, e0, ← h1]
    nlinarith [Real.sin_sq_add_cos_sq (θOf q)]
  · refine polarAng_eq one_pos ?_ ?_ ?_
    · rw [pt_zero, e0, one_mul]
    · rw [pt_one, ← h1, one_mul]
    · rw [sub_self]; exact ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩

/-- `r e^{iφ}` is smooth in smooth `r`, `φ`. -/
theorem contDiffAt_polarPt {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f g : X → ℝ}
    {x : X} (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    ContDiffAt ℝ ∞ (fun y => polarPt (f y) (g y)) x := by
  simp only [polarPt, pt]
  have hc := Real.contDiff_cos.contDiffAt.comp x hg
  have hs := Real.contDiff_sin.contDiffAt.comp x hg
  exact ((hf.mul hc).smul contDiffAt_const).add ((hf.mul hs).smul contDiffAt_const)

/-- The cylinder is jointly smooth in `(θ, t)` wherever `Φ` and `ρS` are. -/
theorem PhiData.contDiffAt_cylθ (P : PhiData) {θ t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : t < 1 ∨ θ ∉ cornerSet)
    (hd : t < 1 ∨ Real.sin 1 * |Real.cos (P.Φ θ t)| ≠ (a - Real.cos 1) * |Real.sin (P.Φ θ t)|) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => P.polar.cylθ p.1 p.2) (θ, t) := by
  have hΦ := P.contDiffAt θ t ht h
  have hρ : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => ρS (P.Φ p.1 p.2) p.2) (θ, t) := by
    have hc := (contDiffAt_ρS (φ := P.Φ θ t) (t := t) hd).comp (θ, t)
      (hΦ.prodMk contDiffAt_snd)
    exact hc
  have hr : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => radF (ρS (P.Φ p.1 p.2) p.2) p.2) (θ, t) := by
    simp only [radF]
    exact ((contDiffAt_const.sub contDiffAt_snd).mul contDiffAt_const).add
      (contDiffAt_snd.mul hρ)
  exact contDiffAt_polarPt hr hΦ

/-- A point of `Σ₁` whose angle is a corner angle `kπ ± 1/2` is one of the four corners. -/
theorem mem_cylCorners_of {q : sigmaCircles 1} (h : θOf q.1 ∈ cornerSet) : q ∈ cylCorners := by
  obtain ⟨k, hk⟩ := h
  set ε : ℝ := (-1) ^ k with hεdef
  have hε : ε = 1 ∨ ε = -1 := by
    rcases Int.even_or_odd k with he | ho
    · exact Or.inl he.neg_one_zpow
    · exact Or.inr ho.neg_one_zpow
  obtain ⟨s, hs, hθ⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ θOf q.1 = s / 2 + k * Real.pi := by
    rcases hk with h | h
    · exact ⟨1, Or.inl rfl, by rw [h]; ring⟩
    · exact ⟨-1, Or.inr rfl, by rw [h]; ring⟩
  have hcos : Real.cos (θOf q.1) = ε * Real.cos (s / 2) := by
    rw [hθ, Real.cos_add_int_mul_pi]
  have hsin : Real.sin (θOf q.1) = ε * Real.sin (s / 2) := by
    rw [hθ, Real.sin_add_int_mul_pi]
  obtain ⟨u, hu⟩ : ∃ u : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1,
      (u : EuclideanSpace ℝ (Fin 1)) 0 = ε := by
    rcases hε with h | h
    · exact ⟨uPos, by rw [uPos_zero, h]⟩
    · exact ⟨uNeg, by rw [uNeg_zero, h]⟩
  have hy : EuclideanSpace.single 0 (ε * s) ∈ sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_E1, single_E1]
    rcases hε with h | h <;> rcases hs with h' | h' <;> rw [h, h'] <;> norm_num
  refine ⟨(u, EuclideanSpace.single 0 (ε * s)), ⟨mem_univ _, hy⟩, Subtype.ext ?_⟩
  rw [← circPt_θOf (circ1 q)]
  show pt (3 + (u : EuclideanSpace ℝ (Fin 1)) 0 *
      Real.cos (EuclideanSpace.single 0 (ε * s) 0 / 2))
    (Real.sin (EuclideanSpace.single 0 (ε * s) 0 / 2)) = circPt (θOf q.1)
  rw [circPt, single_E1, hu, hcos, hsin]
  rcases hε with h | h
  · simp only [h, one_mul]
  · refine pt_congr ?_ ?_
    · rw [h, show -1 * s / 2 = -(s / 2) by ring, Real.cos_neg]
    · rw [h, show -1 * s / 2 = -(s / 2) by ring, Real.sin_neg]; ring

/-- Off the corners, the angle of a point of `Σ₁` is not a corner angle. -/
theorem θOf_not_mem_cornerSet {z : sigmaCircles 1 × Icc (0 : ℝ) 1} (hz : z ∈ cylSmoothSet)
    (h1 : z.2.1 = 1) : θOf z.1.1 ∉ cornerSet := fun hc =>
  hz (Subtype.ext h1) (mem_cylCorners_of hc)

/-- The smoothed profile is jointly continuous; at a corner direction it is the `smax` formula
of the window near `(φ, t)`. -/
theorem continuousAt_ρS (φ t : ℝ) : ContinuousAt (fun p : ℝ × ℝ => ρS p.1 p.2) (φ, t) := by
  by_cases h : t < 1 ∨ Real.sin 1 * |Real.cos φ| ≠ (a - Real.cos 1) * |Real.sin φ|
  · exact (contDiffAt_ρS h).continuousAt
  have hd : Real.sin 1 * |Real.cos φ| = (a - Real.cos 1) * |Real.sin φ| := by
    by_contra hne; exact h (Or.inr hne)
  have hS := sin_one_pos
  have hA := band_pos
  have hsc := Real.sin_sq_add_cos_sq φ
  have hs : Real.sin φ ≠ 0 := by
    intro h0
    rw [h0, abs_zero, mul_zero] at hd
    have hc0 : |Real.cos φ| = 0 := (mul_eq_zero.1 hd).resolve_left hS.ne'
    rw [abs_eq_zero] at hc0
    rw [h0, hc0] at hsc; norm_num at hsc
  have hc : Real.cos φ ≠ 0 := by
    intro h0
    rw [h0, abs_zero, mul_zero] at hd
    have hs0 : |Real.sin φ| = 0 := (mul_eq_zero.1 hd.symm).resolve_left hA.ne'
    rw [abs_eq_zero] at hs0
    rw [h0, hs0] at hsc; norm_num at hsc
  have hsp := abs_pos.2 hs
  set U : Set ℝ := {ψ | Real.cos ψ ≠ 0 ∧ Real.sin ψ ≠ 0 ∧
    Real.sin 1 * |Real.cos ψ| < (a - Real.cos 1 + 1 / 40) * |Real.sin ψ| ∧
    (a - Real.cos 1 - 1 / 40) * |Real.sin ψ| < Real.sin 1 * |Real.cos ψ|} with hUdef
  have hl1 : Continuous fun ψ : ℝ => Real.sin 1 * |Real.cos ψ| := by fun_prop
  have hr1 : Continuous fun ψ : ℝ => (a - Real.cos 1 + 1 / 40) * |Real.sin ψ| := by fun_prop
  have hl2 : Continuous fun ψ : ℝ => (a - Real.cos 1 - 1 / 40) * |Real.sin ψ| := by fun_prop
  have hU : IsOpen U := by
    refine (isOpen_ne_fun Real.continuous_cos continuous_const).inter
      ((isOpen_ne_fun Real.continuous_sin continuous_const).inter
      ((isOpen_lt hl1 hr1).inter (isOpen_lt hl2 hl1)))
  have hφU : φ ∈ U := ⟨hc, hs, by rw [hd]; nlinarith, by rw [hd]; nlinarith⟩
  have hev : ∀ᶠ p : ℝ × ℝ in 𝓝 (φ, t), smax ((1 - p.2) * windowBump p.1)
      (holeRoot |Real.cos p.1| |Real.sin p.1|) (bandDist |Real.sin p.1|) = ρS p.1 p.2 := by
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (hU.mem_nhds hφU)] with p hp
    have hw : InWindow p.1 := ⟨abs_pos.2 hp.1, abs_pos.2 hp.2.1, hp.2.2.1.le, hp.2.2.2.le⟩
    rw [ρS, if_pos hw]
  refine ContinuousAt.congr ?_ hev
  have hsT := Real.smoothTransition.continuous
  have hB : ContinuousAt windowBump φ := by
    have ho : ContinuousAt cornerOffset φ := by
      unfold cornerOffset
      exact ((continuous_const.mul (continuous_abs.comp Real.continuous_cos)).continuousAt.div
        (continuous_abs.comp Real.continuous_sin).continuousAt hsp.ne').sub continuousAt_const
    unfold windowBump
    exact hsT.continuousAt.comp (continuousAt_const.sub (continuousAt_const.mul
      ((continuousAt_const.mul ho).pow 2)))
  have hB' : ContinuousAt (fun p : ℝ × ℝ => windowBump p.1) (φ, t) :=
    ContinuousAt.comp (g := windowBump) (f := Prod.fst) (x := (φ, t)) hB continuousAt_fst
  have hbd : ContinuousAt (fun p : ℝ × ℝ => bandDist |Real.sin p.1|) (φ, t) := by
    unfold bandDist
    exact continuousAt_const.div (by fun_prop) hsp.ne'
  have hh : Continuous fun p : ℝ × ℝ => holeRoot |Real.cos p.1| |Real.sin p.1| := by
    unfold holeRoot
    fun_prop
  unfold smax
  have hε : ContinuousAt (fun p : ℝ × ℝ => (1 - p.2) * windowBump p.1) (φ, t) :=
    (continuousAt_const.sub continuousAt_snd).mul hB'
  exact ((hh.continuousAt.add hbd).div_const 2).add (Real.continuous_sqrt.continuousAt.comp
    ((((hh.continuousAt.sub hbd).div_const 2).pow 2).add (hε.pow 2)))

/-- The cylinder is jointly continuous in `(θ, t)`. -/
theorem PhiData.continuousAt_cylθ (P : PhiData) (θ t : ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => P.polar.cylθ p.1 p.2) (θ, t) := by
  have hΦ : ContinuousAt (fun p : ℝ × ℝ => P.Φ p.1 p.2) (θ, t) := P.continuous.continuousAt
  have hρ : ContinuousAt (fun p : ℝ × ℝ => ρS (P.Φ p.1 p.2) p.2) (θ, t) := by
    have hc := (continuousAt_ρS (P.Φ θ t) t).comp (x := (θ, t)) (hΦ.prodMk continuousAt_snd)
    exact hc
  have hr : ContinuousAt (fun p : ℝ × ℝ => radF (ρS (P.Φ p.1 p.2) p.2) p.2) (θ, t) := by
    unfold radF
    exact ((continuousAt_const.sub continuousAt_snd).mul continuousAt_const).add
      (continuousAt_snd.mul hρ)
  have hc := Real.continuous_cos.continuousAt.comp (x := (θ, t)) hΦ
  have hs := Real.continuous_sin.continuousAt.comp (x := (θ, t)) hΦ
  show ContinuousAt (fun p : ℝ × ℝ => pt (radF (ρS (P.Φ p.1 p.2) p.2) p.2 * Real.cos (P.Φ p.1 p.2))
    (radF (ρS (P.Φ p.1 p.2) p.2) p.2 * Real.sin (P.Φ p.1 p.2))) (θ, t)
  unfold pt
  exact ((hr.mul hc).smul continuousAt_const).add ((hr.mul hs).smul continuousAt_const)

/-- The cylinder on `E2 × ℝ` read through the lift of the angle about `α`. -/
def PhiData.cylLift (P : PhiData) (α : ℝ) (p : E2 × ℝ) : E2 :=
  P.polar.cylθ (liftAng α p.1) p.2

/-- The planar cylinder is the lifted one composed with `Σ₁ × I → ℝ² × ℝ`. -/
theorem PhiData.cylS1_eq_comp (P : PhiData) (α : ℝ) :
    P.polar.cylS1 = P.cylLift α ∘ fun z : sigmaCircles 1 × Icc (0 : ℝ) 1 => (z.1.1, z.2.1) :=
  funext (P.polar.cylS1_eq_lift α)

/-- The inclusion `Σ₁ × I → ℝ² × ℝ` is smooth. -/
theorem contMDiff_incl :
    ContMDiff (𝓑 1) 𝓘(ℝ, E2 × ℝ) ∞
      (fun z : sigmaCircles 1 × Icc (0 : ℝ) 1 => (z.1.1, z.2.1)) := by
  have hv : ContMDiff (𝓡 1) 𝓘(ℝ, E2) ∞ (fun x : sigmaCircles 1 => (x.1 : E2)) :=
    isSmoothEmbedding_val.contMDiff
  exact (hv.comp contMDiff_fst).prodMk_space (contMDiff_subtypeVal_Icc.comp contMDiff_snd)

/-- The planar cylinder is continuous. -/
theorem PhiData.continuous_cylS1 (P : PhiData) : Continuous P.polar.cylS1 := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  obtain ⟨hre, -⟩ := liftAng_θOf (circ1 z.1)
  rw [P.cylS1_eq_comp (θOf z.1.1)]
  have hL : ContinuousAt (fun p : E2 × ℝ => (liftAng (θOf z.1.1) p.1, p.2)) (z.1.1, z.2.1) :=
    (ContinuousAt.comp (g := liftAng (θOf z.1.1)) (f := Prod.fst) (x := (z.1.1, z.2.1))
      (contDiffAt_liftAng hre).continuousAt continuousAt_fst).prodMk continuousAt_snd
  have hG : ContinuousAt (P.cylLift (θOf z.1.1)) (z.1.1, z.2.1) :=
    ContinuousAt.comp (g := fun p : ℝ × ℝ => P.polar.cylθ p.1 p.2)
      (f := fun p : E2 × ℝ => (liftAng (θOf z.1.1) p.1, p.2)) (x := (z.1.1, z.2.1))
      (P.continuousAt_cylθ (liftAng (θOf z.1.1) z.1.1) z.2.1) hL
  exact ContinuousAt.comp (g := P.cylLift (θOf z.1.1))
    (f := fun z : sigmaCircles 1 × Icc (0 : ℝ) 1 => (z.1.1, z.2.1)) (x := z) hG
    contMDiff_incl.continuous.continuousAt

/-- The lifted cylinder is smooth at `(q, t)`, `q ∈ Σ₁`, off the corners at `t = 1`. -/
theorem PhiData.contDiffAt_cylLift (P : PhiData)
    (hdir : ∀ θ ∉ cornerSet, Real.sin 1 * |Real.cos (ψK θ)| ≠ (a - Real.cos 1) * |Real.sin (ψK θ)|)
    {z : sigmaCircles 1 × Icc (0 : ℝ) 1} (hz : z ∈ cylSmoothSet) :
    ContDiffAt ℝ ∞ (P.cylLift (θOf z.1.1)) (z.1.1, z.2.1) := by
  obtain ⟨hre, hα⟩ := liftAng_θOf (circ1 z.1)
  have hcond : z.2.1 < 1 ∨ θOf z.1.1 ∉ cornerSet := by
    rcases z.2.2.2.lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr (θOf_not_mem_cornerSet hz h)
  have hd : z.2.1 < 1 ∨ Real.sin 1 * |Real.cos (P.Φ (θOf z.1.1) z.2.1)| ≠
      (a - Real.cos 1) * |Real.sin (P.Φ (θOf z.1.1) z.2.1)| := by
    rcases z.2.2.2.lt_or_eq with h | h
    · exact Or.inl h
    · right; rw [h, P.one]; exact hdir _ (θOf_not_mem_cornerSet hz h)
  have hH := P.contDiffAt_cylθ z.2.2 hcond hd
  rw [← hα] at hH
  have hL : ContDiffAt ℝ ∞ (fun p : E2 × ℝ => (liftAng (θOf z.1.1) p.1, p.2)) (z.1.1, z.2.1) :=
    (ContDiffAt.comp (g := liftAng (θOf z.1.1)) (f := Prod.fst) (z.1.1, z.2.1)
      (contDiffAt_liftAng hre) contDiffAt_fst).prodMk contDiffAt_snd
  exact ContDiffAt.comp (g := fun p : ℝ × ℝ => P.polar.cylθ p.1 p.2)
    (f := fun p : E2 × ℝ => (liftAng (θOf z.1.1) p.1, p.2)) (z.1.1, z.2.1) hH hL

/-- The planar cylinder is smooth off the corners at `t = 1`. -/
theorem PhiData.contMDiffOn_cylS1 (P : PhiData)
    (hdir : ∀ θ ∉ cornerSet,
      Real.sin 1 * |Real.cos (ψK θ)| ≠ (a - Real.cos 1) * |Real.sin (ψK θ)|) :
    ContMDiffOn (𝓑 1) 𝓘(ℝ, E2) ∞ P.polar.cylS1 cylSmoothSet := by
  intro z hz
  rw [P.cylS1_eq_comp (θOf z.1.1)]
  exact ((P.contDiffAt_cylLift hdir hz).comp_contMDiffAt
    (f := fun z : sigmaCircles 1 × Icc (0 : ℝ) 1 => (z.1.1, z.2.1)) (x := z)
    contMDiff_incl.contMDiffAt).contMDiffWithinAt

section Assembly

variable [ChartedSpace HM Pants] [IsManifold (𝓑 1) ∞ Pants]

/-- The cylinder from the angle, given that the top edge meets the corner directions only at the
corners (`hdir`) and that the planar cylinder is an immersion off the corners (`hder`). -/
def pantsCylOfPhiOf (P : PhiData)
    (hdir : ∀ θ ∉ cornerSet, Real.sin 1 * |Real.cos (ψK θ)| ≠ (a - Real.cos 1) * |Real.sin (ψK θ)|)
    (hder : ∀ z ∈ cylSmoothSet, Injective (mfderiv (𝓑 1) 𝓘(ℝ, E2) P.polar.cylS1 z))
    (hB : PantsBridge) : PantsCyl :=
  pantsCylOfPolar hB P.polar P.zero P.one ρS_one polarPt_top cylRange_polar P.continuous_cylS1
    (P.contMDiffOn_cylS1 hdir) hder

end Assembly

end PantsTrace
