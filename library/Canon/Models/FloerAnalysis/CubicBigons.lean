/-
The two bigons between the real axis and a cubic.
-/
import Canon.HeegaardFloer.Holomorphic.Flavour
import Canon.Lemmas.FloerAnalysis.CLS.MultiplicityExistence
import Canon.Lemmas.FloerAnalysis.Diagram.PlaneTransversalModels
import Canon.Lemmas.FloerAnalysis.HS.NiceCounts
import Canon.Lemmas.FloerAnalysis.NICE.ModelDomain
import Canon.Models.FloerAnalysis.JordanDisc

/-!
# The bigons of the cubic

The cubic `y = x ^ 3 - x` crosses the real axis at `-1`, `0` and `1` and bounds two bigons with it.
The left one is convex, so that a Riemann map makes it a disc, and the right one is the opposite of
the left one.  For the complex structure each bigon has one disc up to translation, and both discs
end at `0`.  The multiplicity of a class at a point off the curves is read off its ends.

## Main results

* `FloerAnalysis.CubicBigons.multiplicity_innerPoint`: the multiplicities at a point of the left
  bigon.
* `FloerAnalysis.CubicBigons.exists_arcs`: the disc chart of the left bigon and its sides.
* `FloerAnalysis.CubicBigons.levelCount_cubic`: the counts of disks with the basepoint in the left
  bigon.
-/

noncomputable section

namespace FloerAnalysis.CubicBigons

open scoped Manifold ContDiff Real Topology
open HeegaardFloer PlaneTransversal
open PlaneModel (planeDisk_eval isWhitneyDisk_planeDisk_iff diskExtension_of_mem cos_nonneg_of_mem
  cos_nonpos_of_mem coe_circlePt_three_pi_div_two hasWinding_of_hasMultiplicity_eval)
open ModelDisk (circlePt norm_circlePt re_circlePt continuous_circlePt)
open Complex (I arg slitPlane)
open Metric (ball closedBall sphere)

/-! ### Multiplicities -/

/-- Let the axis miss a ray from `p` and let `B` miss another one, in the directions that `α` and
`β` take to the negative half axis.  Then the multiplicity at `p` of a class is read off the
arguments of its ends. -/
theorem multiplicity_of_rays {B : Set ℂ} {x y p α β : ℂ} (hα : ‖α‖ = 1) (hβ : ‖β‖ = 1)
    (hA : ∀ w : ℂ, w.im = 0 → α * (w - p) ∈ slitPlane) (hB : ∀ w ∈ B, β * (w - p) ∈ slitPlane)
    {ψ : WhitneyClass (torus axisFamily) (torus fun _ : Fin 1 => B) (Φ fun _ => x) (Φ fun _ => y)}
    {n : ℤ} (h : HasClassMultiplicity SymmetricProductSpace.mk axisFamily (fun _ => B) p ψ n) :
    2 * π * n = (arg (β * (x - p)) - arg (α * (x - p))) -
      (arg (β * (y - p)) - arg (α * (y - p))) := by
  obtain ⟨ξ, rfl⟩ := (MaslovTransport.classEquiv Φ.toHomeomorph
    (CoefficientDiffeomorph.plane_apply ω) axisFamily (fun _ => B) (fun _ => x)
    fun _ => y).surjective ψ
  obtain ⟨U, hU, -, hn⟩ := (ComplexTransport.hasClassMultiplicity_classEquiv_iff Φ.toHomeomorph
    (CoefficientDiffeomorph.plane_apply ω) axisFamily (fun _ => B) p ξ n).1 h
  rw [← planeDisk_eval U] at hU
  have hu := isWhitneyDisk_planeDisk_iff.1 hU
  obtain ⟨ϑ₁, ϑ₂, c₁, c₂, h₁, h₂, hsum⟩ := hasWinding_of_hasMultiplicity_eval hn
  set u : C(closedBall (0 : ℂ) 1, ℂ) := ⟨fun z => U z 0, by fun_prop⟩
  have hπ := Real.pi_pos
  have key : ∀ {s t : ℝ} {γ : ℂ} {ϑ : ℝ → ℝ}, s ≤ t → ‖γ‖ = 1 → ContinuousOn ϑ (Set.Icc s t) →
      (∀ r ∈ Set.Icc s t, Complex.exp (ϑ r * I) = (diskExtension u (Complex.exp (r * I)) - p) /
        ‖diskExtension u (Complex.exp (r * I)) - p‖) →
      (∀ r ∈ Set.Icc s t, γ * (u (circlePt r) - p) ∈ slitPlane) →
      ϑ t - ϑ s = arg (γ * (u (circlePt t) - p)) - arg (γ * (u (circlePt s) - p)) := by
    intro s t γ ϑ hst hγ hϑ he hs
    have hc : Continuous fun r => γ * (u (circlePt r) - p) :=
      continuous_const.mul ((u.continuous.comp continuous_circlePt).sub continuous_const)
    have := ModelDisk.sub_eq_sub_of_exp_eq
      (ϑ' := fun r => arg (γ * (u (circlePt r) - p)) - arg γ) hst hϑ
      (ContinuousOn.sub (fun r hr => ((Complex.continuousAt_arg (hs r hr)).comp
        (f := fun r => γ * (u (circlePt r) - p)) hc.continuousAt).continuousWithinAt)
        continuousOn_const) fun r hr => by
      have h0 := Complex.slitPlane_ne_zero (hs r hr)
      have hγ0 : γ ≠ 0 := left_ne_zero_of_mul h0
      rw [he r hr, Complex.ofReal_sub, sub_mul, Complex.exp_sub, ModelDisk.exp_arg_mul_I h0,
        ModelDisk.exp_arg_mul_I hγ0, hγ, norm_mul, hγ, one_mul, Complex.ofReal_one, div_one,
        show diskExtension u (Complex.exp (r * I)) = u (circlePt r) from
          diskExtension_of_mem u (circlePt r).2]
      field_simp
    simpa using this
  have e₁ := key (by linarith) hα c₁ h₁ fun r hr => hA _ (hu.2.2.1 _ (norm_circlePt r)
    (by rw [re_circlePt]; exact cos_nonneg_of_mem hr))
  have e₂ := key (by linarith) hβ c₂ h₂ fun r hr => hB _ (hu.2.2.2 _ (norm_circlePt r)
    (by rw [re_circlePt]; exact cos_nonpos_of_mem hr))
  rw [show u (circlePt (π / 2)) = y from hu.2.1 _ ModelDisk.coe_circlePt_pi_div_two] at e₁ e₂
  rw [show u (circlePt (-(π / 2))) = x from hu.1 _ ModelDisk.coe_circlePt_neg_pi_div_two] at e₁
  rw [show u (circlePt (3 * π / 2)) = x from hu.1 _ coe_circlePt_three_pi_div_two] at e₂
  linarith

/-- The cubic and the axis miss a vertical ray from each point off them. -/
theorem exists_rays {p : ℂ} (hp : p.im ≠ 0) (hpB : p ∉ Cubic.curve) :
    ∃ α β : ℂ, ‖α‖ = 1 ∧ ‖β‖ = 1 ∧ (∀ w : ℂ, w.im = 0 → α * (w - p) ∈ slitPlane) ∧
      ∀ w ∈ Cubic.curve, β * (w - p) ∈ slitPlane := by
  have hI : ∀ w : ℂ, (0 < p.im - w.im ∨ w.re - p.re ≠ 0 → I * (w - p) ∈ slitPlane) ∧
      (0 < w.im - p.im ∨ w.re - p.re ≠ 0 → -I * (w - p) ∈ slitPlane) := fun w => by
    simp only [Complex.mem_slitPlane_iff, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.neg_re, Complex.neg_im, Complex.sub_re, Complex.sub_im]
    constructor
    · rintro (h | h)
      · left; linarith
      · right; simpa using h
    · rintro (h | h)
      · left; linarith
      · right; intro h'; apply h; linarith
  have hcurve : ∀ w ∈ Cubic.curve, w.re - p.re = 0 → w.im = p.re ^ 3 - p.re := fun w hw h => by
    rw [← sub_eq_zero.1 h]
    exact hw
  refine ⟨if 0 < p.im then I else -I, if p.re ^ 3 - p.re < p.im then I else -I, ?_, ?_,
    fun w hw => ?_, fun w hw => ?_⟩
  · split_ifs <;> simp
  · split_ifs <;> simp
  · split_ifs with h
    · exact (hI w).1 (Or.inl (by rw [hw]; linarith))
    · exact (hI w).2 (Or.inl (by rw [hw]; linarith [lt_of_le_of_ne (not_lt.1 h) hp]))
  · by_cases hre : w.re - p.re = 0
    · have h1 := hcurve w hw hre
      split_ifs with h
      · exact (hI w).1 (Or.inl (by linarith))
      · exact (hI w).2 (Or.inl (by linarith [lt_of_le_of_ne (not_lt.1 h) hpB]))
    · split_ifs
      · exact (hI w).1 (Or.inr hre)
      · exact (hI w).2 (Or.inr hre)

/-- Off the curves the multiplicity of a class depends on its ends only. -/
theorem multiplicity_unique {x y p : ℂ}
    (hp : p ∈ offCurves axisFamily fun _ : Fin 1 => Cubic.curve)
    {ψ ψ' : WhitneyClass (torus axisFamily) (torus fun _ : Fin 1 => Cubic.curve) (Φ fun _ => x)
      (Φ fun _ => y)} {n n' : ℤ}
    (h : HasClassMultiplicity SymmetricProductSpace.mk axisFamily (fun _ => Cubic.curve) p ψ n)
    (h' : HasClassMultiplicity SymmetricProductSpace.mk axisFamily (fun _ => Cubic.curve) p ψ'
      n') : n = n' := by
  obtain ⟨α, β, hα, hβ, hA, hB⟩ := exists_rays
    (fun h => hp (Or.inl (Set.mem_iUnion.2 ⟨0, h⟩))) fun h => hp (Or.inr (Set.mem_iUnion.2 ⟨0, h⟩))
  have h2 := (multiplicity_of_rays hα hβ hA hB h).trans (multiplicity_of_rays hα hβ hA hB h').symm
  exact_mod_cast mul_left_cancel₀ Real.two_pi_pos.ne' h2

/-- The basepoint `-1/2 + i/8`, between the cubic and the axis. -/
abbrev innerPoint : ℂ := -1 / 2 + I / 8

/-- The basepoint lies off the curves. -/
theorem innerPoint_mem : innerPoint ∈ offCurves axisFamily fun _ : Fin 1 => Cubic.curve := by
  rintro (h | h) <;> obtain ⟨k, hk⟩ := Set.mem_iUnion.1 h
  · have h' : innerPoint.im = 0 := hk
    norm_num at h'
  · have h' : innerPoint.im = innerPoint.re ^ 3 - innerPoint.re := hk
    norm_num at h'

open Classical in
/-- A class from `x` to `y` has multiplicity one at the basepoint if it starts at `-1` and ends
elsewhere. -/
theorem multiplicity_innerPoint {x y : ℂ} (hx : x = -1 ∨ x = 0 ∨ x = 1)
    (hy : y = -1 ∨ y = 0 ∨ y = 1)
    {ψ : WhitneyClass (torus axisFamily) (torus fun _ : Fin 1 => Cubic.curve) (Φ fun _ => x)
      (Φ fun _ => y)} {n : ℤ}
    (h : HasClassMultiplicity SymmetricProductSpace.mk axisFamily (fun _ => Cubic.curve)
      innerPoint ψ n) : n = (if x = -1 then 1 else 0) - if y = -1 then 1 else 0 := by
  have h1 := multiplicity_of_rays (α := I) (β := -I) (by simp) (by simp)
    (fun w hw => Complex.mem_slitPlane_iff.2 (Or.inl (by simp [hw]))) (fun w hw => by
      rw [Complex.mem_slitPlane_iff]
      by_cases hre : w.re = -1 / 2
      · left
        have hw' : w.im = w.re ^ 3 - w.re := hw
        simp [hw', hre]
        norm_num
      · right
        simp
        intro h'
        exact hre (by linarith)) h
  have key : ∀ x : ℂ, x = -1 ∨ x = 0 ∨ x = 1 → arg (-I * (x - innerPoint)) -
      arg (I * (x - innerPoint)) = (if x = -1 then 2 * π else 0) - π := by
    rintro x (rfl | rfl | rfl)
    · rw [neg_mul, Complex.arg_neg_eq_arg_add_pi_of_im_neg (by simp; norm_num), if_pos rfl]
      ring
    · rw [neg_mul, Complex.arg_neg_eq_arg_sub_pi_of_im_pos (by simp; norm_num),
        if_neg (by norm_num)]
      ring
    · rw [neg_mul, Complex.arg_neg_eq_arg_sub_pi_of_im_pos (by simp; norm_num),
        if_neg (by norm_num)]
      ring
  rw [key x hx, key y hy] at h1
  have h2 : 2 * π * (n : ℝ) =
      2 * π * (((if x = -1 then 1 else 0) - if y = -1 then 1 else 0 : ℤ) : ℝ) := by
    rw [h1]
    push_cast
    split_ifs <;> ring
  exact_mod_cast mul_left_cancel₀ Real.two_pi_pos.ne' h2

/-! ### The chart of the left bigon -/

/-- The closed bigon between the axis and the cubic over `[-1, 0]`. -/
abbrev lens : Set ℂ :=
  {w | (-1 ≤ w.re ∧ w.re ≤ 0) ∧ 0 ≤ w.im ∧ w.im ≤ w.re ^ 3 - w.re}

/-- The points of the bigon off its sides are inner points. -/
theorem mem_interior_lens {w : ℂ} :
    w ∈ interior lens ↔ w ∈ lens ∧ 0 < w.im ∧ w.im < w.re ^ 3 - w.re := by
  constructor
  · intro h
    refine ⟨interior_subset h, ?_⟩
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 isOpen_interior w h
    have hmem : ∀ r : ℝ, |r| < ε → w + r * I ∈ lens := fun r hr =>
      interior_subset (hb (by simpa [Complex.dist_eq] using hr))
    have h1 := (hmem (-(ε / 2)) (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)).2.1
    have h2 := (hmem (ε / 2) (by rw [abs_of_pos (by linarith)]; linarith)).2.2
    simp at h1 h2
    constructor <;> linarith
  · rintro ⟨⟨⟨h1, h2⟩, -⟩, h3, h4⟩
    have ho : IsOpen {w : ℂ | (-1 < w.re ∧ w.re < 0) ∧ 0 < w.im ∧ w.im < w.re ^ 3 - w.re} :=
      ((isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)).inter
        ((isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt Complex.continuous_im
          ((Complex.continuous_re.pow 3).sub Complex.continuous_re)))
    refine (interior_maximal (fun v hv => ⟨⟨hv.1.1.le, hv.1.2.le⟩, hv.2.1.le, hv.2.2.le⟩) ho :
      _ ⊆ interior lens) ⟨⟨lt_of_le_of_ne h1 fun e => ?_, lt_of_le_of_ne h2 fun e => ?_⟩, h3, h4⟩
    · rw [← e] at h4
      norm_num at h4
      linarith
    · rw [e] at h4
      norm_num at h4
      linarith

/-- The basepoint lies in the bigon. -/
theorem innerPoint_mem_lens : innerPoint ∈ interior lens :=
  mem_interior_lens.2 (by simp [innerPoint]; norm_num)

/-- The bigon is convex. -/
theorem convex_lens : Convex ℝ lens := by
  rintro v ⟨⟨h1, h2⟩, h3, h4⟩ w ⟨⟨h1', h2'⟩, h3', h4'⟩ a b ha hb hab
  obtain rfl : b = 1 - a := by linarith
  have hre : (a • v + (1 - a) • w).re = a * v.re + (1 - a) * w.re := by simp
  have him : (a • v + (1 - a) • w).im = a * v.im + (1 - a) * w.im := by simp
  show (_ ≤ (_ : ℂ).re ∧ (_ : ℂ).re ≤ _) ∧ _ ≤ (_ : ℂ).im ∧ (_ : ℂ).im ≤ (_ : ℂ).re ^ 3 - (_ : ℂ).re
  rw [hre, him]
  refine ⟨⟨by nlinarith, by nlinarith⟩, by positivity, ?_⟩
  have h5 : a * v.re ^ 3 + (1 - a) * w.re ^ 3 - (a * v.re + (1 - a) * w.re) ^ 3 =
      a * (1 - a) * (v.re - w.re) ^ 2 * ((1 + a) * v.re + (2 - a) * w.re) := by ring
  have h6 : a * (1 - a) * (v.re - w.re) ^ 2 * ((1 + a) * v.re + (2 - a) * w.re) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (by nlinarith)
  nlinarith [mul_le_mul_of_nonneg_left h4 ha, mul_le_mul_of_nonneg_left h4' hb]

/-- The bigon is compact. -/
theorem isCompact_lens : IsCompact lens := by
  refine Metric.isCompact_of_isClosed_isBounded ?_
    ((Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 2)).subset fun w hw => ?_)
  · exact ((isClosed_le continuous_const Complex.continuous_re).inter
      (isClosed_le Complex.continuous_re continuous_const)).inter
      ((isClosed_le continuous_const Complex.continuous_im).inter
      (isClosed_le Complex.continuous_im
        ((Complex.continuous_re.pow 3).sub Complex.continuous_re)))
  · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hw
    rw [mem_closedBall_zero_iff]
    have h5 : w.im ≤ 1 := by
      nlinarith [sq_nonneg w.re, mul_nonneg (neg_nonneg.2 h2) (sq_nonneg w.re)]
    refine (Complex.norm_le_abs_re_add_abs_im w).trans ?_
    rw [abs_of_nonpos h2, abs_of_nonneg h3]
    linarith

/-- **The chart of the bigon.** -/
theorem exists_lensChart : ∃ C : NICE.DiscChart ℂ,
    C.param '' closedBall 0 1 = lens ∧ C.param '' ball 0 1 = interior lens := by
  obtain ⟨Ψ, Θ, -, hΘc, hΨ, hΘ, hlt, heq, hΨd, hΘd⟩ := exists_riemann_of_convex convex_lens
    isCompact_lens ⟨_, innerPoint_mem_lens⟩ (γ := id) continuousOn_id (Set.injOn_id _)
    (by rw [Set.image_id]; exact isOpen_interior)
  simp only [Set.image_id] at hΨ hΘ hlt heq hΨd
  set r : ℂ → ℂ := fun z => ((max 1 ‖z‖)⁻¹ : ℝ) • z
  have hr : ∀ z ∈ closedBall (0 : ℂ) 1, r z = z := fun z hz => by
    simp [r, max_eq_left (mem_closedBall_zero_iff.1 hz)]
  have hrm : ∀ z, r z ∈ closedBall (0 : ℂ) 1 := fun z => by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_eq_abs,
      abs_of_pos (lt_max_of_lt_left one_pos), inv_mul_le_iff₀ (lt_max_of_lt_left one_pos), mul_one]
    exact le_max_right _ _
  have hrc : Continuous r := ((continuous_const.max continuous_norm).inv₀
    fun z => (lt_max_of_lt_left (one_pos : (0 : ℝ) < 1)).ne').smul continuous_id
  have hGeq : Set.EqOn (Θ ∘ r) Θ (closedBall 0 1) := fun z hz => by simp [hr z hz]
  have hK : (Θ ∘ r) '' closedBall 0 1 = lens := by
    rw [hGeq.image_eq]
    exact Set.Subset.antisymm (Set.image_subset_iff.2 fun w hw => (hΘ w hw).1)
      fun p hp => ⟨Ψ p, (hΨ p hp).1, (hΨ p hp).2⟩
  have hU : (Θ ∘ r) '' ball 0 1 = interior lens := by
    rw [(hGeq.mono Metric.ball_subset_closedBall).image_eq]
    refine Set.Subset.antisymm (Set.image_subset_iff.2 fun w hw => ?_) fun p hp =>
      ⟨Ψ p, mem_ball_zero_iff.2 (hlt p hp), (hΨ p (interior_subset hp)).2⟩
    obtain ⟨h1, h2⟩ := hΘ w (Metric.ball_subset_closedBall hw)
    by_contra h
    have h3 := heq _ ⟨subset_closure h1, h⟩
    rw [h2] at h3
    exact (mem_ball_zero_iff.1 hw).ne h3
  refine ⟨⟨Θ ∘ r, Ψ, hΘc.comp_continuous hrc hrm, ?_, fun z hz => ?_, hU ▸ isOpen_interior, ?_⟩,
    hK, hU⟩
  · exact mdifferentiableOn_iff_differentiableOn.2
      (hΘd.congr (hGeq.mono Metric.ball_subset_closedBall))
  · rw [hGeq hz]
    exact (hΘ z hz).2
  · rw [hU]
    exact mdifferentiableOn_iff_differentiableOn.2 hΨd

/-! ### The bigons -/

/-- The points off the curves are dense. -/
theorem dense_offCurves_cubic : Dense (offCurves axisFamily fun _ : Fin 1 => Cubic.curve) := by
  refine Metric.dense_iff.2 fun w ε hε => ?_
  obtain ⟨t, ht, ht'⟩ := ((Set.Ioo_infinite hε).sdiff
    (Set.toFinite {-w.im, w.re ^ 3 - w.re - w.im})).nonempty
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ht'
  refine ⟨w + t * I, by simpa [Complex.dist_eq, abs_of_pos ht.1] using ht.2, ?_⟩
  rintro (h | h)
  · obtain ⟨k, hk⟩ := Set.mem_iUnion.1 h
    have h' : (w + t * I).im = 0 := hk
    simp at h'
    exact ht'.1 (by linarith)
  · obtain ⟨k, hk⟩ := Set.mem_iUnion.1 h
    have h' : (w + t * I).im = (w + t * I).re ^ 3 - (w + t * I).re := hk
    simp at h'
    exact ht'.2 (by linarith)

/-- The points of the symmetric product of a point of the plane. -/
theorem points_plane (c : ℂ) : SymmetricProductSpace.points (Φ fun _ => c) = c ::ₘ 0 := by
  rw [CoefficientDiffeomorph.plane_apply ω, SymmetricProductSpace.points_mk]
  simp

/-- The bigon of a chart of the lens, or of the opposite lens, whose two arcs are the sides. -/
theorem exists_bigonModel {C : NICE.DiscChart ℂ} (hC : C.param '' closedBall 0 1 = lens)
    (hC' : C.param '' ball 0 1 = interior lens) {φ₀ φ₁ : ℝ} (h01 : φ₀ < φ₁)
    (h10 : φ₁ < φ₀ + 2 * π) (hA : ∀ ζ ∈ NICE.arc φ₀ φ₁, (C.param ζ).im = 0)
    (hB : ∀ ζ ∈ NICE.arc φ₁ (φ₀ + 2 * π), C.param ζ ∈ Cubic.curve) {s : ℂ} (hs : s = 1 ∨ s = -1) :
    ∃ M : NICE.BigonModel axisFamily (fun _ : Fin 1 => Cubic.curve)
      (Φ fun _ => s * C.param (NICE.circlePoint φ₀)) (Φ fun _ => s * C.param (NICE.circlePoint φ₁)),
      M.chart.param = fun z => s * C.param z := by
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hsA : ∀ w : ℂ, (s * w).im = 0 ↔ w.im = 0 := fun w => by
    rcases hs with rfl | rfl <;> simp
  have hsB : ∀ w : ℂ, s * w ∈ Cubic.curve ↔ w ∈ Cubic.curve := fun w => by
    rcases hs with rfl | rfl
    · rw [one_mul]
    · simp only [Set.mem_ofPred_eq, neg_mul, one_mul, Complex.neg_im, Complex.neg_re]
      constructor <;> intro h <;> linarith
  have hmem : ∀ ξ ∈ closedBall (0 : ℂ) 1,
      (C.param ξ).im = 0 ∨ C.param ξ ∈ Cubic.curve → ‖ξ‖ = 1 := by
    intro ξ hξ h
    by_contra hne
    have h1 : C.param ξ ∈ interior lens := hC' ▸ ⟨ξ, mem_ball_zero_iff.2
      (lt_of_le_of_ne (mem_closedBall_zero_iff.1 hξ) hne), rfl⟩
    obtain ⟨-, h2, h3⟩ := mem_interior_lens.1 h1
    rcases h with h | h
    · exact h2.ne' h
    · exact h3.ne h
  have hcb : ∀ t, NICE.circlePoint t ∈ closedBall (0 : ℂ) 1 := fun t =>
    mem_closedBall_zero_iff.2 (NICE.norm_circlePoint t).le
  have hinj : Set.InjOn C.param (closedBall 0 1) := fun z hz w hw h => by
    rw [← C.coord_param z hz, ← C.coord_param w hw, h]
  have hl₀ : NICE.circlePoint φ₀ ∈ NICE.arc φ₀ φ₁ := ⟨_, Set.left_mem_Icc.2 h01.le, rfl⟩
  have hr₀ : NICE.circlePoint φ₁ ∈ NICE.arc φ₀ φ₁ := ⟨_, Set.right_mem_Icc.2 h01.le, rfl⟩
  have hl₁ : NICE.circlePoint φ₁ ∈ NICE.arc φ₁ (φ₀ + 2 * π) := ⟨_, Set.left_mem_Icc.2 h10.le, rfl⟩
  have hr₁ : NICE.circlePoint φ₀ ∈ NICE.arc φ₁ (φ₀ + 2 * π) :=
    ⟨_, Set.right_mem_Icc.2 h10.le, NICE.circlePoint_add_two_pi _⟩
  have hcross : ∀ ξ ∈ closedBall (0 : ℂ) 1, (C.param ξ).im = 0 → C.param ξ ∈ Cubic.curve →
      C.param ξ = -1 ∨ C.param ξ = 0 := fun ξ hξ h h' => by
    have h1 : C.param ξ ∈ lens := hC ▸ Set.mem_image_of_mem _ hξ
    rcases Cubic.mem_iff.1 ⟨h, h'⟩ with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h1.1.2 (by rw [h]; norm_num)
  have hcorner : ∀ ξ ∈ closedBall (0 : ℂ) 1, (C.param ξ).im = 0 → C.param ξ ∈ Cubic.curve →
      ξ = NICE.circlePoint φ₀ ∨ ξ = NICE.circlePoint φ₁ := fun ξ hξ h h' => by
    have h1 := hcross ξ hξ h h'
    have h2 := hcross _ (hcb φ₀) (hA _ hl₀) (hB _ hr₁)
    have h3 := hcross _ (hcb φ₁) (hA _ hr₀) (hB _ hl₁)
    have h4 : C.param (NICE.circlePoint φ₀) ≠ C.param (NICE.circlePoint φ₁) := fun h =>
      NICE.circlePoint_ne h01 h10 (hinj (hcb _) (hcb _) h)
    by_contra hne
    push Not at hne
    have h5 := fun h => hne.1 (hinj hξ (hcb φ₀) h)
    have h6 := fun h => hne.2 (hinj hξ (hcb φ₁) h)
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
      simp_all
  have himg : (fun z => s * C.param z) '' ball 0 1 =
      (fun w => s * w) ⁻¹' (C.param '' ball 0 1) := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz, by simp only [← mul_assoc, hss, one_mul]⟩
    · rintro ⟨z, hz, h⟩
      exact ⟨z, hz, by simp only [h, ← mul_assoc, hss, one_mul]⟩
  have hP := (point _ ⟨(hsA _).2 (hA _ hl₀), (hsB _).2 (hB _ hr₁)⟩ :
    ↥(torus axisFamily ∩ torus fun _ : Fin 1 => Cubic.curve)).2
  refine ⟨⟨⟨fun z => s * C.param z, fun w => C.coord (s * w), continuous_const.mul
    C.continuous_param, mdifferentiableOn_iff_differentiableOn.2
      ((mdifferentiableOn_iff_differentiableOn.1 C.mdifferentiableOn_param).const_mul s),
    fun z hz => by rw [← mul_assoc, hss, one_mul, C.coord_param z hz],
    himg ▸ C.isOpen_image.preimage (continuous_const.mul continuous_id),
    mdifferentiableOn_iff_differentiableOn.2 ((mdifferentiableOn_iff_differentiableOn.1
      C.mdifferentiableOn_coord).comp (by fun_prop) fun w hw => by rwa [himg] at hw)⟩,
    φ₀, φ₁, h01, h10, hP.1, hP.2, 0, by simp,
    points_plane _, points_plane _, 0, 0, fun ζ hζ => (hsA _).2 (hA ζ hζ),
    fun ζ hζ => (hsB _).2 (hB ζ hζ), fun ζ _ => eventually_nhdsWithin_of_forall fun ξ hξ h => ?_,
    fun ζ _ => eventually_nhdsWithin_of_forall fun ξ hξ h => ?_⟩, rfl⟩
  · have h' := (hsA _).1 h
    refine (NICE.mem_arc_or_mem_arc φ₀ φ₁ (hmem ξ hξ (Or.inl h'))).elim id fun h1 => ?_
    rcases hcorner ξ hξ h' (hB ξ h1) with rfl | rfl
    exacts [hl₀, hr₀]
  · have h' := (hsB _).1 h
    refine (NICE.mem_arc_or_mem_arc φ₀ φ₁ (hmem ξ hξ (Or.inr h'))).elim (fun h1 => ?_) id
    rcases hcorner ξ hξ (hA ξ h1) h' with rfl | rfl
    exacts [hr₁, hl₁]

open Classical in
/-- A bigon between two crossings has an orbit, the only one over all classes, and multiplicity one
at the basepoint if it contains it. -/
theorem exists_singleton {x y : ℂ} (M : NICE.BigonModel axisFamily (fun _ : Fin 1 => Cubic.curve)
    (Φ fun _ => x) (Φ fun _ => y)) :
    (∃ O, ⋃ ψ : WhitneyClass (torus axisFamily) (torus fun _ : Fin 1 => Cubic.curve) (Φ fun _ => x)
      (Φ fun _ => y), unparametrizedModuli 𝓘(ℝ, Fin 1 → ℂ) StandardDisk.smulI (torus axisFamily)
        (torus fun _ : Fin 1 => Cubic.curve) (Φ fun _ => x) (Φ fun _ => y) ψ = {O}) ∧
    (innerPoint ∈ M.chart.param '' ball 0 1 →
      ∃ ψ : WhitneyClass (torus axisFamily) (torus fun _ : Fin 1 => Cubic.curve) (Φ fun _ => x)
        (Φ fun _ => y), HasClassMultiplicity SymmetricProductSpace.mk axisFamily
          (fun _ => Cubic.curve) innerPoint ψ 1) := by
  have hA : IsClosed {w : ℂ | w.im = 0} := isClosed_eq Complex.continuous_im continuous_const
  have hB : IsClosed Cubic.curve := isClosed_eq Complex.continuous_im
    ((Complex.continuous_re.pow 3).sub Complex.continuous_re)
  obtain ⟨u, hW, -, hf, hO, -⟩ := NICE.exists_singleton_bigon M (fun _ => hA) (fun _ => hB)
    (fun i j h => absurd (Subsingleton.elim i j) h) (fun i j h => absurd (Subsingleton.elim i j) h)
    dense_offCurves_cubic (f := fun p => if p ∈ M.chart.param '' ball 0 1 then 1 else 0)
    (fun p _ h => if_pos h) fun p hp h => if_neg fun h' =>
      h (Set.image_mono Metric.ball_subset_closedBall h')
  have hdom : ∀ ψ, IsDomain axisFamily (fun _ : Fin 1 => Cubic.curve) ψ
      fun p => if p ∈ M.chart.param '' ball 0 1 then 1 else 0 := fun ψ p hp n => by
    obtain ⟨k, hk⟩ := CLS.exists_hasClassMultiplicity
      (fun j h => hp (Or.inl (Set.mem_iUnion.2 ⟨j, h⟩)))
      (fun j h => hp (Or.inr (Set.mem_iUnion.2 ⟨j, h⟩))) ψ
    have h1 := (hf p hp _).2 rfl
    exact ⟨fun h => multiplicity_unique hp h h1, fun h => h ▸ multiplicity_unique hp hk h1 ▸ hk⟩
  simp only [hdom, Set.iUnion_true] at hO
  exact ⟨⟨_, hO⟩, fun h => ⟨_, (hf _ innerPoint_mem 1).2 (if_pos h).symm⟩⟩

/-- An open arc of the circle that misses the corners is on one side. -/
theorem side_or_side {C : NICE.DiscChart ℂ}
    (hb : ∀ t, C.param (NICE.circlePoint t) ∈ lens ∧ ((C.param (NICE.circlePoint t)).im = 0 ∨
      C.param (NICE.circlePoint t) ∈ Cubic.curve)) {r t : ℝ}
    (hr : C.param (NICE.circlePoint r) = -1 ∨ C.param (NICE.circlePoint r) = 0)
    (ht : C.param (NICE.circlePoint t) = -1 ∨ C.param (NICE.circlePoint t) = 0)
    (h : ∀ q ∈ Set.Ioo r t, C.param (NICE.circlePoint q) ≠ -1 ∧ C.param (NICE.circlePoint q) ≠ 0) :
    (∀ ζ ∈ NICE.arc r t, (C.param ζ).im = 0) ∨ ∀ ζ ∈ NICE.arc r t, C.param ζ ∈ Cubic.curve := by
  set g : ℝ → ℂ := fun q => C.param (NICE.circlePoint q) with hg
  have hgc : Continuous g := C.continuous_param.comp NICE.continuous_circlePoint
  have hends : ∀ q ∈ Set.Icc r t, q ∈ Set.Ioo r t ∨ (g q).im = 0 ∧ g q ∈ Cubic.curve :=
    fun q hq => by
    rcases Set.eq_endpoints_or_mem_Ioo_of_mem_Icc hq with rfl | rfl | h
    exacts [Or.inr (Cubic.mem_iff.2 (hr.imp_right Or.inl)),
      Or.inr (Cubic.mem_iff.2 (ht.imp_right Or.inl)), Or.inl h]
  have key : ∀ q ∈ Set.Ioo r t, ((g q).im = 0 ∧ 0 < (g q).re ^ 3 - (g q).re - 2 * (g q).im) ∨
      (g q ∈ Cubic.curve ∧ (g q).re ^ 3 - (g q).re - 2 * (g q).im < 0) := fun q hq => by
    obtain ⟨⟨⟨-, h0⟩, h1, h2⟩, h3⟩ := hb q
    have h4 : ¬ ((g q).im = 0 ∧ g q ∈ Cubic.curve) := fun h5 => by
      rcases Cubic.mem_iff.1 h5 with h6 | h6 | h6
      exacts [(h q hq).1 h6, (h q hq).2 h6, absurd h0
        (by rw [show C.param (NICE.circlePoint q) = 1 from h6]; norm_num)]
    rcases h3 with h3 | h3
    · refine Or.inl ⟨h3, ?_⟩
      have := lt_of_le_of_ne h2 fun h5 => h4 ⟨h3, h5⟩
      linarith
    · refine Or.inr ⟨h3, ?_⟩
      have := lt_of_le_of_ne h1 fun h5 => h4 ⟨h5.symm, h3⟩
      have h5 : (g q).im = (g q).re ^ 3 - (g q).re := h3
      linarith
  by_contra! hcon
  obtain ⟨⟨_, ⟨q, hq, rfl⟩, h1⟩, _, ⟨q', hq', rfl⟩, h2⟩ := hcon
  have hq := (hends q hq).resolve_right fun h => h1 h.1
  have hq' := (hends q' hq').resolve_right fun h => h2 h.2
  obtain ⟨p, hp, h0⟩ := isPreconnected_Ioo.intermediate_value hq hq'
    (f := fun q => (g q).re ^ 3 - (g q).re - 2 * (g q).im) (by fun_prop)
    ⟨((key q hq).resolve_left fun h => h1 h.1).2.le,
      ((key q' hq').resolve_right fun h => h2 h.1).2.le⟩
  rcases key p hp with h | h
  · exact h.2.ne' h0
  · exact h.2.ne h0

/-- The chart of the lens with its corners: the axis comes first. -/
theorem exists_arcs : ∃ (C : NICE.DiscChart ℂ) (φ₀ φ₁ : ℝ), C.param '' closedBall 0 1 = lens ∧
    C.param '' ball 0 1 = interior lens ∧ φ₀ < φ₁ ∧ φ₁ < φ₀ + 2 * π ∧
    C.param (NICE.circlePoint φ₀) = -1 ∧ C.param (NICE.circlePoint φ₁) = 0 ∧
    (∀ ζ ∈ NICE.arc φ₀ φ₁, (C.param ζ).im = 0) ∧
      ∀ ζ ∈ NICE.arc φ₁ (φ₀ + 2 * π), C.param ζ ∈ Cubic.curve := by
  obtain ⟨C, hC, hC'⟩ := exists_lensChart
  have hcb : ∀ t, NICE.circlePoint t ∈ closedBall (0 : ℂ) 1 := fun t =>
    mem_closedBall_zero_iff.2 (NICE.norm_circlePoint t).le
  have hinj : Set.InjOn C.param (closedBall 0 1) := fun z hz w hw h => by
    rw [← C.coord_param z hz, ← C.coord_param w hw, h]
  -- points of the boundary come from the circle
  have hpre : ∀ w ∈ lens, w.im = 0 ∨ w ∈ Cubic.curve → ∃ ξ, ‖ξ‖ = 1 ∧ C.param ξ = w := by
    intro w hw h
    obtain ⟨ξ, hξ, rfl⟩ := hC.symm ▸ hw
    refine ⟨ξ, ?_, rfl⟩
    by_contra hne
    obtain ⟨-, h2, h3⟩ := mem_interior_lens.1 (hC' ▸ ⟨ξ, mem_ball_zero_iff.2
      (lt_of_le_of_ne (mem_closedBall_zero_iff.1 hξ) hne), rfl⟩ : C.param ξ ∈ interior lens)
    exact h.elim h2.ne' h3.ne
  have hb : ∀ t, C.param (NICE.circlePoint t) ∈ lens ∧ ((C.param (NICE.circlePoint t)).im = 0 ∨
      C.param (NICE.circlePoint t) ∈ Cubic.curve) := fun t => by
    have h1 : C.param (NICE.circlePoint t) ∈ lens := hC ▸ Set.mem_image_of_mem _ (hcb t)
    refine ⟨h1, or_iff_not_imp_left.2 fun h2 => by_contra fun h3 => ?_⟩
    obtain ⟨ζ, hζ, h4⟩ := hC'.symm ▸ mem_interior_lens.2
      ⟨h1, lt_of_le_of_ne h1.2.1 (Ne.symm h2), lt_of_le_of_ne h1.2.2 h3⟩
    have h5 := hinj (Metric.ball_subset_closedBall hζ) (hcb t) h4
    rw [h5, mem_ball_zero_iff, NICE.norm_circlePoint] at hζ
    exact lt_irrefl _ hζ
  obtain ⟨ξ, hξ, hξ'⟩ := hpre (-1) (by norm_num) (Or.inl (by simp))
  obtain ⟨η, hη, hη'⟩ := hpre 0 (by norm_num) (Or.inl (by simp))
  obtain ⟨φ₀, -, rfl⟩ := NICE.exists_circlePoint_eq 0 hξ
  obtain ⟨φ₁, ⟨h01, h10⟩, rfl⟩ := NICE.exists_circlePoint_eq φ₀ hη
  replace h01 : φ₀ < φ₁ := lt_of_le_of_ne h01 fun h => by
    rw [← h, hξ'] at hη'
    norm_num at hη'
  have hc : ∀ q, φ₀ < q → q < φ₀ + 2 * π → q ≠ φ₁ →
      C.param (NICE.circlePoint q) ≠ -1 ∧ C.param (NICE.circlePoint q) ≠ 0 := fun q h1 h2 h3 => by
    refine ⟨fun h => NICE.circlePoint_ne h1 h2 (hinj (hcb _) (hcb _) (hξ'.trans h.symm)),
      fun h => ?_⟩
    have h4 := hinj (hcb _) (hcb _) (hη'.trans h.symm)
    rcases lt_or_gt_of_ne h3 with h5 | h5
    · exact NICE.circlePoint_ne h5 (by linarith) h4.symm
    · exact NICE.circlePoint_ne h5 (by linarith) h4
  have h1 := side_or_side hb (Or.inl hξ') (Or.inr hη') fun q hq =>
    hc q hq.1 (hq.2.trans h10) hq.2.ne
  have h2 := side_or_side (t := φ₀ + 2 * π) hb (Or.inr hη')
    (Or.inl ((congrArg _ (NICE.circlePoint_add_two_pi φ₀)).trans hξ')) fun q hq =>
      hc q (h01.trans hq.1) hq.2 hq.1.ne'
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · obtain ⟨ζ, hζ, h⟩ := hpre (-1 / 2 + 3 / 8 * I) (by norm_num) (Or.inr (by norm_num))
    have h3 := (NICE.mem_arc_or_mem_arc φ₀ φ₁ hζ).elim (h1 ζ) (h2 ζ)
    rw [h] at h3
    norm_num at h3
  · exact ⟨C, φ₀, φ₁, hC, hC', h01, h10, hξ', hη', h1, h2⟩
  · -- the reversed bigon would have multiplicity one at the basepoint
    exfalso
    obtain ⟨M, hM⟩ := exists_bigonModel hC hC' h10 (by linarith) h2 (by
      rintro _ ⟨t, ht, rfl⟩
      refine h1 _ ⟨t - 2 * π, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
      rw [← NICE.circlePoint_add_two_pi, sub_add_cancel]) (Or.inl rfl)
    obtain ⟨ψ, hψ⟩ := (exists_singleton M).2 (by
      rw [hM]
      simp only [one_mul]
      exact hC' ▸ innerPoint_mem_lens)
    have := multiplicity_innerPoint (by simp [hη']) (by simp [NICE.circlePoint_add_two_pi, hξ']) hψ
    simp [NICE.circlePoint_add_two_pi, hξ', hη'] at this
  · obtain ⟨ζ, hζ, h⟩ := hpre (-1 / 2) (by norm_num) (Or.inl (by norm_num))
    have h3 := (NICE.mem_arc_or_mem_arc φ₀ φ₁ hζ).elim (h1 ζ) (h2 ζ)
    rw [h] at h3
    norm_num at h3

open Classical in
/-- **The counts.**  With the basepoint in the left bigon the discs are one from `-1` to `0` of
multiplicity one and one from `1` to `0` of multiplicity zero. -/
theorem levelCount_cubic {x y : ℂ} (hx : x.im = 0 ∧ x ∈ Cubic.curve)
    (hy : y.im = 0 ∧ y ∈ Cubic.curve) (n : ℤ) :
    levelCount SymmetricProductSpace.mk axisFamily (fun _ => Cubic.curve) innerPoint
      StandardDisk.smulI (Φ fun _ => x) (Φ fun _ => y) n =
        if y = 0 ∧ (x = -1 ∧ n = 1 ∨ x = 1 ∧ n = 0) then 1 else 0 := by
  have hm : ∀ (ψ : WhitneyClass (torus axisFamily) (torus fun _ : Fin 1 => Cubic.curve)
      (Φ fun _ => x) (Φ fun _ => y)) k, HasClassMultiplicity SymmetricProductSpace.mk axisFamily
        (fun _ => Cubic.curve) innerPoint ψ k ↔
          k = (if x = -1 then 1 else 0) - if y = -1 then 1 else 0 := fun ψ k => by
    have h := fun k => multiplicity_innerPoint (Cubic.mem_iff.1 hx) (Cubic.mem_iff.1 hy) (ψ := ψ)
      (n := k)
    obtain ⟨k', hk'⟩ := CLS.exists_hasClassMultiplicity (p := innerPoint)
      (fun j h => innerPoint_mem (Or.inl (Set.mem_iUnion.2 ⟨j, h⟩)))
      (fun j h => innerPoint_mem (Or.inr (Set.mem_iUnion.2 ⟨j, h⟩))) ψ
    exact ⟨h k, fun e => (e.trans (h k' hk').symm) ▸ hk'⟩
  rw [levelCount, diskCount]
  split_ifs with h0 h h
  · omega
  · rfl
  · obtain ⟨C, φ₀, φ₁, hC, hC', h01, h10, h₀, h₁, hA, hB⟩ := exists_arcs
    obtain ⟨M, -⟩ := exists_bigonModel hC hC' h01 h10 hA hB (s := -x)
      (h.2.elim (fun h => Or.inl (by rw [h.1, neg_neg])) fun h => Or.inr (by rw [h.1]))
    rw [h₀, h₁, neg_mul_neg, mul_one, mul_zero, ← h.1] at M
    obtain ⟨⟨O, hO⟩, -⟩ := exists_singleton M
    obtain ⟨ψ, hψ⟩ := Set.mem_iUnion.1 (hO.symm ▸ Set.mem_singleton O)
    have h1 : ∀ ψ', ∀ O' ∈ unparametrizedModuli 𝓘(ℝ, Fin 1 → ℂ) StandardDisk.smulI
        (torus axisFamily) (torus fun _ : Fin 1 => Cubic.curve) (Φ fun _ => x) (Φ fun _ => y) ψ',
        O' = O := fun ψ' O' h => hO.subset (Set.mem_iUnion.2 ⟨ψ', h⟩)
    have h2 := Set.ncard_eq_one.2 ⟨O, Set.eq_singleton_iff_unique_mem.2 ⟨hψ, h1 ψ⟩⟩
    have hμ : ∀ μ, IsMaslovIndex axisFamily (fun _ => Cubic.curve) ψ μ ↔ μ = 1 := fun μ => by
      rw [Cubic.maslov_eq hx hy, h.1]
      rcases h.2 with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [Cubic.height]
    refine (finsum_eq_single _ ψ fun ψ' hψ' => ?_).trans ((if_pos ⟨(hμ 1).2 rfl,
      fun μ => (hμ μ).1, fun k => ?_⟩).trans ((congrArg Nat.cast h2).trans Nat.cast_one))
    · have h3 := (Set.ncard_eq_zero ((Set.finite_singleton O).subset (h1 ψ'))).2
        (Set.eq_empty_iff_forall_notMem.2 fun O' hO' =>
          hψ' (eq_of_mem_unparametrizedModuli (h1 ψ' O' hO' ▸ hO') hψ))
      split_ifs
      exacts [(congrArg Nat.cast h3).trans Nat.cast_zero, rfl]
    · refine (hm ψ k).trans ?_
      rw [h.1]
      rcases h.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
  · refine finsum_eq_zero_of_forall_eq_zero fun ψ => if_neg fun h1 => h ?_
    have h2 := (Cubic.maslov_eq hx hy ψ 1).1 h1.1
    have h3 := (hm ψ n).1 ((h1.2.2 n).2 rfl)
    clear h1 hm h
    rcases Cubic.mem_iff.1 hx with rfl | rfl | rfl <;>
      rcases Cubic.mem_iff.1 hy with rfl | rfl | rfl <;> norm_num [Cubic.height] at h2 <;>
      norm_num at h3 ⊢ <;> exact h3

end FloerAnalysis.CubicBigons
