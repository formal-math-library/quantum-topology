/-
The normal form of a simple closed curve of a surface near its crossings with a cut locus.
-/
import Canon.Lemmas.Skein.FiniteGeneration.EdgeWindow

/-!
# The normal form of a curve near its crossings with a cut locus

Let `K` be a simple closed curve of a surface `F` which crosses a cut locus `Γ` at finitely
many parameters `s t`, up to the period `1`, each time through the edge `y = 0` of a plane
chart `ε (a t)`, at the port `(ξ t, 0)`.  This file moves `K`, without changing the span of the
classes of the framed links whose core is the curve, into a curve `K'` which has the same
crossing parameters and near each of them is the vertical segment
`r ↦ ε (a t) (ξ' t, sg t * c * sin (2 * π * (r - s t)))` through a prescribed port `(ξ' t, 0)`
of the same edge: this is the first step of Bullock's reduction of a link of a thickened
surface to finitely many types of arcs in the cells of the cut surface.

The crossings are treated one after the other.  For one crossing the curve is changed inside a
small window of the parameter by the straight-line interpolation, in the chart, from the lift
of the curve to the vertical segment through the new port (`exists_normalise_crossing`, through
`exists_window_step`); the second coordinate stays strictly monotone along the interpolation
(`straighten_deriv_pos`), so the arcs stay embedded and cross the edge once.  The crossings are
moved in an order in which the path of the moved port contains no other port
(`exists_free_port`).

## Main results

* `Skein.Fibred.exists_contDiff_lift`: a curve lifts through a plane chart to an arc of the
  plane which is smooth on the whole line.
* `Skein.Fibred.exists_normalise_crossing`: one crossing is put in normal form.
* `Skein.Fibred.exists_normal_form_near_crossings`: all crossings are put in normal form.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-! ### Lifting a curve through a plane chart -/

/-- **A curve lifts through a plane chart.**  A smooth curve `K` of the surface which passes
through the point `ε q₀` of a plane chart `ε` at the parameter `s₀` is, near `s₀`, the image
under `ε` of a curve `w` of the plane through `q₀` which is smooth on the whole line. -/
theorem exists_contDiff_lift {ε : ℝ × ℝ → F} (hε : IsPlaneChart I ε) {K : ℝ → F}
    (hK : ContMDiff 𝓘(ℝ, ℝ) I ∞ K) {s₀ : ℝ} {q₀ : ℝ × ℝ} (h0 : K s₀ = ε q₀) :
    ∃ w : ℝ → ℝ × ℝ, ContDiff ℝ ∞ w ∧ w s₀ = q₀ ∧ ∀ᶠ r in 𝓝 s₀, K r = ε (w r) := by
  have hloc := hε.2 q₀
  set Φ := hloc.localInverse with hΦ
  -- the parameters at which the curve is in the domain of the local inverse
  set U : Set ℝ := K ⁻¹' Φ.source with hU
  have hUo : IsOpen U := hloc.localInverse_open_source.preimage hK.continuous
  have hs₀U : s₀ ∈ U := by
    show K s₀ ∈ Φ.source
    rw [h0]
    exact hloc.localInverse_mem_source
  have hw₁ : ∀ r ∈ U, ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun r => Φ (K r)) r := fun r hr =>
    ((hloc.localInverse_contMDiffOn).contMDiffAt
      (hloc.localInverse_open_source.mem_nhds hr)).comp r (hK r)
  -- a bump function at `s₀` supported in `U`
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.1 hUo s₀ hs₀U
  let b : ContDiffBump s₀ := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  have hbsupp : tsupport b ⊆ U := by
    rw [b.tsupport_eq]
    intro r hr
    refine hδU ?_
    rw [Metric.mem_closedBall] at hr
    rw [Metric.mem_ball]
    have : b.rOut = δ / 2 := rfl
    linarith
  have hsmooth : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun r => b r • Φ (K r)) := by
    refine contMDiff_of_tsupport fun r hr => ?_
    have hr' : r ∈ tsupport b := by
      refine tsupport_smul_subset_left (fun r => b r) (fun r => Φ (K r)) ?_
      exact hr
    exact (b.contDiff.contDiffAt.contMDiffAt).smul (hw₁ r (hbsupp hr'))
  refine ⟨fun r => b r • Φ (K r), contMDiff_iff_contDiff.1 hsmooth, ?_, ?_⟩
  · show b s₀ • Φ (K s₀) = q₀
    rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le), one_smul, h0]
    exact hloc.localInverse_left_inv hloc.localInverse_mem_target
  · have h1 : ∀ᶠ r in 𝓝 s₀, b r = 1 := b.eventuallyEq_one
    filter_upwards [h1, hUo.mem_nhds hs₀U] with r hr hrU
    show K r = ε (b r • Φ (K r))
    rw [hr, one_smul]
    exact (hloc.localInverse_right_inv hrU).symm

/-! ### A bump which decreases with the distance -/

/-- For an antitone differentiable function `b`, the derivative of `r ↦ b ((r - s₀) ^ 2)` at `r`
has the sign opposite to that of `r - s₀`. -/
theorem deriv_comp_sq_sub_mul_nonpos {b : ℝ → ℝ} (hb : Differentiable ℝ b) (hba : Antitone b)
    (s₀ r : ℝ) : deriv (fun r => b ((r - s₀) ^ 2)) r * (r - s₀) ≤ 0 := by
  have h1 : HasDerivAt (fun r : ℝ => (r - s₀) ^ 2) (2 * (r - s₀)) r := by
    have h2 : HasDerivAt (fun x : ℝ => (x - s₀) * (x - s₀)) (1 * (r - s₀) + (r - s₀) * 1) r :=
      ((hasDerivAt_id' r).sub_const s₀).mul ((hasDerivAt_id' r).sub_const s₀)
    have e : (fun r : ℝ => (r - s₀) ^ 2) = fun x : ℝ => (x - s₀) * (x - s₀) := by
      funext x
      ring
    rw [e]
    exact h2.congr_deriv (by ring)
  have h3 : HasDerivAt b (deriv b ((r - s₀) ^ 2)) ((r - s₀) ^ 2) := (hb _).hasDerivAt
  have h4 : HasDerivAt (fun r => b ((r - s₀) ^ 2)) (deriv b ((r - s₀) ^ 2) * (2 * (r - s₀))) r :=
    h3.comp r h1
  rw [h4.deriv]
  have h5 : deriv b ((r - s₀) ^ 2) ≤ 0 := hba.deriv_nonpos
  nlinarith [sq_nonneg (r - s₀)]

/-- A smooth bump around `s₀` which decreases with the distance from `s₀`: it is `1` up to the
distance `d`, vanishes from the distance `ρ` on, and its derivative at `r` has the sign opposite
to that of `r - s₀`. -/
theorem exists_even_bump (s₀ : ℝ) {d ρ : ℝ} (hd : 0 < d) (hdρ : d < ρ) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ r, 0 ≤ χ r) ∧ (∀ r, χ r ≤ 1) ∧
      (∀ r, |r - s₀| ≤ d → χ r = 1) ∧ (∀ r, ρ ≤ |r - s₀| → χ r = 0) ∧
      ∀ r, deriv χ r * (r - s₀) ≤ 0 := by
  have hpos : 0 < ρ ^ 2 - d ^ 2 := by nlinarith
  obtain ⟨b, hbdef⟩ : ∃ b : ℝ → ℝ,
      ∀ v, b v = 1 - Real.smoothTransition ((v - d ^ 2) / (ρ ^ 2 - d ^ 2)) := ⟨_, fun _ => rfl⟩
  have hbs : ContDiff ℝ ∞ b := by
    rw [show b = fun v => 1 - Real.smoothTransition ((v - d ^ 2) / (ρ ^ 2 - d ^ 2)) from
      funext hbdef]
    exact contDiff_const.sub
      (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _))
  have hba : Antitone b := fun v v' hvv' => by
    have h1 : (v - d ^ 2) / (ρ ^ 2 - d ^ 2) ≤ (v' - d ^ 2) / (ρ ^ 2 - d ^ 2) :=
      div_le_div_of_nonneg_right (by linarith) hpos.le
    have h2 := Real.smoothTransition.monotone h1
    rw [hbdef, hbdef]
    linarith
  have hsq : ContDiff ℝ ∞ (fun r : ℝ => (r - s₀) ^ 2) := (contDiff_id.sub contDiff_const).pow 2
  refine ⟨fun r => b ((r - s₀) ^ 2), hbs.comp hsq, fun r => ?_, fun r => ?_, fun r hr => ?_,
    fun r hr => ?_, fun r => deriv_comp_sq_sub_mul_nonpos (hbs.differentiable (by simp)) hba s₀ r⟩
  · show 0 ≤ b _
    rw [hbdef]
    linarith [Real.smoothTransition.le_one ((( r - s₀) ^ 2 - d ^ 2) / (ρ ^ 2 - d ^ 2))]
  · show b _ ≤ 1
    rw [hbdef]
    linarith [Real.smoothTransition.nonneg ((( r - s₀) ^ 2 - d ^ 2) / (ρ ^ 2 - d ^ 2))]
  · show b _ = 1
    rw [hbdef, Real.smoothTransition.zero_of_nonpos, sub_zero]
    refine div_nonpos_of_nonpos_of_nonneg ?_ hpos.le
    have h1 := abs_le.1 hr
    nlinarith
  · show b _ = 0
    rw [hbdef, Real.smoothTransition.one_of_one_le, sub_self]
    rw [one_le_div hpos]
    have h1 : ρ ^ 2 ≤ |r - s₀| ^ 2 := pow_le_pow_left₀ (hd.le.trans hdρ.le) hr 2
    rw [sq_abs] at h1
    linarith

/-! ### Keeping away from the rest of the curve -/

/-- The parameters outside the windows of radius `ρ` around the translates of `s₀` by integers
are, up to the period, the parameters of the segment from `s₀ + ρ` to `s₀ + 1 - ρ`. -/
theorem exists_mem_Icc_of_forall_le {X : Type*} {K : ℝ → X} (hKper : ∀ r, K (r + 1) = K r)
    {s₀ ρ r' : ℝ} (h : ∀ m : ℤ, ρ ≤ |r' - s₀ - m|) :
    ∃ r'' ∈ Icc (s₀ + ρ) (s₀ + 1 - ρ), K r'' = K r' := by
  refine ⟨r' - ⌊r' - s₀⌋, ⟨?_, ?_⟩, ?_⟩
  · have h1 := h ⌊r' - s₀⌋
    have h2 : 0 ≤ r' - s₀ - ⌊r' - s₀⌋ := sub_nonneg.2 (Int.floor_le _)
    rw [abs_of_nonneg h2] at h1
    linarith
  · have h1 := h (⌊r' - s₀⌋ + 1)
    have h2 : r' - s₀ - ((⌊r' - s₀⌋ + 1 : ℤ) : ℝ) ≤ 0 := by
      push_cast
      linarith [Int.lt_floor_add_one (r' - s₀)]
    rw [abs_of_nonpos h2] at h1
    push_cast at h1
    linarith
  · have h2 := apply_add_int_of_periodic_curve hKper (-⌊r' - s₀⌋) r'
    rw [← h2]
    push_cast
    ring_nf

/-- The parameters of the segment from `s₀ + ρ` to `s₀ + 1 - ρ` are outside the windows of radius
`ρ` around the translates of `s₀` by integers. -/
theorem forall_le_of_mem_Icc {s₀ ρ r : ℝ} (hr : r ∈ Icc (s₀ + ρ) (s₀ + 1 - ρ)) (m : ℤ) :
    ρ ≤ |r - s₀ - m| := by
  rcases le_or_gt m 0 with hm | hm
  · have h1 : (m : ℝ) ≤ 0 := by exact_mod_cast hm
    exact le_trans (by linarith [hr.1]) (le_abs_self _)
  · have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    exact le_trans (by linarith [hr.2]) (neg_le_abs _)

/-- **Keeping away from the rest of the curve.**  Let `S` be a compact subset of the plane whose
image under the continuous map `ε` misses the part of the closed curve `K` outside the windows of
radius `ρ` around the translates of `s₀` by integers.  Then the image of a neighbourhood of `S`
of some positive radius misses that part of `K`. -/
theorem exists_pos_forall_ne_rest [T2Space F] {ε : ℝ × ℝ → F} (hεc : Continuous ε) {K : ℝ → F}
    (hKc : Continuous K) (hKper : ∀ r, K (r + 1) = K r) (s₀ ρ : ℝ) {S : Set (ℝ × ℝ)}
    (hS : IsCompact S)
    (hSK : ∀ p ∈ S, ∀ r', (∀ m : ℤ, ρ ≤ |r' - s₀ - m|) → ε p ≠ K r') :
    ∃ η > 0, ∀ p ∈ S, ∀ q, dist q p < η → ∀ r', (∀ m : ℤ, ρ ≤ |r' - s₀ - m|) → ε q ≠ K r' := by
  set C : Set (ℝ × ℝ) := ε ⁻¹' (K '' Icc (s₀ + ρ) (s₀ + 1 - ρ)) with hC
  have hCc : IsClosed C := ((isCompact_Icc.image hKc).isClosed).preimage hεc
  have hdisj : Disjoint S C := by
    rw [Set.disjoint_left]
    rintro p hp ⟨r, hr, hrp⟩
    exact hSK p hp r (forall_le_of_mem_Icc hr) hrp.symm
  obtain ⟨δ, hδ, hδd⟩ := hdisj.exists_thickenings hS hCc
  refine ⟨δ, hδ, fun p hp q hq r' hr' he => ?_⟩
  have h1 : q ∈ Metric.thickening δ S := Metric.mem_thickening_iff.2 ⟨p, hp, hq⟩
  obtain ⟨r'', hr'', hK''⟩ := exists_mem_Icc_of_forall_le hKper hr'
  have h2 : q ∈ C := ⟨r'', hr'', by rw [hK'', he]⟩
  exact Set.disjoint_left.1 hδd h1 (Metric.self_subset_thickening hδ C h2)

/-! ### The straightening arcs -/

open Real in
/-- **The straightening arcs rise.**  Let `y` be a function vanishing at `s₀` whose derivative,
times the sign `sg`, is larger than `2 * π * c` on the window `|r - s₀| < ρ`, and let `χ` be a
function with values in `[0, 1]` decreasing with the distance from `s₀`.  Then the
interpolations from `y` to `r ↦ sg * c * sin (2 * π * (r - s₀))` with the weight `u * χ`,
`0 ≤ u ≤ 1`, have a derivative of the sign of `sg` on the window. -/
theorem straighten_deriv_pos {y χ : ℝ → ℝ} (hy : Differentiable ℝ y) (hχ : Differentiable ℝ χ)
    {s₀ ρ sg c : ℝ} (hsg : sg = 1 ∨ sg = -1) (hc : 0 < c) (hρ : ρ ≤ 1 / 4) (hy0 : y s₀ = 0)
    (hyd : ∀ r, |r - s₀| < ρ → 2 * π * c < sg * deriv y r)
    (hχ0 : ∀ r, 0 ≤ χ r) (hχ1 : ∀ r, χ r ≤ 1) (hχd : ∀ r, deriv χ r * (r - s₀) ≤ 0)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {r : ℝ} (hr : |r - s₀| < ρ) :
    0 < sg * deriv (fun r => y r + u * χ r * (sg * c * sin (2 * π * (r - s₀)) - y r)) r := by
  have hsg2 : sg * sg = 1 := by rcases hsg with h | h <;> rw [h] <;> norm_num
  have hπ := Real.pi_pos
  have hsin : ∀ x, HasDerivAt (fun r => sin (2 * π * (r - s₀)))
      (cos (2 * π * (x - s₀)) * (2 * π)) x := fun x => by
    have h1 : HasDerivAt (fun r : ℝ => 2 * π * (r - s₀)) (2 * π) x := by
      have h2 := ((hasDerivAt_id' x).sub_const s₀).const_mul (2 * π)
      rwa [mul_one] at h2
    exact (Real.hasDerivAt_sin _).comp x h1
  -- the difference of the two functions, with the sign
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ → ℝ, ∀ r, D r = sg * y r - c * sin (2 * π * (r - s₀)) :=
    ⟨_, fun _ => rfl⟩
  have hDeq : D = fun r => sg * y r - c * sin (2 * π * (r - s₀)) := funext hDdef
  have hDd : ∀ x, HasDerivAt D (sg * deriv y x - c * (cos (2 * π * (x - s₀)) * (2 * π))) x :=
    fun x => by
      rw [hDeq]
      exact ((hy x).hasDerivAt.const_mul sg).sub ((hsin x).const_mul c)
  have hDc : Continuous D := continuous_iff_continuousAt.2 fun x => (hDd x).continuousAt
  have hmem : ∀ {x : ℝ}, |x - s₀| < ρ ↔ x ∈ Ioo (s₀ - ρ) (s₀ + ρ) := fun {x} => by
    rw [abs_lt, mem_Ioo]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hDmono : StrictMonoOn D (Ioo (s₀ - ρ) (s₀ + ρ)) :=
    strictMonoOn_of_deriv_pos (convex_Ioo _ _) hDc.continuousOn fun x hx => by
      rw [interior_Ioo] at hx
      rw [(hDd x).deriv]
      have h1 := hyd x (hmem.2 hx)
      have h2 : cos (2 * π * (x - s₀)) ≤ 1 := Real.cos_le_one _
      have h3 : c * (cos (2 * π * (x - s₀)) * (2 * π)) ≤ 2 * π * c := by
        have h4 : c * (2 * π) * cos (2 * π * (x - s₀)) ≤ c * (2 * π) * 1 :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        linarith
      linarith
  have hD0 : D s₀ = 0 := by
    rw [hDdef, hy0, sub_self, mul_zero, mul_zero, Real.sin_zero, mul_zero, sub_zero]
  have hρpos : 0 < ρ := lt_of_le_of_lt (abs_nonneg _) hr
  have hs₀ : s₀ ∈ Ioo (s₀ - ρ) (s₀ + ρ) := ⟨by linarith, by linarith⟩
  -- the derivative of the weight and the difference have opposite signs
  have hχD : deriv χ r * D r ≤ 0 := by
    rcases lt_trichotomy r s₀ with h | h | h
    · have h1 : D r < 0 := by
        have h2 := hDmono (hmem.1 hr) hs₀ h
        rwa [hD0] at h2
      have h2 : 0 ≤ deriv χ r := by
        by_contra hneg
        rw [not_le] at hneg
        have h3 := hχd r
        have h4 : 0 < deriv χ r * (r - s₀) := mul_pos_of_neg_of_neg hneg (by linarith)
        linarith
      exact mul_nonpos_of_nonneg_of_nonpos h2 h1.le
    · rw [h, hD0, mul_zero]
    · have h1 : 0 < D r := by
        have h2 := hDmono hs₀ (hmem.1 hr) h
        rwa [hD0] at h2
      have h2 : deriv χ r ≤ 0 := by
        by_contra hpos
        rw [not_le] at hpos
        have h3 := hχd r
        have h4 : 0 < deriv χ r * (r - s₀) := mul_pos hpos (by linarith)
        linarith
      exact mul_nonpos_of_nonpos_of_nonneg h2 h1.le
  -- the derivative of the interpolation
  have hY : HasDerivAt (fun r => y r + u * χ r * (sg * c * sin (2 * π * (r - s₀)) - y r))
      (deriv y r + (u * deriv χ r * (sg * c * sin (2 * π * (r - s₀)) - y r) +
        u * χ r * (sg * c * (cos (2 * π * (r - s₀)) * (2 * π)) - deriv y r))) r :=
    (hy r).hasDerivAt.add ((((hχ r).hasDerivAt.const_mul u).mul
      (((hsin r).const_mul (sg * c)).sub (hy r).hasDerivAt)))
  rw [hY.deriv]
  have ht0 : 0 ≤ u * χ r := mul_nonneg hu.1 (hχ0 r)
  have ht1 : u * χ r ≤ 1 := by
    calc u * χ r ≤ 1 * 1 := mul_le_mul hu.2 (hχ1 r) (hχ0 r) zero_le_one
      _ = 1 := one_mul 1
  have ha := hyd r hr
  have hco : 0 < cos (2 * π * (r - s₀)) := by
    have h1 := abs_lt.1 hr
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
    · have : -(π / 2) = 2 * π * (-(1 / 4)) := by ring
      rw [this]
      exact mul_lt_mul_of_pos_left (by linarith) (by positivity)
    · have : π / 2 = 2 * π * (1 / 4) := by ring
      rw [this]
      exact mul_lt_mul_of_pos_left (by linarith) (by positivity)
  have hco1 : cos (2 * π * (r - s₀)) ≤ 1 := Real.cos_le_one _
  have e : sg * (deriv y r + (u * deriv χ r * (sg * c * sin (2 * π * (r - s₀)) - y r) +
      u * χ r * (sg * c * (cos (2 * π * (r - s₀)) * (2 * π)) - deriv y r))) =
      (1 - u * χ r) * (sg * deriv y r) + u * χ r * (2 * π * c * cos (2 * π * (r - s₀))) +
        u * (-(deriv χ r * D r)) := by
    rw [hDdef]
    linear_combination (u * deriv χ r * c * sin (2 * π * (r - s₀)) +
      u * χ r * c * cos (2 * π * (r - s₀)) * (2 * π)) * hsg2
  rw [e]
  have h2 : 0 < 2 * π * c * cos (2 * π * (r - s₀)) := by positivity
  have h3 : 2 * π * c * cos (2 * π * (r - s₀)) ≤ 2 * π * c := by
    have h4 : 2 * π * c * cos (2 * π * (r - s₀)) ≤ 2 * π * c * 1 :=
      mul_le_mul_of_nonneg_left hco1 (by positivity)
    linarith
  have h1 : 2 * π * c * cos (2 * π * (r - s₀)) ≤
      (1 - u * χ r) * (sg * deriv y r) + u * χ r * (2 * π * c * cos (2 * π * (r - s₀))) := by
    have h5 : (1 - u * χ r) * (2 * π * c * cos (2 * π * (r - s₀))) ≤
        (1 - u * χ r) * (sg * deriv y r) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  have h4 : 0 ≤ u * (-(deriv χ r * D r)) := mul_nonneg hu.1 (by linarith)
  linarith

/-! ### One crossing: straightening and sliding along the edge -/

open Real in
/-- **One crossing is put in normal form.**  Let `K` be a simple closed curve of the surface
`F`, `ε` a plane chart and `Γ` a subset of `F` (a cut locus).  Suppose that near the parameter
`s₀` the curve is `ε ∘ w`, with `w` an arc of the plane through `(ξ, 0)` whose second
coordinate has at `s₀` a derivative of the sign of `sg`, larger than `2 * π * c` in absolute
value; that near the segment of the axis from `(ξ, 0)` to `(ξ', 0)` the set `Γ` is the axis;
that this segment meets `K` at `K s₀` only; and that `s₀` is the only parameter at distance
less than `ρm` from `s₀` at which `K` meets `Γ`.  Then there is a simple closed curve `K'`
spanning the same classes of framed links as `K`, which meets `Γ` at the same parameters, is
`K` outside the windows of radius `ρm` around the translates of `s₀` by integers, and near
`s₀` is the vertical segment `r ↦ ε (ξ', sg * c * sin (2 * π * (r - s₀)))`. -/
theorem exists_normalise_crossing [T2Space F] [IsManifold I ∞ F]
    (o : Manifold.Orientation (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) (R : Type*) [CommRing R] (A : Rˣ)
    {ε : ℝ × ℝ → F} (hε : IsPlaneChart I ε) (Γ : Set F) {K : ℝ → F}
    (hK : IsCoreSystem I (fun _ : Fin 1 => K)) {s₀ ξ ξ' sg c ρm : ℝ} (hsg : sg = 1 ∨ sg = -1)
    (hc : 0 < c) (hρm : 0 < ρm) {w : ℝ → ℝ × ℝ} (hw : ContDiff ℝ ∞ w)
    (hwK : ∀ᶠ r in 𝓝 s₀, K r = ε (w r)) (hw0 : w s₀ = (ξ, 0))
    (hwd : 2 * π * c < sg * deriv (fun r => (w r).2) s₀)
    (haxis : ∃ ρa > 0, ∀ x ∈ uIcc ξ ξ', ∀ x' y, |x' - x| < ρa → |y| < ρa →
      (ε (x', y) ∈ Γ ↔ y = 0))
    (hfree : ∀ x ∈ uIcc ξ ξ', ∀ r', (∀ m : ℤ, r' ≠ s₀ + m) → ε (x, 0) ≠ K r')
    (hKΓ : ∀ r, |r - s₀| < ρm → (K r ∈ Γ ↔ r = s₀)) :
    ∃ K' : ℝ → F, IsCoreSystem I (fun _ : Fin 1 => K') ∧
      coreSpan o R A (fun (_ : Fin 1) r => (K' r, (0 : ℝ))) =
        coreSpan o R A (fun (_ : Fin 1) r => (K r, (0 : ℝ))) ∧
      (∀ r, K' r ∈ Γ ↔ K r ∈ Γ) ∧
      (∃ d > 0, ∀ r, |r - s₀| ≤ d → K' r = ε (ξ', sg * c * sin (2 * π * (r - s₀)))) ∧
      ∀ r, (∀ m : ℤ, ρm ≤ |r - s₀ - m|) → K' r = K r := by
  have hπ := Real.pi_pos
  have hKc : Continuous K := (hK.1 0).continuous
  have hKper : ∀ r, K (r + 1) = K r := hK.2.1 0
  obtain ⟨ρa, hρa, haxis⟩ := haxis
  obtain ⟨y, hydef⟩ : ∃ y : ℝ → ℝ, ∀ r, y r = (w r).2 := ⟨_, fun _ => rfl⟩
  have hyeq : y = fun r => (w r).2 := funext hydef
  have hys : ContDiff ℝ ∞ y := by
    rw [hyeq]
    exact contDiff_snd.comp hw
  rw [← hyeq] at hwd
  -- the window on which the curve is in the chart and rises fast enough
  obtain ⟨ρ₁, hρ₁, hlift⟩ : ∃ ρ₁ > 0, ∀ r, |r - s₀| < ρ₁ → K r = ε (w r) := by
    obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 hwK
    exact ⟨δ, hδ, fun r hr => h (by rwa [Real.dist_eq])⟩
  obtain ⟨ρ₂, hρ₂, hder⟩ : ∃ ρ₂ > 0, ∀ r, |r - s₀| < ρ₂ → 2 * π * c < sg * deriv y r := by
    have hcont : Continuous (fun r => sg * deriv y r) :=
      continuous_const.mul (hys.continuous_deriv (by simp))
    have hopen : IsOpen {r | 2 * π * c < sg * deriv y r} := isOpen_lt continuous_const hcont
    obtain ⟨δ, hδ, h⟩ := Metric.isOpen_iff.1 hopen s₀ hwd
    exact ⟨δ, hδ, fun r hr => h (by rw [Metric.mem_ball, Real.dist_eq]; exact hr)⟩
  obtain ⟨ρ, hρpos, hρ1, hρ2, hρ3, hρ4⟩ :
      ∃ ρ > 0, ρ ≤ ρ₁ ∧ ρ ≤ ρ₂ ∧ ρ ≤ ρm ∧ ρ ≤ 1 / 4 :=
    ⟨min (min ρ₁ ρ₂) (min ρm (1 / 4)), lt_min (lt_min hρ₁ hρ₂) (lt_min hρm (by norm_num)),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  -- a neighbourhood of the segment which misses the rest of the curve
  obtain ⟨η, hη, hηK⟩ := exists_pos_forall_ne_rest hε.2.contMDiff.continuous hKc hKper s₀ ρ
    (S := (fun x : ℝ => ((x, 0) : ℝ × ℝ)) '' uIcc ξ ξ')
    (isCompact_uIcc.image (by fun_prop)) (by
      rintro p ⟨x, hx, rfl⟩ r' hr'
      refine hfree x hx r' fun m hm => ?_
      have h1 := hr' m
      rw [hm, add_sub_cancel_left, sub_self, abs_zero] at h1
      linarith)
  obtain ⟨β, hβ, hβa, hβη⟩ : ∃ β > 0, β ≤ ρa ∧ β ≤ η :=
    ⟨min ρa η, lt_min hρa hη, min_le_left _ _, min_le_right _ _⟩
  -- the inner window, on which the curve is near its point at `s₀`
  obtain ⟨ρ₃, hρ₃, hwβ⟩ : ∃ ρ₃ > 0, ∀ r, |r - s₀| < ρ₃ → |(w r).1 - ξ| < β ∧ |(w r).2| < β := by
    obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.1 hw.continuous.continuousAt β hβ
    refine ⟨δ, hδ, fun r hr => ?_⟩
    have h1 : dist (w r) (w s₀) < β := h (by rwa [Real.dist_eq])
    rw [hw0, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero] at h1
    exact h1
  obtain ⟨ρ', hρ'pos, hρ'ρ, hρ'3, hρ'β⟩ :
      ∃ ρ' > 0, ρ' < ρ ∧ ρ' ≤ ρ₃ ∧ 2 * π * c * ρ' < β := by
    refine ⟨min (ρ / 2) (min ρ₃ (β / (4 * π * c))), lt_min (by positivity)
      (lt_min hρ₃ (by positivity)), lt_of_le_of_lt (min_le_left _ _) (by linarith),
      (min_le_right _ _).trans (min_le_left _ _), ?_⟩
    have h1 : min (ρ / 2) (min ρ₃ (β / (4 * π * c))) ≤ β / (4 * π * c) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have h2 : 2 * π * c * (β / (4 * π * c)) = β / 2 := by
      field_simp
      ring
    calc 2 * π * c * min (ρ / 2) (min ρ₃ (β / (4 * π * c)))
        ≤ 2 * π * c * (β / (4 * π * c)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = β / 2 := h2
      _ < β := by linarith
  obtain ⟨χ, hχs, hχ0, hχ1, hχin, hχout, hχd⟩ :=
    exists_even_bump s₀ (d := ρ' / 2) (ρ := ρ') (by positivity) (by linarith)
  -- the arcs
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ → ℝ × ℝ, ∀ r, T r = (ξ', sg * c * sin (2 * π * (r - s₀))) :=
    ⟨_, fun _ => rfl⟩
  have hTs : ContDiff ℝ ∞ T := by
    rw [show T = fun r => (ξ', sg * c * sin (2 * π * (r - s₀))) from funext hTdef]
    exact contDiff_const.prodMk (contDiff_const.mul
      (Real.contDiff_sin.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))))
  obtain ⟨W, hWdef⟩ : ∃ W : ℝ → ℝ → ℝ × ℝ, ∀ u r, W u r = w r + (u * χ r) • (T r - w r) :=
    ⟨_, fun _ _ => rfl⟩
  have hWs : ContDiff ℝ ∞ (fun q : ℝ × ℝ => W q.1 q.2) := by
    rw [show (fun q : ℝ × ℝ => W q.1 q.2) =
      fun q : ℝ × ℝ => w q.2 + (q.1 * χ q.2) • (T q.2 - w q.2) from funext fun q => hWdef _ _]
    exact (hw.comp contDiff_snd).add ((contDiff_fst.mul (hχs.comp contDiff_snd)).smul
      ((hTs.comp contDiff_snd).sub (hw.comp contDiff_snd)))
  have hW2 : ∀ u, (fun r => (W u r).2) =
      fun r => y r + u * χ r * (sg * c * sin (2 * π * (r - s₀)) - y r) := fun u => by
    funext r
    rw [hWdef, hTdef, hydef]
    rfl
  have hy0 : y s₀ = 0 := by rw [hydef, hw0]
  -- the box
  obtain ⟨Q, hQdef⟩ : ∃ Q : Set (ℝ × ℝ),
      ∀ q, q ∈ Q ↔ ∃ x ∈ uIcc ξ ξ', |q.1 - x| < β ∧ |q.2| < β := ⟨{q | _}, fun _ => Iff.rfl⟩
  have hstep := exists_window_step o R A hε Γ hK (s₀ := s₀) (ρ := ρ) (ρ' := ρ') hρ'ρ
    (by linarith) (W := W) hWs
    (fun r hr => by
      rw [hWdef, zero_mul, zero_smul, add_zero]
      exact (hlift r (lt_of_lt_of_le hr hρ1)).symm)
    (fun u r hr hr' => by
      rw [hWdef, hχout r hr, mul_zero, zero_smul, add_zero]
      exact (hlift r (lt_of_lt_of_le hr' hρ1)).symm)
    (sg := sg)
    (fun u hu r hr => by
      rw [hW2]
      exact straighten_deriv_pos (hys.differentiable (by simp)) (hχs.differentiable (by simp))
        hsg hc hρ4 hy0 (fun r hr => hder r (lt_of_lt_of_le hr hρ2)) hχ0 hχ1 hχd hu hr)
    (fun u hu => by
      have h1 : (W u s₀).2 = y s₀ + u * χ s₀ * (sg * c * sin (2 * π * (s₀ - s₀)) - y s₀) :=
        congrFun (hW2 u) s₀
      rw [h1, hy0, sub_self, mul_zero, Real.sin_zero, mul_zero, sub_zero, mul_zero, add_zero])
    (Q := Q)
    (fun u hu r hr => by
      have ht : u * χ r ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg hu.1 (hχ0 r), by
        calc u * χ r ≤ 1 * 1 := mul_le_mul hu.2 (hχ1 r) (hχ0 r) zero_le_one
          _ = 1 := one_mul 1⟩
      obtain ⟨hw1, hw2⟩ := hwβ r (lt_of_lt_of_le hr hρ'3)
      rw [hQdef]
      refine ⟨ξ + (u * χ r) • (ξ' - ξ),
        (convex_uIcc ξ ξ').add_smul_sub_mem left_mem_uIcc right_mem_uIcc ht, ?_, ?_⟩
      · have e : (W u r).1 - (ξ + (u * χ r) • (ξ' - ξ)) = (1 - u * χ r) * ((w r).1 - ξ) := by
          rw [hWdef, hTdef]
          simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
          ring
        rw [e, abs_mul, abs_of_nonneg (by linarith [ht.2] : (0 : ℝ) ≤ 1 - u * χ r)]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) (by linarith [ht.1])) hw1
      · have hT2 : |sg * c * sin (2 * π * (r - s₀))| < β := by
          have h1 : |sg| = 1 := by rcases hsg with h | h <;> rw [h] <;> norm_num
          rw [abs_mul, abs_mul, h1, one_mul, abs_of_pos hc]
          have h2 : |sin (2 * π * (r - s₀))| ≤ 2 * π * ρ' := by
            refine (Real.abs_sin_le_abs).trans ?_
            rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
            exact mul_le_mul_of_nonneg_left hr.le (by positivity)
          calc c * |sin (2 * π * (r - s₀))| ≤ c * (2 * π * ρ') :=
                mul_le_mul_of_nonneg_left h2 hc.le
            _ = 2 * π * c * ρ' := by ring
            _ < β := hρ'β
        have e : (W u r).2 = (w r).2 + (u * χ r) • (sg * c * sin (2 * π * (r - s₀)) - (w r).2) := by
          rw [hWdef, hTdef]
          rfl
        rw [e]
        have h3 := (convex_Ioo (-β) β).add_smul_sub_mem (abs_lt.1 hw2) (abs_lt.1 hT2) ht
        exact abs_lt.2 h3)
    (fun q hq => by
      obtain ⟨x, hx, h1, h2⟩ := (hQdef q).1 hq
      exact haxis x hx q.1 q.2 (lt_of_lt_of_le h1 hβa) (lt_of_lt_of_le h2 hβa))
    (fun q hq r' hr' => by
      obtain ⟨x, hx, h1, h2⟩ := (hQdef q).1 hq
      refine hηK (x, 0) ⟨x, hx, rfl⟩ q ?_ r' hr'
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
      exact lt_of_lt_of_le (max_lt h1 h2) hβη)
    (fun r hr => hKΓ r (lt_of_lt_of_le (hr.trans hρ'ρ) hρ3))
  obtain ⟨K', hK', hspan, hΓ, hform, hrest⟩ := hstep
  refine ⟨K', hK', hspan, hΓ, ⟨ρ' / 2, by positivity, fun r hr => ?_⟩, fun r hr => ?_⟩
  · rw [hform r (by linarith), hWdef, hχin r hr, mul_one, one_smul, add_sub_cancel, hTdef]
  · exact hrest r fun m => le_trans (by linarith) (hr m)

/-! ### The order in which the crossings are moved -/

/-- **A port with a free path.**  Let finitely many ports lie at the positions `ξ t` on the lines
`a t`, to be moved to the positions `ξ' t`, which are in the same order on every line.  Then
some port has no other port of its line on its path. -/
theorem exists_free_port {τ ι : Type*} (U : Finset τ) (hU : U.Nonempty) (a : τ → ι)
    (ξ ξ' : τ → ℝ) (hord : ∀ t t', a t = a t' → (ξ t < ξ t' ↔ ξ' t < ξ' t'))
    (hne : ∀ t t', a t = a t' → ξ t = ξ t' → t = t') :
    ∃ t ∈ U, ∀ t' ∈ U, t' ≠ t → a t' = a t → ξ t' ∉ uIcc (ξ t) (ξ' t) := by
  classical
  by_cases hR : (U.filter fun t => ξ t ≤ ξ' t).Nonempty
  · -- the rightmost of the ports which move to the right
    obtain ⟨t, ht, hmax⟩ := Finset.exists_max_image _ ξ hR
    rw [Finset.mem_filter] at ht
    refine ⟨t, ht.1, fun t' ht' hne' ha hmem => ?_⟩
    rw [uIcc_of_le ht.2, mem_Icc] at hmem
    have h1 : ξ t < ξ t' := lt_of_le_of_ne hmem.1 fun h => hne' (hne t t' ha.symm h).symm
    have h2 : ξ' t < ξ' t' := (hord t t' ha.symm).1 h1
    have h3 : t' ∈ U.filter fun t => ξ t ≤ ξ' t := Finset.mem_filter.2 ⟨ht', by linarith⟩
    exact absurd (hmax t' h3) (not_le.2 h1)
  · -- all ports move to the left: the leftmost one
    rw [Finset.not_nonempty_iff_eq_empty] at hR
    obtain ⟨t, ht, hmin⟩ := Finset.exists_min_image U ξ hU
    have hleft : ∀ t ∈ U, ξ' t < ξ t := fun t ht => by
      by_contra h
      have h1 : t ∈ U.filter fun t => ξ t ≤ ξ' t := Finset.mem_filter.2 ⟨ht, not_lt.1 h⟩
      rw [hR] at h1
      exact absurd h1 (Finset.notMem_empty _)
    refine ⟨t, ht, fun t' ht' hne' ha hmem => ?_⟩
    rw [uIcc_of_ge (hleft t ht).le, mem_Icc] at hmem
    have h1 : ξ t' < ξ t := lt_of_le_of_ne hmem.2 fun h => hne' (hne t' t ha h)
    exact absurd (hmin t' ht') (not_le.2 h1)

/-- A port which has been moved to its final position `ξ' t'`, the ports `ζ` being in the order
of the positions `ξ`, is not on the path of a port `t` which is still at `ξ t`. -/
theorem notMem_uIcc_of_moved {τ ι : Type*} {a : τ → ι} {ξ ξ' ζ : τ → ℝ}
    (hord : ∀ t t', a t = a t' → (ξ t < ξ t' ↔ ξ' t < ξ' t'))
    (hadm : ∀ t t', a t = a t' → (ζ t < ζ t' ↔ ξ t < ξ t')) {t t' : τ} (ha : a t' = a t)
    (ht : ζ t = ξ t) (ht' : ζ t' = ξ' t') (hne : ξ t' ≠ ξ t) : ζ t' ∉ uIcc (ξ t) (ξ' t) := by
  intro hmem
  rw [mem_uIcc] at hmem
  rcases lt_or_gt_of_ne hne with h | h
  · have h1 : ζ t' < ζ t := (hadm t' t ha).2 h
    have h2 : ξ' t' < ξ' t := (hord t' t ha).1 h
    rw [ht] at h1
    rw [ht'] at h1 hmem
    rcases hmem with ⟨h3, -⟩ | ⟨h3, -⟩ <;> linarith
  · have h1 : ζ t < ζ t' := (hadm t t' ha.symm).2 h
    have h2 : ξ' t < ξ' t' := (hord t t' ha.symm).1 h
    rw [ht] at h1
    rw [ht'] at h1 hmem
    rcases hmem with ⟨-, h3⟩ | ⟨-, h3⟩ <;> linarith

/-- Moving a port along a path which contains no other port of its line keeps the ports in the
order of the positions `ξ`. -/
theorem lt_update_iff_of_notMem_uIcc {τ ι : Type*} [DecidableEq τ] {a : τ → ι} {ξ ζ : τ → ℝ}
    (hadm : ∀ t t', a t = a t' → (ζ t < ζ t' ↔ ξ t < ξ t')) {t : τ} (ht : ζ t = ξ t) {x : ℝ}
    (hfree : ∀ t', t' ≠ t → a t' = a t → ζ t' ∉ uIcc (ξ t) x) (t₁ t₂ : τ) (ha : a t₁ = a t₂) :
    Function.update ζ t x t₁ < Function.update ζ t x t₂ ↔ ξ t₁ < ξ t₂ := by
  by_cases h1 : t₁ = t <;> by_cases h2 : t₂ = t
  · rw [h1, h2]
    simp
  · rw [h1, Function.update_self, Function.update_of_ne h2]
    have h3 := hfree t₂ h2 (by rw [← ha, h1])
    have h4 := hadm t t₂ (by rw [← h1]; exact ha)
    rw [ht] at h4
    rw [← h4]
    constructor
    · intro h5
      by_contra h6
      exact h3 (mem_uIcc.2 (Or.inr ⟨h5.le, not_lt.1 h6⟩))
    · intro h5
      by_contra h6
      exact h3 (mem_uIcc.2 (Or.inl ⟨h5.le, not_lt.1 h6⟩))
  · rw [h2, Function.update_self, Function.update_of_ne h1]
    have h3 := hfree t₁ h1 (by rw [ha, h2])
    have h4 := hadm t₁ t (by rw [← h2]; exact ha)
    rw [ht] at h4
    rw [← h4]
    constructor
    · intro h5
      by_contra h6
      exact h3 (mem_uIcc.2 (Or.inl ⟨not_lt.1 h6, h5.le⟩))
    · intro h5
      by_contra h6
      exact h3 (mem_uIcc.2 (Or.inr ⟨not_lt.1 h6, h5.le⟩))
  · rw [Function.update_of_ne h1, Function.update_of_ne h2]
    exact hadm t₁ t₂ ha

/-- Finitely many parameters which are pairwise different up to the period `1` are at a
distance bounded below from the translates of each other by integers. -/
theorem exists_pos_sep {l : ℕ} (s : Fin l → ℝ)
    (hsinj : ∀ t t' (m : ℤ), s t' = s t + m → t = t') :
    ∃ δ > 0, δ ≤ 1 ∧ ∀ t t' (m : ℤ), t ≠ t' → δ ≤ |s t' - s t - m| := by
  rcases isEmpty_or_nonempty (Fin l) with h | h
  · exact ⟨1, one_pos, le_rfl, fun t => (IsEmpty.false t).elim⟩
  · obtain ⟨p₀, hp₀⟩ := Finite.exists_min fun p : Fin l × Fin l =>
      if p.1 = p.2 then (1 : ℝ) else |s p.2 - s p.1 - round (s p.2 - s p.1)|
    have hpos : ∀ p : Fin l × Fin l,
        0 < if p.1 = p.2 then (1 : ℝ) else |s p.2 - s p.1 - round (s p.2 - s p.1)| := fun p => by
      split_ifs with hp
      · exact one_pos
      · refine abs_pos.2 fun h0 => hp (hsinj p.1 p.2 (round (s p.2 - s p.1)) ?_)
        linarith
    refine ⟨min 1 _, lt_min one_pos (hpos p₀), min_le_left _ _, fun t t' m htt' => ?_⟩
    have h1 := hp₀ (t, t')
    simp only [if_neg htt'] at h1
    exact (min_le_right _ _).trans (h1.trans (round_le _ m))

/-! ### All crossings -/

open Real in
/-- **The normal form, from lifts of the curve at its crossings.**  The statement of
`exists_normal_form_near_crossings` for one amplitude `c`, when the curve is given near each
crossing parameter `s t` as the image `ε (a t) ∘ w t` of an arc `w t` of the plane, smooth on
the whole line, whose second coordinate has at `s t` a derivative of the sign `sg t`, larger
than `2 * π * c` in absolute value. -/
theorem exists_normal_form_of_lifts [T2Space F] [IsManifold I ∞ F]
    (o : Manifold.Orientation (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) (R : Type*) [CommRing R] (A : Rˣ)
    {ι : Type*} (ε : ι → ℝ × ℝ → F) (hε : ∀ a, IsPlaneChart I (ε a)) (Γ : Set F)
    {K : ℝ → F} (hK : IsCoreSystem I (fun _ : Fin 1 => K))
    {l : ℕ} (s : Fin l → ℝ) (a : Fin l → ι) (ξ ξ' sg : Fin l → ℝ)
    (hsg : ∀ t, sg t = 1 ∨ sg t = -1)
    (hcross : ∀ r, K r ∈ Γ ↔ ∃ t, ∃ m : ℤ, r = s t + m)
    (hsinj : ∀ t t' (m : ℤ), s t' = s t + m → t = t')
    {w : Fin l → ℝ → ℝ × ℝ} (hw : ∀ t, ContDiff ℝ ∞ (w t))
    (hwK : ∀ t, ∀ᶠ r in 𝓝 (s t), K r = ε (a t) (w t r)) (hw0 : ∀ t, w t (s t) = (ξ t, 0))
    {c : ℝ} (hc : 0 < c) (hwd : ∀ t, 2 * π * c < sg t * deriv (fun r => (w t r).2) (s t))
    (haxis : ∀ t, ∃ ρ > 0, ∀ x ∈ Set.uIcc (ξ t) (ξ' t), ∀ x' y, |x' - x| < ρ → |y| < ρ →
      (ε (a t) (x', y) ∈ Γ ↔ y = 0))
    (hord : ∀ t t', a t = a t' → (ξ t < ξ t' ↔ ξ' t < ξ' t'))
    (hedge : ∀ t t', a t ≠ a t' → ∀ x ∈ Set.uIcc (ξ t) (ξ' t), ∀ x' ∈ Set.uIcc (ξ t') (ξ' t'),
      ε (a t) (x, 0) ≠ ε (a t') (x', 0)) :
    ∃ d > 0, ∃ K' : ℝ → F, IsCoreSystem I (fun _ : Fin 1 => K') ∧
      coreSpan o R A (fun (_ : Fin 1) r => (K' r, (0 : ℝ))) =
        coreSpan o R A (fun (_ : Fin 1) r => (K r, (0 : ℝ))) ∧
      (∀ r, K' r ∈ Γ ↔ K r ∈ Γ) ∧
      ∀ t r, |r - s t| ≤ d → K' r = ε (a t) (ξ' t, sg t * c * sin (2 * π * (r - s t))) := by
  classical
  -- the ports of the curve
  have hport : ∀ t, K (s t) = ε (a t) (ξ t, 0) := fun t => by
    rw [← hw0 t]
    exact (hwK t).self_of_nhds
  have hne : ∀ t t', a t = a t' → ξ t = ξ t' → t = t' := fun t t' ha hξ => by
    have h1 : K (s t) = K (s t') := by rw [hport, hport, ha, hξ]
    obtain ⟨-, k, hk⟩ := hK.2.2.2.1 0 0 _ _ h1
    exact hsinj t t' k hk
  obtain ⟨δ, hδ, hδ1, hsep⟩ := exists_pos_sep s hsinj
  -- the crossings are put in normal form one after the other
  have key : ∀ n ≤ l, ∃ (P : Finset (Fin l)) (ζ : Fin l → ℝ), P.card = n ∧
      (∀ t ∈ P, ζ t = ξ' t) ∧ (∀ t ∉ P, ζ t = ξ t) ∧
      (∀ t t', a t = a t' → (ζ t < ζ t' ↔ ξ t < ξ t')) ∧
      ∃ (K' : ℝ → F) (d : ℝ), 0 < d ∧ d ≤ δ / 2 ∧ IsCoreSystem I (fun _ : Fin 1 => K') ∧
        coreSpan o R A (fun (_ : Fin 1) r => (K' r, (0 : ℝ))) =
          coreSpan o R A (fun (_ : Fin 1) r => (K r, (0 : ℝ))) ∧
        (∀ r, K' r ∈ Γ ↔ K r ∈ Γ) ∧
        (∀ t ∈ P, ∀ r, |r - s t| ≤ d →
          K' r = ε (a t) (ξ' t, sg t * c * sin (2 * π * (r - s t)))) ∧
        ∀ t ∉ P, ∀ r, |r - s t| ≤ d → K' r = K r := by
    intro n
    induction n with
    | zero =>
      intro _
      exact ⟨∅, ξ, Finset.card_empty, fun t ht => absurd ht (Finset.notMem_empty t),
        fun t _ => rfl, fun t t' _ => Iff.rfl, K, δ / 2, by positivity, le_rfl, hK, rfl,
        fun r => Iff.rfl, fun t ht => absurd ht (Finset.notMem_empty t), fun t _ r _ => rfl⟩
    | succ n ih =>
      intro hn
      obtain ⟨P, ζ, hcard, hζP, hζU, hadm, K', d, hd, hdδ, hK', hspan, hΓ, hform, hrest⟩ :=
        ih (by omega)
      have hK'per : ∀ r, K' (r + 1) = K' r := hK'.2.1 0
      -- a crossing which has not been moved and whose path is free
      have hU : (Finset.univ \ P).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro h0
        have h1 : P = Finset.univ := by
          rw [Finset.sdiff_eq_empty_iff_subset] at h0
          exact Finset.univ_subset_iff.1 h0
        rw [h1, Finset.card_univ, Fintype.card_fin] at hcard
        omega
      obtain ⟨t, htU, hfreeU⟩ := exists_free_port (Finset.univ \ P) hU a ξ ξ' hord hne
      have htP : t ∉ P := (Finset.mem_sdiff.1 htU).2
      have hblock : ∀ t', t' ≠ t → a t' = a t → ζ t' ∉ uIcc (ξ t) (ξ' t) := fun t' htt' ha => by
        by_cases ht'P : t' ∈ P
        · exact notMem_uIcc_of_moved hord hadm ha (hζU t htP) (hζP t' ht'P)
            fun h => htt' (hne t' t ha h)
        · rw [hζU t' ht'P]
          exact hfreeU t' (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, ht'P⟩) htt' ha
      -- the ports of the current curve
      have hcur : ∀ t', K' (s t') = ε (a t') (ζ t', 0) := fun t' => by
        by_cases ht'P : t' ∈ P
        · rw [hform t' ht'P (s t') (by rw [sub_self, abs_zero]; exact hd.le), hζP t' ht'P,
            sub_self, mul_zero, Real.sin_zero, mul_zero]
        · rw [hrest t' ht'P (s t') (by rw [sub_self, abs_zero]; exact hd.le), hζU t' ht'P]
          exact hport t'
      have hζmem : ∀ t', ζ t' ∈ uIcc (ξ t') (ξ' t') := fun t' => by
        by_cases ht'P : t' ∈ P
        · rw [hζP t' ht'P]
          exact right_mem_uIcc
        · rw [hζU t' ht'P]
          exact left_mem_uIcc
      obtain ⟨ρa, hρa, haxt⟩ := haxis t
      obtain ⟨K'', hK'', hspan', hΓ', ⟨d₁, hd₁, hform'⟩, hrest'⟩ :=
        exists_normalise_crossing o R A (hε (a t)) Γ hK' (s₀ := s t) (ξ := ξ t) (ξ' := ξ' t)
          (sg := sg t) (c := c) (ρm := δ / 2) (hsg t) hc (by positivity) (hw t)
          (by
            have h1 : ∀ᶠ r in 𝓝 (s t), |r - s t| < d := by
              have h2 : Metric.ball (s t) d ∈ 𝓝 (s t) := Metric.ball_mem_nhds _ hd
              filter_upwards [h2] with r hr
              rwa [Metric.mem_ball, Real.dist_eq] at hr
            filter_upwards [hwK t, h1] with r hr1 hr2
            rw [hrest t htP r hr2.le]
            exact hr1)
          (hw0 t) (hwd t) ⟨ρa, hρa, haxt⟩
          (by
            intro x hx r' hr' he
            have h1 : ε (a t) (x, 0) ∈ Γ :=
              (haxt x hx x 0 (by rw [sub_self, abs_zero]; exact hρa)
                (by rw [abs_zero]; exact hρa)).2 rfl
            rw [he, hΓ] at h1
            obtain ⟨t', m, hr'eq⟩ := (hcross r').1 h1
            have htt' : t' ≠ t := fun h => hr' m (by rw [hr'eq, h])
            have h2 : K' r' = ε (a t') (ζ t', 0) := by
              rw [hr'eq, apply_add_int_of_periodic_curve hK'per m (s t')]
              exact hcur t'
            rw [h2] at he
            by_cases ha : a t = a t'
            · rw [← ha] at he
              have h3 : x = ζ t' := congrArg Prod.fst ((hε (a t)).1 he)
              exact hblock t' htt' ha.symm (h3 ▸ hx)
            · exact hedge t t' ha x hx (ζ t') (hζmem t') he)
          (by
            intro r hr
            rw [hΓ, hcross]
            constructor
            · rintro ⟨t', m, rfl⟩
              by_cases htt' : t = t'
              · rw [← htt'] at hr ⊢
                have h1 : |(m : ℝ)| < 1 := by
                  rw [add_sub_cancel_left] at hr
                  linarith
                have h2 : m = 0 := by
                  have h3 : |m| < 1 := by exact_mod_cast h1
                  exact Int.abs_lt_one_iff.1 h3
                rw [h2, Int.cast_zero, add_zero]
              · have h1 := hsep t t' (-m) htt'
                rw [Int.cast_neg, sub_neg_eq_add] at h1
                rw [show s t' + (m : ℝ) - s t = s t' - s t + m by ring] at hr
                linarith
            · intro h
              exact ⟨t, 0, by rw [h, Int.cast_zero, add_zero]⟩)
      -- the other crossings are outside the window of the change
      have hout : ∀ t', t' ≠ t → ∀ r, |r - s t'| ≤ min d d₁ → ∀ m : ℤ, δ / 2 ≤ |r - s t - m| :=
        fun t' htt' r hr m => by
          have h1 := hsep t t' m (Ne.symm htt')
          have h2 : |s t' - s t - m| ≤ |r - s t - m| + |r - s t'| := by
            have e : s t' - s t - m = (r - s t - m) - (r - s t') := by ring
            rw [e]
            exact abs_sub _ _
          have h3 : |r - s t'| ≤ δ / 2 := hr.trans ((min_le_left _ _).trans hdδ)
          linarith
      refine ⟨insert t P, Function.update ζ t (ξ' t), ?_, ?_, ?_,
        lt_update_iff_of_notMem_uIcc hadm (hζU t htP) hblock, K'', min d d₁, lt_min hd hd₁,
        (min_le_left _ _).trans hdδ, hK'', hspan'.trans hspan,
        fun r => (hΓ' r).trans (hΓ r), ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem htP, hcard]
      · intro t' ht'
        rcases Finset.mem_insert.1 ht' with h | h
        · rw [h, Function.update_self]
        · have h1 : t' ≠ t := fun h' => htP (h' ▸ h)
          rw [Function.update_of_ne h1]
          exact hζP t' h
      · intro t' ht'
        have h1 : t' ≠ t := fun h => ht' (h ▸ Finset.mem_insert_self _ _)
        have h2 : t' ∉ P := fun h => ht' (Finset.mem_insert_of_mem h)
        rw [Function.update_of_ne h1]
        exact hζU t' h2
      · intro t' ht' r hr
        rcases Finset.mem_insert.1 ht' with h | h
        · rw [h] at hr ⊢
          exact hform' r (hr.trans (min_le_right _ _))
        · have h1 : t' ≠ t := fun h' => htP (h' ▸ h)
          rw [hrest' r (hout t' h1 r hr)]
          exact hform t' h r (hr.trans (min_le_left _ _))
      · intro t' ht' r hr
        have h1 : t' ≠ t := fun h => ht' (h ▸ Finset.mem_insert_self _ _)
        have h2 : t' ∉ P := fun h => ht' (Finset.mem_insert_of_mem h)
        rw [hrest' r (hout t' h1 r hr)]
        exact hrest t' h2 r (hr.trans (min_le_left _ _))
  obtain ⟨P, ζ, hcard, -, -, -, K', d, hd, -, hK', hspan, hΓ, hform, -⟩ := key l le_rfl
  have hP : P = Finset.univ := Finset.eq_univ_of_card P (by rw [hcard, Fintype.card_fin])
  exact ⟨d, hd, K', hK', hspan, hΓ, fun t r hr => hform t (hP ▸ Finset.mem_univ t) r hr⟩

/-- **The normal form of a curve near its crossings with the cut locus** (Bullock, the isotopy
which makes the arcs of a link near the cuts vertical and equally placed).  Let `K` be a simple
closed curve of the surface `F` which meets the cut locus `Γ` exactly at the parameters
`s t`, up to the period, and there crosses the edge `y = 0` of the plane chart `ε (a t)` at
the port `(ξ t, 0)`, in the direction `sg t`.  Let `ξ' t` be new ports on the same edges, in
the same order on every chart, such that near the segments of the axes from `(ξ t, 0)` to
`(ξ' t, 0)` the set `Γ` is the axis, and that the segments of different charts are disjoint.
Then for every small amplitude `c` there is a simple closed curve `K'` spanning the same
classes of framed links as `K`, which meets `Γ` at the same parameters, and near each `s t` is
the vertical segment `r ↦ ε (a t) (ξ' t, sg t * c * sin (2 * π * (r - s t)))`. -/
theorem exists_normal_form_near_crossings [T2Space F] [IsManifold I ∞ F]
    (o : Manifold.Orientation (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) (R : Type*) [CommRing R] (A : Rˣ)
    {ι : Type*} (ε : ι → ℝ × ℝ → F) (hε : ∀ a, IsPlaneChart I (ε a)) (Γ : Set F)
    {K : ℝ → F} (hK : IsCoreSystem I (fun _ : Fin 1 => K))
    {l : ℕ} (s : Fin l → ℝ) (a : Fin l → ι) (ξ ξ' sg : Fin l → ℝ)
    (hsg : ∀ t, sg t = 1 ∨ sg t = -1)
    (hcross : ∀ r, K r ∈ Γ ↔ ∃ t, ∃ m : ℤ, r = s t + m)
    (hsinj : ∀ t t' (m : ℤ), s t' = s t + m → t = t')
    (hlift : ∀ t, ∃ w : ℝ → ℝ × ℝ, ContDiffAt ℝ ∞ w (s t) ∧
      (∀ᶠ r in 𝓝 (s t), K r = ε (a t) (w r)) ∧ w (s t) = (ξ t, 0) ∧
      0 < sg t * deriv (fun r => (w r).2) (s t))
    (haxis : ∀ t, ∃ ρ > 0, ∀ x ∈ Set.uIcc (ξ t) (ξ' t), ∀ x' y, |x' - x| < ρ → |y| < ρ →
      (ε (a t) (x', y) ∈ Γ ↔ y = 0))
    (hord : ∀ t t', a t = a t' → (ξ t < ξ t' ↔ ξ' t < ξ' t'))
    (hedge : ∀ t t', a t ≠ a t' → ∀ x ∈ Set.uIcc (ξ t) (ξ' t), ∀ x' ∈ Set.uIcc (ξ t') (ξ' t'),
      ε (a t) (x, 0) ≠ ε (a t') (x', 0)) :
    ∃ c₀ > 0, ∀ c, 0 < c → c ≤ c₀ → ∃ d > 0, ∃ K' : ℝ → F,
      IsCoreSystem I (fun _ : Fin 1 => K') ∧
      coreSpan o R A (fun (_ : Fin 1) r => (K' r, (0 : ℝ))) =
        coreSpan o R A (fun (_ : Fin 1) r => (K r, (0 : ℝ))) ∧
      (∀ r, K' r ∈ Γ ↔ ∃ t, ∃ m : ℤ, r = s t + m) ∧
      ∀ t r, |r - s t| ≤ d →
        K' r = ε (a t) (ξ' t, sg t * c * Real.sin (2 * Real.pi * (r - s t))) := by
  have hπ := Real.pi_pos
  -- lifts of the curve which are smooth on the whole line
  have hglob : ∀ t, ∃ w : ℝ → ℝ × ℝ, ContDiff ℝ ∞ w ∧
      (∀ᶠ r in 𝓝 (s t), K r = ε (a t) (w r)) ∧ w (s t) = (ξ t, 0) ∧
      0 < sg t * deriv (fun r => (w r).2) (s t) := fun t => by
    obtain ⟨w₀, -, hw₀K, hw₀0, hw₀d⟩ := hlift t
    have h0 : K (s t) = ε (a t) (ξ t, 0) := by
      rw [← hw₀0]
      exact hw₀K.self_of_nhds
    obtain ⟨w, hw, hw0, hwK⟩ := exists_contDiff_lift (hε (a t)) (hK.1 0) h0
    refine ⟨w, hw, hwK, hw0, ?_⟩
    have hev : (fun r => (w r).2) =ᶠ[𝓝 (s t)] fun r => (w₀ r).2 := by
      filter_upwards [hwK, hw₀K] with r h1 h2
      have h3 : w r = w₀ r := (hε (a t)).1 (h1.symm.trans h2)
      show (w r).2 = (w₀ r).2
      rw [h3]
    rw [hev.deriv_eq]
    exact hw₀d
  choose w hw hwK hw0 hwd using hglob
  -- the bound of the amplitudes
  obtain ⟨c₀, hc₀, hc₀w⟩ :
      ∃ c₀ > 0, ∀ t, 2 * Real.pi * c₀ < sg t * deriv (fun r => (w t r).2) (s t) := by
    rcases isEmpty_or_nonempty (Fin l) with h | h
    · exact ⟨1, one_pos, fun t => (IsEmpty.false t).elim⟩
    · obtain ⟨t₀, ht₀⟩ := Finite.exists_min fun t => sg t * deriv (fun r => (w t r).2) (s t)
      have h0 := hwd t₀
      refine ⟨sg t₀ * deriv (fun r => (w t₀ r).2) (s t₀) / (4 * Real.pi), by positivity,
        fun t => ?_⟩
      have h1 : sg t₀ * deriv (fun r => (w t₀ r).2) (s t₀) ≤
          sg t * deriv (fun r => (w t r).2) (s t) := ht₀ t
      have h2 : 2 * Real.pi * (sg t₀ * deriv (fun r => (w t₀ r).2) (s t₀) / (4 * Real.pi)) =
          sg t₀ * deriv (fun r => (w t₀ r).2) (s t₀) / 2 := by
        field_simp
        ring
      rw [h2]
      linarith
  refine ⟨c₀, hc₀, fun c hc hcc₀ => ?_⟩
  obtain ⟨d, hd, K', hK', hspan, hΓ, hform⟩ := exists_normal_form_of_lifts o R A ε hε Γ hK s a
    ξ ξ' sg hsg hcross hsinj hw hwK hw0 hc
    (fun t => lt_of_le_of_lt (mul_le_mul_of_nonneg_left hcc₀ (by positivity)) (hc₀w t))
    haxis hord hedge
  exact ⟨d, hd, K', hK', hspan, fun r => (hΓ r).trans (hcross r), hform⟩

end Skein.Fibred
