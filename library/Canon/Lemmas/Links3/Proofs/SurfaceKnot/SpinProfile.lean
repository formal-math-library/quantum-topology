import Canon.Lemmas.SurfaceKnot.TwistSpun.ProfileExists
import Canon.Lemmas.SurfaceKnot.TwistSpun.Spin
import Canon.Lemmas.Tangle.CollaredCurves
import Canon.Lemmas.Diagram.CornerChart
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Profiles and arcs for twist spinning

`SurfaceKnot.TwistSpun.IsSpinProfile` is the condition on a curve that the proofs spin.  Officially
one spins a `SurfaceKnot.TwistSpinArc`, an arc that comes with the closing arc below the plane and
lies in the plane `y = 0` outside the ball.  The profiles with the last property, run in the
official direction, are exactly the official arcs whose height is the sine of the parameter near
both ends, and every official arc is one of these in another parameter.  The surface that the
proofs make from a profile is the official `2`-twist spin.

## Main results

* `isSpinProfile_iff`: which profiles are official arcs.
* `exists_isSpinProfile_comp`: every official arc has a parameter in which it is a profile.
* `isTwistSpin_spunKnot`: the spun surfaces agree.
-/

open Real Set Filter Metric
open scoped Manifold ContDiff Topology
open SurfaceKnot SurfaceKnot.TwistSpun
open TangleB.Curve (smoothStep smoothStep_of_le smoothStep_of_ge smoothStep_contDiff
  smoothStep_lt_half half_lt_smoothStep smoothStep_hasDerivAt_half)

namespace Published3.Links.SpinProfile

variable {γ : ℝ → EuclideanSpace ℝ (Fin 3)}

/-- The arc below the plane that leads from one end of a profile back to the other. -/
noncomputable def closingArc (a b t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[b + (a - b) * smoothStep ((t - π) / π), 0, sin t]

/-- The closing arc is smooth. -/
theorem contDiff_closingArc (a b : ℝ) : ContDiff ℝ ∞ (closingArc a b) := by
  have h : ContDiff ℝ ∞ fun t => smoothStep ((t - π) / π) :=
    smoothStep_contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact contDiff_const.add (contDiff_const.mul h)
  · exact contDiff_const
  · exact contDiff_sin

/-- The closing arc starts vertically. -/
theorem closingArc_of_le {a b t : ℝ} (h : t ≤ 4 * π / 3) : closingArc a b t = !₂[b, 0, sin t] := by
  rw [closingArc, smoothStep_of_le (by rw [div_le_iff₀ pi_pos]; linarith), mul_zero, add_zero]

/-- The closing arc ends vertically. -/
theorem closingArc_of_ge {a b t : ℝ} (h : 5 * π / 3 ≤ t) : closingArc a b t = !₂[a, 0, sin t] := by
  rw [closingArc, smoothStep_of_ge (by rw [le_div_iff₀ pi_pos]; linarith), mul_one,
    add_sub_cancel]

/-- The closing arc is regular. -/
theorem deriv_closingArc_ne_zero {a b t : ℝ} (hab : a ≠ b) (ht : t ∈ Ioo π (2 * π)) :
    deriv (closingArc a b) t ≠ 0 := fun h => by
  have hd (i : Fin 3) : HasDerivAt (fun s => closingArc a b s i) 0 t := by
    have := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t
      ((contDiff_closingArc a b).differentiable (by simp) t).hasDerivAt
    rwa [h, map_zero] at this
  have hc : cos t = 0 := (hasDerivAt_sin t).unique (hd 2)
  obtain rfl : t = 3 * π / 2 := by
    obtain ⟨k, rfl⟩ := cos_eq_zero_iff.1 hc
    have h1 : (0 : ℝ) < k := by nlinarith [ht.1, pi_pos]
    have h2 : (k : ℝ) < 2 := by nlinarith [ht.2, pi_pos]
    obtain rfl : k = 1 := by
      have h1' : (0 : ℤ) < k := by exact_mod_cast h1
      have h2' : k < (2 : ℤ) := by exact_mod_cast h2
      omega
    push_cast
    ring
  have hs : HasDerivAt (fun s => smoothStep ((s - π) / π)) (6 * (1 / π)) (3 * π / 2) :=
    HasDerivAt.comp (h₂ := smoothStep) (3 * π / 2)
      (by
        rw [show (3 * π / 2 - π) / π = 1 / 2 by field_simp; ring]
        exact smoothStep_hasDerivAt_half)
      (((hasDerivAt_id' _).sub_const _).div_const _)
  have h0 := ((hs.const_mul (a - b)).const_add b).unique (hd 0)
  have : a - b ≠ 0 := sub_ne_zero.2 hab
  have := pi_pos.ne'
  simp_all

/-- The closing arc does not meet itself. -/
theorem injOn_closingArc {a b : ℝ} (hab : a ≠ b) : InjOn (closingArc a b) (Ioo π (2 * π)) := by
  intro s hs t ht e
  have hx := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) e
  have hz := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) e
  simp only [closingArc] at hx hz
  obtain ⟨k, hk | hk⟩ := sin_eq_sin_iff.1 (show sin s = sin t from hz)
  · have h1 : (-1 : ℝ) < k := by nlinarith [hs.1, hs.2, ht.1, ht.2, pi_pos]
    have h2 : (k : ℝ) < 1 := by nlinarith [hs.1, hs.2, ht.1, ht.2, pi_pos]
    obtain rfl : k = 0 := by
      have h1' : (-1 : ℤ) < k := by exact_mod_cast h1
      have h2' : k < (1 : ℤ) := by exact_mod_cast h2
      omega
    simpa using hk.symm
  · have h1 : (0 : ℝ) < k := by nlinarith [hs.1, hs.2, ht.1, ht.2, pi_pos]
    have h2 : (k : ℝ) < 2 := by nlinarith [hs.1, hs.2, ht.1, ht.2, pi_pos]
    obtain rfl : k = 1 := by
      have h1' : (0 : ℤ) < k := by exact_mod_cast h1
      have h2' : k < (2 : ℤ) := by exact_mod_cast h2
      omega
    have hu : (t - π) / π = 1 - (s - π) / π := by
      rw [hk]
      field_simp
      push_cast
      ring
    have hst : smoothStep ((s - π) / π) = smoothStep (1 - (s - π) / π) :=
      hu ▸ mul_left_cancel₀ (sub_ne_zero.2 hab) (add_left_cancel hx)
    rcases lt_trichotomy ((s - π) / π) (1 / 2) with h | h | h
    · linarith [smoothStep_lt_half h,
        half_lt_smoothStep (show 1 / 2 < 1 - (s - π) / π by linarith)]
    · have h' : (t - π) / π = (s - π) / π := by rw [hu, h]; norm_num
      exact (sub_left_injective ((div_left_inj' pi_pos.ne').1 h')).symm
    · linarith [half_lt_smoothStep h,
        smoothStep_lt_half (show 1 - (s - π) / π < 1 / 2 by linarith)]

/-- At a pole of the ball a profile is on the axis at distance one from the centre. -/
theorem apply_pole (h : IsSpinProfile γ) {e : ℝ} (he : e ∈ ({π / 3, 2 * π / 3} : Set ℝ)) :
    γ e = !₂[γ e 0, 0, 2] ∧ |γ e 0| = 1 := by
  have hπ := pi_pos
  obtain ⟨h1, h2⟩ := (h.axial e he).self_of_nhds
  have hγ : γ e = !₂[γ e 0, 0, 2] := by
    ext i
    fin_cases i <;> simp [h1, h2]
  have hn : ‖γ e - twistCentre‖ = |γ e 0| := by
    rw [hγ, twistCentre, EuclideanSpace.norm_eq, ← sqrt_sq_eq_abs]
    simp [Fin.sum_univ_three]
  have hout : ¬ γ e ∈ ball twistCentre 1 := fun hb => by
    have := (h.mem_ball_iff e (by rcases he with rfl | rfl <;> constructor <;> linarith)).1 hb
    rcases he with rfl | rfl
    exacts [lt_irrefl _ this.1, lt_irrefl _ this.2]
  rw [mem_ball_iff_norm, hn, not_lt] at hout
  refine ⟨hγ, le_antisymm ?_ hout⟩
  have hcl : e ∈ closure (Ioo (π / 3) (2 * π / 3)) := by
    rw [closure_Ioo (by linarith)]
    rcases he with rfl | rfl <;> constructor <;> linarith
  have : γ e ∈ closedBall twistCentre 1 := closure_ball_subset_closedBall
    (map_mem_closure h.contDiff.continuous hcl fun v hv => (h.mem_ball_iff v
      ⟨by linarith [hv.1], by linarith [hv.2]⟩).2 hv)
  rwa [mem_closedBall_iff_norm, hn] at this

/-- A profile that lies in the plane `y = 0` outside the ball and starts on its left side is an
official arc. -/
theorem exists_twistSpinArc (h : IsSpinProfile γ)
    (hpl : ∀ v ∈ Icc 0 π \ Ioo (π / 3) (2 * π / 3), γ v 1 = 0) (hneg : γ (π / 3) 0 < 0) :
    ∃ c : TwistSpinArc, ∀ᶠ v in 𝓝ˢ (Icc 0 π), c.knot 0 v = γ v := by
  have hπ := pi_pos
  set a := γ 0 0
  set b := γ π 0
  have hv0 : ∀ᶠ v in 𝓝 0, γ v = !₂[a, 0, sin v] := h.vertical 0 (Or.inl rfl)
  have hvπ : ∀ᶠ v in 𝓝 π, γ v = !₂[b, 0, sin v] := h.vertical π (Or.inr rfl)
  have hab : a ≠ b := fun hab => hπ.ne (h.injOn ⟨le_rfl, hπ.le⟩ ⟨hπ.le, le_rfl⟩ (by
    rw [hv0.self_of_nhds, hvπ.self_of_nhds, hab, sin_zero, sin_pi]))
  -- one period of the closed curve
  set F : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => if t ≤ π then γ t else closingArc a b t
  have hFl : ∀ t ≤ π, F t = γ t := fun t ht => if_pos ht
  have hFr : ∀ t, π < t → F t = closingArc a b t := fun t ht => if_neg ht.not_ge
  have eπ : F =ᶠ[𝓝 π] γ := by
    filter_upwards [hvπ, Iio_mem_nhds (show π < 4 * π / 3 by linarith)] with t ht ht'
    rcases le_or_gt t π with h' | h'
    · exact hFl t h'
    · rw [hFr t h', closingArc_of_le (le_of_lt ht'), ht]
  have el : ∀ t ≤ π, F =ᶠ[𝓝 t] γ := fun t ht => by
    rcases ht.eq_or_lt with rfl | ht
    · exact eπ
    · filter_upwards [Iio_mem_nhds ht] with s hs using hFl s (le_of_lt hs)
  have er : ∀ t, π < t → F =ᶠ[𝓝 t] closingArc a b := fun t ht => by
    filter_upwards [Ioi_mem_nhds ht] with s hs using hFr s hs
  have hF : ContDiff ℝ ∞ F := contDiff_iff_contDiffAt.2 fun t => by
    rcases le_or_gt t π with ht | ht
    · exact h.contDiff.contDiffAt.congr_of_eventuallyEq (el t ht)
    · exact (contDiff_closingArc a b).contDiffAt.congr_of_eventuallyEq (er t ht)
  obtain ⟨ε, hε, hε0⟩ := Metric.eventually_nhds_iff.1 hv0
  have hmin : 0 < min ε (π / 3) := lt_min hε (by linarith)
  obtain ⟨η, hη, hηε, hηπ⟩ : ∃ η > 0, η < ε ∧ η < π / 3 :=
    ⟨min ε (π / 3) / 2, half_pos hmin, by linarith [min_le_left ε (π / 3)],
      by linarith [min_le_right ε (π / 3)]⟩
  obtain ⟨C, hC, hper, hCF⟩ := Function.exists_contDiff_periodic_eqOn hF (T := 2 * π) hη
    (by linarith) fun t ht => by
      have h1 := abs_le.1 ht
      rw [hFr _ (by linarith), closingArc_of_ge (by linarith), hFl _ (by linarith),
        hε0 (by rw [Real.dist_eq, sub_zero]; linarith), sin_add_two_pi]
  have hCe : ∀ t ∈ Icc 0 (2 * π), C =ᶠ[𝓝 t] F := fun t ht => by
    filter_upwards [Icc_mem_nhds (show -η < t by linarith [ht.1])
      (show t < 2 * π + η by linarith [ht.2])] with s hs using hCF s hs
  have hCl : ∀ t ∈ Icc 0 π, C =ᶠ[𝓝 t] γ := fun t ht =>
    (hCe t ⟨ht.1, by linarith [ht.2]⟩).trans (el t ht.2)
  have hCr : ∀ t ∈ Ioo π (2 * π), C =ᶠ[𝓝 t] closingArc a b := fun t ht =>
    (hCe t ⟨by linarith [ht.1], ht.2.le⟩).trans (er t ht.1)
  have hcase : ∀ t ∈ Ico 0 (2 * π), t ∈ Icc 0 π ∨ t ∈ Ioo π (2 * π) := fun t ht =>
    (le_or_gt t π).imp (fun h => ⟨ht.1, h⟩) fun h => ⟨h, ht.2⟩
  have hmod : ∀ t, ∃ k : ℤ, t - k * (2 * π) ∈ Ico 0 (2 * π) ∧
      ∀ s, C (s - k * (2 * π)) = C s := fun t => by
    refine ⟨toIcoDiv two_pi_pos 0 t, ?_, fun s => hper.sub_int_mul_eq _⟩
    have := toIcoMod_mem_Ico two_pi_pos 0 t
    rwa [zero_add, toIcoMod, zsmul_eq_mul] at this
  have hnn : ∀ t ∈ Icc 0 π, 0 ≤ γ t 2 := fun t ht => by
    rcases ht.1.eq_or_lt with rfl | h0
    · simp [hv0.self_of_nhds]
    rcases ht.2.eq_or_lt with rfl | h1
    · simp [hvπ.self_of_nhds]
    exact (h.pos t ⟨h0, h1⟩).le
  have hsin : ∀ t ∈ Ioo π (2 * π), sin t < 0 := fun t ht => by
    rw [← sin_sub_two_pi]
    exact sin_neg_of_neg_of_neg_pi_lt (by linarith [ht.2]) (by linarith [ht.1])
  have hinj : InjOn C (Ico 0 (2 * π)) := fun s hs t ht e => by
    rcases hcase s hs with hs | hs <;> rcases hcase t ht with ht | ht
    · rw [(hCl s hs).self_of_nhds, (hCl t ht).self_of_nhds] at e
      exact h.injOn hs ht e
    · rw [(hCl s hs).self_of_nhds, (hCr t ht).self_of_nhds] at e
      have := hnn s hs
      rw [e] at this
      exact absurd (hsin t ht) this.not_gt
    · rw [(hCr s hs).self_of_nhds, (hCl t ht).self_of_nhds] at e
      have := hnn t ht
      rw [← e] at this
      exact absurd (hsin s hs) this.not_gt
    · rw [(hCr s hs).self_of_nhds, (hCr t ht).self_of_nhds] at e
      exact injOn_closingArc hab hs ht e
  let K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 :=
    Knot.Link.ofContDiff (fun _ => C) (fun _ => hC) (fun _ => hper)
      (fun _ t => by
        obtain ⟨k, hk, hCk⟩ := hmod t
        have hd : deriv C t = deriv C (t - k * (2 * π)) := by
          rw [← deriv_comp_sub_const, funext hCk]
        rw [hd]
        rcases hcase _ hk with hk | hk
        · rw [(hCl _ hk).deriv_eq]
          exact h.deriv_ne_zero _ hk
        · rw [(hCr _ hk).deriv_eq]
          exact deriv_closingArc_ne_zero hab hk)
      fun i j s t e => ⟨Subsingleton.elim i j, by
        obtain ⟨k, hk, hCk⟩ := hmod s
        obtain ⟨l, hl, hCl⟩ := hmod t
        have := hinj hk hl (by rw [hCk, hCl]; exact e)
        exact ⟨k - l, by push_cast; linarith⟩⟩
  have hK : ∀ t ∈ Icc 0 π, ∀ᶠ s in 𝓝 t, K 0 s = γ s := hCl
  have hKr : ∀ t ∈ Ioo π (2 * π), K 0 t = closingArc a b t := fun t ht => (hCr t ht).self_of_nhds
  have hend : ∀ e ∈ ({0, π} : Set ℝ), e ∈ Icc 0 π := by
    rintro e (rfl | rfl)
    exacts [⟨le_rfl, hπ.le⟩, ⟨hπ.le, le_rfl⟩]
  have hpole : ∀ e ∈ ({π / 3, 2 * π / 3} : Set ℝ), e ∈ Icc 0 π := by
    rintro e (rfl | rfl) <;> constructor <;> linarith
  obtain ⟨p1, p2⟩ := apply_pole h (e := π / 3) (Or.inl rfl)
  obtain ⟨q1, q2⟩ := apply_pole h (e := 2 * π / 3) (Or.inr rfl)
  have p3 : γ (π / 3) 0 = -1 := by
    rcases abs_eq_abs.1 (p2.trans abs_one.symm) with h | h
    exacts [by linarith, h]
  have q3 : γ (2 * π / 3) 0 = 1 := by
    refine (abs_eq_abs.1 (q2.trans abs_one.symm)).resolve_right fun h' => ?_
    have := h.injOn (hpole _ (Or.inl rfl)) (hpole _ (Or.inr rfl)) (by rw [p1, q1, p3, h'])
    linarith
  refine ⟨⟨K, fun t ht => ?_, fun t ht => ?_, fun e he => ?_, fun t ht => ?_, fun t ht => ?_,
    fun t ht => ?_, ?_, ?_, fun e he => ?_⟩, eventually_nhdsSet_iff_forall.2 hK⟩
  · rw [(hK t (Ioo_subset_Icc_self ht)).self_of_nhds]
    exact h.pos t ht
  · rw [hKr t ht]
    exact hsin t ht
  · filter_upwards [hK e (hend e he), h.vertical e he] with t h1 h2
    rw [h1, (hK e (hend e he)).self_of_nhds, h2]
    rfl
  · have ht' : t ∈ Icc 0 π := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [(hK t ht').self_of_nhds]
    exact (h.mem_ball_iff t ht').2 ht
  · rw [(hK t ht.1).self_of_nhds]
    exact fun hb => ht.2 ((h.mem_ball_iff t ht.1).1 hb)
  · rcases ht.1.2.eq_or_lt with rfl | h2
    · rw [← zero_add (2 * π), K.periodic, (hK 0 (hend 0 (Or.inl rfl))).self_of_nhds,
        hv0.self_of_nhds]
      rfl
    rcases hcase t ⟨ht.1.1, h2⟩ with h1 | h1
    · rw [(hK t h1).self_of_nhds]
      exact hpl t ⟨h1, ht.2⟩
    · rw [hKr t h1]
      rfl
  · rw [(hK _ (hpole _ (Or.inl rfl))).self_of_nhds, p1, p3]
  · rw [(hK _ (hpole _ (Or.inr rfl))).self_of_nhds, q1, q3]
  · filter_upwards [hK e (hpole e he), h.axial e he] with t h1 h2
    rwa [h1]

/-- An official arc is a profile in every parameter that keeps the ends and the poles and in which
its height near the ends is the sine of the parameter. -/
theorem isSpinProfile_comp (c : TwistSpinArc) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hd : ∀ t, 0 < deriv φ t) (hfix : ∀ e ∈ ({0, π / 3, 2 * π / 3, π} : Set ℝ), φ e = e)
    (hz : ∀ e ∈ ({0, π} : Set ℝ), ∀ᶠ v in 𝓝 e, c.knot 0 (φ v) 2 = sin v) :
    IsSpinProfile fun v => c.knot 0 (φ v) := by
  have hπ := pi_pos
  have hm : StrictMono φ := strictMono_of_deriv_pos hd
  have h0 : φ 0 = 0 := hfix 0 (by simp)
  have h1 : φ (π / 3) = π / 3 := hfix _ (by simp)
  have h2 : φ (2 * π / 3) = 2 * π / 3 := hfix _ (by simp)
  have h3 : φ π = π := hfix π (by simp)
  have hI : ∀ {v}, v ∈ Icc 0 π → φ v ∈ Icc 0 π := fun hv =>
    ⟨h0 ▸ hm.monotone hv.1, h3 ▸ hm.monotone hv.2⟩
  have hW : ∀ v, v ∈ Ioo (π / 3) (2 * π / 3) ↔ φ v ∈ Ioo (π / 3) (2 * π / 3) := fun v => by
    rw [mem_Ioo, mem_Ioo, ← hm.lt_iff_lt, h1, ← hm.lt_iff_lt (b := 2 * π / 3), h2]
  have ht : ∀ e ∈ ({0, π / 3, 2 * π / 3, π} : Set ℝ), Tendsto φ (𝓝 e) (𝓝 e) := fun e he => by
    simpa only [hfix e he] using hφ.continuous.tendsto e
  refine ⟨(c.knot.contDiff 0).comp hφ, fun v _ => ?_, fun v hv w hw e => ?_, fun e he => ?_,
    fun v hv => ?_, fun v hv => ?_, fun e he => ?_⟩
  · have := ((c.knot.contDiff 0).differentiable (by simp) (φ v)).hasDerivAt.scomp v
      (hφ.differentiable (by simp) v).hasDerivAt
    rw [show (fun v => c.knot 0 (φ v)) = c.knot 0 ∘ φ from rfl, this.deriv]
    exact smul_ne_zero (hd v).ne' (deriv_knot_ne_zero c _)
  · obtain ⟨-, k, hk⟩ := c.knot.injective' 0 0 (φ v) (φ w) e
    have h1 : (-1 : ℝ) < k := by nlinarith [(hI hv).1, (hI hw).2]
    have h2 : (k : ℝ) < 1 := by nlinarith [(hI hv).2, (hI hw).1]
    obtain rfl : k = 0 := by
      have h1' : (-1 : ℤ) < k := by exact_mod_cast h1
      have h2' : k < (1 : ℤ) := by exact_mod_cast h2
      omega
    exact hm.injective (by simpa [sub_eq_zero] using hk)
  · have he' : e ∈ ({0, π / 3, 2 * π / 3, π} : Set ℝ) := by
      rcases he with rfl | rfl <;> simp
    simp only [hfix e he']
    filter_upwards [hz e he, (ht e he').eventually (c.vertical e he),
      (ht e he').eventually (eventually_planar c he)] with v e1 e2 e3
    ext i
    fin_cases i
    exacts [e2, e3, e1]
  · exact c.arc_pos _ ⟨h0 ▸ hm hv.1, h3 ▸ hm hv.2⟩
  · rw [hW]
    exact ⟨fun hb => by_contra fun hw => c.not_mem_ball _ ⟨hI hv, hw⟩ hb, c.mem_ball _⟩
  · exact (ht e (by rcases he with rfl | rfl <;> simp)).eventually (c.axial e he)

/-- Being a profile depends on the curve near `[0, π]` only. -/
theorem isSpinProfile_congr {γ' : ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsSpinProfile γ)
    (hγ' : ContDiff ℝ ∞ γ') (he : ∀ᶠ v in 𝓝ˢ (Icc 0 π), γ v = γ' v) : IsSpinProfile γ' := by
  have hπ := pi_pos
  have he' : ∀ v ∈ Icc 0 π, γ =ᶠ[𝓝 v] γ' := eventually_nhdsSet_iff_forall.1 he
  have hv : ∀ v ∈ Icc 0 π, γ v = γ' v := fun v hv => (he' v hv).self_of_nhds
  have hend : ∀ e ∈ ({0, π} : Set ℝ), e ∈ Icc 0 π := by
    rintro e (rfl | rfl)
    exacts [⟨le_rfl, hπ.le⟩, ⟨hπ.le, le_rfl⟩]
  have hpole : ∀ e ∈ ({π / 3, 2 * π / 3} : Set ℝ), e ∈ Icc 0 π := by
    rintro e (rfl | rfl) <;> constructor <;> linarith
  refine ⟨hγ', fun v hv => (he' v hv).deriv_eq ▸ h.deriv_ne_zero v hv, h.injOn.congr hv,
    fun e he => ?_, fun v hv' => hv v (Ioo_subset_Icc_self hv') ▸ h.pos v hv',
    fun v hv' => hv v hv' ▸ h.mem_ball_iff v hv', fun e he => ?_⟩
  · filter_upwards [h.vertical e he, he' e (hend e he)] with v h1 h2
    rw [← h2, h1, hv e (hend e he)]
  · filter_upwards [h.axial e he, he' e (hpole e he)] with v h1 h2
    rwa [← h2]

/-- **Which profiles are official arcs.**  A smooth curve is a profile that lies in the plane
`y = 0` outside the ball and enters the ball on its left side exactly when it runs along an official
arc whose height near both ends is the sine of the parameter. -/
theorem isSpinProfile_iff (hγ : ContDiff ℝ ∞ γ) :
    (IsSpinProfile γ ∧ (∀ v ∈ Icc 0 π \ Ioo (π / 3) (2 * π / 3), γ v 1 = 0) ∧ γ (π / 3) 0 < 0) ↔
      ∃ c : TwistSpinArc, (∀ᶠ v in 𝓝ˢ (Icc 0 π), c.knot 0 v = γ v) ∧
        ∀ e ∈ ({0, π} : Set ℝ), ∀ᶠ v in 𝓝 e, c.knot 0 v 2 = sin v := by
  have hπ := pi_pos
  have hend : ∀ e ∈ ({0, π} : Set ℝ), e ∈ Icc 0 π := by
    rintro e (rfl | rfl)
    exacts [⟨le_rfl, hπ.le⟩, ⟨hπ.le, le_rfl⟩]
  constructor
  · rintro ⟨h, hpl, hneg⟩
    obtain ⟨c, hc⟩ := exists_twistSpinArc h hpl hneg
    refine ⟨c, hc, fun e he => ?_⟩
    filter_upwards [eventually_nhdsSet_iff_forall.1 hc e (hend e he), h.vertical e he]
      with v h1 h2
    rw [h1, h2]
    rfl
  · rintro ⟨c, hc, hz⟩
    have hv : ∀ v ∈ Icc 0 π, c.knot 0 v = γ v := fun v hv =>
      (eventually_nhdsSet_iff_forall.1 hc v hv).self_of_nhds
    refine ⟨isSpinProfile_congr (isSpinProfile_comp c contDiff_id (by simp) (by simp) hz) hγ hc,
      fun v h => ?_, ?_⟩
    · rw [← hv v h.1]
      exact c.planar v ⟨⟨h.1.1, by linarith [h.1.2]⟩, h.2⟩
    · rw [← hv _ ⟨by linarith, by linarith⟩, c.pole_neg]
      simp

/-- Two increasing changes of parameter that agree near a point can be glued there. -/
theorem exists_glued_param {f g : ℝ → ℝ} {a : ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hf' : ∀ t, 0 < deriv f t) (hg' : ∀ t, 0 < deriv g t) (he : f =ᶠ[𝓝 a] g) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t, 0 < deriv φ t) ∧ (∀ t ≤ a, φ =ᶠ[𝓝 t] f) ∧
      ∀ t, a ≤ t → φ =ᶠ[𝓝 t] g := by
  let φ : ℝ → ℝ := fun t => if t ≤ a then f t else g t
  have hl : ∀ t ≤ a, φ t = f t := fun t ht => if_pos ht
  have hr : ∀ t, a < t → φ t = g t := fun t ht => if_neg ht.not_ge
  have el : ∀ t ≤ a, φ =ᶠ[𝓝 t] f := fun t ht => by
    rcases ht.eq_or_lt with rfl | ht
    · filter_upwards [he] with s hs
      rcases le_or_gt s t with h | h
      exacts [hl s h, (hr s h).trans hs.symm]
    · filter_upwards [Iio_mem_nhds ht] with s hs using hl s (le_of_lt hs)
  have er : ∀ t, a ≤ t → φ =ᶠ[𝓝 t] g := fun t ht => by
    rcases ht.eq_or_lt with rfl | ht
    · exact (el a le_rfl).trans he
    · filter_upwards [Ioi_mem_nhds ht] with s hs using hr s hs
  refine ⟨φ, contDiff_iff_contDiffAt.2 fun t => ?_, fun t => ?_, el, er⟩
  · rcases le_total t a with ht | ht
    exacts [hf.contDiffAt.congr_of_eventuallyEq (el t ht),
      hg.contDiffAt.congr_of_eventuallyEq (er t ht)]
  · rcases le_total t a with ht | ht
    exacts [(el t ht).deriv_eq ▸ hf' t, (er t ht).deriv_eq ▸ hg' t]

/-- **Every official arc is a profile** in a suitable parameter. -/
theorem exists_isSpinProfile_comp (c : TwistSpinArc) : ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧
    (∀ t, 0 < deriv φ t) ∧ (∀ e ∈ ({0, π / 3, 2 * π / 3, π} : Set ℝ), φ e = e) ∧
      IsSpinProfile fun v => c.knot 0 (φ v) := by
  have hπ := pi_pos
  have hz := contDiff_euclidean.1 (c.knot.contDiff 0) 2
  obtain ⟨z0, dz0, zπ, dzπ⟩ := knot_vertical c
  obtain ⟨ψ₀, hψ₀, e₀, d₀, g₀⟩ := exists_germ (e := 0) hz dz0 contDiff_sin (by simp) (by simp [z0])
  obtain ⟨ψ₁, hψ₁, e₁, d₁, g₁⟩ := exists_germ (e := π) hz.neg (by rw [deriv.fun_neg]; linarith)
    contDiff_sin.neg (by rw [deriv.fun_neg]; simp) (by simp [zπ])
  have hid : ∀ t, 0 < deriv (id : ℝ → ℝ) t := by simp
  obtain ⟨φL, hL, dL, L₀, L₁⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_between
    (show (0 : ℝ) < π / 3 by linarith) (.of_forall fun _ => hψ₀.contDiffAt)
    (.of_forall fun _ => contDiffAt_id) (by simpa [e₀] using hπ) d₀ (hid _)
  obtain ⟨φR, hR, dR, R₀, R₁⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_between
    (show 2 * π / 3 < π by linarith) (.of_forall fun _ => contDiffAt_id)
    (.of_forall fun _ => hψ₁.contDiffAt) (by simp only [id, e₁]; linarith) (hid _) d₁
  obtain ⟨χ, hχ, dχ, χl, χr⟩ := exists_glued_param hL contDiff_id dL hid L₁
  obtain ⟨φ, hφ, dφ, φl, φr⟩ := exists_glued_param (a := 2 * π / 3) hχ hR dχ dR
    ((χr _ (by linarith)).trans R₀.symm)
  have h₀ : φ =ᶠ[𝓝 0] ψ₀ := ((φl 0 (by linarith)).trans (χl 0 (by linarith))).trans L₀
  have h₁ : φ =ᶠ[𝓝 π] ψ₁ := (φr π (by linarith)).trans R₁
  have hfix : ∀ e ∈ ({0, π / 3, 2 * π / 3, π} : Set ℝ), φ e = e := by
    rintro e (rfl | rfl | rfl | rfl)
    exacts [h₀.eq_of_nhds.trans e₀,
      (φl _ (by linarith)).eq_of_nhds.trans (χr _ le_rfl).eq_of_nhds,
      (φl _ le_rfl).eq_of_nhds.trans (χr _ (by linarith)).eq_of_nhds, h₁.eq_of_nhds.trans e₁]
  refine ⟨φ, hφ, dφ, hfix, isSpinProfile_comp c hφ dφ hfix ?_⟩
  rintro e (rfl | rfl)
  · filter_upwards [h₀, g₀] with v h h'
    rw [h, h']
  · filter_upwards [h₁, g₁] with v h h'
    rw [h]
    exact neg_inj.1 h'

/-- **The spun surfaces agree.**  The surface-knot made from a profile is the official `2`-twist
spin of the arc along which the profile runs. -/
theorem isTwistSpin_spunKnot (h : IsSpinProfile γ)
    (o : Manifold.Orientation (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    {c : TwistSpinArc} (hc : ∀ v ∈ Icc 0 π, c.knot 0 v = γ v) :
    IsTwistSpin 2 c (h.spunKnot o) := by
  refine h.range_spun.trans (image_congr ?_)
  rintro ⟨θ, v⟩ ⟨-, hv⟩
  simp [spunPoint, hc v hv]

end Published3.Links.SpinProfile
