import Canon.Other.Proofs.Lemmas.Analysis.PeriodicGluing
import Canon.Other.Proofs.Lemmas.Knot.LinkIsotopyExtension
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FennRourke.CrossingModel

/-!
# A closed curve through the cylinder of a twist

A closed curve that meets a cylinder about the disc of a full twist in two straight crossing
strands is carried by the twist to a curve isotopic to the one in which the two strands pass each
other on the opposite sides.

## Main definitions

* `Canon.CrossingModel.IsThrough`: such a curve.
* `Canon.CrossingModel.family`: the curves from the twisted one to the switched one.

## Main results

* `Canon.CrossingModel.IsThrough.exists_isotopy`
-/

noncomputable section

open Real Set Filter Function
open scoped ContDiff Topology

namespace Canon.CrossingModel

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- A cut-off that is one up to the distance one and vanishes from `3 / 2` on. -/
def nearCut (z : ℝ) : ℝ := smoothTransition ((9 / 4 - z ^ 2) / (5 / 4))

/-- The cut-off and a bounded extension of the coordinate, about `t₀` at the scale `c / 16`. -/
def windowCoord (t₀ c t : ℝ) : ℝ × ℝ :=
  periodicContinuation one_pos
    (fun r => (nearCut (16 * (r - 1 / 2) / c),
      16 * (r - 1 / 2) / c * nearCut (2 / 3 * (16 * (r - 1 / 2) / c)))) (t - t₀ + 1 / 2)

/-- A change supported in a window about `t₀`, repeated periodically. -/
def windowOffset (t₀ c : ℝ) (δ : ℝ → E) (t : ℝ) : E :=
  (windowCoord t₀ c t).1 • δ (windowCoord t₀ c t).2

lemma nearCut_of_le {z : ℝ} (hz : |z| ≤ 1) : nearCut z = 1 :=
  smoothTransition.one_of_one_le (by nlinarith [sq_abs z, abs_nonneg z])

lemma nearCut_of_ge {z : ℝ} (hz : 3 / 2 ≤ |z|) : nearCut z = 0 :=
  smoothTransition.zero_of_nonpos (by nlinarith [sq_abs z, abs_nonneg z])

lemma contDiff_nearCut : ContDiff ℝ ∞ nearCut :=
  smoothTransition.contDiff.comp (by fun_prop)

variable {t₀ c : ℝ} {δ : ℝ → E}

lemma contDiff_windowCoord (hc : 0 < c) (hc' : c < 3) : ContDiff ℝ ∞ (windowCoord t₀ c) := by
  refine (contDiff_periodicContinuation one_pos ?_ ?_).comp
    ((contDiff_id.sub contDiff_const).add contDiff_const)
  · have hz : ContDiff ℝ ∞ fun r : ℝ => 16 * (r - 1 / 2) / c := by fun_prop
    exact (contDiff_nearCut.comp hz).prodMk
      (hz.mul (contDiff_nearCut.comp (contDiff_const.mul hz)))
  · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (show (0 : ℝ) < 1 / 16 by norm_num)] with r hr
    obtain ⟨h1, h2⟩ := abs_lt.1 (by simpa using hr : |r| < 1 / 16)
    have far : ∀ x : ℝ, 7 / 16 ≤ |x| → 7 / 3 ≤ |16 * x / c| := fun x hx => by
      rw [abs_div, abs_mul, abs_of_pos hc, abs_of_pos (by norm_num : (0 : ℝ) < 16),
        le_div_iff₀ hc]
      nlinarith
    have fa := far (r + 1 - 1 / 2) (le_abs.2 (.inl (by linarith)))
    have fb := far (r - 1 / 2) (le_abs.2 (.inr (by linarith)))
    have h3 : ∀ y : ℝ, 7 / 3 ≤ |y| → nearCut y = 0 ∧ nearCut (2 / 3 * y) = 0 := fun y hy =>
      ⟨nearCut_of_ge (by linarith), nearCut_of_ge (by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3)]; linarith)⟩
    simp only [(h3 _ fa).1, (h3 _ fa).2, (h3 _ fb).1, (h3 _ fb).2, mul_zero]

lemma windowCoord_periodic (t : ℝ) (j : ℤ) : windowCoord t₀ c (t + j) = windowCoord t₀ c t := by
  simp only [windowCoord, show t + j - t₀ + 1 / 2 = t - t₀ + 1 / 2 + j * (1 : ℝ) by ring]
  exact (periodicContinuation_periodic one_pos _).int_mul j _

lemma windowOffset_periodic (t : ℝ) (j : ℤ) :
    windowOffset t₀ c δ (t + j) = windowOffset t₀ c δ t := by
  simp only [windowOffset, windowCoord_periodic]

/-- In its window the change is the given one. -/
lemma windowOffset_apply (hc : 0 < c) (hδ : ∀ z, 1 ≤ |z| → δ z = 0) {z : ℝ}
    (hz : |c * z / 16| < 1 / 2) (j : ℤ) : windowOffset t₀ c δ (t₀ + c * z / 16 + j) = δ z := by
  rw [windowOffset_periodic]
  obtain ⟨h1, h2⟩ := abs_lt.1 hz
  rw [windowOffset, windowCoord,
    periodicContinuation_eq one_pos _ ⟨by linarith, by linarith⟩]
  have e : 16 * (t₀ + c * z / 16 - t₀ + 1 / 2 - 1 / 2) / c = z := by field_simp; ring
  simp only [e]
  rcases le_or_gt |z| (3 / 2) with h | h
  · rw [show nearCut (2 / 3 * z) = 1 from nearCut_of_le (by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3)]; linarith), mul_one]
    rcases le_or_gt |z| 1 with h' | h'
    · rw [nearCut_of_le h', one_smul]
    · rw [hδ z h'.le, smul_zero]
  · rw [nearCut_of_ge h.le, zero_smul, hδ z (by linarith)]

/-- Outside its window the change is zero. -/
lemma windowOffset_eq_zero (hc : 0 < c) (hc' : c < 3) (hδ : ∀ z, 1 ≤ |z| → δ z = 0) {t : ℝ}
    (h : ∀ z, |z| < 1 → ∀ j : ℤ, t ≠ t₀ + c * z / 16 + j) : windowOffset t₀ c δ t = 0 := by
  set r := Int.fract (t - t₀ + 1 / 2)
  set z := 16 * (r - 1 / 2) / c
  have e : t = t₀ + c * z / 16 + ⌊t - t₀ + 1 / 2⌋ := by
    simp only [z, r, Int.fract]; field_simp; ring
  have hz : |c * z / 16| ≤ 1 / 2 := by
    rw [show c * z / 16 = r - 1 / 2 by simp only [z]; field_simp, abs_le]
    constructor <;> linarith [Int.fract_nonneg (t - t₀ + 1 / 2), Int.fract_lt_one (t - t₀ + 1 / 2)]
  have h1 : 1 ≤ |z| := not_lt.1 fun hlt => h z hlt _ e
  rcases hz.lt_or_eq with hlt | heq
  · rw [e, windowOffset_apply hc hδ hlt, hδ z h1]
  · have h32 : 3 / 2 ≤ |z| := by
      rw [abs_div, abs_mul, abs_of_pos hc, abs_of_pos (by norm_num : (0 : ℝ) < 16)] at heq
      nlinarith
    rw [windowOffset, windowCoord, periodicContinuation,
      show toIcoMod one_pos 0 (t - t₀ + 1 / 2) = r by simp [r, toIcoMod_zero_one]]
    simp only [show 16 * (r - 1 / 2) / c = z from rfl, nearCut_of_ge h32, zero_smul]

/-- The closed curve meets the cylinder of half height `3 / 2` in the two windows alone, which
run straight through it, the second upwards for `σ = 1` and downwards for `σ = -1`. -/
structure IsThrough (σ m : ℤ) (C : ℝ → E) (t₀ u₀ c : ℝ) : Prop where
  dir : σ = 1 ∨ σ = -1
  sign : m = 1 ∨ m = -1
  pos : 0 < c
  small : c < 1
  smooth : ContDiff ℝ ∞ C
  periodic : Periodic C 1
  deriv_ne_zero : ∀ t, deriv C t ≠ 0
  inj : ∀ s t, C s = C t → ∃ k : ℤ, t = s + k
  first : ∀ z, |z| ≤ 2 → C (t₀ + c * z / 16) = point m (-(straight z / 2)) z
  second : ∀ z, |z| ≤ 2 → C (u₀ + c * ((σ : ℝ) * z) / 16) = point m (straight z / 2) z
  meets : ∀ t, C t 0 ^ 2 + C t 1 ^ 2 ≤ 1 → |C t 2| ≤ 3 / 2 →
    ∃ j : ℤ, t = t₀ + c * C t 2 / 16 + j ∨ t = u₀ + c * ((σ : ℝ) * C t 2) / 16 + j

/-- The change of the first strand. -/
def shift (m : ℤ) (u z : ℝ) : E := point m ((between u z - straight z) / 2) 0

/-- The curves from the twisted curve to the switched one. -/
def family (σ m : ℤ) (C : ℝ → E) (t₀ u₀ c u t : ℝ) : E :=
  C t + windowOffset t₀ c (fun z => -shift m u z) t +
    windowOffset u₀ c (fun z => shift m u ((σ : ℝ) * z)) t

lemma shift_eq_zero (m : ℤ) (u : ℝ) {z : ℝ} (hz : 1 ≤ |z|) : shift m u z = 0 := by
  rw [shift, between_eq_straight u hz]
  ext j; fin_cases j <;> simp [point]

variable {σ m : ℤ} {C : ℝ → E} {u₀ : ℝ}

namespace IsThrough

variable (h : IsThrough σ m C t₀ u₀ c)
include h

lemma curve_add_int (t : ℝ) (j : ℤ) : C (t + j) = C t := by
  simpa using h.periodic.int_mul j t

lemma abs_window_lt {z : ℝ} (hz : |z| ≤ 2) : |c * z / 16| < 1 / 2 := by
  rw [abs_div, abs_mul, abs_of_pos h.pos, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
  nlinarith [h.small, h.pos, abs_nonneg z]

/-- The direction of the second strand keeps distances. -/
lemma abs_dir_mul (z : ℝ) : |(σ : ℝ) * z| = |z| := by
  rcases h.dir with rfl | rfl <;> simp

lemma dir_mul_self (z : ℝ) : (σ : ℝ) * ((σ : ℝ) * z) = z := by
  rcases h.dir with rfl | rfl <;> simp

lemma shift_dir_eq_zero (u : ℝ) {z : ℝ} (hz : 1 ≤ |z|) : shift m u ((σ : ℝ) * z) = 0 :=
  shift_eq_zero m u (by rwa [h.abs_dir_mul])

/-- The windows are apart. -/
lemma window_ne {z z' : ℝ} (hz : |z| ≤ 2) (hz' : |z'| ≤ 2) (j : ℤ) :
    t₀ + c * z / 16 ≠ u₀ + c * z' / 16 + j := fun e => by
  have e1 := congrArg C e
  rw [h.curve_add_int, h.first z hz, ← h.dir_mul_self z',
    h.second _ (by rwa [h.abs_dir_mul])] at e1
  have := congrArg (fun p : E => p 0) e1
  simp [point, straight] at this
  norm_num at this

lemma family_first {z : ℝ} (hz : |z| ≤ 2) (u : ℝ) (j : ℤ) :
    family σ m C t₀ u₀ c u (t₀ + c * z / 16 + j) = point m (-(between u z / 2)) z := by
  rw [family, windowOffset_apply h.pos (fun z hz => by rw [shift_eq_zero m u hz, neg_zero])
      (h.abs_window_lt hz), windowOffset_eq_zero h.pos (by linarith [h.small])
      (fun z hz => h.shift_dir_eq_zero u hz) fun z' hz' k e => h.window_ne hz
        (hz'.le.trans one_le_two) (k - j) (by push_cast; linarith),
    add_zero, h.curve_add_int, h.first z hz]
  ext i; fin_cases i <;> simp [shift, point] <;> ring

lemma family_second {z : ℝ} (hz : |z| ≤ 2) (u : ℝ) (j : ℤ) :
    family σ m C t₀ u₀ c u (u₀ + c * ((σ : ℝ) * z) / 16 + j) = point m (between u z / 2) z := by
  have hz' : |(σ : ℝ) * z| ≤ 2 := by rwa [h.abs_dir_mul]
  rw [family, windowOffset_apply h.pos (fun z hz => h.shift_dir_eq_zero u hz)
      (h.abs_window_lt hz'), windowOffset_eq_zero (δ := fun z => -shift m u z) h.pos
      (by linarith [h.small]) (fun z hz => by rw [shift_eq_zero m u hz, neg_zero])
      fun z'' hz'' k e => h.window_ne (hz''.le.trans one_le_two) hz' (j - k)
        (by push_cast; linarith),
    add_zero, h.curve_add_int, h.second z hz, h.dir_mul_self]
  ext i; fin_cases i <;> simp [shift, point] <;> ring

omit h in
lemma radius_straight {z : ℝ} (hz : |z| ≤ 2) : ‖straight z / 2‖ < 1 := by
  have := (sq_norm_straight_le hz).1
  rw [norm_div, Complex.norm_ofNat, div_lt_one (by norm_num : (0 : ℝ) < 2)]
  nlinarith [norm_nonneg (straight z)]

/-- The windows lie in the cylinder. -/
lemma radius_window {z : ℝ} (hz : |z| ≤ 2) (j : ℤ) {t : ℝ}
    (ht : t = t₀ + c * z / 16 + j ∨ t = u₀ + c * ((σ : ℝ) * z) / 16 + j) :
    C t 0 ^ 2 + C t 1 ^ 2 < 1 ∧ C t 2 = z := by
  have hr := radius_straight hz
  rcases ht with rfl | rfl <;>
    simp only [h.curve_add_int, h.first z hz, h.second z hz, radius_point h.sign, point_apply_two,
      norm_neg, and_true] <;> nlinarith [norm_nonneg (straight z / 2)]

lemma family_eq_self (u : ℝ) {t : ℝ} (ht : ¬(C t 0 ^ 2 + C t 1 ^ 2 ≤ 1 ∧ |C t 2| ≤ 3 / 2)) :
    family σ m C t₀ u₀ c u t = C t := by
  rw [family, windowOffset_eq_zero h.pos (by linarith [h.small])
      (fun z hz => by rw [shift_eq_zero m u hz, neg_zero]) fun z hz j e => ht ?_,
    windowOffset_eq_zero h.pos (by linarith [h.small]) (fun z hz => h.shift_dir_eq_zero u hz)
      fun z hz j e => ht ?_, add_zero, add_zero]
  · rw [← h.dir_mul_self z] at e
    obtain ⟨h1, h2⟩ := h.radius_window (z := (σ : ℝ) * z)
      (by rw [h.abs_dir_mul]; linarith) j (.inr e)
    exact ⟨h1.le, h2 ▸ by rw [h.abs_dir_mul]; linarith⟩
  · obtain ⟨h1, h2⟩ := h.radius_window (hz.le.trans one_le_two) j (.inl e)
    exact ⟨h1.le, h2 ▸ by linarith⟩

/-- The curve keeps off the wall of the twist. -/
theorem notMem_twistWall (t : ℝ) : C t ∉ twistWall := fun ⟨h1, h2⟩ => by
  obtain ⟨j, hj⟩ := h.meets t h1.le (h2.trans (by norm_num))
  have := (h.radius_window (z := C t 2) (h2.trans (by norm_num)) j hj).1
  linarith

lemma family_zero (t : ℝ) : family σ m C t₀ u₀ c 0 t = fullTwist m (C t) := by
  by_cases ht : C t 0 ^ 2 + C t 1 ^ 2 ≤ 1 ∧ |C t 2| ≤ 3 / 2
  · obtain ⟨j, hj⟩ := h.meets t ht.1 ht.2
    have hz : |C t 2| ≤ 2 := ht.2.trans (by norm_num)
    have hr := radius_straight hz
    rcases hj with hj | hj
    · conv_lhs => rw [hj, h.family_first hz, between_zero, mul_div_right_comm, ← neg_mul]
      conv_rhs => rw [hj, h.curve_add_int, h.first _ hz, fullTwist_point h.sign (by rwa [norm_neg])]
    · conv_lhs => rw [hj, h.family_second hz, between_zero, mul_div_right_comm]
      conv_rhs => rw [hj, h.curve_add_int, h.second _ hz, fullTwist_point h.sign hr]
  · rw [h.family_eq_self 0 ht]
    rcases not_and_or.1 ht with h1 | h1
    · rw [fullTwist_of_one_le_radius m (not_le.1 h1).le]
    · rw [fullTwist_of_one_le_abs m (by linarith [not_le.1 h1])]

lemma contDiff_family : ContDiff ℝ ∞ (uncurry (family σ m C t₀ u₀ c)) := by
  have hs : ∀ s₀, ContDiff ℝ ∞ fun p : ℝ × ℝ => windowCoord s₀ c p.2 := fun s₀ =>
    (contDiff_windowCoord h.pos (by linarith [h.small])).comp contDiff_snd
  have hd : ∀ g : ℝ × ℝ → ℝ, ContDiff ℝ ∞ g → ContDiff ℝ ∞ fun p => shift m p.1 (g p) := fun g hg =>
    contDiff_point (((contDiff_between.comp (contDiff_fst.prodMk hg)).sub
      (contDiff_straight.comp hg)).div_const 2) contDiff_const
  exact ((h.smooth.comp contDiff_snd).add ((hs t₀).fst.smul (hd _ (hs t₀).snd).neg)).add
    ((hs u₀).fst.smul (hd _ (contDiff_const.mul (hs u₀).snd)))

lemma family_periodic (u : ℝ) : Periodic (family σ m C t₀ u₀ c u) 1 := fun t => by
  simp only [family, ← Int.cast_one (R := ℝ), windowOffset_periodic, h.curve_add_int]

lemma family_deriv_ne_zero (u t : ℝ) : deriv (family σ m C t₀ u₀ c u) t ≠ 0 := by
  by_cases ht : C t 0 ^ 2 + C t 1 ^ 2 ≤ 1 ∧ |C t 2| ≤ 3 / 2
  · obtain ⟨j, hj⟩ := h.meets t ht.1 ht.2
    intro e
    have hd := (contDiff_family h).comp ((contDiff_const (c := u)).prodMk contDiff_id)
    have h2 : HasDerivAt (fun s => family σ m C t₀ u₀ c u s 2) 0 t := by
      have := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt t
        (hd.differentiable (by simp) t).hasDerivAt
      rw [show uncurry
        (family σ m C t₀ u₀ c) ∘ (fun s => (u, id s)) = family σ m C t₀ u₀ c u from rfl,
        e, map_zero] at this
      exact this
    obtain ⟨d, hd, s₀, hs₀, hf⟩ : ∃ d : ℝ, d ≠ 0 ∧ ∃ s₀, t = s₀ + c * (d * C t 2) / 16 + j ∧
        ∀ z, |z| ≤ 2 → family σ m C t₀ u₀ c u (s₀ + c * (d * z) / 16 + j) 2 = z := by
      rcases hj with hj | hj
      · exact ⟨1, one_ne_zero, t₀, by rwa [one_mul], fun z hz => by
          rw [one_mul, h.family_first hz, point_apply_two]⟩
      · exact ⟨σ, by rcases h.dir with rfl | rfl <;> simp, u₀, hj, fun z hz => by
          rw [h.family_second hz, point_apply_two]⟩
    have hl : (fun s => family σ m C t₀ u₀ c u s 2) =ᶠ[𝓝 t]
        fun s => 16 * (s - j - s₀) / (c * d) := by
      have hc := h.pos.ne'
      have : ∀ᶠ s in 𝓝 t, |16 * (s - j - s₀) / (c * d)| < 2 := by
        refine ContinuousAt.eventually_lt (by fun_prop) continuousAt_const ?_
        rw [show 16 * (t - j - s₀) / (c * d) = C t 2 by
          rw [show t - j - s₀ = c * (d * C t 2) / 16 by linarith]; field_simp]
        linarith [ht.2]
      filter_upwards [this] with s hs
      conv_lhs => rw [show s = s₀ + c * (d * (16 * (s - j - s₀) / (c * d))) / 16 + j by
        field_simp; ring]
      exact hf _ hs.le
    have h16 := (((((hasDerivAt_id t).sub_const (j : ℝ)).sub_const s₀).const_mul 16).div_const
      (c * d))
    have := h2.unique (h16.congr_of_eventuallyEq hl)
    exact (div_ne_zero (show (16 : ℝ) * 1 ≠ 0 by norm_num) (mul_ne_zero h.pos.ne' hd)) this.symm
  · have hev : family σ m C t₀ u₀ c u =ᶠ[𝓝 t] C := by
      have hcl : IsClosed {p : E | p 0 ^ 2 + p 1 ^ 2 ≤ 1 ∧ |p 2| ≤ 3 / 2} :=
        IsClosed.inter (s₁ := {p : E | p 0 ^ 2 + p 1 ^ 2 ≤ 1}) (s₂ := {p : E | |p 2| ≤ 3 / 2})
          (isClosed_le (by fun_prop) continuous_const) (isClosed_le (by fun_prop) continuous_const)
      filter_upwards [h.smooth.continuous.continuousAt.preimage_mem_nhds
        (hcl.isOpen_compl.mem_nhds ht)] with s hs using h.family_eq_self u hs
    rw [hev.deriv_eq]
    exact h.deriv_ne_zero t

lemma family_mem (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) {t : ℝ}
    (ht : C t 0 ^ 2 + C t 1 ^ 2 ≤ 1 ∧ |C t 2| ≤ 3 / 2) :
    family σ m C t₀ u₀ c u t 0 ^ 2 + family σ m C t₀ u₀ c u t 1 ^ 2 ≤ 1 ∧
      |family σ m C t₀ u₀ c u t 2| ≤ 3 / 2 := by
  obtain ⟨j, hj⟩ := h.meets t ht.1 ht.2
  have hz : |C t 2| ≤ 2 := ht.2.trans (by norm_num)
  have hn : ‖between u (C t 2) / 2‖ < 1 := by
    rw [norm_div, Complex.norm_ofNat, div_lt_one (by norm_num : (0 : ℝ) < 2)]
    exact norm_between_lt hu hz
  have hn2 := mul_self_lt_mul_self (norm_nonneg _) hn
  rcases hj with hj | hj
  · rw [hj, h.family_first hz u j, radius_point h.sign, norm_neg, point_apply_two]
    exact ⟨by nlinarith, ht.2⟩
  · rw [hj, h.family_second hz u j, radius_point h.sign, point_apply_two]
    exact ⟨by nlinarith, ht.2⟩

lemma family_injective {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {s t : ℝ}
    (e : family σ m C t₀ u₀ c u s = family σ m C t₀ u₀ c u t) : ∃ k : ℤ, t = s + k := by
  set B : E → Prop := fun p => p 0 ^ 2 + p 1 ^ 2 ≤ 1 ∧ |p 2| ≤ 3 / 2
  have win : ∀ r, B (C r) → ∃ (z : ℝ) (j : ℤ),
      family σ m C t₀ u₀ c u r 2 = z ∧
      (r = t₀ + c * z / 16 + j ∧ family σ m C t₀ u₀ c u r 0 = (-(between u z / 2)).re ∧
          family σ m C t₀ u₀ c u r 1 = -(m : ℝ) * (-(between u z / 2)).im ∨
        r = u₀ + c * ((σ : ℝ) * z) / 16 + j ∧
          family σ m C t₀ u₀ c u r 0 = (between u z / 2).re ∧
          family σ m C t₀ u₀ c u r 1 = -(m : ℝ) * (between u z / 2).im) := by
    intro r hr
    obtain ⟨j, hj⟩ := h.meets r hr.1 hr.2
    have hz : |C r 2| ≤ 2 := hr.2.trans (by norm_num)
    rcases hj with hj | hj
    · have ev := h.family_first hz u j
      rw [← hj] at ev
      exact ⟨C r 2, j, by rw [ev, point_apply_two],
        .inl ⟨hj, by simp [ev, point], by simp [ev, point]⟩⟩
    · have ev := h.family_second hz u j
      rw [← hj] at ev
      exact ⟨C r 2, j, by rw [ev, point_apply_two],
        .inr ⟨hj, by simp [ev, point], by simp [ev, point]⟩⟩
  by_cases hs : B (C s) <;> by_cases ht : B (C t)
  · obtain ⟨z, j, e2, hz⟩ := win s hs
    obtain ⟨z', j', e2', hz'⟩ := win t ht
    obtain rfl : z = z' := by rw [← e2, ← e2', e]
    have hne : between u z / 2 ≠ -(between u z / 2) := fun he =>
      between_ne_zero u z (by linear_combination he)
    have same : ∀ P Q : ℂ, P.re = Q.re → -(m : ℝ) * P.im = -(m : ℝ) * Q.im → P = Q := fun P Q a b =>
      Complex.ext a (mul_left_cancel₀ (by rcases h.sign with rfl | rfl <;> norm_num) b)
    rcases hz with ⟨a, a0, a1⟩ | ⟨a, a0, a1⟩ <;> rcases hz' with ⟨b, b0, b1⟩ | ⟨b, b0, b1⟩
    · exact ⟨j' - j, by push_cast; linarith⟩
    · exact absurd (same _ _ (by rw [← a0, e, b0]) (by rw [← a1, e, b1])) hne.symm
    · exact absurd (same _ _ (by rw [← a0, e, b0]) (by rw [← a1, e, b1])) hne
    · exact ⟨j' - j, by push_cast; linarith⟩
  · exact absurd (h.family_eq_self u ht ▸ e ▸ h.family_mem u hu hs) ht
  · exact absurd (h.family_eq_self u hs ▸ e.symm ▸ h.family_mem u hu ht) hs
  · rw [h.family_eq_self u hs, h.family_eq_self u ht] at e
    exact h.inj s t e

/-- An ambient isotopy carries a twisted link, of which the curve is the component that enters the
cylinder, to the one with the strands switched, parameters kept. -/
theorem exists_isotopy {L : Link} {i : Fin L.numComponents} (hC : L.curve i = C)
    (hoff : ∀ k ≠ i, ∀ t, ¬(L.curve k t 0 ^ 2 + L.curve k t 1 ^ 2 ≤ 1 ∧ |L.curve k t 2| ≤ 3 / 2)) :
    ∃ χ : AmbientIsotopy, (∀ t, χ.toFun 1 (fullTwist m (C t)) = family σ m C t₀ u₀ c 1 t) ∧
      ∀ k ≠ i, ∀ t, χ.toFun 1 (fullTwist m (L.curve k t)) = L.curve k t := by
  classical
  let H : Fin L.numComponents → ℝ → ℝ → E := fun k u t =>
    if k = i then family σ m C t₀ u₀ c u t else L.curve k t
  have hHi : ∀ u, H i u = family σ m C t₀ u₀ c u := fun u => funext fun t => if_pos rfl
  have hHk : ∀ k ≠ i, ∀ u, H k u = L.curve k := fun k hk u => funext fun t => if_neg hk
  have hH : ∀ k, ContDiff ℝ ∞ (uncurry (H k)) := fun k => by
    rcases eq_or_ne k i with rfl | hk
    · rw [show uncurry (H k) = uncurry (family σ m C t₀ u₀ c) from
        congrArg uncurry (funext hHi)]
      exact h.contDiff_family
    · rw [show uncurry (H k) = fun p : ℝ × ℝ => L.curve k p.2 from
        funext fun p => congrFun (hHk k hk p.1) p.2]
      exact (L.smooth k).comp contDiff_snd
  have hne : ∀ u ∈ Icc (0 : ℝ) 1, ∀ k ≠ i, ∀ s t, H i u s ≠ L.curve k t := by
    intro u hu k hk s t e
    rw [hHi] at e
    by_cases hs : C s 0 ^ 2 + C s 1 ^ 2 ≤ 1 ∧ |C s 2| ≤ 3 / 2
    · exact hoff k hk t (e ▸ h.family_mem u hu hs)
    · rw [h.family_eq_self u hs, ← hC] at e
      exact hk (L.eq_imp i k s t e).1.symm
  obtain ⟨χ, hχ⟩ := Link.exists_ambientIsotopy_of_family hH (a := 0) (b := 1) fun u hu => by
    rw [uIcc_of_le zero_le_one] at hu
    refine ⟨⟨L.numComponents, fun k => H k u, fun k =>
      (hH k).comp (contDiff_const.prodMk contDiff_id), fun k => ?_, fun k t => ?_,
      fun k l s t e => ?_⟩, Equiv.refl _, fun _ => rfl⟩
    · rcases eq_or_ne k i with rfl | hk
      · rw [hHi]; exact h.family_periodic u
      · rw [hHk k hk]; exact L.periodic k
    · rcases eq_or_ne k i with rfl | hk
      · rw [hHi]; exact h.family_deriv_ne_zero u t
      · rw [hHk k hk]; exact L.deriv_ne_zero k t
    · rcases eq_or_ne k i with rfl | hk <;> rcases eq_or_ne l k with rfl | hl
      · rw [hHi] at e; exact ⟨rfl, h.family_injective hu e⟩
      · rw [hHk l hl] at e; exact absurd e (hne u hu l hl s t)
      · rw [hHk l hk] at e; exact L.eq_imp l l s t e
      · rcases eq_or_ne l i with rfl | hl'
        · rw [hHk k hk] at e; exact absurd e.symm (hne u hu k hk t s)
        · rw [hHk k hk, hHk l hl'] at e; exact L.eq_imp k l s t e
  refine ⟨χ, fun t => ?_, fun k hk t => ?_⟩
  · rw [← h.family_zero, ← hHi, ← hHi]
    exact hχ i t
  · have hfix : fullTwist m (L.curve k t) = L.curve k t := by
      rcases not_and_or.1 (hoff k hk t) with h1 | h1
      · exact fullTwist_of_one_le_radius m (not_le.1 h1).le
      · exact fullTwist_of_one_le_abs m (by linarith [not_le.1 h1])
    have := hχ k t
    rw [hHk k hk, hHk k hk] at this
    rwa [hfix]

end IsThrough

end Canon.CrossingModel
