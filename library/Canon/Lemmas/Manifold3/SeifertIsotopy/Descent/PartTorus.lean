/-
The part of a framed level as a torus with the dividing circle crushed.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Model.Blowup
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Homotopy.Lifting

/-!
# The torus of a part

In a frame the part of the level with index `i` is a strip modulo the vertical translations, with
half of a bank at each spot of one edge. The horizontal coordinate and the height over the
collapsed slits, shifted by half a period, carry it onto the torus, the dividing circle to a
point and the bottom circle into the circle `G.1 = 1`; there the winding of the part is linear.

Route: the chart, extended by the banks in polar coordinates at the two spots, carries three
compact sets onto the part, so a function on the part is continuous when its three pullbacks
are; the real defect of the winding extends to the banks by lifting through the exponential.

## Main definitions

* `Manifold3.SeifertIsotopy.partHeight`: the height on a part, a whole number on the edges.

## Main results

* `Manifold3.SeifertIsotopy.LevelFrame.exists_partMap_chart`,
  `Manifold3.SeifertIsotopy.LevelFrame.exists_partMap`

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Filter Topology Real
open Complex (I)

noncomputable section

namespace Manifold3.SeifertIsotopy

open Blowup

/-- The height on a part: the collapsed height of the lifted point shifted by half a period. -/
def partHeight (z : ℂ) : ℝ :=
  collapse z.re ((liftPoint z).2 - 1 / 2)

/-- The height on a part at the bank of a spot of height zero. -/
def bankLevel (u : Circle) : ℝ :=
  -(1 / 2) + 2 * bankHeight u

theorem liftPoint_add_intCast {z : ℂ} (hz : z ∉ spots) (n : ℤ) :
    liftPoint (z + n * I) = (z.re, (liftPoint z).2 + n) := by
  have hns : ((z.re, (liftPoint z).2 + n) : ℝ × ℝ) ∉ slits := fun h => liftPoint_notMem hz
    ⟨h.1, by
      have h2 := h.2
      rwa [show 2 * π * ((liftPoint z).2 + n) = 2 * π * (liftPoint z).2 + n * (2 * π) by ring,
        cos_add_int_mul_two_pi] at h2⟩
  rw [show z + n * I = ⟨z.re, collapse z.re ((liftPoint z).2 + n)⟩ from Complex.ext (by simp) (by
    simp [collapse_add_int, collapse_liftPoint]), liftPoint_collapse hns]

/-- The height on a part is at most one below the height. -/
theorem partHeight_mem (z : ℂ) : z.im - 1 ≤ partHeight z ∧ partHeight z ≤ z.im := by
  have hc := collapse_liftPoint z
  refine ⟨?_, le_of_le_of_eq (collapse_mono _ (by linarith)) hc⟩
  rw [partHeight, ← hc, sub_le_iff_le_add]
  refine le_of_le_of_eq (collapse_mono _ (by linarith)) (show collapse z.re
    ((liftPoint z).2 - 1 / 2 + ((1 : ℤ) : ℝ)) = _ from ?_)
  rw [collapse_add_int]
  simp

theorem partHeight_add_intCast {z : ℂ} (hz : z ∉ spots) (n : ℤ) :
    partHeight (z + n * I) = partHeight z + n := by
  rw [partHeight, liftPoint_add_intCast hz, partHeight, ← collapse_add_int,
    show (z + n * I).re = z.re by simp, show (liftPoint z).2 + n - 1 / 2 =
      (liftPoint z).2 - 1 / 2 + n by ring]

theorem continuousAt_partHeight {z : ℂ} (hz : z ∉ spots) : ContinuousAt partHeight z := by
  have h : ContinuousAt (fun w : ℂ => (w.re, (liftPoint w).2 - 1 / 2)) z :=
    Complex.continuous_re.continuousAt.prodMk
      ((continuous_snd.continuousAt.comp (continuousAt_liftPoint hz)).sub continuousAt_const)
  exact continuous_collapse.continuousAt.comp (f := fun w : ℂ => (w.re, (liftPoint w).2 - 1 / 2)) h

/-- On the edges the height is the lattice height below. -/
theorem partHeight_edge {z : ℂ} (hz : z ∉ spots) {m : ℤ} (hm : z.re = m / 2) :
    partHeight z = ⌊z.im⌋ := by
  have hw : width z.re = 0 := (width_eq_zero_iff _).2 ⟨m, hm⟩
  have hc := collapse_liftPoint z
  set ψ := (liftPoint z).2
  have hv : ¬|Int.fract ψ - 1 / 2| ≤ 1 / 4 := fun h =>
    liftPoint_notMem hz ⟨abs_eq_zero.1 hw, (cos_nonpos_iff ψ).2 h⟩
  obtain ⟨h1, h2⟩ := fract_sub_half_mem ψ
  have hfr := Int.floor_add_fract ψ
  rw [collapse, hw, stretch_zero_left] at hc
  set v := Int.fract ψ - 1 / 2 with hvdef
  rw [abs_le, not_and_or, not_le, not_le] at hv
  rcases hv with hv | hv
  · have hcl : clamp v = -(1 / 4) := by rw [clamp, min_eq_right (by linarith), max_eq_left hv.le]
    rw [hcl] at hc
    have hfl : ⌊z.im⌋ = ⌊ψ⌋ - 1 :=
      Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
    rw [partHeight, show ψ - 1 / 2 = ((⌊ψ⌋ - 1 : ℤ) : ℝ) + 1 / 2 + (v + 1 / 2) by
      rw [hvdef]; push_cast; linarith,
      collapse_of_mem _ _ (by linarith) (by linarith), hw, stretch_zero_left,
      clamp_of_mem (abs_le.2 ⟨by linarith, by linarith⟩), hfl]
    ring
  · have hcl : clamp v = 1 / 4 := by rw [clamp, min_eq_left hv.le, max_eq_right (by norm_num)]
    rw [hcl] at hc
    have hfl : ⌊z.im⌋ = ⌊ψ⌋ := Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩
    rw [partHeight, show ψ - 1 / 2 = ((⌊ψ⌋ : ℤ) : ℝ) + 1 / 2 + (v - 1 / 2) by
      rw [hvdef]; linarith,
      collapse_of_mem _ _ (by linarith) (by linarith), hw, stretch_zero_left,
      clamp_of_mem (abs_le.2 ⟨by linarith, by linarith⟩), hfl]
    ring

/-- Towards a spot of height zero the height tends to that of the direction. -/
theorem tendsto_partHeight_bank {p : ℂ} (hp : p ∈ spots) (hp0 : p.im = 0) (u : Circle) :
    Tendsto (fun q : ℝ × Circle => partHeight (p + q.1 * q.2)) (𝓝[>] 0 ×ˢ 𝓝 u)
      (𝓝 (bankLevel u)) := by
  obtain ⟨m, -, hm, -⟩ := id hp
  have hval : collapse p.re (p.im + 1 / 2 + bankHeight u - 1 / 2) = bankLevel u := by
    obtain ⟨hb1, hb2⟩ := abs_le.1 (abs_bankHeight_le u)
    have hw : width p.re = 0 := (width_eq_zero_iff _).2 ⟨m, hm⟩
    rw [hp0, bankLevel]
    rcases le_or_gt 0 (bankHeight u) with h | h
    · rw [show (0 : ℝ) + 1 / 2 + bankHeight u - 1 / 2 =
        ((0 : ℤ) : ℝ) + 1 / 2 + (bankHeight u - 1 / 2) by push_cast; ring,
        collapse_of_mem _ _ (by linarith) (by linarith), hw, stretch_zero_left,
        clamp, min_eq_right (by linarith), max_eq_left (by linarith)]
      push_cast
      ring
    · rw [show (0 : ℝ) + 1 / 2 + bankHeight u - 1 / 2 =
        ((-1 : ℤ) : ℝ) + 1 / 2 + (bankHeight u + 1 / 2) by push_cast; ring,
        collapse_of_mem _ _ (by linarith) (by linarith), hw, stretch_zero_left,
        clamp, min_eq_left (by linarith), max_eq_right (by norm_num)]
      push_cast
      ring
  have hl := tendsto_liftPoint_bank hp u
  have h := ((continuous_collapse.tendsto _).comp
    (((continuous_fst.tendsto _).comp hl).prodMk_nhds
      (((continuous_snd.tendsto _).comp hl).sub_const (1 / 2))))
  rw [← hval]
  exact h

/-- An integer-valued function continuous on a connected set is constant there. -/
theorem eq_of_intValued {Y : Type*} [TopologicalSpace Y] {S : Set Y} (hS : IsPreconnected S)
    {f : Y → ℝ} (hf : ContinuousOn f S) (hi : ∀ a ∈ S, ∃ n : ℤ, f a = n) {a b : Y}
    (ha : a ∈ S) (hb : b ∈ S) : f a = f b := by
  obtain ⟨m, hm⟩ := hi a ha
  obtain ⟨n, hn⟩ := hi b hb
  wlog hle : m ≤ n generalizing a b m n
  · exact (this hb ha n hn m hm (le_of_not_ge hle)).symm
  by_contra hne
  have hlt : m + 1 ≤ n := lt_of_le_of_ne hle fun e => hne (by rw [hm, hn, e])
  have hlt' : (m : ℝ) + 1 ≤ n := by exact_mod_cast hlt
  obtain ⟨c, hc, he⟩ := hS.intermediate_value ha hb hf
    (show (m : ℝ) + 1 / 2 ∈ Icc (f a) (f b) by rw [hm, hn]; constructor <;> linarith)
  obtain ⟨j, hj⟩ := hi c hc
  rw [hj] at he
  have : (((2 * j : ℤ)) : ℝ) = ((2 * m + 1 : ℤ) : ℝ) := by push_cast; linarith
  have := (Int.cast_inj (α := ℝ)).1 this
  omega

theorem exists_int_of_exp_eq {s t : ℝ}
    (h : Circle.exp (2 * π * s) = Circle.exp (2 * π * t)) : ∃ n : ℤ, s = t + n := by
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 h
  exact ⟨n, mul_left_cancel₀ two_pi_pos.ne' (by linarith)⟩

theorem exp_two_pi_add_intCast (t : ℝ) (n : ℤ) :
    Circle.exp (2 * π * (t + n)) = Circle.exp (2 * π * t) :=
  Circle.exp_eq_exp.2 ⟨n, by ring⟩

/-- A function is continuous on the image of a compact set if its pullback is. -/
theorem continuousOn_image_of_comp {K X Z : Type*} [TopologicalSpace K] [TopologicalSpace X]
    [T2Space X] [TopologicalSpace Z] {S : Set K} (hS : IsCompact S) {f : K → X}
    (hf : ContinuousOn f S) {g : X → Z} (hg : ContinuousOn (g ∘ f) S) :
    ContinuousOn g (f '' S) := by
  refine continuousOn_iff_isClosed.2 fun t ht => ?_
  obtain ⟨u, hu, hue⟩ := continuousOn_iff_isClosed.1 hg t ht
  refine ⟨f '' (S ∩ u), ((hS.inter_right hu).image_of_continuousOn
    (hf.mono inter_subset_left)).isClosed, ?_⟩
  ext x
  constructor
  · rintro ⟨hx, a, ha, rfl⟩
    have : a ∈ u ∩ S := hue ▸ ⟨hx, ha⟩
    exact ⟨⟨a, ⟨this.2, this.1⟩, rfl⟩, a, ha, rfl⟩
  · rintro ⟨⟨a, ⟨ha, hau⟩, rfl⟩, -⟩
    have : a ∈ (g ∘ f) ⁻¹' t ∩ S := hue.symm ▸ ⟨hau, ha⟩
    exact ⟨this.1, a, ha, rfl⟩

/-- A circle-valued function continuous on a rectangle has a real lift there. -/
theorem exists_lift_rectangle {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) {F : ℝ × ℝ → Circle}
    (hF : ContinuousOn F (Icc a b ×ˢ Icc c d)) {q₀ : ℝ × ℝ} (hq₀ : q₀ ∈ Icc a b ×ˢ Icc c d)
    {t₀ : ℝ} (ht₀ : Circle.exp (2 * π * t₀) = F q₀) :
    ∃ r : ℝ × ℝ → ℝ, Continuous r ∧ r q₀ = t₀ ∧
      ∀ q ∈ Icc a b ×ˢ Icc c d, Circle.exp (2 * π * r q) = F q := by
  let cl : ℝ × ℝ → ℝ × ℝ := fun q => (max a (min b q.1), max c (min d q.2))
  have hclmem : ∀ q, cl q ∈ Icc a b ×ˢ Icc c d := fun q =>
    ⟨⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩,
      ⟨le_max_left _ _, max_le hcd (min_le_left _ _)⟩⟩
  have hclid : ∀ q ∈ Icc a b ×ˢ Icc c d, cl q = q := by
    rintro ⟨s, t⟩ ⟨hs, ht⟩
    exact Prod.ext (by simp [cl, hs.1, hs.2]) (by simp [cl, ht.1, ht.2])
  let f : C(ℝ × ℝ, Circle) := ⟨F ∘ cl, hF.comp_continuous (by fun_prop) hclmem⟩
  obtain ⟨g, ⟨hg0, hg⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts f q₀
    (2 * π * t₀) (by simp [f, hclid q₀ hq₀, ht₀])
  refine ⟨fun q => g q / (2 * π), g.continuous.div_const _, ?_, fun q hq => ?_⟩
  · simp only [hg0]
    field_simp
  · rw [mul_div_cancel₀ _ two_pi_pos.ne']
    have := congrFun hg q
    simp only [Function.comp_apply] at this
    rw [this]
    simp [f, hclid q hq]

theorem re_exp (θ : ℝ) : (Circle.exp θ : ℂ).re = cos θ := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

theorem im_exp (θ : ℝ) : (Circle.exp θ : ℂ).im = sin θ := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]

/-- A point of the half plane in polar coordinates. -/
theorem exists_polar_half {w : ℂ} (hw : 0 ≤ w.re) :
    ∃ θ ∈ Icc (-(π / 2)) (π / 2), w = ‖w‖ * (Circle.exp θ : ℂ) :=
  ⟨w.arg, abs_le.1 (Complex.abs_arg_le_pi_div_two_iff.2 hw),
    by rw [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]⟩

theorem bankHeight_exp_pi_sub (θ : ℝ) :
    bankHeight (Circle.exp (π - θ)) = bankHeight (Circle.exp θ) := by
  rw [bankHeight, bankHeight, re_exp, im_exp, re_exp, im_exp, cos_pi_sub, sin_pi_sub, abs_neg]

/-- The point of the circle in the direction of the side: `θ` to the right or to the left. -/
def sideDir (right : Bool) (θ : ℝ) : Circle :=
  Circle.exp (cond right (π - θ) θ)

/-- The spot at height zero on the left or the right edge of the strip. -/
def sideSpot (k : ℤ) (right : Bool) : ℂ :=
  ⟨cond right (((k : ℝ) + 1) / 2) ((k : ℝ) / 2), 0⟩

theorem sideSpot_mem (k : ℤ) (right : Bool) : sideSpot k right ∈ spots := by
  cases right
  · exact ⟨k, 0, rfl, by simp [sideSpot]⟩
  · exact ⟨k + 1, 0, by simp [sideSpot], by simp [sideSpot]⟩

theorem bankLevel_sideDir (right : Bool) (θ : ℝ) :
    bankLevel (sideDir right θ) = bankLevel (Circle.exp θ) := by
  cases right
  · rfl
  · rw [bankLevel, bankLevel, sideDir, cond_true, bankHeight_exp_pi_sub]

theorem sideDir_re (right : Bool) (θ : ℝ) :
    (sideDir right θ : ℂ).re = cond right (-cos θ) (cos θ) := by
  cases right
  · exact re_exp θ
  · rw [sideDir, cond_true, re_exp, cos_pi_sub, cond_true]

theorem sideDir_im (right : Bool) (θ : ℝ) : (sideDir right θ : ℂ).im = sin θ := by
  cases right
  · exact im_exp θ
  · rw [sideDir, cond_true, im_exp, sin_pi_sub]

theorem continuous_sideDir (right : Bool) : Continuous (sideDir right) := by
  cases right
  · exact Circle.exp.continuous
  · exact Circle.exp.continuous.comp (continuous_const.sub continuous_id)

theorem continuous_sidePoint (k : ℤ) (right : Bool) :
    Continuous fun x : ℝ × ℝ => sideSpot k right + x.1 * (sideDir right x.2 : ℂ) :=
  continuous_const.add ((Complex.continuous_ofReal.comp continuous_fst).mul
    (continuous_subtype_val.comp ((continuous_sideDir right).comp continuous_snd)))

/-- Small half discs at the spots lie in the strip and meet the spots only at the centres. -/
theorem side_point_mem (k : ℤ) (right : Bool) {q θ : ℝ} (hq : q ∈ Icc (0 : ℝ) (1 / 8))
    (hθ : θ ∈ Icc (-(π / 2)) (π / 2)) :
    sideSpot k right + q * (sideDir right θ : ℂ) ∈ spotStrip k ∧
      (0 < q → sideSpot k right + q * (sideDir right θ : ℂ) ∉ spots) := by
  have hc : 0 ≤ cos θ := cos_nonneg_of_mem_Icc hθ
  have hc1 := cos_le_one θ
  obtain ⟨hq0, hq8⟩ := hq
  have hre : (sideSpot k right + q * (sideDir right θ : ℂ)).re =
      cond right (((k : ℝ) + 1) / 2 - q * cos θ) ((k : ℝ) / 2 + q * cos θ) := by
    rw [Complex.add_re, Complex.re_ofReal_mul, sideDir_re]
    cases right <;> simp [sideSpot, sub_eq_add_neg]
  have him : (sideSpot k right + q * (sideDir right θ : ℂ)).im = q * sin θ := by
    rw [Complex.add_im, Complex.im_ofReal_mul, sideDir_im]
    simp [sideSpot]
  refine ⟨?_, ?_⟩
  · show _ ∈ Icc _ _
    rw [hre]
    cases right <;> simp only [cond_true, cond_false] <;> constructor <;> nlinarith
  · rintro hq' ⟨m, n, hm, hn⟩
    rw [hre] at hm
    rw [him] at hn
    have hn0 : n = 0 := by
      have h1 := abs_sin_le_one θ
      have h2 : |(n : ℝ)| < 1 := by
        rw [← hn, abs_mul, abs_of_pos hq']
        nlinarith
      exact_mod_cast Int.abs_lt_one_iff.1 (by exact_mod_cast h2)
    have hs : sin θ = 0 := by
      rw [hn0, Int.cast_zero, mul_eq_zero] at hn
      exact hn.resolve_left hq'.ne'
    have hcos : cos θ = 1 := by nlinarith [sin_sq_add_cos_sq θ]
    rw [hcos, mul_one] at hm
    cases right <;> simp only [cond_true, cond_false] at hm
    · have h1 : (k : ℝ) < m := by linarith
      have h2 : (m : ℝ) < k + 1 := by linarith
      have h1' : k < m := by exact_mod_cast h1
      have h2' : m < k + 1 := by exact_mod_cast h2
      omega
    · have h1 : (k : ℝ) < m := by linarith
      have h2 : (m : ℝ) < k + 1 := by linarith
      have h1' : k < m := by exact_mod_cast h1
      have h2' : m < k + 1 := by exact_mod_cast h2
      omega

/-- The body of a period of the strip: off small discs at the two spots. -/
def stripBody (k : ℤ) : Set ℂ :=
  {z | z.re ∈ Icc ((k : ℝ) / 2) ((k + 1) / 2) ∧ z.im ∈ Icc (-(1 / 2) : ℝ) (1 / 2) ∧
    ∀ right, 1 / 8 ≤ ‖z - sideSpot k right‖}

theorem isCompact_stripBody (k : ℤ) : IsCompact (stripBody k) := by
  refine (isCompact_Icc.reProdIm isCompact_Icc).of_isClosed_subset ?_
    fun z hz => ⟨hz.1, hz.2.1⟩
  refine IsClosed.inter (isClosed_Icc.preimage Complex.continuous_re)
    (IsClosed.inter (isClosed_Icc.preimage Complex.continuous_im) ?_)
  show IsClosed {z : ℂ | ∀ right, 1 / 8 ≤ ‖z - sideSpot k right‖}
  simp only [ofPred_forall]
  exact isClosed_iInter fun right => isClosed_le continuous_const (by fun_prop)

theorem stripBody_subset (k : ℤ) : stripBody k ⊆ spotStrip k \ spots := by
  refine fun z hz => ⟨hz.1, fun ⟨m, n, hm, hn⟩ => ?_⟩
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := hz
  rw [hm] at h1 h2
  rw [hn] at h3 h4
  have hn0 : n = 0 := by
    have a : (-1 : ℝ) < n := by linarith
    have b : (n : ℝ) < 1 := by linarith
    have a' : -1 < n := by exact_mod_cast a
    have b' : n < 1 := by exact_mod_cast b
    omega
  have ha : k ≤ m := by
    have : (k : ℝ) ≤ m := by linarith
    exact_mod_cast this
  have hb : m ≤ k + 1 := by
    have : (m : ℝ) ≤ k + 1 := by linarith
    exact_mod_cast this
  rcases (show m = k ∨ m = k + 1 by omega) with rfl | rfl
  · have := h5 false
    rw [show z = sideSpot m false from Complex.ext hm (by simp [sideSpot, hn, hn0])] at this
    norm_num at this
  · have := h5 true
    rw [show z = sideSpot k true from
      Complex.ext (by simpa [sideSpot] using hm) (by simp [sideSpot, hn, hn0])] at this
    norm_num at this

namespace LevelFrame

variable {M : Type*} [TopologicalSpace M] {L A A' D D' : Set M} {α β : Fin 3 → ℤ}
  (Φ : LevelFrame L A A' D D' α β)

/-- The chart extended by the bank in polar coordinates at a spot of an edge. -/
def polarChart (k : ℤ) (right : Bool) (q : ℝ × ℝ) : M :=
  if 0 < q.1 then Φ.chart (sideSpot k right + q.1 * (sideDir right q.2 : ℂ))
  else Φ.bank (sideSpot k right) (sideDir right q.2)

theorem continuousOn_polarChart (k : ℤ) (right : Bool) :
    ContinuousOn (Φ.polarChart k right) (Icc 0 (1 / 8) ×ˢ Icc (-(π / 2)) (π / 2)) := by
  have hdir := continuous_sideDir right
  rintro ⟨q, θ⟩ ⟨hq, hθ⟩
  rcases hq.1.eq_or_lt with h0 | h0
  · obtain rfl : q = 0 := h0.symm
    refine ((?_ : ContinuousWithinAt (Φ.polarChart k right) ({0} ×ˢ univ) (0, θ)).union
      (?_ : ContinuousWithinAt (Φ.polarChart k right) (Ioi 0 ×ˢ univ) (0, θ))).mono ?_
    · refine ContinuousWithinAt.congr
        ((Φ.bank (sideSpot k right)).continuous.comp (hdir.comp continuous_snd)).continuousWithinAt
        (fun x hx => ?_) ?_ <;> simp only [polarChart, comp_apply]
      · rw [hx.1, if_neg (lt_irrefl _)]
      · rw [if_neg (lt_irrefl _)]
    · have hval : Φ.polarChart k right (0, θ) =
          Φ.bank (sideSpot k right) (sideDir right θ) := if_neg (lt_irrefl _)
      rw [ContinuousWithinAt, hval]
      refine Tendsto.congr' ?_ ((Φ.tendsto_bank _ (sideSpot_mem k right) (sideDir right θ)).comp
        (?_ : Tendsto (fun x : ℝ × ℝ => (x.1, sideDir right x.2))
          (𝓝[Ioi 0 ×ˢ univ] ((0 : ℝ), θ)) (𝓝[>] 0 ×ˢ 𝓝 (sideDir right θ))))
      · filter_upwards [self_mem_nhdsWithin] with x hx
        exact (if_pos hx.1).symm
      · rw [nhdsWithin_prod_eq, nhdsWithin_univ]
        exact Tendsto.prodMap tendsto_id (hdir.tendsto θ)
    · rintro ⟨x, y⟩ ⟨hx, -⟩
      rcases hx.1.eq_or_lt with e | e
      · exact Or.inl ⟨e.symm, trivial⟩
      · exact Or.inr ⟨e, trivial⟩
  · refine ContinuousAt.continuousWithinAt ?_
    have hev : (fun x : ℝ × ℝ => Φ.chart (sideSpot k right + x.1 * (sideDir right x.2 : ℂ))) =ᶠ[
        𝓝 (q, θ)] Φ.polarChart k right := by
      filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds h0] with x hx
      exact (if_pos hx).symm
    refine ContinuousAt.congr ?_ hev
    exact ContinuousAt.comp' (Φ.continuousAt_chart ((side_point_mem k right hq hθ).2 h0))
      (continuous_sidePoint k right).continuousAt

/-- A winding lift on a strip rises by `β` a period. -/
theorem lift_add_intCast {k : ℤ} {i : Fin 3} {W : M → Circle} {ℓ : ℂ → ℝ}
    (hℓ : ContinuousOn ℓ (spotStrip k \ spots))
    (hW : ∀ z ∈ spotStrip k \ spots, W (Φ.chart z) = Circle.exp (2 * π * ℓ z))
    (hends : ∀ z ∉ spots, (z.re = k / 2 → ℓ z = (β i * ⌊z.im⌋ : ℤ)) ∧
      (z.re = (k + 1) / 2 → ℓ z = (α i + β i * ⌊z.im⌋ : ℤ)))
    {z : ℂ} (hz : z ∈ spotStrip k \ spots) (n : ℤ) :
    ℓ (z + n * I) = ℓ z + β i * n := by
  have hshift : ∀ w ∈ spotStrip k \ spots, w + n * I ∈ spotStrip k \ spots := fun w hw =>
    ⟨show (w + n * I).re ∈ Icc ((k : ℝ) / 2) ((k + 1) / 2) by
        simpa [spotStrip] using hw.1,
      fun ⟨m, j, hm, hj⟩ => hw.2 ⟨m, j - n, by simpa using hm, by
        push_cast
        simp at hj
        linarith⟩⟩
  have hint : ∀ w ∈ spotStrip k \ spots, ∃ j : ℤ, ℓ (w + n * I) - ℓ w - β i * n = j := by
    intro w hw
    have he : Φ.chart (w + n * I) = Φ.chart w :=
      ((Φ.chart_eq_iff w hw.2 _ (hshift w hw).2).2 ⟨0, n, by simp⟩).symm
    obtain ⟨j, hj⟩ := exists_int_of_exp_eq
      ((hW _ (hshift w hw)).symm.trans ((congrArg W he).trans (hW w hw)))
    exact ⟨j - β i * n, by push_cast; linarith⟩
  by_cases hedge : z.re = k / 2 ∨ z.re = (k + 1) / 2
  · have hre : (z + n * I).re = z.re := by simp
    have hfl : ⌊(z + n * I).im⌋ = ⌊z.im⌋ + n := by simp
    rcases hedge with h | h
    · rw [(hends _ (hshift z hz).2).1 (hre.trans h), (hends z hz.2).1 h, hfl]
      push_cast
      ring
    · rw [(hends _ (hshift z hz).2).2 (hre.trans h), (hends z hz.2).2 h, hfl]
      push_cast
      ring
  · push Not at hedge
    set S : Set ℂ := {w | w.re ∈ Ioo ((k : ℝ) / 2) ((k + 1) / 2)}
    set e : ℂ := ⟨(k : ℝ) / 2, 1 / 2⟩
    have he : e ∉ spots := fun ⟨m, j, _, hj⟩ => by
      have h1 : (1 / 2 : ℝ) = j := hj
      have : ((2 * j : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
      have := (Int.cast_inj (α := ℝ)).1 this
      omega
    have hsub : insert e S ⊆ spotStrip k \ spots := by
      rintro w (rfl | hw)
      · exact ⟨⟨le_rfl, show (k : ℝ) / 2 ≤ (k + 1) / 2 by linarith⟩, he⟩
      · refine ⟨Ioo_subset_Icc_self hw, fun ⟨m, j, hm, _⟩ => ?_⟩
        have h1 := hw.1
        have h2 := hw.2
        rw [hm] at h1 h2
        have a : (k : ℝ) < m := by linarith
        have b : (m : ℝ) < k + 1 := by linarith
        have a' : k < m := by exact_mod_cast a
        have b' : m < k + 1 := by exact_mod_cast b
        omega
    have hS : IsPreconnected (insert e S) := by
      refine ((convex_Ioo _ _).linear_preimage Complex.reLm).isPreconnected.subset_closure
        (subset_insert _ _) (insert_subset ?_ subset_closure)
      show e ∈ closure (Complex.re ⁻¹' Ioo ((k : ℝ) / 2) ((k + 1) / 2))
      rw [Complex.closure_preimage_re, closure_Ioo (by linarith : (k : ℝ) / 2 ≠ (k + 1) / 2)]
      exact ⟨le_rfl, show (k : ℝ) / 2 ≤ (k + 1) / 2 by linarith⟩
    have hzS : z ∈ insert e S := Or.inr
      ⟨lt_of_le_of_ne hz.1.1 (Ne.symm hedge.1), lt_of_le_of_ne hz.1.2 hedge.2⟩
    have hd : ContinuousOn (fun w => ℓ (w + n * I) - ℓ w - β i * n) (insert e S) :=
      (((hℓ.comp (by fun_prop) fun w hw => hshift w hw).mono hsub).sub
        (hℓ.mono hsub)).sub continuousOn_const
    have h := eq_of_intValued hS hd (fun w hw => hint w (hsub hw)) hzS (mem_insert e S)
    have h0 : ℓ (e + n * I) - ℓ e - β i * n = 0 := by
      rw [(hends e he).1 rfl, (hends _ (hshift e (hsub (mem_insert e S))).2).1 (by simp [e])]
      simp [e]
      ring
    linarith [h.trans h0]

/-- Points of one strip with one image differ by whole periods. -/
theorem exists_eq_add_intCast {k : ℤ} {z w : ℂ} (hz : z ∈ spotStrip k \ spots)
    (hw : w ∈ spotStrip k \ spots) (h : Φ.chart z = Φ.chart w) : ∃ n : ℤ, w = z + n * I := by
  obtain ⟨m, n, rfl⟩ := (Φ.chart_eq_iff z hz.2 w hw.2).1 h
  obtain ⟨⟨h1, h2⟩, -⟩ := hz
  obtain ⟨⟨h3, h4⟩, -⟩ := hw
  simp only [Complex.add_re, Complex.intCast_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.intCast_im, mul_zero, sub_zero, zero_mul, add_zero] at h3 h4
  have a : (-1 : ℝ) < m := by linarith
  have b : (m : ℝ) < 1 := by linarith
  have a' : -1 < m := by exact_mod_cast a
  have b' : m < 1 := by exact_mod_cast b
  exact ⟨n, by rw [show m = 0 by omega]; simp⟩

/-- The part in the level is covered by the chart on one strip and half of a bank. -/
theorem mem_part_cases {i : Fin 3} (hi : i ≠ 0) {k : ℤ} (hk : stripPart k = i) {x : M}
    (hx : x ∈ Φ.part i ∩ L) :
    (∃ z ∈ spotStrip k \ spots, Φ.chart z = x) ∨
      ∃ θ ∈ Icc (-(π / 2)) (π / 2), Φ.bank (sideSpot k false) (Circle.exp θ) = x := by
  have hboth : ∀ m : ℤ, stripPart m ≠ i → x ∈ Φ.part (stripPart m) → x ∈ D' := by
    intro m hm hmem
    have h12 : ∀ j, stripPart j = 1 ∨ stripPart j = 2 := fun j => by
      unfold stripPart; split_ifs <;> simp
    have hi12 : i = 1 ∨ i = 2 := hk ▸ h12 k
    suffices x ∈ Φ.part 1 ∩ Φ.part 2 from (Φ.inter_part ▸ this).2
    rcases hi12 with rfl | rfl <;> rcases h12 m with e | e <;> rw [e] at hm hmem <;>
      first | exact absurd rfl hm | exact ⟨hx.1, hmem⟩ | exact ⟨hmem, hx.1⟩
  by_cases hD : x ∈ D
  · obtain ⟨u, hu⟩ : x ∈ range (Φ.bank (sideSpot k false)) := by
      rw [Φ.range_bank _ (sideSpot_mem k false)]
      exact ⟨hD, hx.2⟩
    right
    rcases le_or_gt 0 (u : ℂ).re with h | h
    · obtain ⟨θ, hθ, he⟩ := exists_polar_half h
      rw [Circle.norm_coe, Complex.ofReal_one, one_mul] at he
      exact ⟨θ, hθ, by rw [← Circle.ext he, hu]⟩
    · have hpart : stripPart (k - 1) ≠ i := by
        rw [← hk, stripPart, stripPart]
        rcases Int.even_or_odd k with e | e
        · rw [if_pos e, if_neg (by simpa [Int.even_sub, parity_simps] using e)]
          decide
        · rw [if_pos (Int.even_sub'.2 (by simpa using e)), if_neg (Int.not_even_iff_odd.2 e)]
          decide
      have hmem : x ∈ Φ.part (stripPart (k - 1)) := by
        have hj : stripPart (k - 1) ≠ 0 := by unfold stripPart; split_ifs <;> decide
        refine (Φ.isClosed_part _ hj).mem_of_tendsto
          (hu ▸ Φ.tendsto_bank _ (sideSpot_mem k false) u) ?_
        have hev : ∀ᶠ q : ℝ × Circle in 𝓝[>] 0 ×ˢ 𝓝 u,
            0 < q.1 ∧ q.1 < 1 / 2 ∧ (q.2 : ℂ).re < 0 := by
          filter_upwards [prod_mem_prod (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))
            ((isOpen_lt (Complex.continuous_re.comp continuous_subtype_val)
              continuous_const).mem_nhds h)] with q hq
          exact ⟨hq.1.1, hq.1.2, hq.2⟩
        filter_upwards [hev] with q hq
        obtain ⟨hq1, hq2, hq3⟩ := hq
        have hlow : -1 ≤ (q.2 : ℂ).re :=
          (abs_le.1 ((Complex.abs_re_le_norm _).trans_eq (Circle.norm_coe _))).1
        refine Φ.image_strip (k - 1) ⟨_, ⟨?_, ?_⟩, rfl⟩
        · show _ ∈ Icc _ _
          simp only [sideSpot, cond_false, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero]
          push_cast
          constructor <;> nlinarith
        · rintro ⟨m, n, hm, -⟩
          simp only [sideSpot, cond_false, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero] at hm
          have a : (k : ℝ) - 1 < m := by nlinarith
          have b : (m : ℝ) < k := by nlinarith
          have a' : k - 1 < m := by exact_mod_cast a
          have b' : m < k := by exact_mod_cast b
          omega
      have hD' := hboth _ hpart hmem
      rw [← hu, Φ.bank_mem_dividing _ (sideSpot_mem k false)] at hD'
      exact absurd hD' h.ne
  · left
    obtain ⟨z, hz, rfl⟩ : x ∈ Φ.chart '' spotsᶜ := by rw [Φ.image_chart]; exact ⟨hx.2, hD⟩
    set m := ⌊2 * z.re⌋
    have h1 := Int.floor_le (2 * z.re)
    have h2 := Int.lt_floor_add_one (2 * z.re)
    -- a strip of the right part with the point
    obtain ⟨m', hm', hzm⟩ : ∃ m', stripPart m' = i ∧ z ∈ spotStrip m' := by
      have hzm : z ∈ spotStrip m := ⟨by linarith, by linarith⟩
      by_cases hm : stripPart m = i
      · exact ⟨m, hm, hzm⟩
      obtain ⟨j, hj⟩ := (Φ.chart_mem_dividing z hz).1
        (hboth m hm (Φ.image_strip m ⟨z, ⟨hzm, hz⟩, rfl⟩))
      have hjm : j = m := by
        refine le_antisymm (Int.le_floor.2 (by linarith)) ?_
        have : (m : ℝ) < j + 1 := by linarith
        exact_mod_cast Int.lt_add_one_iff.1 (by exact_mod_cast this)
      rw [hjm] at hj
      refine ⟨m - 1, ?_, show z.re ∈ Icc _ _ by push_cast; constructor <;> linarith⟩
      have hpar : Even m ↔ ¬Even (m - 1) := by simp
      rw [← hk] at hm ⊢
      unfold stripPart at hm ⊢
      split_ifs at hm ⊢ <;> simp_all
    obtain ⟨t, ht⟩ : (2 : ℤ) ∣ m' - k := by
      rw [← hk] at hm'
      unfold stripPart at hm'
      split_ifs at hm' with a b b
      · exact even_iff_two_dvd.1 (a.sub b)
      · exact absurd hm' (by decide)
      · exact absurd hm' (by decide)
      · exact even_iff_two_dvd.1 ((Int.not_even_iff_odd.1 a).sub_odd (Int.not_even_iff_odd.1 b))
    have ht' : (m' : ℝ) = k + 2 * t := by
      have : m' = k + 2 * t := by omega
      exact_mod_cast this
    have hz' : z - t ∉ spots := fun ⟨a, b, ha, hb⟩ => hz ⟨a + 2 * t, b, by
      push_cast
      simp at ha
      linarith, by simpa using hb⟩
    refine ⟨z - t, ⟨show (z - t).re ∈ Icc _ _ from ?_, hz'⟩, ?_⟩
    · obtain ⟨a, b⟩ := hzm
      simp only [Complex.sub_re, Complex.intCast_re]
      rw [ht'] at a b
      constructor <;> linarith
    · exact ((Φ.chart_eq_iff z hz _ hz').2 ⟨-t, 0, by push_cast; ring⟩).symm

/-- The value of the part map on the chart. -/
def chartValue (k : ℤ) (i : Fin 3) (ℓ : ℂ → ℝ) (z : ℂ) : (Circle × Circle) × ℝ :=
  ((Circle.exp (2 * π * (2 * z.re - k)), Circle.exp (2 * π * partHeight z)),
    ℓ z - α i * (2 * z.re - k) - β i * partHeight z)

/-- The value of the part map on the bank. -/
def bankValue (r : ℝ → ℝ) (θ : ℝ) : (Circle × Circle) × ℝ :=
  ((1, Circle.exp (2 * π * bankLevel (Circle.exp θ))), r θ)

/-- The torus coordinates of the polar chart. -/
def polarCoord (k : ℤ) (right : Bool) (q : ℝ × ℝ) : ℝ × ℝ :=
  if 0 < q.1 then
    (2 * (sideSpot k right + q.1 * (sideDir right q.2 : ℂ)).re - k,
      partHeight (sideSpot k right + q.1 * (sideDir right q.2 : ℂ)))
  else (cond right 1 0, bankLevel (Circle.exp q.2))

theorem continuousOn_polarCoord (k : ℤ) (right : Bool) :
    ContinuousOn (polarCoord k right) (Icc 0 (1 / 8) ×ˢ Icc (-(π / 2)) (π / 2)) := by
  have hdir := continuous_sideDir right
  have hpt := continuous_sidePoint k right
  rintro ⟨q, θ⟩ ⟨hq, hθ⟩
  rcases hq.1.eq_or_lt with h0 | h0
  · obtain rfl : q = 0 := h0.symm
    refine ((?_ : ContinuousWithinAt (polarCoord k right) ({0} ×ˢ univ) (0, θ)).union
      (?_ : ContinuousWithinAt (polarCoord k right) (Ioi 0 ×ˢ univ) (0, θ))).mono ?_
    · refine ContinuousWithinAt.congr
        (f := fun x : ℝ × ℝ => ((cond right 1 0 : ℝ), bankLevel (Circle.exp x.2))) ?_
        (fun x hx => ?_) ?_
      · refine (continuous_const.prodMk ?_).continuousWithinAt
        unfold bankLevel
        have := continuous_bankHeight
        fun_prop
      · rw [polarCoord, hx.1, if_neg (lt_irrefl _)]
      · rw [polarCoord, if_neg (lt_irrefl _)]
    · have hval : polarCoord k right (0, θ) = (cond right 1 0, bankLevel (sideDir right θ)) := by
        rw [bankLevel_sideDir]
        exact if_neg (lt_irrefl _)
      rw [ContinuousWithinAt, hval]
      have h1 : Tendsto (fun x : ℝ × ℝ =>
          2 * (sideSpot k right + x.1 * (sideDir right x.2 : ℂ)).re - k)
          (𝓝[Ioi 0 ×ˢ univ] ((0 : ℝ), θ)) (𝓝 (cond right 1 0)) := by
        have h := (((Complex.continuous_re.comp hpt).const_mul 2).sub
          (continuous_const : Continuous fun _ : ℝ × ℝ => (k : ℝ))).tendsto ((0 : ℝ), θ)
        refine (h.mono_left nhdsWithin_le_nhds).trans_eq (congrArg 𝓝 ?_)
        cases right <;> simp [sideSpot] <;> ring
      have h2 : Tendsto (fun x : ℝ × ℝ =>
          partHeight (sideSpot k right + x.1 * (sideDir right x.2 : ℂ)))
          (𝓝[Ioi 0 ×ˢ univ] ((0 : ℝ), θ)) (𝓝 (bankLevel (sideDir right θ))) := by
        refine (tendsto_partHeight_bank (sideSpot_mem k right) rfl (sideDir right θ)).comp
          (g := fun q : ℝ × Circle => partHeight (sideSpot k right + q.1 * q.2))
          (f := fun x : ℝ × ℝ => (x.1, sideDir right x.2)) ?_
        rw [nhdsWithin_prod_eq, nhdsWithin_univ]
        exact Tendsto.prodMap tendsto_id (hdir.tendsto θ)
      refine (h1.prodMk_nhds h2).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact (if_pos hx.1).symm
    · rintro ⟨x, y⟩ ⟨hx, -⟩
      rcases hx.1.eq_or_lt with e | e
      · exact Or.inl ⟨e.symm, trivial⟩
      · exact Or.inr ⟨e, trivial⟩
  · refine ContinuousAt.continuousWithinAt ?_
    have hev : (fun x : ℝ × ℝ => (2 * (sideSpot k right + x.1 * (sideDir right x.2 : ℂ)).re - k,
        partHeight (sideSpot k right + x.1 * (sideDir right x.2 : ℂ)))) =ᶠ[
        𝓝 (q, θ)] polarCoord k right := by
      filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds h0] with x hx
      exact (if_pos hx).symm
    refine ContinuousAt.congr (ContinuousAt.prodMk
      (((Complex.continuous_re.comp hpt).const_mul 2).sub continuous_const).continuousAt ?_) hev
    exact ContinuousAt.comp' (continuousAt_partHeight ((side_point_mem k right hq hθ).2 h0))
      hpt.continuousAt

/-- The part map at the bank: the winding defect lifted from the half disc. -/
theorem exists_bankLift {k : ℤ} {i : Fin 3} (hk : stripPart k = i) {W : M → Circle}
    (hW : ContinuousOn W (Φ.part i)) {ℓ : ℂ → ℝ} (hℓ : ContinuousOn ℓ (spotStrip k \ spots))
    (hWℓ : ∀ z ∈ spotStrip k \ spots, W (Φ.chart z) = Circle.exp (2 * π * ℓ z))
    (hends : ∀ z ∉ spots, (z.re = k / 2 → ℓ z = (β i * ⌊z.im⌋ : ℤ)) ∧
      (z.re = (k + 1) / 2 → ℓ z = (α i + β i * ⌊z.im⌋ : ℤ))) :
    (∀ right, ∀ θ ∈ Icc (-(π / 2)) (π / 2),
        Φ.bank (sideSpot k right) (sideDir right θ) =
          Φ.bank (sideSpot k false) (Circle.exp θ) ∧
        Φ.bank (sideSpot k false) (Circle.exp θ) ∈ Φ.part i ∩ L) ∧
    ∃ r : ℝ → ℝ, ContinuousOn r (Icc (-(π / 2)) (π / 2)) ∧ r (-(π / 2)) = 0 ∧ r (π / 2) = 0 ∧
      (∀ θ ∈ Icc (-(π / 2)) (π / 2), W (Φ.bank (sideSpot k false) (Circle.exp θ)) =
        Circle.exp (2 * π * r θ) *
          Circle.exp (2 * π * bankLevel (Circle.exp θ)) ^ β i) ∧
      ∀ right, ContinuousOn (fun q : ℝ × ℝ =>
        if 0 < q.1 then (chartValue (α := α) (β := β) k i ℓ
          (sideSpot k right + q.1 * (sideDir right q.2 : ℂ))).2
        else r q.2) (Icc 0 (1 / 8) ×ˢ Icc (-(π / 2)) (π / 2)) := by
  set S : Set (ℝ × ℝ) := Icc 0 (1 / 8) ×ˢ Icc (-(π / 2)) (π / 2) with hS
  have hπ := pi_pos
  have hi0 : i ≠ 0 := hk ▸ (by unfold stripPart; split_ifs <;> decide)
  have hbank : ∀ right θ, Φ.bank (sideSpot k right) (sideDir right θ) =
      Φ.bank (sideSpot k false) (Circle.exp θ) := by
    intro right θ
    cases right
    · rfl
    · rw [show sideSpot k true = sideSpot k false + ((1 / 2 : ℝ) : ℂ) from
        Complex.ext (by simp [sideSpot]; ring) (by simp [sideSpot])]
      exact Φ.bank_half _ (sideSpot_mem k false) _ _
        (by rw [sideDir_re, re_exp, cond_true]) (by rw [sideDir_im, im_exp])
  have hmem : ∀ right, ∀ q ∈ S, Φ.polarChart k right q ∈ Φ.part i := by
    rintro right ⟨q, θ⟩ ⟨hq, hθ⟩
    have hpos : ∀ x ∈ Ioc (0 : ℝ) (1 / 8), Φ.polarChart k right (x, θ) ∈ Φ.part i := fun x hx => by
      rw [polarChart, if_pos hx.1]
      exact hk ▸ Φ.image_strip k ⟨_, ⟨(side_point_mem k right (Ioc_subset_Icc_self hx) hθ).1,
        (side_point_mem k right (Ioc_subset_Icc_self hx) hθ).2 hx.1⟩, rfl⟩
    rcases hq.1.eq_or_lt with h0 | h0
    · obtain rfl : q = 0 := h0.symm
      have hcl : ((0 : ℝ), θ) ∈ closure (Ioc (0 : ℝ) (1 / 8) ×ˢ ({θ} : Set ℝ)) := by
        rw [closure_prod_eq, closure_Ioc (by norm_num), closure_singleton]
        exact ⟨hq, rfl⟩
      have hsub : Ioc (0 : ℝ) (1 / 8) ×ˢ ({θ} : Set ℝ) ⊆ S := by
        rintro ⟨a, b⟩ ⟨ha, rfl⟩
        exact ⟨Ioc_subset_Icc_self ha, hθ⟩
      refine (Φ.isClosed_part i hi0).closure_subset_iff.2 (image_subset_iff.2 ?_)
        ((((Φ.continuousOn_polarChart k right) (0, θ) ⟨hq, hθ⟩).mono hsub).mem_closure_image hcl)
      rintro ⟨a, b⟩ ⟨ha, rfl⟩
      exact hpos a ha
    · exact hpos q ⟨h0, hq.2⟩
  have hlift : ∀ right, ∃ r : ℝ × ℝ → ℝ, Continuous r ∧
      (∀ q ∈ S, 0 < q.1 → r q = (chartValue (α := α) (β := β) k i ℓ
        (sideSpot k right + q.1 * (sideDir right q.2 : ℂ))).2) ∧
      (r (0, -(π / 2)) = 0 ∧ r (0, π / 2) = 0) ∧
      ∀ θ ∈ Icc (-(π / 2)) (π / 2), W (Φ.bank (sideSpot k false) (Circle.exp θ)) =
        Circle.exp (2 * π * r (0, θ)) * Circle.exp (2 * π * bankLevel (Circle.exp θ)) ^ β i := by
    intro right
    let F : ℝ × ℝ → Circle := fun q => W (Φ.polarChart k right q) *
      (Circle.exp (2 * π * ((α i : ℝ) * (polarCoord k right q).1 +
        (β i : ℝ) * (polarCoord k right q).2)))⁻¹
    have hc := continuousOn_polarCoord k right
    have hF : ContinuousOn F S := (hW.comp (Φ.continuousOn_polarChart k right) (hmem right)).mul
      (Circle.exp.continuous.comp_continuousOn (continuousOn_const.mul
        (((continuousOn_const.mul (continuous_fst.comp_continuousOn hc))).add
          (continuousOn_const.mul (continuous_snd.comp_continuousOn hc))))).inv
    have hcv : ∀ q ∈ S, 0 < q.1 → Circle.exp (2 * π * (chartValue (α := α) (β := β) k i ℓ
        (sideSpot k right + q.1 * (sideDir right q.2 : ℂ))).2) = F q := by
      rintro ⟨x, θ⟩ ⟨hx, hθ⟩ hpos
      simp only [F, polarChart, polarCoord, if_pos hpos, chartValue]
      rw [hWℓ _ ⟨(side_point_mem k right hx hθ).1, (side_point_mem k right hx hθ).2 hpos⟩,
        ← Circle.exp_neg, ← Circle.exp_add]
      congr 1
      ring
    have hq₀ : ((1 / 16 : ℝ), π / 2) ∈ S := ⟨⟨by norm_num, by norm_num⟩, ⟨by linarith, le_rfl⟩⟩
    obtain ⟨r, hr, hr0, hrF⟩ := exists_lift_rectangle (by norm_num) (by linarith) hF hq₀
      (hcv _ hq₀ (by norm_num))
    have heq : ∀ q ∈ S, 0 < q.1 → r q = (chartValue (α := α) (β := β) k i ℓ
        (sideSpot k right + q.1 * (sideDir right q.2 : ℂ))).2 := by
      intro q hq hpos
      set T : Set (ℝ × ℝ) := Ioc 0 (1 / 8) ×ˢ Icc (-(π / 2)) (π / 2)
      have hTS : T ⊆ S := prod_mono Ioc_subset_Icc_self subset_rfl
      have hpt : MapsTo (fun x : ℝ × ℝ => sideSpot k right + x.1 * (sideDir right x.2 : ℂ)) T
          (spotStrip k \ spots) := fun x hx =>
        ⟨(side_point_mem k right (Ioc_subset_Icc_self hx.1) hx.2).1,
          (side_point_mem k right (Ioc_subset_Icc_self hx.1) hx.2).2 hx.1.1⟩
      have hptc := continuous_sidePoint k right
      have hcc : ContinuousOn (fun x : ℝ × ℝ => r x - (chartValue (α := α) (β := β) k i ℓ
          (sideSpot k right + x.1 * (sideDir right x.2 : ℂ))).2) T := by
        refine hr.continuousOn.sub (ContinuousOn.sub (ContinuousOn.sub
          (hℓ.comp hptc.continuousOn hpt) (continuousOn_const.mul
          (((Complex.continuous_re.comp hptc).const_mul 2).sub continuous_const).continuousOn)) ?_)
        exact continuousOn_const.mul fun x hx =>
          (ContinuousAt.comp (g := partHeight)
            (f := fun x : ℝ × ℝ => sideSpot k right + x.1 * (sideDir right x.2 : ℂ))
            (continuousAt_partHeight (hpt hx).2) hptc.continuousAt).continuousWithinAt
      have h := eq_of_intValued ((convex_Ioc _ _).prod (convex_Icc _ _)).isPreconnected hcc
        (fun x hx => by
          obtain ⟨n, hn⟩ := exists_int_of_exp_eq
            ((hrF x (hTS hx)).trans (hcv x (hTS hx) hx.1.1).symm)
          exact ⟨n, by linarith⟩)
        (show q ∈ T from ⟨⟨hpos, hq.1.2⟩, hq.2⟩)
        (show ((1 / 16 : ℝ), π / 2) ∈ T from ⟨⟨by norm_num, by norm_num⟩, hq₀.2⟩)
      rw [hr0, sub_self] at h
      exact sub_eq_zero.1 h
    refine ⟨r, hr, heq, ?_, fun θ hθ => ?_⟩
    · -- the ends lie on the edge
      have hend : ∀ θ, θ ∈ Icc (-(π / 2)) (π / 2) → cos θ = 0 → r (0, θ) = 0 := by
        intro θ hθ hcos
        have h1 : EqOn (fun x => r (x, θ)) (fun _ => 0) (Ioc 0 (1 / 8)) := by
          intro x hx
          have hin := side_point_mem k right (Ioc_subset_Icc_self hx) hθ
          show r (x, θ) = 0
          rw [heq (x, θ) ⟨Ioc_subset_Icc_self hx, hθ⟩ hx.1]
          set z := sideSpot k right + x * (sideDir right θ : ℂ) with hzdef
          have hre : z.re = cond right (((k : ℝ) + 1) / 2) ((k : ℝ) / 2) := by
            rw [hzdef, Complex.add_re, Complex.re_ofReal_mul, sideDir_re]
            cases right <;> simp [sideSpot, hcos]
          have hph := partHeight_edge (hin.2 hx.1) (m := cond right (k + 1) k)
            (by rw [hre]; cases right <;> simp)
          simp only [chartValue]
          rw [hph]
          cases right <;> simp only [cond_true, cond_false] at hre
          · rw [(hends z (hin.2 hx.1)).1 hre, hre]
            push_cast
            ring
          · rw [(hends z (hin.2 hx.1)).2 hre, hre]
            push_cast
            ring
        have h2 := h1.closure (hr.comp (continuous_id.prodMk continuous_const)) continuous_const
        rw [closure_Ioc (by norm_num)] at h2
        exact h2 ⟨le_rfl, by norm_num⟩
      exact ⟨hend _ ⟨le_rfl, by linarith⟩ (by simp),
        hend _ ⟨by linarith, le_rfl⟩ cos_pi_div_two⟩
    · have h := hrF (0, θ) ⟨⟨le_rfl, by norm_num⟩, hθ⟩
      simp only [F, polarChart, polarCoord, if_neg (lt_irrefl (0 : ℝ)), hbank] at h
      rw [eq_mul_inv_iff_mul_eq] at h
      rw [← h]
      congr 1
      have hβ : ∀ t : ℝ, Circle.exp t ^ β i = Circle.exp (β i * t) := fun t => by
        rw [← Circle.exp_zsmul, zsmul_eq_mul]
      rw [hβ]
      cases right
      · simp only [cond_false]
        congr 1
        ring
      · simp only [cond_true]
        refine Circle.exp_eq_exp.2 ⟨α i, ?_⟩
        ring
  refine ⟨fun right θ hθ => ⟨hbank right θ, ?_⟩, ?_⟩
  · refine ⟨?_, ?_⟩
    · have := hmem false (0, θ) ⟨⟨le_rfl, by norm_num⟩, hθ⟩
      rwa [polarChart, if_neg (lt_irrefl _), hbank] at this
    · exact (Φ.range_bank _ (sideSpot_mem k false) ▸ mem_range_self _ :
        Φ.bank (sideSpot k false) (Circle.exp θ) ∈ D ∩ L).2
  obtain ⟨r, hr, hreq, hr0, hrW⟩ := hlift false
  refine ⟨fun θ => r (0, θ), (hr.comp (continuous_const.prodMk continuous_id)).continuousOn,
    hr0.1, hr0.2, hrW, fun right => ?_⟩
  obtain ⟨r', hr', hreq', hr0', hrW'⟩ := hlift right
  have hsame : ∀ θ ∈ Icc (-(π / 2)) (π / 2), r' (0, θ) = r (0, θ) := by
    intro θ hθ
    have h := eq_of_intValued isPreconnected_Icc
      (((hr'.comp (continuous_const.prodMk continuous_id)).sub
        (hr.comp (continuous_const.prodMk continuous_id))).continuousOn)
      (fun x hx => by
        obtain ⟨n, hn⟩ := exists_int_of_exp_eq
          (mul_right_cancel ((hrW' x hx).symm.trans (hrW x hx)))
        exact ⟨n, by simp only [Pi.sub_apply, comp_apply, id]; linarith⟩)
      hθ (show π / 2 ∈ Icc (-(π / 2)) (π / 2) from ⟨by linarith, le_rfl⟩)
    simp only [Pi.sub_apply, comp_apply, id, hr0.2, hr0'.2, sub_self] at h
    linarith
  refine hr'.continuousOn.congr fun q hq => ?_
  rcases hq.1.1.eq_or_lt with h0 | h0
  · obtain ⟨x, θ⟩ := q
    obtain rfl : x = 0 := h0.symm
    rw [if_neg (lt_irrefl _), hsame θ hq.2]
  · rw [if_pos h0, hreq' q hq h0]

open Classical in
/-- The map of a point of the part: from the chart if it can, else from the bank. -/
def partValue (k : ℤ) (i : Fin 3) (ℓ : ℂ → ℝ) (r : ℝ → ℝ) (x : M) : (Circle × Circle) × ℝ :=
  if h : ∃ z ∈ spotStrip k \ spots, Φ.chart z = x then
    chartValue (α := α) (β := β) k i ℓ h.choose
  else if h : ∃ θ ∈ Icc (-(π / 2)) (π / 2), Φ.bank (sideSpot k false) (Circle.exp θ) = x then
    bankValue r h.choose
  else ((1, 1), 0)

/-- **The torus of a part, with its coordinates**: twice the real part and the collapsed
height. -/
theorem exists_partMap_chart [T2Space M] {i : Fin 3} (hi : i ≠ 0) :
    ∃ (W : M → Circle) (G : M → Circle × Circle) (R : M → ℝ), ContinuousOn W (Φ.part i) ∧
      (∀ x ∈ Φ.part i ∩ D', W x = 1) ∧ ContinuousOn G (Φ.part i ∩ L) ∧
      (∀ x ∈ Φ.part i ∩ L, G x = 1 ↔ x ∈ D') ∧ InjOn G ((Φ.part i ∩ L) \ D') ∧
      G '' (Φ.part i ∩ L) = univ ∧ (∀ x ∈ Φ.part i ∩ D ∩ L, (G x).1 = 1) ∧
      ContinuousOn R (Φ.part i ∩ L) ∧ (∀ x ∈ Φ.part i ∩ D' ∩ L, R x = 0) ∧
      (∀ x ∈ Φ.part i ∩ L,
        W x = Circle.exp (2 * π * R x) * (G x).1 ^ α i * (G x).2 ^ β i) ∧
      (∀ k : ℤ, stripPart k = i → ∃ ℓ : ℂ → ℝ, ContinuousOn ℓ (spotStrip k \ spots) ∧
        (∀ z ∈ spotStrip k \ spots, W (Φ.chart z) = Circle.exp (2 * π * ℓ z)) ∧
        ∀ z ∉ spots, (z.re = k / 2 → ℓ z = (β i * ⌊z.im⌋ : ℤ)) ∧
          (z.re = (k + 1) / 2 → ℓ z = (α i + β i * ⌊z.im⌋ : ℤ))) ∧
      ∀ k : ℤ, stripPart k = i → ∀ z ∈ spotStrip k \ spots,
        G (Φ.chart z) = (Circle.exp (2 * π * (2 * z.re)), Circle.exp (2 * π * partHeight z)) := by
  obtain ⟨k, hk⟩ : ∃ k, stripPart k = i := by
    fin_cases i
    · exact absurd rfl hi
    · exact ⟨0, rfl⟩
    · exact ⟨1, by simp [stripPart]⟩
  obtain ⟨W, hW, hW1, hlifts⟩ := Φ.part_winding i hi
  obtain ⟨ℓ, hℓ, hWℓ, hends⟩ := hlifts k hk
  obtain ⟨hbank, r, hr, hrlo, hrhi, hrW, hrpolar⟩ := Φ.exists_bankLift hk hW hℓ hWℓ hends
  set P := Φ.part i ∩ L
  set V := Φ.partValue k i ℓ r
  have hexp : ∀ (t : ℝ) (n : ℤ), Circle.exp t ^ n = Circle.exp (n * t) := fun t n => by
    rw [← Circle.exp_zsmul, zsmul_eq_mul]
  -- the values
  have hVchart : ∀ z ∈ spotStrip k \ spots,
      V (Φ.chart z) = chartValue (α := α) (β := β) k i ℓ z := by
    intro z hz
    have h : ∃ w ∈ spotStrip k \ spots, Φ.chart w = Φ.chart z := ⟨z, hz, rfl⟩
    simp only [V, partValue, dif_pos h]
    obtain ⟨hw, he⟩ := h.choose_spec
    obtain ⟨n, hn⟩ := Φ.exists_eq_add_intCast hz hw he.symm
    rw [hn, chartValue, chartValue, Φ.lift_add_intCast hℓ hWℓ hends hz,
      partHeight_add_intCast hz.2, exp_two_pi_add_intCast]
    simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
    congr 1
    ring
  have hinjθ : InjOn (fun θ : ℝ => Circle.exp θ) (Icc (-(π / 2)) (π / 2)) := fun a ha b hb h => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
    have hπ := pi_pos
    have a1 : (-1 : ℝ) < m := by nlinarith [ha.1, hb.2]
    have a2 : (m : ℝ) < 1 := by nlinarith [ha.2, hb.1]
    have a1' : -1 < m := by exact_mod_cast a1
    have a2' : m < 1 := by exact_mod_cast a2
    obtain rfl : m = 0 := by omega
    simpa using hm
  have hVbank : ∀ θ ∈ Icc (-(π / 2)) (π / 2),
      V (Φ.bank (sideSpot k false) (Circle.exp θ)) = bankValue r θ := by
    intro θ hθ
    have hno : ¬∃ z ∈ spotStrip k \ spots,
        Φ.chart z = Φ.bank (sideSpot k false) (Circle.exp θ) := fun ⟨z, hz, he⟩ => by
      have h1 : Φ.bank (sideSpot k false) (Circle.exp θ) ∈ D ∩ L :=
        Φ.range_bank _ (sideSpot_mem k false) ▸ mem_range_self _
      exact (he ▸ Φ.chart_mem hz.2).2 h1.1
    have h : ∃ t ∈ Icc (-(π / 2)) (π / 2), Φ.bank (sideSpot k false) (Circle.exp t) =
        Φ.bank (sideSpot k false) (Circle.exp θ) := ⟨θ, hθ, rfl⟩
    simp only [V, partValue, dif_neg hno, dif_pos h]
    rw [hinjθ h.choose_spec.1 hθ (Φ.injective_bank _ (sideSpot_mem k false) h.choose_spec.2)]
  have hchartP : ∀ z ∈ spotStrip k \ spots, Φ.chart z ∈ P := fun z hz =>
    ⟨hk ▸ Φ.image_strip k ⟨z, hz, rfl⟩, (Φ.chart_mem hz.2).1⟩
  -- continuity
  set S : Set (ℝ × ℝ) := Icc 0 (1 / 8) ×ˢ Icc (-(π / 2)) (π / 2)
  have hpoly : ∀ right, ∀ q ∈ S, V (Φ.polarChart k right q) =
      ((Circle.exp (2 * π * (polarCoord k right q).1),
        Circle.exp (2 * π * (polarCoord k right q).2)),
        if 0 < q.1 then (chartValue (α := α) (β := β) k i ℓ
          (sideSpot k right + q.1 * (sideDir right q.2 : ℂ))).2 else r q.2) := by
    rintro right ⟨x, θ⟩ ⟨hx, hθ⟩
    rcases hx.1.eq_or_lt with h0 | h0
    · obtain rfl : x = 0 := h0.symm
      simp only [polarChart, polarCoord, if_neg (lt_irrefl (0 : ℝ)), (hbank right θ hθ).1,
        hVbank θ hθ, bankValue]
      cases right <;> simp [Circle.exp_two_pi]
    · simp only [polarChart, polarCoord, if_pos h0]
      rw [hVchart _ ⟨(side_point_mem k right hx hθ).1, (side_point_mem k right hx hθ).2 h0⟩]
      rfl
  have hcont : ContinuousOn V P := by
    have hbody : ContinuousOn V (Φ.chart '' stripBody k) := by
      refine continuousOn_image_of_comp (isCompact_stripBody k)
        (fun z hz => (Φ.continuousAt_chart (stripBody_subset k hz).2).continuousWithinAt) ?_
      refine ContinuousOn.congr (f := chartValue (α := α) (β := β) k i ℓ) ?_
        fun z hz => hVchart z (stripBody_subset k hz)
      have hph : ContinuousOn partHeight (stripBody k) := fun z hz =>
        (continuousAt_partHeight (stripBody_subset k hz).2).continuousWithinAt
      have hl := hℓ.mono (stripBody_subset k)
      unfold chartValue
      fun_prop
    have hside : ∀ right, ContinuousOn V (Φ.polarChart k right '' S) := fun right => by
      refine continuousOn_image_of_comp (isCompact_Icc.prod isCompact_Icc)
        (Φ.continuousOn_polarChart k right) ?_
      refine ContinuousOn.congr ?_ (hpoly right)
      have hc := continuousOn_polarCoord k right
      exact ((Circle.exp.continuous.comp_continuousOn (continuousOn_const.mul
        (continuous_fst.comp_continuousOn hc))).prodMk (Circle.exp.continuous.comp_continuousOn
          (continuousOn_const.mul (continuous_snd.comp_continuousOn hc)))).prodMk (hrpolar right)
    have hclosed : ∀ right, IsClosed (Φ.polarChart k right '' S) := fun right =>
      ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
        (Φ.continuousOn_polarChart k right)).isClosed
    refine ((hbody.union_of_isClosed ((hside false).union_of_isClosed (hside true) (hclosed _)
      (hclosed _)) (((isCompact_stripBody k).image_of_continuousOn fun z hz =>
        (Φ.continuousAt_chart (stripBody_subset k hz).2).continuousWithinAt).isClosed)
      ((hclosed _).union (hclosed _)))).mono ?_
    intro x hx
    rcases Φ.mem_part_cases hi hk hx with ⟨z, hz, rfl⟩ | ⟨θ, hθ, rfl⟩
    · -- shift into one period
      set n := round z.im
      have hn := abs_sub_round z.im
      set z' := z + (-n : ℤ) * I with hz'def
      have hz'ns : z' ∉ spots := fun ⟨a, b, ha, hb⟩ => hz.2 ⟨a, b + n, by
        simpa [hz'def] using ha, by
        simp [hz'def] at hb
        push_cast
        linarith⟩
      have hz'im : |z'.im| ≤ 1 / 2 := by simpa [hz'def, ← sub_eq_add_neg] using hn
      have hz' : z' ∈ spotStrip k \ spots :=
        ⟨show z'.re ∈ Icc ((k : ℝ) / 2) ((k + 1) / 2) by
          simpa [hz'def, spotStrip] using hz.1, hz'ns⟩
      rw [show Φ.chart z = Φ.chart z' from
        (Φ.chart_eq_iff z hz.2 z' hz'ns).2 ⟨0, -n, by simp [hz'def]⟩]
      have hnear : ∀ right, ‖z' - sideSpot k right‖ ≤ 1 / 8 →
          Φ.chart z' ∈ Φ.polarChart k right '' S := by
        intro right hle
        have hw : 0 ≤ (cond right (-1 : ℝ) 1) * (z' - sideSpot k right).re := by
          obtain ⟨h1, h2⟩ := hz'.1
          cases right <;> simp [sideSpot] <;> linarith
        obtain ⟨θ, hθ, he⟩ := exists_polar_half (w := ⟨(cond right (-1 : ℝ) 1) *
          (z' - sideSpot k right).re, (z' - sideSpot k right).im⟩) hw
        have hnorm : ‖(⟨(cond right (-1 : ℝ) 1) * (z' - sideSpot k right).re,
            (z' - sideSpot k right).im⟩ : ℂ)‖ = ‖z' - sideSpot k right‖ := by
          rw [Complex.norm_def, Complex.norm_def]
          congr 1
          cases right <;> simp [Complex.normSq_apply]; ring
        rw [hnorm] at he
        have hpos : 0 < ‖z' - sideSpot k right‖ := norm_pos_iff.2 fun e =>
          hz'ns (sub_eq_zero.1 e ▸ sideSpot_mem k right)
        refine ⟨(_, θ), ⟨⟨norm_nonneg _, hle⟩, hθ⟩, ?_⟩
        rw [polarChart, if_pos hpos]
        congr 1
        have her := congrArg Complex.re he
        have hei := congrArg Complex.im he
        simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, re_exp,
          im_exp, zero_mul, sub_zero, add_zero] at her hei
        refine Complex.ext ?_ ?_
        · rw [Complex.add_re, Complex.re_ofReal_mul, sideDir_re]
          cases right <;> simp at her ⊢ <;> linarith
        · rw [Complex.add_im, Complex.im_ofReal_mul, sideDir_im]
          cases right <;> simp at hei ⊢ <;> linarith
      by_cases hF : ‖z' - sideSpot k false‖ ≤ 1 / 8
      · exact Or.inr (Or.inl (hnear false hF))
      by_cases hT : ‖z' - sideSpot k true‖ ≤ 1 / 8
      · exact Or.inr (Or.inr (hnear true hT))
      exact Or.inl ⟨z', ⟨hz'.1, ⟨(abs_le.1 hz'im).1, (abs_le.1 hz'im).2⟩, fun right => by
        cases right <;> linarith⟩, rfl⟩
    · exact Or.inr (Or.inl ⟨(0, θ), ⟨⟨le_rfl, by norm_num⟩, hθ⟩, if_neg (lt_irrefl _)⟩)
  refine ⟨W, fun x => (V x).1, fun x => (V x).2, hW, hW1, continuous_fst.comp_continuousOn hcont,
    fun x hx => ?_, ?_, ?_, ?_, continuous_snd.comp_continuousOn hcont, ?_, fun x hx => ?_, hlifts,
    fun k' hk' z hz => ?_⟩
  · -- the dividing circle goes to the point
    rcases Φ.mem_part_cases hi hk hx with ⟨z, hz, rfl⟩ | ⟨θ, hθ, rfl⟩
    · simp only [hVchart z hz, chartValue, Φ.chart_mem_dividing z hz.2]
      constructor
      · intro h
        obtain ⟨n, hn⟩ := exists_int_of_exp_eq ((congrArg Prod.fst h).trans
          (show (1 : Circle) = Circle.exp (2 * π * 0) by simp))
        exact ⟨k + n, by push_cast; linarith⟩
      · rintro ⟨m, hm⟩
        rw [partHeight_edge hz.2 hm, hm]
        ext1 <;> refine Circle.exp_eq_one.2 ?_
        · exact ⟨m - k, by push_cast; ring⟩
        · exact ⟨⌊z.im⌋, by ring⟩
    · simp only [hVbank θ hθ, bankValue, Φ.bank_mem_dividing _ (sideSpot_mem k false), re_exp]
      obtain ⟨hb1, hb2⟩ := abs_le.1 (abs_bankHeight_le (Circle.exp θ))
      constructor
      · intro h
        obtain ⟨n, hn⟩ := exists_int_of_exp_eq ((congrArg Prod.snd h).trans
          (show (1 : Circle) = Circle.exp (2 * π * 0) by simp))
        simp only [bankLevel] at hn
        have hcases : n = 0 ∨ n = -1 := by
          have a : (-2 : ℝ) < n := by linarith
          have b : (n : ℝ) < 1 := by linarith
          have a' : -2 < n := by exact_mod_cast a
          have b' : n < 1 := by exact_mod_cast b
          omega
        have hc := cos_nonneg_of_mem_Icc hθ
        rcases hcases with rfl | rfl
        · have := eq_of_bankHeight_eq (u := Circle.exp θ) (v := Circle.exp (π / 2))
            (by rw [bankHeight, bankHeight] at *; simp at hn ⊢; linarith)
            (by simp)
          rw [← re_exp, this, re_exp, cos_pi_div_two]
        · have := eq_of_bankHeight_eq (u := Circle.exp θ) (v := Circle.exp (-(π / 2)))
            (by rw [bankHeight, bankHeight] at *; simp at hn ⊢; linarith)
            (by simp)
          rw [← re_exp, this, re_exp, cos_neg, cos_pi_div_two]
      · intro hcos
        have hs : sin θ = 1 ∨ sin θ = -1 := by
          have := sin_sq_add_cos_sq θ
          rw [hcos] at this
          exact sq_eq_one_iff.1 (by linarith)
        refine Prod.ext rfl (Circle.exp_eq_one.2 ?_)
        rcases hs with hs | hs
        · exact ⟨0, by simp [bankLevel, bankHeight, hcos, hs]; norm_num⟩
        · exact ⟨-1, by simp [bankLevel, bankHeight, hcos, hs]; norm_num⟩
  · -- injectivity off it
    rintro x ⟨hx, hxD⟩ y ⟨hy, hyD⟩ h
    have key : ∀ z ∈ spotStrip k \ spots, Φ.chart z ∉ D' →
        2 * z.re - k ∈ Ioo (0 : ℝ) 1 ∧ 0 < width z.re := fun z hz hnd => by
      have hne : ∀ m : ℤ, z.re ≠ m / 2 := fun m hm =>
        hnd ((Φ.chart_mem_dividing z hz.2).2 ⟨m, hm⟩)
      obtain ⟨h1, h2⟩ := hz.1
      refine ⟨⟨?_, ?_⟩, lt_of_le_of_ne (width_mem _).1 fun e =>
        let ⟨m, hm⟩ := (width_eq_zero_iff _).1 e.symm
        hne m hm⟩
      · linarith [lt_of_le_of_ne h1 (Ne.symm (hne k))]
      · have := lt_of_le_of_ne h2 (by simpa using hne (k + 1))
        linarith
    have mixed : ∀ z ∈ spotStrip k \ spots, ∀ θ ∈ Icc (-(π / 2)) (π / 2), Φ.chart z ∉ D' →
        (V (Φ.chart z)).1 ≠ (V (Φ.bank (sideSpot k false) (Circle.exp θ))).1 := by
      intro z hz θ hθ hnd he
      rw [hVchart z hz, hVbank θ hθ] at he
      obtain ⟨n, hn⟩ := exists_int_of_exp_eq ((congrArg Prod.fst he).trans
        (show (1 : Circle) = Circle.exp (2 * π * 0) by simp))
      obtain ⟨⟨a1, a2⟩, -⟩ := key z hz hnd
      have a : (0 : ℝ) < n := by linarith
      have b : (n : ℝ) < 1 := by linarith
      have a' : (0 : ℤ) < n := by exact_mod_cast a
      have b' : n < 1 := by exact_mod_cast b
      omega
    rcases Φ.mem_part_cases hi hk hx with ⟨z, hz, rfl⟩ | ⟨θ, hθ, rfl⟩ <;>
      rcases Φ.mem_part_cases hi hk hy with ⟨w, hw, rfl⟩ | ⟨φ, hφ, rfl⟩
    · simp only [hVchart z hz, hVchart w hw, chartValue, Prod.mk.injEq] at h
      obtain ⟨n, hn⟩ := exists_int_of_exp_eq h.1
      obtain ⟨m, hm⟩ := exists_int_of_exp_eq h.2
      obtain ⟨⟨a1, a2⟩, hwz⟩ := key z hz hxD
      obtain ⟨⟨b1, b2⟩, -⟩ := key w hw hyD
      have hn0 : n = 0 := by
        have a : (-1 : ℝ) < n := by linarith
        have b : (n : ℝ) < 1 := by linarith
        have a' : -1 < n := by exact_mod_cast a
        have b' : n < 1 := by exact_mod_cast b
        omega
      have hre : z.re = w.re := by rw [hn0] at hn; simp at hn; linarith
      rw [partHeight, partHeight, ← collapse_add_int, ← hre] at hm
      have hψ : (liftPoint z).2 = (liftPoint w).2 + m := by
        rcases lt_trichotomy ((liftPoint z).2 - 1 / 2) ((liftPoint w).2 - 1 / 2 + m)
          with hl | hl | hl
        · exact absurd hm (collapse_strictMono hwz hl).ne
        · linarith
        · exact absurd hm (collapse_strictMono hwz hl).ne'
      refine (Φ.chart_eq_iff z hz.2 w hw.2).2 ⟨0, -m, ?_⟩
      have hzim := collapse_liftPoint z
      rw [hψ, collapse_add_int, hre, collapse_liftPoint] at hzim
      refine Complex.ext (by simp [hre]) ?_
      simp
      linarith
    · exact absurd h (mixed z hz φ hφ hxD)
    · exact absurd h.symm (mixed w hw θ hθ hyD)
    · simp only [hVbank θ hθ, hVbank φ hφ, bankValue, Prod.mk.injEq] at h
      obtain ⟨n, hn⟩ := exists_int_of_exp_eq h.2
      simp only [bankLevel] at hn
      have hlt : ∀ t ∈ Icc (-(π / 2)) (π / 2),
          Φ.bank (sideSpot k false) (Circle.exp t) ∉ D' → |bankHeight (Circle.exp t)| < 1 / 4 := by
        intro t ht hnd
        refine lt_of_le_of_ne (abs_bankHeight_le _) fun e => hnd ?_
        rw [Φ.bank_mem_dividing _ (sideSpot_mem k false)]
        by_contra hre
        rw [bankHeight, abs_div, abs_of_pos (mul_pos four_pos (bank_denom_pos _)),
          div_eq_iff (mul_pos four_pos (bank_denom_pos _)).ne'] at e
        nlinarith [abs_pos.2 hre, pi_pos]
      obtain ⟨a1, a2⟩ := abs_lt.1 (hlt θ hθ hxD)
      obtain ⟨b1, b2⟩ := abs_lt.1 (hlt φ hφ hyD)
      have hn0 : n = 0 := by
        have a : (-1 : ℝ) < n := by linarith
        have b : (n : ℝ) < 1 := by linarith
        have a' : -1 < n := by exact_mod_cast a
        have b' : n < 1 := by exact_mod_cast b
        omega
      rw [eq_of_bankHeight_eq (u := Circle.exp θ) (v := Circle.exp φ)
        (by rw [hn0] at hn; simp at hn; linarith) (by
          rw [re_exp, re_exp]
          exact mul_nonneg (cos_nonneg_of_mem_Icc hθ) (cos_nonneg_of_mem_Icc hφ))]
  · -- surjectivity
    refine eq_univ_of_forall fun ⟨a, b⟩ => ?_
    obtain ⟨s, rfl⟩ := Circle.exp_surjective a
    obtain ⟨t, rfl⟩ := Circle.exp_surjective b
    obtain ⟨f, hf0, hf1, hfe⟩ : ∃ f : ℝ, 0 ≤ f ∧ f < 1 ∧
        Circle.exp (2 * π * f) = Circle.exp s :=
      ⟨Int.fract (s / (2 * π)), Int.fract_nonneg _, Int.fract_lt_one _,
        Circle.exp_eq_exp.2 ⟨-⌊s / (2 * π)⌋, by
          rw [Int.fract, mul_sub, mul_div_cancel₀ _ two_pi_pos.ne']
          push_cast
          ring⟩⟩
    rcases hf0.eq_or_lt with h0 | h0
    · -- on the bank
      have hc : ContinuousOn (fun θ => bankLevel (Circle.exp θ)) (Icc (-(π / 2)) (π / 2)) := by
        unfold bankLevel
        have := continuous_bankHeight
        fun_prop
      have hlo : bankLevel (Circle.exp (-(π / 2))) = -1 := by
        simp [bankLevel, bankHeight]
        norm_num
      have hhi : bankLevel (Circle.exp (π / 2)) = 0 := by
        simp [bankLevel, bankHeight]
        norm_num
      obtain ⟨θ, hθ, he⟩ := intermediate_value_Icc (by linarith [pi_pos]) hc
        (show Int.fract (t / (2 * π)) - 1 ∈ Icc _ _ by
          rw [hlo, hhi]
          exact ⟨by linarith [Int.fract_nonneg (t / (2 * π))],
            by linarith [Int.fract_lt_one (t / (2 * π))]⟩)
      refine ⟨_, (hbank false θ hθ).2, ?_⟩
      simp only [hVbank θ hθ, bankValue]
      rw [show bankLevel (Circle.exp θ) = _ from he, ← hfe, ← h0]
      refine Prod.ext (by simp) (Circle.exp_eq_exp.2 ⟨-⌊t / (2 * π)⌋ - 1, ?_⟩)
      rw [Int.fract, mul_sub, mul_sub, mul_div_cancel₀ _ two_pi_pos.ne']
      push_cast
      ring
    · -- off it
      set x : ℝ := (k + f) / 2 with hxdef
      obtain ⟨ψ, hψ⟩ := exists_collapse_eq x (t / (2 * π))
      have hx : 0 < width x := by
        refine lt_of_le_of_ne (width_mem _).1 fun e => ?_
        obtain ⟨m, hm⟩ := (width_eq_zero_iff _).1 e.symm
        have a : (k : ℝ) < m := by linarith
        have b : (m : ℝ) < k + 1 := by linarith
        have a' : k < m := by exact_mod_cast a
        have b' : m < k + 1 := by exact_mod_cast b
        omega
      have hns : (x, ψ + 1 / 2) ∉ slits := fun h => hx.ne' (abs_eq_zero.2 h.1)
      set z : ℂ := ⟨x, collapse x (ψ + 1 / 2)⟩
      have hz : z ∈ spotStrip k \ spots := ⟨show x ∈ Icc _ _ by constructor <;> linarith,
        fun h => hns ((collapse_mem_spots_iff _ _).1 h)⟩
      refine ⟨_, hchartP z hz, ?_⟩
      simp only [hVchart z hz, chartValue, partHeight, z, liftPoint_collapse hns]
      refine Prod.ext ?_ ?_
      · simp only [← hfe]
        congr 1
        ring
      · simp only [add_sub_cancel_right, hψ]
        rw [mul_div_cancel₀ _ two_pi_pos.ne']
  · -- the bottom circle
    rintro x ⟨⟨hxi, hxD⟩, hxL⟩
    rcases Φ.mem_part_cases hi hk ⟨hxi, hxL⟩ with ⟨z, hz, rfl⟩ | ⟨θ, hθ, rfl⟩
    · exact absurd hxD (Φ.chart_mem hz.2).2
    · simp [hVbank θ hθ, bankValue]
  · -- no defect on the dividing circle
    rintro x ⟨⟨hxi, hxD⟩, hxL⟩
    rcases Φ.mem_part_cases hi hk ⟨hxi, hxL⟩ with ⟨z, hz, rfl⟩ | ⟨θ, hθ, rfl⟩
    · obtain ⟨m, hm⟩ := (Φ.chart_mem_dividing z hz.2).1 hxD
      obtain ⟨h1, h2⟩ := hz.1
      simp only [hVchart z hz, chartValue, partHeight_edge hz.2 hm]
      have hm' : m = k ∨ m = k + 1 := by
        have a : (k : ℝ) ≤ m := by linarith
        have b : (m : ℝ) ≤ k + 1 := by linarith
        have a' : k ≤ m := by exact_mod_cast a
        have b' : m ≤ k + 1 := by exact_mod_cast b
        omega
      rcases hm' with rfl | rfl
      · rw [(hends z hz.2).1 hm, hm]
        push_cast
        ring
      · push_cast at hm
        rw [(hends z hz.2).2 hm, hm]
        push_cast
        ring
    · rw [Φ.bank_mem_dividing _ (sideSpot_mem k false), re_exp] at hxD
      simp only [hVbank θ hθ, bankValue]
      have hπ := pi_pos
      have hθ' : θ = -(π / 2) ∨ θ = π / 2 := by
        by_contra hc
        push Not at hc
        exact (cos_pos_of_mem_Ioo
          ⟨lt_of_le_of_ne hθ.1 (Ne.symm hc.1), lt_of_le_of_ne hθ.2 hc.2⟩).ne' hxD
      rcases hθ' with rfl | rfl
      · exact hrlo
      · exact hrhi
  · -- the winding
    rcases Φ.mem_part_cases hi hk hx with ⟨z, hz, rfl⟩ | ⟨θ, hθ, rfl⟩
    · simp only [hVchart z hz, chartValue, hWℓ z hz, hexp, ← Circle.exp_add]
      congr 1
      ring
    · simp [hVbank θ hθ, bankValue, hrW θ hθ]
  · -- the coordinates
    obtain ⟨m, hm⟩ : ∃ m : ℤ, k' = k + 2 * m := by
      obtain ⟨m, hm⟩ : Even (k' - k) := by
        have : stripPart k' = stripPart k := hk'.trans hk.symm
        unfold stripPart at this
        split_ifs at this with h1 h2 h2 <;>
          first
          | exact absurd this (by decide)
          | exact h1.sub h2
          | exact Int.even_sub.2 (iff_of_false h1 h2)
      exact ⟨m, by omega⟩
    have hz' : z + (-m : ℤ) ∈ spotStrip k \ spots := by
      refine ⟨?_, fun ⟨p, n, hp, hn⟩ => hz.2 ⟨p + 2 * m, n, ?_, by simpa using hn⟩⟩
      · obtain ⟨h1, h2⟩ := hz.1
        rw [hm] at h1 h2
        push_cast at h1 h2
        show (z + ((-m : ℤ) : ℂ)).re ∈ Icc ((k : ℝ) / 2) ((k + 1) / 2)
        simp
        constructor <;> linarith
      · simp at hp
        push_cast
        linarith
    have hph : partHeight (z + (-m : ℤ)) = partHeight z := by
      have := congrArg Prod.snd (liftPoint_add_int hz.2 (-m) 0)
      simp only [partHeight, Int.cast_zero, zero_mul, add_zero] at this ⊢
      rw [this, show (z + ((-m : ℤ) : ℂ)).re = z.re + ((-2 * m : ℤ) : ℝ) / 2 by simp; ring,
        collapse_add_half]
    rw [show Φ.chart z = Φ.chart (z + (-m : ℤ)) from
      (Φ.chart_eq_iff z hz.2 _ hz'.2).2 ⟨-m, 0, by simp⟩]
    refine (congrArg Prod.fst (hVchart _ hz')).trans (Prod.ext ?_ ?_)
    · simp only [chartValue]
      refine Circle.exp_eq_exp.2 ⟨-2 * m - k, ?_⟩
      simp
      ring
    · simp only [chartValue, hph]

/-- **The torus of a part.** -/
theorem exists_partMap [T2Space M] {i : Fin 3} (hi : i ≠ 0) :
    ∃ (W : M → Circle) (G : M → Circle × Circle) (R : M → ℝ), ContinuousOn W (Φ.part i) ∧
      (∀ x ∈ Φ.part i ∩ D', W x = 1) ∧ ContinuousOn G (Φ.part i ∩ L) ∧
      (∀ x ∈ Φ.part i ∩ L, G x = 1 ↔ x ∈ D') ∧ InjOn G ((Φ.part i ∩ L) \ D') ∧
      G '' (Φ.part i ∩ L) = univ ∧ (∀ x ∈ Φ.part i ∩ D ∩ L, (G x).1 = 1) ∧
      ContinuousOn R (Φ.part i ∩ L) ∧ (∀ x ∈ Φ.part i ∩ D' ∩ L, R x = 0) ∧
      (∀ x ∈ Φ.part i ∩ L,
        W x = Circle.exp (2 * π * R x) * (G x).1 ^ α i * (G x).2 ^ β i) ∧
      ∀ k : ℤ, stripPart k = i → ∃ ℓ : ℂ → ℝ, ContinuousOn ℓ (spotStrip k \ spots) ∧
        (∀ z ∈ spotStrip k \ spots, W (Φ.chart z) = Circle.exp (2 * π * ℓ z)) ∧
        ∀ z ∉ spots, (z.re = k / 2 → ℓ z = (β i * ⌊z.im⌋ : ℤ)) ∧
          (z.re = (k + 1) / 2 → ℓ z = (α i + β i * ⌊z.im⌋ : ℤ)) :=
  let ⟨W, G, R, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, _⟩ := Φ.exists_partMap_chart hi
  ⟨W, G, R, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁⟩

end LevelFrame

end Manifold3.SeifertIsotopy
