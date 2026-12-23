import Canon.Other.Proofs.Lemmas.Manifold.Surface.Baer.BandOfCoordinate
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Baer.QuarterChart

/-!
# Bands about the circles in the planes of symmetry

The vertical plane of symmetry cuts the standard surface in one circle over each gap between
consecutive holes, the horizontal one in the boundary circles of the planar region. Each has a
band: the first coordinate is the direction seen from a point of the axis, the second one is read
from the distance to the plane.

## Main results

* `Canon.StandardSurface.exists_meridianBand`: the band about the circle over a gap;
* `Canon.StandardSurface.exists_equatorBand`: the band about a boundary circle;
* `Canon.StandardSurface.axisPoint_cases`: the points of the axis on the surface.
-/

noncomputable section

open Set Filter Function Complex
open scoped Manifold Topology ContDiff Real

namespace Canon

/-- The point of the plane in the direction of a vector whose modulus is the exponential of a
number. -/
def rayPoint (w : ℝ) (v : ℂ) : ℂ := (Real.exp w / ‖v‖) • v

/-- Its modulus. -/
theorem norm_rayPoint (w : ℝ) {v : ℂ} (hv : v ≠ 0) : ‖rayPoint w v‖ = Real.exp w := by
  rw [rayPoint, norm_smul, Real.norm_of_nonneg (by positivity),
    div_mul_cancel₀ _ (norm_ne_zero_iff.2 hv)]

/-- Equal points come from equal numbers and vectors on one ray. -/
theorem eq_of_rayPoint_eq {w w' : ℝ} {v v' : ℂ} (hv : v ≠ 0) (hv' : v' ≠ 0)
    (h : rayPoint w v = rayPoint w' v') : w = w' ∧ ∃ c : ℝ, 0 < c ∧ v' = c • v := by
  have hw : w = w' := Real.exp_injective (by
    rw [← norm_rayPoint w hv, ← norm_rayPoint w' hv', h])
  subst hw
  refine ⟨rfl, ‖v'‖ / ‖v‖, by positivity, ?_⟩
  have h2 := congrArg ((‖v'‖ / Real.exp w) • ·) h
  simp only [rayPoint, smul_smul] at h2
  have e1 : ‖v'‖ / Real.exp w * (Real.exp w / ‖v'‖) = 1 := by
    field_simp [norm_ne_zero_iff.2 hv', Real.exp_ne_zero]
  have e2 : ‖v'‖ / Real.exp w * (Real.exp w / ‖v‖) = ‖v'‖ / ‖v‖ := by
    field_simp [Real.exp_ne_zero]
  rw [e1, e2, one_smul] at h2
  exact h2.symm

/-- Where a moving point stands still, the number stands still and the vector moves along
itself. -/
theorem eq_zero_of_hasDerivAt_rayPoint {W : ℝ → ℝ} {V : ℝ → ℂ} {W' : ℝ} {V' : ℂ} {t : ℝ}
    (hW : HasDerivAt W W' t) (hV : HasDerivAt V V' t) (hV0 : V t ≠ 0)
    (h : HasDerivAt (fun s => rayPoint (W s) (V s)) 0 t) :
    W' = 0 ∧ (V t).re * V'.im = (V t).im * V'.re := by
  set P : ℝ → ℂ := fun s => rayPoint (W s) (V s) with hP
  have hre := reCLM.hasFDerivAt.comp_hasDerivAt t h
  have him := imCLM.hasFDerivAt.comp_hasDerivAt t h
  have hne : ∀ᶠ s in 𝓝 t, V s ≠ 0 := hV.continuousAt.eventually_ne hV0
  refine ⟨?_, ?_⟩
  · have h1 : HasDerivAt (fun s => (P s).re * (P s).re + (P s).im * (P s).im) 0 t :=
      ((hre.mul hre).add (him.mul him)).congr_deriv (by simp)
    have h2 : HasDerivAt (fun s => Real.exp (2 * W s)) (Real.exp (2 * W t) * (2 * W')) t :=
      (hW.const_mul 2).exp
    have h3 := h1.unique (h2.congr_of_eventuallyEq (hne.mono fun s hs => by
      show (P s).re * (P s).re + (P s).im * (P s).im = Real.exp (2 * W s)
      rw [← normSq_apply, normSq_eq_norm_sq, hP, norm_rayPoint _ hs, sq, ← Real.exp_add]
      ring_nf))
    simpa [Real.exp_ne_zero] using h3.symm
  · have hVre := reCLM.hasFDerivAt.comp_hasDerivAt t hV
    have hVim := imCLM.hasFDerivAt.comp_hasDerivAt t hV
    have h1 : HasDerivAt (fun s => (P s).re * (V s).im - (P s).im * (V s).re)
        ((P t).re * V'.im - (P t).im * V'.re) t :=
      ((hre.mul hVim).sub (him.mul hVre)).congr_deriv (by simp [P])
    have h2 : (fun s => (P s).re * (V s).im - (P s).im * (V s).re) = fun _ => 0 :=
      funext fun s => by simp [P, rayPoint]; ring
    rw [h2] at h1
    have h3 := (hasDerivAt_const t (0 : ℝ)).unique h1
    simp only [P, rayPoint, smul_re, smul_im, smul_eq_mul] at h3
    have hc : Real.exp (W t) / ‖V t‖ ≠ 0 := by positivity
    refine sub_eq_zero.1 ((mul_eq_zero.1 ?_).resolve_left hc)
    linear_combination -h3

/-- The point is smooth in both arguments off the zero vector. -/
theorem contDiffAt_rayPoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {W : E → ℝ}
    {V : E → ℂ} {x : E} (hW : ContDiffAt ℝ ∞ W x) (hV : ContDiffAt ℝ ∞ V x) (hV0 : V x ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => rayPoint (W y) (V y)) x :=
  (hW.exp.div (hV.norm ℝ hV0) (norm_ne_zero_iff.2 hV0)).smul hV

/-- The signs read from the exponential coordinates. -/
theorem sign_of_rayPoint_eq {w a b : ℝ} {v : ℂ} (hv : v ≠ 0)
    (h : rayPoint w v = exp (a + b * I)) :
    w = a ∧ SignType.sign v.re = SignType.sign (Real.cos b) ∧
      SignType.sign v.im = SignType.sign (Real.sin b) := by
  have hw : w = a := Real.exp_injective (by
    rw [← norm_rayPoint w hv, h, norm_exp]; simp)
  have hc : 0 < Real.exp w / ‖v‖ := by positivity
  have hre := congrArg re h
  have him := congrArg im h
  simp [rayPoint, exp_re, exp_im, hw] at hre him
  rw [hw] at hc
  refine ⟨hw, ?_, ?_⟩
  · have := congrArg SignType.sign hre
    rwa [sign_mul, sign_mul, sign_pos hc, sign_pos (Real.exp_pos a), one_mul, one_mul] at this
  · have := congrArg SignType.sign him
    rwa [sign_mul, sign_mul, sign_pos hc, sign_pos (Real.exp_pos a), one_mul, one_mul] at this

namespace StandardSurface

open HandlebodyProfile RegularFunction

variable {g : ℕ} {k : ℕ}

/-- A point of the axis inside a gap, from which its circle is seen. -/
def gapCentre (k : ℕ) : ℝ := 3 * k + 3 / 2

variable (g) in
/-- The part of the surface near the vertical plane over a gap between holes. -/
def gap (k : ℕ) : Set (Surface g) :=
  {p | |incl p 1| < 1 / 4 ∧ (k ≠ 0 → 3 * (k : ℝ) < incl p 0) ∧
    (k < g → incl p 0 < 3 * (k : ℝ) + 3)}

/-- The half width of the bands about the boundary circles. -/
def collarWidth : ℝ := √(edge - bump (1 / 2)) / 2

variable (g) in
/-- The part of the surface near a boundary circle and the horizontal plane. -/
def collar (l : Option (Fin g)) : Set (Surface g) :=
  {p | factor g l (incl p) < 1 / 4 ∧ |incl p 2| < collarWidth}

/-- One for the outer circle, minus one for a hole. -/
def side (l : Option (Fin g)) : ℝ := if l = none then 1 else -1

variable (g) in
/-- The vector whose direction turns along the circle over a gap. -/
def meridianVec (k : ℕ) (q : Space) : ℂ := ((gapCentre k - q 0 : ℝ) : ℂ) + (q 2 : ℝ) * I

/-- The vector whose direction turns along a boundary circle. -/
def equatorVec (l : Option (Fin g)) (q : Space) : ℂ :=
  ((side l * (q 0 - centre g l) : ℝ) : ℂ) + (q 1 : ℝ) * I

/-- The width of the collars is positive. -/
theorem collarWidth_pos : 0 < collarWidth :=
  half_pos (Real.sqrt_pos.2 (sub_pos.2 (strictMonoOn_bump (mem_Ici.2 (by norm_num))
    (mem_Ici.2 zero_le_one) (by norm_num))))

/-- Over a closed gap the centre of a hole is on one side. -/
theorem centre_le_or_le {x : ℝ} (hlo : k ≠ 0 → 3 * (k : ℝ) ≤ x)
    (hhi : k < g → x ≤ 3 * (k : ℝ) + 3) (i : Fin g) :
    (3 * ((i : ℕ) + 1 : ℝ) ≤ x ∧ (i : ℕ) < k) ∨ (x ≤ 3 * ((i : ℕ) + 1 : ℝ) ∧ k ≤ (i : ℕ)) := by
  rcases lt_or_ge (i : ℕ) k with h | h
  · have : ((i : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast h
    exact .inl ⟨by linarith [hlo (by omega)], h⟩
  · have : (k : ℝ) ≤ (i : ℕ) := by exact_mod_cast h
    exact .inr ⟨by linarith [hhi (h.trans_lt i.2)], h⟩

/-- Over a gap a factor which is less than one half increases towards the middle of the gap. -/
theorem side_mul_pos (hk : k ≤ g) {q : Space} (hy : |q 1| ≤ 1 / 4)
    (hlo : k ≠ 0 → 3 * (k : ℝ) ≤ q 0) (hhi : k < g → q 0 ≤ 3 * (k : ℝ) + 3)
    {l : Option (Fin g)} (hl : factor g l q < 1 / 2) (hl0 : 0 ≤ factor g l q) :
    0 < side l * ((q 0 - centre g l) * (q 0 - gapCentre k)) := by
  have hy2 : q 1 ^ 2 ≤ 1 / 16 := by
    rw [← sq_abs]; nlinarith [abs_nonneg (q 1)]
  cases l with
  | none =>
    simp only [factor] at hl
    simp only [side, if_pos, centre, sub_zero, one_mul, gapCentre]
    have hk' : (k : ℝ) ≤ g := by exact_mod_cast hk
    rcases le_or_gt 0 (q 0) with hx | hx
    · have hx' : 3 * (g : ℝ) + 3 / 2 < q 0 := by
        by_contra hn
        rw [not_lt] at hn
        nlinarith [pow_le_pow_left₀ hx hn 2]
      exact mul_pos (by linarith [g.cast_nonneg (α := ℝ)]) (by linarith)
    · exact mul_pos_of_neg_of_neg hx (by linarith [k.cast_nonneg (α := ℝ)])
  | some i =>
    simp only [factor] at hl hl0
    simp only [side, reduceCtorEq, if_false, centre, gapCentre]
    rcases centre_le_or_le hlo hhi i with ⟨h, hik⟩ | ⟨h, hik⟩
    · have hik' : ((i : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast hik
      have h1 : 3 / 4 < q 0 - 3 * (((i : ℕ) : ℝ) + 1) := by nlinarith
      have h2 : q 0 - 3 * (((i : ℕ) : ℝ) + 1) < 3 / 2 := by nlinarith
      nlinarith [mul_pos (show 0 < q 0 - 3 * (((i : ℕ) : ℝ) + 1) by linarith)
        (show 0 < 3 * (k : ℝ) + 3 / 2 - q 0 by linarith)]
    · have hik' : (k : ℝ) ≤ (i : ℕ) := by exact_mod_cast hik
      have h1 : 3 / 4 < 3 * (((i : ℕ) : ℝ) + 1) - q 0 := by nlinarith
      have h2 : 3 * (((i : ℕ) : ℝ) + 1) - q 0 < 3 / 2 := by nlinarith
      nlinarith [mul_pos (show 0 < 3 * (((i : ℕ) : ℝ) + 1) - q 0 by linarith)
        (show 0 < q 0 - (3 * (k : ℝ) + 3 / 2) by linarith)]

/-- A point of the closed gap is in the gap. -/
theorem mem_gap {p : Surface g} (hk : k ≤ g) (hy : |incl p 1| < 1 / 4)
    (hlo : k ≠ 0 → 3 * (k : ℝ) ≤ incl p 0) (hhi : k < g → incl p 0 ≤ 3 * (k : ℝ) + 3) :
    p ∈ gap g k := by
  have hy2 : incl p 1 ^ 2 < 1 := by
    rw [← sq_abs]; nlinarith [abs_nonneg (incl p 1)]
  refine ⟨hy, fun h0 => (hlo h0).lt_of_ne fun e => ?_, fun h0 => (hhi h0).lt_of_ne fun e => ?_⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
    have := factor_incl_nonneg p (some ⟨m, hk⟩)
    simp [factor, ← e] at this
    linarith [(sq_lt_one_iff_abs_lt_one _).1 hy2]
  · have := factor_incl_nonneg p (some ⟨k, h0⟩)
    simp only [factor, e] at this
    nlinarith

/-- Every point near the vertical plane is over a gap. -/
theorem exists_mem_gap {p : Surface g} (hy : |incl p 1| < 1 / 4) : ∃ k ≤ g, p ∈ gap g k := by
  refine ⟨min g ⌊incl p 0 / 3⌋₊, min_le_left _ _, mem_gap (min_le_left _ _) hy (fun h => ?_)
    fun h => ?_⟩
  · have hx : 0 ≤ incl p 0 / 3 := by
      by_contra hn
      rw [Nat.floor_of_nonpos (not_le.1 hn).le] at h
      simp at h
    have h1 : ((min g ⌊incl p 0 / 3⌋₊ : ℕ) : ℝ) ≤ (⌊incl p 0 / 3⌋₊ : ℝ) := by
      exact_mod_cast min_le_right _ _
    linarith [Nat.floor_le hx]
  · rw [min_eq_right (by omega)]
    linarith [Nat.lt_floor_add_one (incl p 0 / 3)]

/-- The gaps are disjoint. -/
theorem gap_unique {p : Surface g} {k k' : ℕ} (hk : k ≤ g) (hk' : k' ≤ g) (h : p ∈ gap g k)
    (h' : p ∈ gap g k') : k = k' := by
  by_contra hne
  have key : ∀ {a b : ℕ}, a < b → b ≤ g → p ∈ gap g a → p ∈ gap g b → False := by
    intro a b hab hb ha hb'
    have : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
    linarith [ha.2.2 (by omega), hb'.2.1 (by omega)]
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  exacts [key hlt hk' h h', key hlt hk h' h]

/-- The collars are disjoint. -/
theorem collar_unique {p : Surface g} {l l' : Option (Fin g)} (h : p ∈ collar g l)
    (h' : p ∈ collar g l') : l = l' := by
  by_contra hne
  linarith [half_le_factor (l := l') (h.1.trans (by norm_num)) hne, h'.1]

/-- A point of the surface of height zero is in the middle of a collar. -/
theorem exists_mem_collar {p : Surface g} (hz : incl p 2 = 0) : ∃ l, p ∈ collar g l := by
  obtain ⟨l, hl⟩ := (height_eq_zero_iff p).1 hz
  exact ⟨l, by rw [hl]; norm_num, by simpa [hz] using collarWidth_pos⟩

/-- In a collar the height vanishes only on the circle. -/
theorem factor_eq_zero_of_mem_collar {p : Surface g} {l : Option (Fin g)} (h : p ∈ collar g l)
    (hz : incl p 2 = 0) : factor g l (incl p) = 0 := by
  obtain ⟨l', hl'⟩ := (height_eq_zero_iff p).1 hz
  rcases eq_or_ne l l' with rfl | hne
  · exact hl'
  · linarith [half_le_factor (l := l') (h.1.trans (by norm_num)) hne]

/-- The points of the axis on the surface, seen from a gap and a boundary circle through them. -/
theorem axisPoint_cases {p : Surface g} {l : Option (Fin g)} (hk : k ≤ g) (hp : p ∈ gap g k)
    (hy : incl p 1 = 0) (hl : factor g l (incl p) = 0) :
    (l = none ∧ k = 0 ∧ incl p 0 = -(3 * (g : ℝ) + 2)) ∨
      (l = none ∧ k = g ∧ incl p 0 = 3 * (k : ℝ) + 2) ∨
      (∃ i : Fin g, l = some i ∧ (i : ℕ) = k ∧ incl p 0 = 3 * (k : ℝ) + 2) ∨
      ∃ i : Fin g, l = some i ∧ (i : ℕ) + 1 = k ∧ incl p 0 = 3 * (k : ℝ) + 1 := by
  have hpos := side_mul_pos hk hp.1.le (fun h => (hp.2.1 h).le) (fun h => (hp.2.2 h).le)
    (l := l) (by rw [hl]; norm_num) hl.ge
  cases l with
  | none =>
    simp [factor, hy, sub_eq_zero] at hl
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hl with e | e
    · refine .inr (.inl ⟨rfl, le_antisymm hk (not_lt.1 fun h => ?_), ?_⟩)
      · have : (k : ℝ) + 1 ≤ g := by exact_mod_cast h
        linarith [hp.2.2 h]
      · have : k = g := le_antisymm hk (not_lt.1 fun h => by
          have : (k : ℝ) + 1 ≤ g := by exact_mod_cast h
          linarith [hp.2.2 h])
        subst this
        linarith
    · refine .inl ⟨rfl, by_contra fun h => ?_, by linarith⟩
      linarith [hp.2.1 h, k.cast_nonneg (α := ℝ), g.cast_nonneg (α := ℝ)]
  | some i =>
    simp [factor, hy, sub_eq_zero] at hl
    simp only [side, reduceCtorEq, if_false, centre, gapCentre] at hpos
    rcases centre_le_or_le (fun h => (hp.2.1 h).le) (fun h => (hp.2.2 h).le) i with
      ⟨h, hik⟩ | ⟨h, hik⟩
    · rcases hl with e | e
      · have hik' : (i : ℕ) + 1 = k := by
          by_contra hn
          have : ((i : ℕ) : ℝ) + 2 ≤ k := by exact_mod_cast (show (i : ℕ) + 2 ≤ k by omega)
          linarith [hp.2.1 (by omega)]
        refine .inr (.inr (.inr ⟨i, rfl, hik', ?_⟩))
        rw [← hik']
        push_cast
        linarith
      · linarith
    · rcases hl with e | e
      · linarith
      · have hik' : (i : ℕ) = k := by
          by_contra hn
          have : (k : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast (show k + 1 ≤ (i : ℕ) by omega)
          linarith [hp.2.2 (by omega)]
        exact .inr (.inr (.inl ⟨i, rfl, hik', by rw [← hik']; linarith⟩))

/-- Over a gap the vector of the direction does not vanish. -/
theorem meridianVec_ne_zero (hk : k ≤ g) {p : Surface g} (hy : |incl p 1| ≤ 1 / 4)
    (hlo : k ≠ 0 → 3 * (k : ℝ) ≤ incl p 0) (hhi : k < g → incl p 0 ≤ 3 * (k : ℝ) + 3) :
    meridianVec k (incl p) ≠ 0 := by
  intro e
  have hx := congrArg re e
  have hz := congrArg im e
  simp [meridianVec] at hx hz
  obtain ⟨l, hl⟩ := (height_eq_zero_iff p).1 hz
  have := side_mul_pos hk hy hlo hhi (l := l) (by rw [hl]; norm_num) hl.ge
  simp [show incl p 0 - gapCentre k = 0 by linarith] at this

/-- The band about the circle over a gap. -/
theorem exists_meridianBand (hk : k ≤ g) :
    ∃ e : ℝ × ℝ → Surface g, IsAnnularBand (𝓡 2) e ∧ range e = gap g k ∧
      ∀ s t, SignType.sign (incl (e (s, t)) 1) = SignType.sign t ∧
        SignType.sign (incl (e (s, t)) 2) = SignType.sign (Real.sin (2 * π * s)) ∧
        SignType.sign (gapCentre k - incl (e (s, t)) 0) =
          SignType.sign (Real.cos (2 * π * s)) := by
  set G : Space → ℂ := fun q => rayPoint (q 1) (meridianVec k q)
  set C : Set (Surface g) := {p | |incl p 1| ≤ 1 / 4 ∧ (k ≠ 0 → 3 * (k : ℝ) ≤ incl p 0) ∧
    (k < g → incl p 0 ≤ 3 * (k : ℝ) + 3)}
  have hc : ∀ j : Fin 3, Continuous fun p : Surface g => incl p j := fun j =>
    (EuclideanSpace.proj j).continuous.comp isEmbedding_incl.continuous
  have hV : IsOpen (gap g k) := by
    refine (isOpen_lt (hc 1).abs continuous_const).inter (IsOpen.inter ?_ ?_)
    · show IsOpen {p : Surface g | k ≠ 0 → 3 * (k : ℝ) < incl p 0}
      by_cases h : k = 0
      · simp [h]
      · simpa [h] using isOpen_lt continuous_const (hc 0)
    · show IsOpen {p : Surface g | k < g → incl p 0 < 3 * (k : ℝ) + 3}
      by_cases h : k < g
      · simpa [h] using isOpen_lt (hc 0) continuous_const
      · simp [h]
  have hC : IsCompact C := by
    refine IsClosed.isCompact
      ((isClosed_le (hc 1).abs continuous_const).inter (IsClosed.inter ?_ ?_))
    · show IsClosed {p : Surface g | k ≠ 0 → 3 * (k : ℝ) ≤ incl p 0}
      by_cases h : k = 0
      · simp [h]
      · simpa [h] using isClosed_le continuous_const (hc 0)
    · show IsClosed {p : Surface g | k < g → incl p 0 ≤ 3 * (k : ℝ) + 3}
      by_cases h : k < g
      · simpa [h] using isClosed_le (hc 0) continuous_const
      · simp [h]
  have hVC : gap g k ⊆ C := fun p hp =>
    ⟨hp.1.le, fun h => (hp.2.1 h).le, fun h => (hp.2.2 h).le⟩
  have hv : ∀ p ∈ C, meridianVec k (incl p) ≠ 0 := fun p hp =>
    meridianVec_ne_zero hk hp.1 hp.2.1 hp.2.2
  have hvc : ContDiff ℝ ∞ (meridianVec k) := by
    unfold meridianVec
    exact (ofRealCLM.contDiff.comp
      (by fun_prop : ContDiff ℝ ∞ fun q : Space => gapCentre k - q 0)).add
      ((ofRealCLM.contDiff.comp (by fun_prop : ContDiff ℝ ∞ fun q : Space => q 2)).mul
        contDiff_const)
  have hGat : ∀ p ∈ C, ContDiffAt ℝ ∞ G (incl p) := fun p hp =>
    contDiffAt_rayPoint (by fun_prop) hvc.contDiffAt (hv p hp)
  have hne : (gap g k).Nonempty := by
    have hreg : InRegion g (gapCentre k, 0) := fun l => by
      cases l with
      | none =>
        have hk' : (k : ℝ) ≤ g := by exact_mod_cast hk
        simp [factor, gapCentre]
        nlinarith [k.cast_nonneg (α := ℝ)]
      | some i =>
        simp [factor, gapCentre]
        rcases lt_or_ge (i : ℕ) k with h | h
        · have : ((i : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast h
          exact le_trans (by linarith) (le_abs_self _)
        · have : (k : ℝ) ≤ (i : ℕ) := by exact_mod_cast h
          exact le_trans (by linarith) (neg_le_abs _)
    refine ⟨lift g true (gapCentre k, 0), ?_, fun _ => ?_, fun _ => ?_⟩ <;>
      rw [incl_lift true hreg] <;> simp [gapCentre]
  have hinj : InjOn (fun p => G (incl p)) (gap g k) := by
    have key : ∀ p ∈ gap g k, ∀ p' ∈ gap g k, incl p' 1 = incl p 1 → ∀ c : ℝ, 1 < c →
        meridianVec k (incl p') ≠ c • meridianVec k (incl p) := by
      intro p hp p' hp' hy c hc1 e
      have hx := congrArg re e
      have hz := congrArg im e
      simp [meridianVec] at hx hz
      have hd : ∀ l, factor g l (incl p) < 1 / 2 →
          factor g l (incl p') < factor g l (incl p) := by
        intro l hl
        have hpos := side_mul_pos hk hp.1.le (fun h => (hp.2.1 h).le) (fun h => (hp.2.2 h).le)
          hl (factor_incl_nonneg p l)
        set u := incl p 0 - centre g l
        set w := incl p 0 - gapCentre k
        have hdiff : factor g l (incl p') - factor g l (incl p) =
            -side l * ((c - 1) * w * (u + (incl p' 0 - centre g l))) := by
          have : incl p' 0 = incl p 0 + (c - 1) * w := by simp only [w]; linarith
          cases l <;> simp [factor, side, centre, u, hy, this] <;> ring
        have hsame : 0 ≤ side l * ((incl p' 0 - centre g l) * w) := by
          cases l with
          | none =>
            simp [side, centre, u] at hpos ⊢
            have : incl p' 0 = incl p 0 + (c - 1) * w := by simp only [w]; linarith
            rw [this]
            nlinarith [mul_nonneg (sub_nonneg.2 hc1.le) (mul_self_nonneg w)]
          | some i =>
            simp only [side, reduceCtorEq, if_false, centre, u] at hpos ⊢
            rcases centre_le_or_le (fun h => (hp.2.1 h).le) (fun h => (hp.2.2 h).le) i with
              ⟨h, hik⟩ | ⟨h, hik⟩ <;>
            rcases centre_le_or_le (fun h => (hp'.2.1 h).le) (fun h => (hp'.2.2 h).le) i with
              ⟨h', hik'⟩ | ⟨h', hik'⟩
            · have hw : w < 0 := by
                by_contra hn
                nlinarith [mul_nonneg (sub_nonneg.2 h) (not_lt.1 hn)]
              nlinarith
            · omega
            · omega
            · have hw : 0 < w := by
                by_contra hn
                nlinarith [mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 h) (not_lt.1 hn)]
              nlinarith
        nlinarith [mul_pos (sub_pos.2 hc1) (add_pos_of_pos_of_nonneg hpos hsame)]
      have hP : profile g (incl p') ≤ profile g (incl p) := by
        refine sub_le_sub_left (Finset.sum_le_sum fun l _ => ?_) _
        rcases lt_or_ge (factor g l (incl p)) (1 / 2) with hl | hl
        · exact monotone_bump (by linarith [hd l hl])
        · exact (bump_of_nonpos (by linarith)).trans_le (bump_nonneg _)
      rw [← sq_height p', ← sq_height p, hz] at hP
      have hz0 : incl p 2 = 0 := by
        by_contra h0
        have h2 : 0 < incl p 2 ^ 2 := by positivity
        nlinarith [mul_lt_mul_of_pos_right (show (1 : ℝ) < c ^ 2 by nlinarith) h2]
      obtain ⟨l, hl⟩ := (height_eq_zero_iff p).1 hz0
      linarith [hd l (by rw [hl]; norm_num), factor_incl_nonneg p' l]
    intro p hp p' hp' he
    obtain ⟨hy, c, hc0, hv'⟩ := eq_of_rayPoint_eq (hv p (hVC hp)) (hv p' (hVC hp')) he
    rcases lt_trichotomy c 1 with hlt | rfl | hgt
    · refine absurd ?_ (key p' hp' p hp hy c⁻¹ ((one_lt_inv₀ hc0).2 hlt))
      rw [hv', smul_smul, inv_mul_cancel₀ hc0.ne', one_smul]
    · have h1 := congrArg re hv'
      have h2 := congrArg im hv'
      simp [meridianVec] at h1 h2
      refine isEmbedding_incl.injective ?_
      ext j
      fin_cases j <;> simp [h1, h2, hy]
    · exact absurd hv' (key p hp p' hp' hy.symm c hgt)
  have hd : ∀ p ∈ gap g k, Injective (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (fun x => G (incl x)) p) := by
    intro p hp
    refine injective_mfderiv_comp_incl ((hGat p (hVC hp)).differentiableAt (by simp))
      fun w hrw hu => ?_
    set q := incl p
    have hline : HasDerivAt (fun t : ℝ => q + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add q
    have hc' : ∀ j, HasDerivAt (fun t : ℝ => (q + t • w) j) (w j) 0 := fun j => by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (w j)).const_add (q j)
    obtain ⟨hw1, hcross⟩ := eq_zero_of_hasDerivAt_rayPoint (t := (0 : ℝ)) (hc' 1)
      (((((hc' 0).const_sub (gapCentre k)).ofReal_comp).add ((hc' 2).ofReal_comp.mul_const I)))
      (by simpa [meridianVec] using hv p (hVC hp))
      ((((hGat p (hVC hp)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline
        (by simp [q])).congr_deriv hu)
    simp at hcross
    rw [fderiv_rounded_apply] at hrw
    simp only [hw1, mul_zero, add_zero] at hrw
    set x' := q 0 - gapCentre k
    have hterm : ∀ l, deriv bump (1 - 2 * factor g l q) * ((if l = none then -1 else 1) *
        ((q 0 - centre g l) * x')) ≤ 0 ∧ (factor g l q = 0 →
        deriv bump (1 - 2 * factor g l q) * ((if l = none then -1 else 1) *
        ((q 0 - centre g l) * x')) < 0) := fun l => by
      rcases lt_or_ge (factor g l q) (1 / 2) with hl | hl
      · have hpos := side_mul_pos hk hp.1.le (fun h => (hp.2.1 h).le) (fun h => (hp.2.2 h).le)
          hl (factor_incl_nonneg p l)
        have hb := deriv_bump_pos (show 0 < 1 - 2 * factor g l q by linarith)
        have : (if l = none then -1 else 1) * ((q 0 - centre g l) * x') < (0 : ℝ) := by
          cases l <;> simp [side, x'] at hpos ⊢ <;> linarith
        exact ⟨(mul_neg_of_pos_of_neg hb this).le, fun _ => mul_neg_of_pos_of_neg hb this⟩
      · rw [deriv_bump_of_nonpos (by linarith)]
        exact ⟨by simp, fun e => by linarith⟩
    set S := ∑ l, deriv bump (1 - 2 * factor g l q) * ((if l = none then -1 else 1) *
        ((q 0 - centre g l) * x'))
    have hS : S ≤ 0 ∧ (q 2 = 0 → S < 0) := by
      refine ⟨Finset.sum_nonpos fun l _ => (hterm l).1, fun hz => ?_⟩
      obtain ⟨l, hl⟩ := (height_eq_zero_iff p).1 hz
      exact Finset.sum_neg' (fun l _ => (hterm l).1) ⟨l, Finset.mem_univ l, (hterm l).2 hl⟩
    have h1 : w 0 * (4 * S - 2 * q 2 ^ 2) = 0 := by
      have e : 4 * S * w 0 = x' * (4 * ∑ l, deriv bump (1 - 2 * factor g l q) *
          ((if l = none then -1 else 1) * ((q 0 - centre g l) * w 0))) := by
        simp only [S, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun l _ => by ring
      linear_combination e + x' * hrw - 2 * q 2 * hcross
    have hneg : 4 * S - 2 * q 2 ^ 2 < 0 := by
      rcases eq_or_ne (q 2) 0 with hz | hz
      · rw [hz]; linarith [hS.2 hz]
      · have : 0 < q 2 ^ 2 := by positivity
        linarith [hS.1]
    have hw0 := (mul_eq_zero.1 h1).resolve_right hneg.ne
    have hw2 : w 2 = 0 := by
      by_contra hne'
      simp [hw0] at hcross hrw
      rcases hrw with h | h
      · exact hv p (hVC hp) (by
          have := hcross.resolve_right hne'
          simp [meridianVec, q, h, this])
      · exact hne' h
    ext j
    fin_cases j <;> simpa
  have hnorm : ∀ p ∈ C, ‖G (incl p)‖ = Real.exp (incl p 1) := fun p hp =>
    norm_rayPoint _ (hv p hp)
  obtain ⟨e, he, hr, hval⟩ := exists_annularBand_of_coordinate (G := fun p => G (incl p))
    (η := 1 / 4) (by norm_num) hV hne hC hVC
    (fun p hp => ((hGat p hp).continuousAt.comp
      isEmbedding_incl.continuous.continuousAt).continuousWithinAt)
    (fun p hp => ((hGat p (hVC hp)).contMDiffAt.comp p (contMDiff_incl p)).contMDiffWithinAt)
    hd hinj
    (fun p hp => by
      rw [hnorm p (hVC hp)]
      exact ⟨Real.exp_lt_exp.2 (abs_lt.1 hp.1).1, Real.exp_lt_exp.2 (abs_lt.1 hp.1).2⟩)
    fun p hp h1 h2 => by
      rw [hnorm p hp] at h1 h2
      exact mem_gap hk (abs_lt.2 ⟨Real.exp_lt_exp.1 h1, Real.exp_lt_exp.1 h2⟩) hp.2.1 hp.2.2
  refine ⟨e, he, hr, fun s t => ?_⟩
  obtain ⟨h1, h2, h3⟩ := sign_of_rayPoint_eq
    (hv _ (hVC (hr ▸ mem_range_self (s, t)))) (hval s t)
  refine ⟨?_, ?_, ?_⟩
  · rw [h1, sign_squeezeLine (by norm_num)]
  · simpa [meridianVec] using h3
  · simpa [meridianVec] using h2

/-- The band about a boundary circle. -/
theorem exists_equatorBand (l : Option (Fin g)) :
    ∃ e : ℝ × ℝ → Surface g, IsAnnularBand (𝓡 2) e ∧ range e = collar g l ∧
      ∀ s t, SignType.sign (incl (e (s, t)) 2) = SignType.sign t ∧
        SignType.sign (incl (e (s, t)) 1) = SignType.sign (Real.sin (2 * π * s)) ∧
        SignType.sign (side l * (incl (e (s, t)) 0 - centre g l)) =
          SignType.sign (Real.cos (2 * π * s)) := by
  set G : Space → ℂ := fun q => rayPoint (q 2) (equatorVec l q)
  set C : Set (Surface g) := {p | factor g l (incl p) ≤ 1 / 4 ∧ |incl p 2| ≤ collarWidth}
  have hc : ∀ j : Fin 3, Continuous fun p : Surface g => incl p j := fun j =>
    (EuclideanSpace.proj j).continuous.comp isEmbedding_incl.continuous
  have hcf : Continuous fun p : Surface g => factor g l (incl p) :=
    (contDiff_factor g l).continuous.comp isEmbedding_incl.continuous
  have hV : IsOpen (collar g l) :=
    (isOpen_lt hcf continuous_const).inter (isOpen_lt (hc 2).abs continuous_const)
  have hC : IsCompact C := IsClosed.isCompact
    ((isClosed_le hcf continuous_const).inter (isClosed_le (hc 2).abs continuous_const))
  have hVC : collar g l ⊆ C := fun p hp => ⟨hp.1.le, hp.2.le⟩
  have hsq : side l ^ 2 = 1 := by rw [side]; split_ifs <;> norm_num
  have hr0 : ∀ p ∈ C, 0 < (incl p 0 - centre g l) ^ 2 + incl p 1 ^ 2 := fun p hp => by
    have h := factor_incl_nonneg p l
    obtain ⟨h', -⟩ := hp
    cases l with
    | none =>
      simp only [factor, centre, sub_zero] at h h' ⊢
      nlinarith [g.cast_nonneg (α := ℝ)]
    | some i =>
      simp only [factor, centre] at h ⊢
      linarith
  have hv : ∀ p ∈ C, equatorVec l (incl p) ≠ 0 := fun p hp e => by
    have hx := congrArg re e
    have hy := congrArg im e
    simp [equatorVec] at hx hy
    have hs0 : side l ≠ 0 := fun e => by simp [e] at hsq
    have := hr0 p hp
    rcases hx with hx | hx
    · exact hs0 hx
    · simp [hy, hx] at this
  have hvc : ContDiff ℝ ∞ (equatorVec l) := by
    unfold equatorVec
    exact (ofRealCLM.contDiff.comp
      (by fun_prop : ContDiff ℝ ∞ fun q : Space => side l * (q 0 - centre g l))).add
      ((ofRealCLM.contDiff.comp (by fun_prop : ContDiff ℝ ∞ fun q : Space => q 1)).mul
        contDiff_const)
  have hGat : ∀ p ∈ C, ContDiffAt ℝ ∞ G (incl p) := fun p hp =>
    contDiffAt_rayPoint (by fun_prop) hvc.contDiffAt (hv p hp)
  have hne : (collar g l).Nonempty := by
    let x : ℝ := centre g l + if l = none then 3 * (g : ℝ) + 2 else 1
    have hf : factor g l !₂[x, 0, 0] = 0 := by cases l <;> simp [factor, centre, x]
    have hreg : InRegion g (x, 0) := fun l' => by
      rcases eq_or_ne l' l with rfl | hne
      · exact hf.ge
      · linarith [half_le_factor (l := l') (by rw [hf]; norm_num) hne.symm]
    refine ⟨lift g true (x, 0), ?_, ?_⟩
    · rw [incl_lift true hreg]
      have : factor g l !₂[x, (0 : ℝ), sign true * √(profile g !₂[x, 0, 0])] = 0 := by
        cases l <;> simp [factor, centre, x]
      rw [this]; norm_num
    · simpa [incl_lift true hreg, profile_eq_zero hf] using collarWidth_pos
  have hinj : InjOn (fun p => G (incl p)) (collar g l) := by
    intro p hp p' hp' he
    obtain ⟨hz, c, hc0, hv'⟩ := eq_of_rayPoint_eq (hv p (hVC hp)) (hv p' (hVC hp')) he
    have hz2 : bump (1 - 2 * factor g l (incl p)) = bump (1 - 2 * factor g l (incl p')) := by
      have h1 := profile_eq_of_factor_lt (hp.1.trans (by norm_num))
      have h2 := profile_eq_of_factor_lt (hp'.1.trans (by norm_num))
      rw [← sq_height] at h1 h2
      rw [hz] at h1
      linarith
    have hf := strictMonoOn_bump.injOn (mem_Ici.2 (by linarith [hp.1]))
      (mem_Ici.2 (by linarith [hp'.1])) hz2
    have h1 := congrArg re hv'
    have h2 := congrArg im hv'
    simp [equatorVec] at h1 h2
    have hs0 : side l ≠ 0 := fun e => by simp [e] at hsq
    have h1' : incl p' 0 - centre g l = c * (incl p 0 - centre g l) :=
      mul_left_cancel₀ hs0 (by linear_combination h1)
    have hc1 : c = 1 := by
      have hr := hr0 p (hVC hp)
      have e : (incl p' 0 - centre g l) ^ 2 + incl p' 1 ^ 2 =
          (incl p 0 - centre g l) ^ 2 + incl p 1 ^ 2 := by
        cases l <;> simp [factor, centre] at hf ⊢ <;> linarith
      rw [h1', h2] at e
      have : (c ^ 2 - 1) * ((incl p 0 - centre g l) ^ 2 + incl p 1 ^ 2) = 0 := by
        linear_combination e
      nlinarith [(mul_eq_zero.1 this).resolve_right hr.ne']
    subst hc1
    refine isEmbedding_incl.injective ?_
    ext j
    fin_cases j <;> simp [hz] <;> linarith
  have hd : ∀ p ∈ collar g l, Injective (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (fun x => G (incl x)) p) := by
    intro p hp
    refine injective_mfderiv_comp_incl ((hGat p (hVC hp)).differentiableAt (by simp))
      fun w hrw hu => ?_
    set q := incl p
    have hline : HasDerivAt (fun t : ℝ => q + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add q
    have hc' : ∀ j, HasDerivAt (fun t : ℝ => (q + t • w) j) (w j) 0 := fun j => by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (w j)).const_add (q j)
    obtain ⟨hw2, hcross⟩ := eq_zero_of_hasDerivAt_rayPoint (t := (0 : ℝ)) (hc' 2)
      ((((((hc' 0).sub_const (centre g l)).const_mul (side l)).ofReal_comp).add
        ((hc' 1).ofReal_comp.mul_const I)))
      (by simpa [equatorVec] using hv p (hVC hp))
      ((((hGat p (hVC hp)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline
        (by simp [q])).congr_deriv hu)
    simp at hcross
    rw [fderiv_rounded_apply, Finset.sum_eq_single l (fun l' _ hl' => by
      rw [deriv_bump_of_nonpos (by
        linarith [half_le_factor (l := l') (q := q) (hp.1.trans (by norm_num)) hl'.symm]),
        zero_mul])
      (fun h => absurd (Finset.mem_univ l) h), hw2, mul_zero, sub_zero] at hrw
    have hb := (deriv_bump_pos (show 0 < 1 - 2 * factor g l q by linarith [hp.1])).ne'
    have hrad : (q 0 - centre g l) * w 0 + q 1 * w 1 = 0 := by
      cases l <;> simp [hb] at hrw ⊢ <;> linarith
    have hcr : (q 0 - centre g l) * w 1 = q 1 * w 0 := by
      linear_combination side l * hcross - ((q 0 - centre g l) * w 1 - q 1 * w 0) * hsq
    have h0 := (hr0 p (hVC hp)).ne'
    have hw0 : w 0 = 0 := (mul_eq_zero.1 (show w 0 * ((q 0 - centre g l) ^ 2 + q 1 ^ 2) = 0 by
      linear_combination (q 0 - centre g l) * hrad - q 1 * hcr)).resolve_right h0
    have hw1 : w 1 = 0 := (mul_eq_zero.1 (show w 1 * ((q 0 - centre g l) ^ 2 + q 1 ^ 2) = 0 by
      linear_combination q 1 * hrad + (q 0 - centre g l) * hcr)).resolve_right h0
    ext j
    fin_cases j <;> simpa
  have hnorm : ∀ p ∈ C, ‖G (incl p)‖ = Real.exp (incl p 2) := fun p hp =>
    norm_rayPoint _ (hv p hp)
  obtain ⟨e, he, hr, hval⟩ := exists_annularBand_of_coordinate (G := fun p => G (incl p))
    (η := collarWidth) collarWidth_pos hV hne hC hVC
    (fun p hp => ((hGat p hp).continuousAt.comp
      isEmbedding_incl.continuous.continuousAt).continuousWithinAt)
    (fun p hp => ((hGat p (hVC hp)).contMDiffAt.comp p (contMDiff_incl p)).contMDiffWithinAt)
    hd hinj
    (fun p hp => by
      rw [hnorm p (hVC hp)]
      exact ⟨Real.exp_lt_exp.2 (abs_lt.1 hp.2).1, Real.exp_lt_exp.2 (abs_lt.1 hp.2).2⟩)
    fun p hp h1 h2 => by
      rw [hnorm p hp] at h1 h2
      have habs := abs_lt.2 ⟨Real.exp_lt_exp.1 h1, Real.exp_lt_exp.1 h2⟩
      refine ⟨hp.1.lt_of_ne fun e => ?_, habs⟩
      have h3 := profile_eq_of_factor_lt (k := l) (q := incl p) (by rw [e]; norm_num)
      rw [← sq_height, e, show (1 : ℝ) - 2 * (1 / 4) = 1 / 2 by norm_num] at h3
      have h4 : incl p 2 ^ 2 < collarWidth ^ 2 :=
        sq_lt_sq.2 (by rwa [abs_of_pos collarWidth_pos])
      have h5 : 0 < edge - bump (1 / 2) := by
        linarith [strictMonoOn_bump (mem_Ici.2 (by norm_num : (0 : ℝ) ≤ 1 / 2))
          (mem_Ici.2 zero_le_one) (by norm_num), show edge = bump 1 from rfl]
      rw [collarWidth, div_pow, Real.sq_sqrt h5.le, h3] at h4
      linarith
  refine ⟨e, he, hr, fun s t => ?_⟩
  obtain ⟨h1, h2, h3⟩ := sign_of_rayPoint_eq
    (hv _ (hVC (hr ▸ mem_range_self (s, t)))) (hval s t)
  refine ⟨?_, ?_, ?_⟩
  · rw [h1, sign_squeezeLine collarWidth_pos]
  · simpa [equatorVec] using h3
  · simpa [equatorVec] using h2

end StandardSurface

end Canon

end
