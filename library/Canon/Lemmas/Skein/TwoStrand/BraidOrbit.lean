/-
From the flat two-braid about the axis to the orbit picture.
-/
import Canon.Lemmas.Skein.TwoStrand.Strips
import Canon.Lemmas.Skein.TwoStrand.BraidModel
import Canon.Lemmas.Skein.TwoStrand.ChartWindows
import Canon.Lemmas.Skein.BandFamilyOpens
import Canon.Lemmas.Skein.OpensRestrict
import Canon.Lemmas.Skein.GridBands
import Canon.Lemmas.Skein.BallSign
import Canon.Lemmas.Skein.StripTurn

/-!
# The flat two-braid and the orbit picture

The flat two-braid about the axis, `Skein.TwoStrand.rigidPair fun _ _ => 0`, consists of two
bands with horizontal cross-sections whose centres run at the angles `halfTurns u` and
`halfTurns u + π` about the axis: seen from above, the bands cross over `u = -1`, where the first
is the upper one, and over `u = 1`, where the second is the upper one.  The orbit picture
`Skein.TwoStrand.orbitPair` has the same two crossings.  This file joins the two pictures by the
isotopy `Skein.TwoStrand.braidToOrbit` which interpolates the centre lines and the heights
linearly.  The bands stay disjoint: outside the two windows `|u ± 1| < 1/8` of the half turns
their projections to the horizontal plane are disjoint, and inside a window the heights of the
two bands at both ends of the isotopy have opposite signs, strictly so for the braid.

## Main results

* `Skein.TwoStrand.braidToOrbit_injective`: at every time the two strips are embedded and
  disjoint.
* `Skein.TwoStrand.exists_bandIsotopic_orbitPair`: a framed link of an open subset of `ℝ³` which
  is the flat two-braid in a chart of the standard ball is joined by an isotopy of bands to a
  framed link which is the orbit picture there, and whose bands have the strands of the orbit
  picture as lengthwise windows.
-/

open Set Function Real

open scoped Manifold ContDiff

noncomputable section

namespace Skein

namespace TwoStrand

/-- The isotopy from the strand `ς` of the flat two-braid about the axis, at the time `0`, to the
strand `ς` of the orbit picture, at the time `1`: the centre lines and the heights are
interpolated linearly. -/
def braidToOrbit (ς : ℝ) (x : ℝ × ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[x.2.1, ς * ((1 - x.1) * cos (halfTurns x.2.1) + x.1 * profile x.2.1) + x.2.2 / 16,
    ς * ((1 - x.1) * sin (halfTurns x.2.1) + x.1 * height 1 (-1) ς x.2)]

/-- The isotopy from the flat two-braid to the orbit picture is smooth in the time and the two
parameters of the strand. -/
theorem contDiff_braidToOrbit (ς : ℝ) : ContDiff ℝ ∞ (braidToOrbit ς) := by
  rw [contDiff_euclidean]
  have hu : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => x.2.1 := contDiff_fst.comp contDiff_snd
  have hs : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => x.2.2 := contDiff_snd.comp contDiff_snd
  have hτ : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => x.1 := contDiff_fst
  have hp : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => profile x.2.1 := contDiff_profile.comp hu
  have hc : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => cos (halfTurns x.2.1) :=
    contDiff_cos.comp (contDiff_halfTurns.comp hu)
  have hsn : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => sin (halfTurns x.2.1) :=
    contDiff_sin.comp (contDiff_halfTurns.comp hu)
  have hh : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => height 1 (-1) ς x.2 :=
    (contDiff_height 1 (-1) ς).comp contDiff_snd
  intro i
  fin_cases i
  · simpa [braidToOrbit] using hu
  · simpa [braidToOrbit] using
      (contDiff_const.mul (((contDiff_const.sub hτ).mul hc).add (hτ.mul hp))).add
        (hs.div_const 16)
  · simpa [braidToOrbit] using
      contDiff_const.mul (((contDiff_const.sub hτ).mul hsn).add (hτ.mul hh))

/-- At the time `0` the strands are the bands of the flat two-braid about the axis. -/
theorem braidToOrbit_zero (k : Fin 2) (q : ℝ × ℝ) :
    braidToOrbit (sgn k) (0, q) = rigidPair (fun _ _ => 0) k q := by
  ext i
  fin_cases i <;> simp [braidToOrbit, rigidPair]

/-- At the time `1` the strands are those of the orbit picture. -/
theorem braidToOrbit_one (ς : ℝ) (q : ℝ × ℝ) :
    braidToOrbit ς (1, q) = pairStrip 1 (-1) 0 ς q := by
  ext i
  fin_cases i <;> simp [braidToOrbit, pairStrip]

/-- Near the first crossing the height of a strand of the orbit picture is the first hill. -/
theorem height_of_abs_add_le {ς u s : ℝ} (hς : ς = 1 ∨ ς = -1) (h : |u + 1| ≤ 1 / 8)
    (hs : |s| ≤ 1) : height 1 (-1) ς (u, s) = hill (8 * (u + 1) - ς * s / 4) := by
  have h' := abs_le.1 h
  have hs' := abs_le.1 hs
  unfold height
  rw [hill_of_one_le (x := 8 * (u - 1) + ς * s / 4)
    (by rw [le_abs]; right; rcases hς with rfl | rfl <;> linarith)]
  ring

/-- Near the second crossing the height of a strand of the orbit picture is minus the second
hill. -/
theorem height_of_abs_sub_le {ς u s : ℝ} (hς : ς = 1 ∨ ς = -1) (h : |u - 1| ≤ 1 / 8)
    (hs : |s| ≤ 1) : height 1 (-1) ς (u, s) = -hill (8 * (u - 1) + ς * s / 4) := by
  have h' := abs_le.1 h
  have hs' := abs_le.1 hs
  unfold height
  rw [hill_of_one_le (x := 8 * (u + 1) - ς * s / 4)
    (by rw [le_abs]; left; rcases hς with rfl | rfl <;> linarith)]
  ring

/-- Far from the crossings the heights of the orbit picture vanish. -/
theorem height_of_le_abs {ς u s : ℝ} (hς : ς = 1 ∨ ς = -1) (h : 5 / 4 ≤ |u|) (hs : |s| ≤ 1) :
    height 1 (-1) ς (u, s) = 0 := by
  have hs' := abs_le.1 hs
  unfold height
  rw [hill_of_one_le, hill_of_one_le]
  · ring
  · rcases le_abs.1 h with h | h
    · rw [le_abs]; left; rcases hς with rfl | rfl <;> simp only <;> linarith
    · rw [le_abs]; right; rcases hς with rfl | rfl <;> simp only <;> linarith
  · rcases le_abs.1 h with h | h
    · rw [le_abs]; left; rcases hς with rfl | rfl <;> simp only <;> linarith
    · rw [le_abs]; right; rcases hς with rfl | rfl <;> simp only <;> linarith

/-- The height function of the orbit picture is at most `1` in absolute value. -/
theorem abs_height_one_neg_one_le (ς : ℝ) (q : ℝ × ℝ) : |height 1 (-1) ς q| ≤ 1 := by
  unfold height
  rw [abs_le]
  constructor <;>
    linarith [hill_nonneg (8 * (q.1 + 1) - ς * q.2 / 4), hill_le_one (8 * (q.1 + 1) - ς * q.2 / 4),
      hill_nonneg (8 * (q.1 - 1) + ς * q.2 / 4), hill_le_one (8 * (q.1 - 1) + ς * q.2 / 4)]

/-- Outside the two windows the profile is at least `1/8`. -/
theorem le_profile_of_le_abs {u : ℝ} (h : 9 / 8 ≤ |u|) : 1 / 8 ≤ profile u := by
  rcases le_total |u| (29 / 16) with h1 | h1
  · rw [profile_eq_abs (by linarith) h1]
    linarith
  · linarith [(profile_mem_of_le_abs h1).1]

/-- Between the two windows the profile is at most `-1/8`. -/
theorem profile_le_of_abs_le {u : ℝ} (h : |u| ≤ 7 / 8) : profile u ≤ -(1 / 8) := by
  rcases le_total (3 / 16) |u| with h1 | h1
  · rw [profile_eq_abs h1 (by linarith)]
    linarith
  · rw [profile_of_abs_le (by linarith)]
    have := corner_le (l := 1 / 8) (by norm_num) u
    linarith

/-- Near the two ends the strands do not move. -/
theorem braidToOrbit_of_le_abs {ς : ℝ} (hς : ς = 1 ∨ ς = -1) (τ : ℝ) {u s : ℝ}
    (hu : 35 / 16 ≤ |u|) (hs : |s| ≤ 1) : braidToOrbit ς (τ, u, s) = braidToOrbit ς (0, u, s) := by
  have h1 : (9 : ℝ) / 8 ≤ |u| := by linarith
  have h2 : (5 : ℝ) / 4 ≤ |u| := by linarith
  ext i
  fin_cases i
  · rfl
  · simp [braidToOrbit, cos_halfTurns_of_abs_ge h1, profile_of_le_abs hu]
  · simp [braidToOrbit, sin_halfTurns_of_abs_ge h1, height_of_le_abs hς h2 hs]

/-- A convex combination of two numbers of `[-1, 1]` lies in `[-1, 1]`. -/
theorem abs_combination_le {τ a b : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |(1 - τ) * a + τ * b| ≤ 1 := by
  have ha' := abs_le.1 ha
  have hb' := abs_le.1 hb
  have h1 := sub_nonneg.2 hτ.2
  rw [abs_le]
  constructor
  · nlinarith [mul_nonneg h1 (by linarith [ha'.1] : (0 : ℝ) ≤ a + 1),
      mul_nonneg hτ.1 (by linarith [hb'.1] : (0 : ℝ) ≤ b + 1)]
  · nlinarith [mul_nonneg h1 (by linarith [ha'.2] : (0 : ℝ) ≤ 1 - a),
      mul_nonneg hτ.1 (by linarith [hb'.2] : (0 : ℝ) ≤ 1 - b)]

/-- The strands stay in the standard ball. -/
theorem braidToOrbit_mem_standardBall {ς : ℝ} (hς : ς = 1 ∨ ς = -1) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) {q : ℝ × ℝ} (hq : q ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) :
    braidToOrbit ς (τ, q) ∈ standardBall := by
  obtain ⟨hu, hs⟩ := hq
  have hp : |profile q.1| ≤ 1 := by
    have := profile_mem q.1
    rw [abs_le]
    constructor <;> linarith [this.1, this.2]
  have h1 := abs_le.1 (abs_combination_le hτ (abs_cos_le_one (halfTurns q.1)) hp)
  have h2 := abs_le.1 (abs_combination_le hτ (abs_sin_le_one (halfTurns q.1))
    (abs_height_one_neg_one_le ς q))
  intro k
  fin_cases k
  · exact abs_le.2 hu
  · show |ς * ((1 - τ) * cos (halfTurns q.1) + τ * profile q.1) + q.2 / 16| ≤ 3
    rw [abs_le]
    rcases hς with rfl | rfl <;> constructor <;> linarith [hs.1, hs.2]
  · show |ς * ((1 - τ) * sin (halfTurns q.1) + τ * height 1 (-1) ς q)| ≤ 3
    rw [abs_le]
    rcases hς with rfl | rfl <;> constructor <;> linarith

/-- The strands are immersed. -/
theorem injective_fderiv_braidToOrbit (ς τ : ℝ) (q : ℝ × ℝ) :
    Injective (fderiv ℝ (fun q : ℝ × ℝ => braidToOrbit ς (τ, q)) q) := by
  have hf : DifferentiableAt ℝ (fun q : ℝ × ℝ => braidToOrbit ς (τ, q)) q :=
    (((contDiff_braidToOrbit ς).comp (contDiff_const.prodMk contDiff_id)).differentiable
      (by simp)).differentiableAt
  have hg : ContDiff ℝ ∞ fun u : ℝ => ς * ((1 - τ) * cos (halfTurns u) + τ * profile u) :=
    contDiff_const.mul ((contDiff_const.mul (contDiff_cos.comp contDiff_halfTurns)).add
      (contDiff_const.mul contDiff_profile))
  refine injective_fderiv_of_triangular hf
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).prod (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)))
    (g := fun u => ς * ((1 - τ) * cos (halfTurns u) + τ * profile u)) (a := 1) (c := 1 / 16)
    one_ne_zero (by norm_num) (hg.differentiable (by simp)).differentiableAt fun p => ?_
  simp [braidToOrbit]
  ring

/-- The two strands are disjoint at every time.  Outside the two windows of the half turns their
projections to the plane of the first two coordinates are disjoint.  Inside the first window the
first strand is above the plane and the second below it, inside the second window the other way
round; there the heights of the braid do not vanish, and those of the orbit picture do not
vanish where its two strands cross. -/
theorem braidToOrbit_one_ne_neg_one {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) {q q' : ℝ × ℝ}
    (hq : q ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) (hq' : q' ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) :
    braidToOrbit 1 (τ, q) ≠ braidToOrbit (-1) (τ, q') := by
  intro h
  obtain ⟨u, s⟩ := q
  obtain ⟨u', s'⟩ := q'
  obtain ⟨-, hs⟩ := hq
  obtain ⟨-, hs'⟩ := hq'
  simp only at hs hs'
  have h0 : u = u' := by
    have := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
    simpa [braidToOrbit] using this
  subst h0
  have h1 : 1 * ((1 - τ) * cos (halfTurns u) + τ * profile u) + s / 16 =
      -1 * ((1 - τ) * cos (halfTurns u) + τ * profile u) + s' / 16 := by
    have := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h
    simpa [braidToOrbit] using this
  have h2 : 1 * ((1 - τ) * sin (halfTurns u) + τ * height 1 (-1) 1 (u, s)) =
      -1 * ((1 - τ) * sin (halfTurns u) + τ * height 1 (-1) (-1) (u, s')) := by
    have := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h
    simpa [braidToOrbit] using this
  have hV : |(1 - τ) * cos (halfTurns u) + τ * profile u| ≤ 1 / 16 := by
    rw [abs_le]
    constructor <;> linarith [hs.1, hs.2, hs'.1, hs'.2]
  have hV' := abs_le.1 hV
  have hτ1 := sub_nonneg.2 hτ.2
  have hsa : |s| ≤ 1 := abs_le.2 hs
  have hsa' : |s'| ≤ 1 := abs_le.2 hs'
  rcases le_total (9 / 8) |u| with hu | hu
  · -- outside the windows
    have hp := le_profile_of_le_abs hu
    rw [cos_halfTurns_of_abs_ge hu] at hV'
    nlinarith [mul_nonneg hτ.1 (by linarith : (0 : ℝ) ≤ profile u - 1 / 8)]
  rcases le_total |u| (7 / 8) with hu' | hu'
  · -- between the windows
    have hp := profile_le_of_abs_le hu'
    have hu'' := abs_le.1 hu'
    rw [cos_halfTurns_of_mem (by linarith [hu''.1]) hu''.2] at hV'
    nlinarith [mul_nonneg hτ.1 (by linarith : (0 : ℝ) ≤ -(1 / 8) - profile u)]
  rcases le_total 0 u with hu0 | hu0
  · -- the second window
    rw [abs_of_nonneg hu0] at hu hu'
    have hw : |u - 1| ≤ 1 / 8 := by rw [abs_le]; constructor <;> linarith
    rw [height_of_abs_sub_le (Or.inl rfl) hw hsa, height_of_abs_sub_le (Or.inr rfl) hw hsa'] at h2
    have hS : sin (halfTurns u) ≤ 0 := by
      rcases eq_or_lt_of_le hu with hu1 | hu1
      · rw [sin_halfTurns_of_ge hu1.ge]
      rcases eq_or_lt_of_le hu' with hu2 | hu2
      · rw [sin_halfTurns_of_mem (by linarith) hu2.ge]
      · exact (sin_halfTurns_neg (by rw [abs_lt]; constructor <;> linarith)).le
    have n1 := hill_nonneg (8 * (u - 1) + 1 * s / 4)
    have n2 := hill_nonneg (8 * (u - 1) + -1 * s' / 4)
    have k1 : (1 - τ) * sin (halfTurns u) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hτ1 hS
    have k2 : 0 ≤ τ * hill (8 * (u - 1) + 1 * s / 4) := mul_nonneg hτ.1 n1
    have k3 : 0 ≤ τ * hill (8 * (u - 1) + -1 * s' / 4) := mul_nonneg hτ.1 n2
    have z1 : (1 - τ) * sin (halfTurns u) = 0 := by linarith
    have z2 : τ * hill (8 * (u - 1) + 1 * s / 4) = 0 := by linarith
    -- the time is `1`, or the braid is at a multiple of a half turn
    by_cases hτ' : τ = 1
    · subst hτ'
      have hprof : |profile u| ≤ 1 / 16 := by simpa using hV
      have hu1 := abs_le.1 (abs_abs_sub_one_le_of_abs_profile_le hprof)
      rw [abs_of_nonneg hu0] at hu1
      have p2 : 0 < hill (8 * (u - 1) + 1 * s / 4) := by
        rw [hill_pos_iff, abs_lt]; constructor <;> linarith [hs.1, hs.2]
      linarith
    · have hS0 : sin (halfTurns u) = 0 := by
        rcases mul_eq_zero.1 z1 with h3 | h3
        · exact absurd (by linarith : τ = 1) hτ'
        · exact h3
      -- then the window is left
      rcases eq_or_lt_of_le hu with hu1 | hu1
      · have hp := le_profile_of_le_abs (u := u) (by rw [abs_of_nonneg hu0]; exact hu1.ge)
        rw [cos_halfTurns_of_ge hu1.ge] at hV'
        nlinarith [mul_nonneg hτ.1 (by linarith : (0 : ℝ) ≤ profile u - 1 / 8)]
      rcases eq_or_lt_of_le hu' with hu2 | hu2
      · have hp := profile_le_of_abs_le (u := u) (by rw [abs_of_nonneg hu0]; exact hu2.ge)
        rw [cos_halfTurns_of_mem (by linarith) hu2.ge] at hV'
        nlinarith [mul_nonneg hτ.1 (by linarith : (0 : ℝ) ≤ -(1 / 8) - profile u)]
      · have := sin_halfTurns_neg (u := u) (by rw [abs_lt]; constructor <;> linarith)
        linarith
  · -- the first window
    rw [abs_of_nonpos hu0] at hu hu'
    have hw : |u + 1| ≤ 1 / 8 := by rw [abs_le]; constructor <;> linarith
    rw [height_of_abs_add_le (Or.inl rfl) hw hsa, height_of_abs_add_le (Or.inr rfl) hw hsa'] at h2
    have hS : 0 ≤ sin (halfTurns u) := by
      rcases eq_or_lt_of_le hu with hu1 | hu1
      · rw [sin_halfTurns_of_le (by linarith)]
      rcases eq_or_lt_of_le hu' with hu2 | hu2
      · rw [sin_halfTurns_of_mem (by linarith) (by linarith)]
      · exact (sin_halfTurns_pos (by rw [abs_lt]; constructor <;> linarith)).le
    have n1 := hill_nonneg (8 * (u + 1) - 1 * s / 4)
    have n2 := hill_nonneg (8 * (u + 1) - -1 * s' / 4)
    have k1 : 0 ≤ (1 - τ) * sin (halfTurns u) := mul_nonneg hτ1 hS
    have k2 : 0 ≤ τ * hill (8 * (u + 1) - 1 * s / 4) := mul_nonneg hτ.1 n1
    have k3 : 0 ≤ τ * hill (8 * (u + 1) - -1 * s' / 4) := mul_nonneg hτ.1 n2
    have z1 : (1 - τ) * sin (halfTurns u) = 0 := by linarith
    have z2 : τ * hill (8 * (u + 1) - 1 * s / 4) = 0 := by linarith
    by_cases hτ' : τ = 1
    · subst hτ'
      have hprof : |profile u| ≤ 1 / 16 := by simpa using hV
      have hu1 := abs_le.1 (abs_abs_sub_one_le_of_abs_profile_le hprof)
      rw [abs_of_nonpos hu0] at hu1
      have p2 : 0 < hill (8 * (u + 1) - 1 * s / 4) := by
        rw [hill_pos_iff, abs_lt]; constructor <;> linarith [hs.1, hs.2]
      linarith
    · have hS0 : sin (halfTurns u) = 0 := by
        rcases mul_eq_zero.1 z1 with h3 | h3
        · exact absurd (by linarith : τ = 1) hτ'
        · exact h3
      rcases eq_or_lt_of_le hu with hu1 | hu1
      · have hp := le_profile_of_le_abs (u := u) (by rw [abs_of_nonpos hu0]; exact hu1.ge)
        rw [cos_halfTurns_of_le (by linarith)] at hV'
        nlinarith [mul_nonneg hτ.1 (by linarith : (0 : ℝ) ≤ profile u - 1 / 8)]
      rcases eq_or_lt_of_le hu' with hu2 | hu2
      · have hp := profile_le_of_abs_le (u := u) (by rw [abs_of_nonpos hu0]; exact hu2.ge)
        rw [cos_halfTurns_of_mem (by linarith) (by linarith)] at hV'
        nlinarith [mul_nonneg hτ.1 (by linarith : (0 : ℝ) ≤ -(1 / 8) - profile u)]
      · have := sin_halfTurns_pos (u := u) (by rw [abs_lt]; constructor <;> linarith)
        linarith

/-- Each strand is embedded, and the two strands are disjoint, at every time. -/
theorem braidToOrbit_injective {ς ς' : ℝ} (hς : ς = 1 ∨ ς = -1) (hς' : ς' = 1 ∨ ς' = -1) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) {q q' : ℝ × ℝ} (hq : q ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)
    (hq' : q' ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)
    (h : braidToOrbit ς (τ, q) = braidToOrbit ς' (τ, q')) : ς = ς' ∧ q = q' := by
  have same : ∀ σ : ℝ, braidToOrbit σ (τ, q) = braidToOrbit σ (τ, q') → q = q' := by
    intro σ hσ
    have h0 : q.1 = q'.1 := by
      have := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) hσ
      simpa [braidToOrbit] using this
    have h1 : σ * ((1 - τ) * cos (halfTurns q.1) + τ * profile q.1) + q.2 / 16 =
        σ * ((1 - τ) * cos (halfTurns q'.1) + τ * profile q'.1) + q'.2 / 16 := by
      have := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) hσ
      simpa [braidToOrbit] using this
    rw [h0] at h1
    exact Prod.ext h0 (by linarith)
  rcases hς with rfl | rfl <;> rcases hς' with rfl | rfl
  · exact ⟨rfl, same 1 h⟩
  · exact absurd h (braidToOrbit_one_ne_neg_one hτ hq hq')
  · exact absurd h.symm (braidToOrbit_one_ne_neg_one hτ hq' hq)
  · exact ⟨rfl, same (-1) h⟩

/-- The strands of the orbit picture lie in the standard ball. -/
theorem pairStrip_orbit_mem_standardBall {ς : ℝ} (hς : ς = 1 ∨ ς = -1) {q : ℝ × ℝ}
    (hq : q ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) : pairStrip 1 (-1) 0 ς q ∈ standardBall := by
  rw [← braidToOrbit_one]
  exact braidToOrbit_mem_standardBall hς ⟨zero_le_one, le_rfl⟩ hq

/-- The sign of a strand is `1` or `-1`. -/
theorem sgn_eq (k : Fin 2) : sgn k = 1 ∨ sgn k = -1 := by
  fin_cases k
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The two strands have different signs. -/
theorem sgn_injective : Injective sgn := by
  intro j j' h
  fin_cases j <;> fin_cases j' <;> simp [sgn] at h ⊢ <;> norm_num at h

/-- The orbit picture is the union of its two strands. -/
theorem iUnion_pairStrip_orbit :
    (⋃ k : Fin 2, pairStrip 1 (-1) 0 (sgn k) '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)) =
      orbitPair := by
  ext x
  simp only [mem_iUnion, Fin.exists_fin_two, sgn_zero, sgn_one]
  rfl

/-- The orbit picture lies in the standard ball. -/
theorem orbitPair_subset_standardBall : orbitPair ⊆ standardBall := by
  rintro _ (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
  · exact pairStrip_orbit_mem_standardBall (Or.inl rfl) hq
  · exact pairStrip_orbit_mem_standardBall (Or.inr rfl) hq

/-- **From the flat two-braid to the orbit picture.**  Let `χ` be a chart of the open subset `U`
of `ℝ³` on an open set `Z` containing the standard ball, and let the framed link `L` of `U` have
a band family `b` whose bands `ι 0`, `ι 1` run through the chart as the two bands of the flat
two-braid about the axis (lengthwise windows), `L` meeting the image of the standard ball in the
flat two-braid only.  Then there is a framed link `LO` of `U`, joined to `L` by an isotopy of
bands, which coincides with `L` outside the image of the standard ball and is the orbit picture
`Skein.TwoStrand.orbitPair` inside; it has a band family in which the two strands of the orbit
picture are lengthwise windows, with the parameters of the old windows. -/
theorem exists_bandIsotopic_orbitPair (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)))
    {Z : Set (EuclideanSpace ℝ (Fin 3))} (hZ : IsOpen Z)
    {χ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hχ : ContDiffOn ℝ ∞ χ Z)
    (hχU : MapsTo χ Z (U : Set (EuclideanSpace ℝ (Fin 3))))
    (hχdet : ∀ p ∈ Z, 0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      fun j => fderiv ℝ χ p (EuclideanSpace.single j (1 : ℝ)))
    (hχi : InjOn χ Z) (hball : standardBall ⊆ Z)
    {L : FramedLink (𝓡 3) U} {n : ℕ} {b : Fin n → ℝ × ℝ → U} (hb : IsBandFamily (𝓡 3) b)
    (hL : (L : Set U) = bandSet b) {ι : Fin 2 → Fin n} {t₀ c e : Fin 2 → ℝ}
    (hc : ∀ k, c k ≠ 0) (he : ∀ k, |e k| = 1)
    (hwin : ∀ k, ∀ u ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      (b (ι k) (t₀ k + c k * u, e k * s) : EuclideanSpace ℝ (Fin 3)) =
        χ (rigidPair (fun _ _ => 0) k (u, s)))
    (hin : Subtype.val '' (L : Set U) ∩ χ '' standardBall =
      χ '' pic (rigidPair fun _ _ => 0)) :
    ∃ (LO : FramedLink (𝓡 3) U) (bO : Fin n → ℝ × ℝ → U), IsBandFamily (𝓡 3) bO ∧
      (LO : Set U) = bandSet bO ∧
      Subtype.val '' (LO : Set U) =
        (Subtype.val '' (L : Set U) \ χ '' standardBall) ∪ χ '' orbitPair ∧
      (∀ k, ∀ u ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
        (bO (ι k) (t₀ k + c k * u, e k * s) : EuclideanSpace ℝ (Fin 3)) =
          χ (pairStrip 1 (-1) 0 (sgn k) (u, s))) ∧
      L.BandIsotopic LO := by
  -- a global map which is the chart on the standard ball
  obtain ⟨φ, hφ, hφχ⟩ := exists_isOrientedBall_of_contMDiffOn (Manifold.Orientation.euclidean 3)
    hZ hball (ψ := χ) hχ.contMDiffOn
    (fun p hp => by
      rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos]
      exact hχdet p hp)
    (hχi.mono hball)
  have hφS : ∀ S : Set (EuclideanSpace ℝ (Fin 3)), S ⊆ standardBall → φ '' S = χ '' S := fun S hS =>
    image_congr fun x hx => hφχ x (hS hx)
  -- the bands in `ℝ³`
  set B : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun i p => (b i p : EuclideanSpace ℝ (Fin 3)) with hBdef
  have hB : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) B := hb.subtype_val
  have hLB : Subtype.val '' (L : Set U) = bandSet B := by
    rw [hL]
    exact image_val_bandSet fun _ _ _ _ => rfl
  -- the pictures at the two ends
  have hflat : (⋃ j : Fin 2, (fun q : ℝ × ℝ => braidToOrbit (sgn j) (0, q)) ''
      (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)) = pic (rigidPair fun _ _ => 0) :=
    iUnion_congr fun j => image_congr fun q _ => braidToOrbit_zero j q
  have horbit : (⋃ j : Fin 2, (fun q : ℝ × ℝ => braidToOrbit (sgn j) (1, q)) ''
      (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)) = orbitPair := by
    rw [← iUnion_pairStrip_orbit]
    exact iUnion_congr fun j => image_congr fun q _ => braidToOrbit_one (sgn j) q
  have hflatB : pic (rigidPair fun _ _ => 0) ⊆ standardBall := pic_rigidPair_subset _
  have hinB : bandSet B ∩ φ '' standardBall =
      φ '' ⋃ j : Fin 2, (fun q : ℝ × ℝ => braidToOrbit (sgn j) (0, q)) ''
        (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) := by
    rw [hflat, hφS _ hflatB, hφS _ subset_rfl, ← hLB]
    exact hin
  obtain ⟨G, hGsm, hGband, hGset, hGwin, -⟩ := exists_bands_of_chart_windows
    (IsOrientedBall.contDiff hφ) hφ.2.2 (fun p _ => IsOrientedBall.injective_fderiv hφ p) hB
    (fun j => braidToOrbit (sgn j)) (fun j => contDiff_braidToOrbit _) ι t₀ c e hc he
    (by
      intro j u hu s hs
      show (b (ι j) (t₀ j + c j * u, e j * s) : EuclideanSpace ℝ (Fin 3)) =
        φ (braidToOrbit (sgn j) (0, u, s))
      rw [braidToOrbit_zero, hφχ _ (rigidPair_mem_standardBall _ j ⟨hu, hs⟩)]
      exact hwin j u hu s hs)
    hinB (δ := 1 / 2) (by norm_num)
    (by
      intro j τ u s hu hu' hs
      refine braidToOrbit_of_le_abs (sgn_eq j) τ ?_ hs
      rcases hu' with h | h
      · rw [le_abs]; right; linarith
      · rw [le_abs]; left; linarith)
    (S := Icc (0 : ℝ) 1) ⟨le_rfl, zero_le_one⟩
    (fun τ hτ j q hq => braidToOrbit_mem_standardBall (sgn_eq j) hτ hq)
    (fun τ _ j q _ => injective_fderiv_braidToOrbit _ τ q)
    (fun τ hτ j j' q hq q' hq' h => by
      obtain ⟨h1, h2⟩ := braidToOrbit_injective (sgn_eq j) (sgn_eq j') hτ hq hq' h
      exact ⟨sgn_injective h1, h2⟩)
  -- the bands lie in `U`
  have hGU : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ i s t, |t| ≤ 1 → G τ i (s, t) ∈ U := by
    intro τ hτ i s t ht
    have h1 : G τ i (s, t) ∈ bandSet (G τ) := ⟨i, s, t, ht, rfl⟩
    rw [hGset τ hτ] at h1
    rcases h1 with ⟨⟨j, s', t', -, h2⟩, -⟩ | ⟨p, hp, h2⟩
    · rw [← h2]
      exact (b j (s', t')).2
    · obtain ⟨j, q, hq, rfl⟩ := mem_iUnion.1 hp
      have hmem : braidToOrbit (sgn j) (τ, q) ∈ standardBall :=
        braidToOrbit_mem_standardBall (sgn_eq j) hτ hq
      rw [← h2, hφχ _ hmem]
      exact hχU (hball hmem)
  obtain ⟨G', hG'sm, hG'band, hG'0, hG'1⟩ := exists_bands_opens_of_family (F := G) (U := U)
    (fun i => (hGsm i).contMDiff) hGband hGU
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hv0 : Subtype.val '' bandSet (G' 0) = bandSet (G 0) := image_val_bandSet hG'0
  have hv1 : Subtype.val '' bandSet (G' 1) = bandSet (G 1) := image_val_bandSet hG'1
  have hset0 : bandSet (G 0) = bandSet B := by
    rw [hGset 0 h0, ← hinB]
    exact sdiff_union_inter _ _
  have hL0 : (L : Set U) = bandSet (G' 0) := by
    apply Subtype.val_injective.image_injective
    rw [hLB, hv0, hset0]
  have habs : ∀ {e s : ℝ}, |e| = 1 → s ∈ Icc (-1 : ℝ) 1 → |e * s| ≤ 1 := by
    intro e s he hs
    rw [abs_mul, he, one_mul]
    exact abs_le.2 hs
  refine ⟨⟨bandSet (G' 1), n, G' 1, hG'band 1, rfl⟩, G' 1, hG'band 1, rfl, ?_, ?_,
    ⟨n, G', hG'sm, fun u _ => hG'band u, hL0, rfl⟩⟩
  · show Subtype.val '' bandSet (G' 1) = _
    rw [hv1, hGset 1 h1, horbit, hφS _ orbitPair_subset_standardBall, hφS _ subset_rfl, hLB]
  · intro k u hu s hs
    rw [hG'1 _ _ _ (habs (he k) hs), hGwin 1 k u hu s hs]
    show φ (braidToOrbit (sgn k) (1, u, s)) = _
    rw [braidToOrbit_one, hφχ _ (pairStrip_orbit_mem_standardBall (sgn_eq k) ⟨hu, hs⟩)]

end TwoStrand

end Skein
