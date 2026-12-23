/-
The picture with the turn-backs of the strips `out` and `inn` across the bridge: its loop lies
in a ball.
-/
import Canon.Lemmas.QuantumRep.InfiniteImage.BridgeTriplePicture
import Canon.Lemmas.QuantumRep.InfiniteImage.RingBall
import Canon.Lemmas.Skein.TripleTwistCapsCyl

/-!
# The turn-backs of `out` and `inn` across the bridge

In the computation of the bridge twist on the middle link of the three-dimensional block the
framed link `K₂` occurs: the three bands across the bridge with the strips `out` and `inn`
replaced, over the zone `A` of the model cylinder, by their turn-backs
(`Skein.TripleTwist.picA`).  The bands `out` and `inn` with the turn-backs form a loop round the
hole `0` which is cut at the middle height of the zone `A`: it lies over the ring round the hole
`0` cut at that height, which is a coordinate box of the neighbourhood of the handlebody.  Hence
the class of `K₂` is a multiple of the class of its remaining component, the band `far`.

## Main statements

* `Skein.TripleTwist.picA_cases`: a point of the picture lies on the side of `far` or, off the
  middle height of the zone `A`, on the side of `out` and `inn`.
* `Surface.StandardModel.bridgeModelChart_mem_image_ringChart`: the points of the model chart on
  the side of `out` and `inn`, off a height, lie over the ring cut at that height.
* `Surface.StandardModel.ringBand_mem_ring_or_cyl`: a band about the hole `0` lies over the cut
  ring, or on the cut inside the model cylinder.
* `Surface.StandardModel.exists_far_picA`: the class of `K₂` is a multiple of the class of its
  part beyond a plane, which is a framed link.
-/

open Set Function QuantumRep.InfiniteImage
open Complex (I exp)
open scoped Manifold ContDiff

noncomputable section

namespace Skein.TripleTwist

open StripTube

variable {s w a δ : ℝ}

/-- **The two sides of the picture with the turn-backs of `out` and `inn`.**  A point of the
picture lies on the strip `far`, between `3 s - w` and `3 s + w` from the plane of the axis, or
it lies at most `w` beyond the plane of the axis on the side of `out`, and then not at the
middle height `-a / 2` of the zone `A`. -/
theorem picA_cases (hs : 0 < s) (hw : 0 < w) (hws : 32 * w ≤ s) (ha : 0 < a)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ picA s w a δ) :
    (3 * s - w ≤ p 1 ∧ p 1 ≤ 3 * s + w) ∨ (p 0 ≠ -(a / 2) ∧ -(3 * s) - w ≤ p 1 ∧ p 1 ≤ w) := by
  have hre : ∀ z : ℂ, ‖cx p - z‖ ≤ w → |p 1 - z.re| ≤ w := fun z hz =>
    (Complex.abs_re_le_norm (cx p - z)).trans hz
  rcases hp with ⟨htri, hnot⟩ | hcap
  · obtain ⟨-, k, hk⟩ := mem_triPic.1 htri
    have h1 := norm_cx_sub_le_of_mem hw.le hk
    rw [pairPos_zero] at h1
    have htube : p 0 = -(a / 2) → ‖pos s k - midA s‖ = 5 * s / 2 → False := by
      intro h0 hmid
      refine hnot ⟨?_, ?_⟩
      · rw [h0]
        constructor <;> linarith
      · have h2 := norm_add_le (cx p - pos s k) (pos s k - midA s)
        rw [sub_add_sub_cancel] at h2
        linarith
    fin_cases k
    · right
      have h2 := abs_le.1 (hre _ h1)
      have h3 : (pos s ⟨0, by norm_num⟩).re = -(3 * s) := by
        show (outPos s).re = _
        simp [outPos]
      rw [h3] at h2
      exact ⟨fun h0 => htube h0 (norm_outPos_sub_midA hs.le), by linarith [h2.1],
        by linarith [h2.2]⟩
    · left
      have h2 := abs_le.1 (hre _ h1)
      have h3 : (pos s ⟨1, by norm_num⟩).re = 3 * s := by
        show (farPos s).re = _
        simp [farPos]
      rw [h3] at h2
      exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
    · right
      have h2 := abs_le.1 (hre _ h1)
      have h3 : (pos s ⟨2, by norm_num⟩).re = 0 := by
        show (innPos s).re = _
        simp [innPos]
      rw [h3] at h2
      exact ⟨fun h0 => htube h0 (norm_innPos_sub_midA hs.le), by linarith [h2.1],
        by linarith [h2.2]⟩
  · right
    obtain ⟨⟨r, hr, hpr⟩, h0, -⟩ := mem_aff_image_turnBacks (by linarith : (0 : ℝ) < 2 * w)
      le_rfl (by linarith : 9 * (2 * w) ≤ 5 * s / 2) hcap
    have hr' := abs_le.1 hr
    have h1 : p 1 = -(3 * s / 2) + 3 / 5 * r := by
      have h := congrArg Complex.re hpr
      rw [exp_tilt] at h
      simp only [midA] at h
      have h2 : (cx p).re = p 1 := rfl
      rw [h2] at h
      rw [h]
      simp
      ring
    refine ⟨fun h => ?_, by rw [h1]; linarith [hr'.1], by rw [h1]; linarith [hr'.2]⟩
    rw [h, sub_neg_eq_add, neg_add_cancel, abs_zero] at h0
    linarith

end Skein.TripleTwist

namespace Surface.StandardModel

open Skein Skein.PlanarAnnuli Skein.CircleBand Skein.StripTube Skein.TripleTwist

variable {g : ℕ} {ε y₀ : ℝ}

/-- The projection to the plane of a point of the model chart of the bridge arm over the
straight box: the model point `p` lies over the point `(x₀ + p 1, p 0)`. -/
theorem planeProj_bridgeModelChart (hg : 2 ≤ g) {p : EuclideanSpace ℝ (Fin 3)}
    (h0 : |p 0| ≤ 1 / (10 * g)) (h1 : |p 1| ≤ 1 / (5 * g)) :
    planeProj (bridgeModelChart g p) = ⟨neckCentre g + p 1, p 0⟩ := by
  have h := sheetChart_boxBend_eq_bridgeModelChart hg (κ := 1 / 2) (by norm_num)
    (z := ⟨neckCentre g + p 1, p 0⟩) (by
      show |neckCentre g + p 1 - neckCentre g| ≤ 1 / (5 * (g : ℝ))
      rwa [add_sub_cancel_left]) h0 (1 - 2 * p 2)
  have e : (!₂[(⟨neckCentre g + p 1, p 0⟩ : ℂ).im,
      (⟨neckCentre g + p 1, p 0⟩ : ℂ).re - neckCentre g,
      -(1 / 2 * (1 - 2 * p 2 - 1))] : EuclideanSpace ℝ (Fin 3)) = p := by
    ext i
    fin_cases i
    · rfl
    · show neckCentre g + p 1 - neckCentre g = p 1
      ring
    · show -(1 / 2 * (1 - 2 * p 2 - 1)) = p 2
      ring
  rw [e] at h
  rw [← h, sheetChart, planeProj_sheet, boxBend_fst]

/-- **The side of `out` and `inn` of the model chart lies over the cut ring.**  A point of the
model chart of the bridge arm over the straight box, between `ρ/2` before and `ρ/10` beyond the
plane of the axis and not at the height `y₀`, which lies in the neighbourhood of the handlebody,
is a point of the image of the coordinate box of the ring round the hole `0` cut at the height
`y₀`. -/
theorem bridgeModelChart_mem_image_ringChart (hg : 2 ≤ g) (hε : 0 < ε)
    {p : EuclideanSpace ℝ (Fin 3)} (hq : bridgeModelChart g p ∈ handleSet g ε)
    (h0 : |p 0| ≤ 1 / (10 * g)) (hy : p 0 ≠ y₀) (h1 : -(1 / 2 * holeRadius g) ≤ p 1)
    (h2 : p 1 < 1 / 10 * holeRadius g) :
    bridgeModelChart g p ∈
      ringChart g ε '' {p | ∀ i, ringLo g y₀ i < p i ∧ p i < ringHi g y₀ i} := by
  have hg0 : 0 < g := by omega
  have hgr : (0 : ℝ) < g := Nat.cast_pos.2 hg0
  have hρ := holeRadius_pos hg0
  have hρg : holeRadius g = 1 / (3 * (g : ℝ)) := rfl
  have e10 : 1 / (10 * (g : ℝ)) = 3 / 10 * holeRadius g := by rw [hρg]; field_simp
  have e5 : 1 / (5 * (g : ℝ)) = 3 / 5 * holeRadius g := by rw [hρg]; field_simp
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  set ρ := holeRadius g with hρdef
  set v : ℝ := p 0 / (2 * ρ) with hv
  set D : ℝ := 3 * ρ + p 1 with hD
  have hD1 : 5 / 2 * ρ ≤ D := by rw [hD]; linarith
  have hD2 : D < 31 / 10 * ρ := by rw [hD]; linarith
  have hD0 : 0 < D := by linarith
  have hv2 : v ^ 2 ≤ 9 / 16 := by
    have h3 : |v| ≤ 3 / 20 := by
      rw [hv, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * ρ), div_le_iff₀ (by positivity)]
      rw [e10] at h0
      linarith
    have h4 := abs_le.1 h3
    nlinarith
  have hroot1 : 1 ≤ √(1 + v ^ 2) := by
    rw [Real.le_sqrt' one_pos]
    nlinarith [sq_nonneg v]
  have hroot2 : √(1 + v ^ 2) ≤ 5 / 4 := by
    rw [Real.sqrt_le_left (by norm_num)]
    nlinarith
  have hroot0 : 0 < √(1 + v ^ 2) := by linarith
  have hang : 2 * Real.pi * (Real.arctan v / (2 * Real.pi)) = Real.arctan v :=
    mul_div_cancel₀ _ hπ
  have hcos : Real.cos (2 * Real.pi * (Real.arctan v / (2 * Real.pi))) = 1 / √(1 + v ^ 2) := by
    rw [hang, Real.cos_arctan]
  have hsin : Real.sin (2 * Real.pi * (Real.arctan v / (2 * Real.pi))) = v / √(1 + v ^ 2) := by
    rw [hang, Real.sin_arctan]
  have hside : IsStraightSide g (bridgeFactor g) 1 (6 / 5 * ρ) (7 / 5 * ρ) (5 / 2 * ρ)
      (31 / 10 * ρ) :=
    isStraightSide_bridgeFactor_one hg0 le_rfl (by linarith) (by linarith) (by linarith) le_rfl
      le_rfl
  have hc0 : sideCentre g 1 + D = neckCentre g + p 1 := by
    rw [hD]
    unfold sideCentre
    ring
  refine mem_image_ringChart hg hε hq (σ := Real.arctan v / (2 * Real.pi))
    (r := D * √(1 + v ^ 2)) ?_ ?_ ?_ ?_
  · nlinarith
  · have hb : ringOuter g (Real.arctan v / (2 * Real.pi)) = 31 / 10 * ρ * √(1 + v ^ 2) := by
      unfold ringOuter
      rw [← hρdef, bulge_of_ge (by
        rw [one_mul, hcos, le_div_iff₀ hroot0]
        linarith), one_mul, hcos]
      field_simp
    rw [hb]
    nlinarith
  · intro k hk
    have h3 : Real.arctan v - Real.arctan (y₀ / (2 * ρ)) = 2 * Real.pi * k := by
      unfold ringCut at hk
      rw [← hρdef] at hk
      field_simp at hk
      linarith
    have h4 := Real.neg_pi_div_two_lt_arctan v
    have h5 := Real.arctan_lt_pi_div_two v
    have h6 := Real.neg_pi_div_two_lt_arctan (y₀ / (2 * ρ))
    have h7 := Real.arctan_lt_pi_div_two (y₀ / (2 * ρ))
    have hπ0 := Real.pi_pos
    have hk0 : k = 0 := by
      have h8 : (-1 : ℝ) < 2 * k := by nlinarith
      have h9 : (2 : ℝ) * k < 1 := by nlinarith
      have h10 : (-1 : ℤ) < 2 * k := by exact_mod_cast h8
      have h11 : 2 * k < (1 : ℤ) := by exact_mod_cast h9
      omega
    rw [hk0, Int.cast_zero, mul_zero, sub_eq_zero] at h3
    have h12 := Real.arctan_injective h3
    apply hy
    rw [hv] at h12
    field_simp at h12
    linarith
  · rw [planeProj_bridgeModelChart hg h0 (by
      rw [e5, abs_le]
      constructor <;> linarith)]
    have hre : ((sideCentre g 1 : ℂ) +
        ((D * √(1 + v ^ 2) : ℝ) : ℂ) * curve (Real.arctan v / (2 * Real.pi))).re =
        neckCentre g + p 1 := by
      rw [re_add_mul_curve, hcos, ← hc0]
      field_simp
    have him : ((sideCentre g 1 : ℂ) +
        ((D * √(1 + v ^ 2) : ℝ) : ℂ) * curve (Real.arctan v / (2 * Real.pi))).im = D * v := by
      rw [im_add_mul_curve, hsin]
      field_simp
    have hfac : bridgeFactor g (neckCentre g + p 1) = 2 * ρ / D := by
      have hx : (1 : ℝ) * (neckCentre g + p 1 - sideCentre g 1) = D := by
        rw [← hc0]
        ring
      rw [hside.factor_eq _ (by rw [hx]; exact hD1) (by rw [hx]; exact hD2.le), hx]
    refine Complex.ext hre.symm ?_
    show p 0 = _ * colRate (bridgeFactor g) 1 _
    rw [colRate_one, hre, him, hfac, hv]
    field_simp

/-- The curves with a straight side are functions of the angle. -/
theorem bulge_add_intCast (e r d σ : ℝ) (k : ℤ) : bulge e r d (σ + k) = bulge e r d σ := by
  have h : Function.Periodic (bulge e r d) 1 := fun s => bulge_add_one e r d s
  have h2 := h.int_mul k σ
  rwa [mul_one] at h2

/-- **The band `far` lies beyond the plane.**  The points of the star-shaped annulus of the band
about the hole `1` lie at least `16ρ/5` from the centre of the hole `0`, measured along the real
axis. -/
theorem le_re_of_mem_far (hg : 0 < g) {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1 / 4 * holeRadius g)
    {z : ℂ}
    (hz : z ∈ starAnnulus (tripleCentre g 2)
      (bulge (tripleSide 2) (tripleInner g 2) (tripleNear g w 2))
      (bulge (tripleSide 2) (tripleOuter g 2) (tripleFar g w 2))) :
    sideCentre g 1 + 16 / 5 * holeRadius g ≤ z.re := by
  have hρ := holeRadius_pos hg
  obtain ⟨σ, r, h1, h2, rfl⟩ := hz
  have h1' : bulge (-1) (6 / 5 * holeRadius g) (51 / 20 * holeRadius g - w) σ ≤ r := h1
  have h2' : r ≤ bulge (-1) (7 / 5 * holeRadius g) (51 / 20 * holeRadius g + w) σ := h2
  have he : |(-1 : ℝ)| = 1 := by rw [abs_neg, abs_one]
  have hr0 : 0 ≤ r :=
    le_trans (by positivity) ((le_bulge he (by positivity) (by linarith) σ).trans h1')
  have h3 := side_mul_re_sub_le (g := g) he (by positivity : (0 : ℝ) ≤ 7 / 5 * holeRadius g)
    (by linarith : 7 / 5 * holeRadius g ≤ 51 / 20 * holeRadius g + w) hr0 h2'
  have h4 : tripleCentre g 2 = (sideCentre g (-1) : ℂ) := rfl
  rw [h4]
  unfold sideCentre at h3 ⊢
  linarith

/-- **A band about the hole `0` lies over the cut ring, or on the cut in the model cylinder.**
Let a band about the centre of the hole `0` lie between two curves with a straight side across
the bridge, inside the ring.  A point of the band, with the columns rescaled, lifted to a level
`ℓ` and bent, which lies in the neighbourhood of the handlebody, is a point of the image of the
coordinate box of the ring cut at the height `y₀` or a point of the image of the model cylinder
under the model chart of the bridge arm. -/
theorem ringBand_mem_ring_or_cyl (hg : 2 ≤ g) (hε : 0 < ε) {δ : ℝ} (hy : |y₀| ≤ δ)
    (hδ' : δ ≤ 1 / (10 * g)) {r₁ r₂ d₁ d₂ ℓ : ℝ} (hr₁ : 6 / 5 * holeRadius g ≤ r₁)
    (hrd : r₁ ≤ d₁) (hr₂ : r₂ < 19 / 10 * holeRadius g) (hd₁ : 5 / 2 * holeRadius g ≤ d₁)
    (hd₂ : d₂ < 31 / 10 * holeRadius g) (hℓ : |ℓ - 1| ≤ 6 / 5 * holeRadius g) {σ r : ℝ}
    (h1 : bulge 1 r₁ d₁ σ ≤ r) (h2 : r ≤ bulge 1 r₂ d₂ σ)
    (hq : sheetChart g (boxBend g (1 / 2) 1 (colScale (bridgeFactor g) 1
      ((sideCentre g 1 : ℂ) + (r : ℂ) * curve σ, ℓ))) ∈ handleSet g ε) :
    sheetChart g (boxBend g (1 / 2) 1 (colScale (bridgeFactor g) 1
        ((sideCentre g 1 : ℂ) + (r : ℂ) * curve σ, ℓ))) ∈
        ringChart g ε '' {p | ∀ j, ringLo g y₀ j < p j ∧ p j < ringHi g y₀ j} ∨
      sheetChart g (boxBend g (1 / 2) 1 (colScale (bridgeFactor g) 1
        ((sideCentre g 1 : ℂ) + (r : ℂ) * curve σ, ℓ))) ∈
        bridgeModelChart g '' cyl (Icc (-δ) δ) (16 * (1 / (20 * g))) := by
  have hg0 : 0 < g := by omega
  have hgr : (0 : ℝ) < g := Nat.cast_pos.2 hg0
  have hρ := holeRadius_pos hg0
  have hρg : holeRadius g = 1 / (3 * (g : ℝ)) := rfl
  have es : 1 / (20 * (g : ℝ)) = 3 / 20 * holeRadius g := by rw [hρg]; field_simp
  have e10 : 1 / (10 * (g : ℝ)) = 3 / 10 * holeRadius g := by rw [hρg]; field_simp
  have e5 : 1 / (5 * (g : ℝ)) = 3 / 5 * holeRadius g := by rw [hρg]; field_simp
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  have hrb : r₁ ≤ r := (le_bulge abs_one (by linarith) hrd σ).trans h1
  by_cases hσ : ∀ k : ℤ, σ ≠ ringCut g y₀ + k
  · left
    refine mem_image_ringChart hg hε hq (σ := σ) (r := r) (by linarith) ?_ hσ ?_
    · exact lt_of_le_of_lt h2 (bulge_lt_bulge hr₂ hd₂ σ)
    · rw [sheetChart, planeProj_sheet, boxBend_fst]
      rfl
  · right
    push Not at hσ
    obtain ⟨k, hk⟩ := hσ
    set ρ := holeRadius g with hρdef
    set v : ℝ := y₀ / (2 * ρ) with hv
    have hy10 : |y₀| ≤ 3 / 10 * ρ := by
      rw [← e10]
      exact hy.trans hδ'
    have hv2 : v ^ 2 ≤ 9 / 16 := by
      have h3 : |v| ≤ 3 / 20 := by
        rw [hv, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * ρ),
          div_le_iff₀ (by positivity)]
        linarith
      have h4 := abs_le.1 h3
      nlinarith
    have hroot1 : 1 ≤ √(1 + v ^ 2) := by
      rw [Real.le_sqrt' one_pos]
      nlinarith [sq_nonneg v]
    have hroot2 : √(1 + v ^ 2) ≤ 5 / 4 := by
      rw [Real.sqrt_le_left (by norm_num)]
      nlinarith
    have hroot0 : 0 < √(1 + v ^ 2) := by linarith
    have hang : 2 * Real.pi * ringCut g y₀ = Real.arctan v := by
      unfold ringCut
      rw [← hρdef, mul_div_cancel₀ _ hπ]
    have hcos : Real.cos (2 * Real.pi * ringCut g y₀) = 1 / √(1 + v ^ 2) := by
      rw [hang, Real.cos_arctan]
    have hsin : Real.sin (2 * Real.pi * ringCut g y₀) = v / √(1 + v ^ 2) := by
      rw [hang, Real.sin_arctan]
    have hcurve : curve σ = curve (ringCut g y₀) := by rw [hk, curve_add_intCast]
    have hb : ∀ r' d' : ℝ, bulge 1 r' d' σ = d' * √(1 + v ^ 2) := by
      intro r' d'
      rw [hk, bulge_add_intCast, bulge_of_ge (by
        rw [one_mul, hcos, le_div_iff₀ hroot0]
        linarith), one_mul, hcos]
      field_simp
    rw [hb] at h1 h2
    set D : ℝ := r / √(1 + v ^ 2) with hD
    have hD1 : d₁ ≤ D := by
      rw [hD, le_div_iff₀ hroot0]
      exact h1
    have hD2 : D ≤ d₂ := by
      rw [hD, div_le_iff₀ hroot0]
      exact h2
    have hD0 : 0 < D := by linarith
    have hre : ((sideCentre g 1 : ℂ) + (r : ℂ) * curve σ).re = sideCentre g 1 + D := by
      rw [hcurve, re_add_mul_curve, hcos, hD]
      ring
    have him : ((sideCentre g 1 : ℂ) + (r : ℂ) * curve σ).im = D * v := by
      rw [hcurve, im_add_mul_curve, hsin, hD]
      ring
    have hside : IsStraightSide g (bridgeFactor g) 1 (6 / 5 * ρ) (7 / 5 * ρ) (5 / 2 * ρ)
        (31 / 10 * ρ) :=
      isStraightSide_bridgeFactor_one hg0 le_rfl (by linarith) (by linarith) (by linarith)
        le_rfl le_rfl
    have hfac : bridgeFactor g (sideCentre g 1 + D) = 2 * ρ / D := by
      have hx : (1 : ℝ) * (sideCentre g 1 + D - sideCentre g 1) = D := by ring
      rw [hside.factor_eq _ (by rw [hx]; linarith) (by rw [hx]; linarith), hx]
    have hcol : colScale (bridgeFactor g) 1 ((sideCentre g 1 : ℂ) + (r : ℂ) * curve σ, ℓ) =
        ((⟨sideCentre g 1 + D, y₀⟩ : ℂ), ℓ) := by
      refine Prod.ext (Complex.ext hre ?_) rfl
      show _ * colRate (bridgeFactor g) 1 _ = y₀
      rw [colRate_one, hre, him, hfac, hv]
      field_simp
    have hc0 : sideCentre g 1 + D - neckCentre g = D - 3 * ρ := by
      unfold sideCentre
      ring
    have hX : |D - 3 * ρ| ≤ 1 / 2 * ρ := by
      rw [abs_le]
      constructor <;> linarith
    rw [hcol, sheetChart_boxBend_eq_bridgeModelChart hg (by norm_num)
      (z := ⟨sideCentre g 1 + D, y₀⟩) (by
        show |sideCentre g 1 + D - neckCentre g| ≤ 1 / (5 * (g : ℝ))
        rw [hc0, e5]
        linarith) (by
        show |y₀| ≤ 1 / (10 * (g : ℝ))
        rw [e10]
        exact hy10) ℓ]
    refine mem_image_of_mem _ ⟨abs_le.1 hy, ?_⟩
    have hn := Complex.norm_le_abs_re_add_abs_im
      (cx (!₂[y₀, sideCentre g 1 + D - neckCentre g, -(1 / 2 * (ℓ - 1))] :
        EuclideanSpace ℝ (Fin 3)))
    have hre' : (cx (!₂[y₀, sideCentre g 1 + D - neckCentre g, -(1 / 2 * (ℓ - 1))] :
        EuclideanSpace ℝ (Fin 3))).re = D - 3 * ρ := hc0
    have him' : (cx (!₂[y₀, sideCentre g 1 + D - neckCentre g, -(1 / 2 * (ℓ - 1))] :
        EuclideanSpace ℝ (Fin 3))).im = -(1 / 2 * (ℓ - 1)) := rfl
    rw [hre', him'] at hn
    have hl : |-(1 / 2 * (ℓ - 1))| ≤ 3 / 5 * ρ := by
      rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith
    refine hn.trans ?_
    rw [es]
    linarith

/-- **The loop of the turn-backs of `out` and `inn` lies in a ball.**  Let `K` be the framed
link of the three bands across the bridge and `K₂` a framed link which is `K` outside the image
of the model cylinder and the picture with the turn-backs of `out` and `inn` inside.  Then the
part of `K₂` beyond the plane at the distance `16ρ/5` from the centre of the hole `0` is a
framed link `S`, and the class of `K₂` in the skein module of the neighbourhood is a multiple of
the class of `S`. -/
theorem exists_far_picA (hg : 2 ≤ g) (hε : 0 < ε)
    {w δ a : ℝ} (hw : 0 < w) (hws : 32 * w ≤ 1 / (20 * g)) (ha : 0 < a) (haδ : a < δ)
    (hδ' : δ ≤ 1 / (10 * g))
    {K K₂ : FramedLink (𝓡 3) (handleNbhd hg ε)} {β : Fin 3 → ℝ × ℝ → handleNbhd hg ε}
    (hK : (K : Set (handleNbhd hg ε)) = bandSet β)
    (hplane : ∀ i, Subtype.val '' Skein.band β i =
      (fun z : ℂ => sheetChart g (boxBend g (1 / 2) 1
        (colScale (bridgeFactor g) 1 (z, tripleLevel g i)))) ''
        starAnnulus (tripleCentre g i)
          (bulge (tripleSide i) (tripleInner g i) (tripleNear g w i))
          (bulge (tripleSide i) (tripleOuter g i) (tripleFar g w i)))
    (hK₂ : Subtype.val '' (K₂ : Set (handleNbhd hg ε)) =
      (Subtype.val '' (K : Set (handleNbhd hg ε)) \
          bridgeModelChart g '' cyl (Icc (-δ) δ) (16 * (1 / (20 * g)))) ∪
        bridgeModelChart g '' picA (1 / (20 * g)) w a δ)
    (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ S : FramedLink (𝓡 3) (handleNbhd hg ε),
      Subtype.val '' (S : Set (handleNbhd hg ε)) =
        Subtype.val '' (K₂ : Set (handleNbhd hg ε)) ∩
          {q | sideCentre g 1 + 16 / 5 * holeRadius g ≤ q 0} ∧
      ∃ x : R, SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens
          (handleNbhd hg ε)) R A K₂ =
        x • SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens
          (handleNbhd hg ε)) R A S := by
  classical
  have hg0 : 0 < g := by omega
  have hgr : (0 : ℝ) < g := Nat.cast_pos.2 hg0
  have hρ := holeRadius_pos hg0
  have hρg : holeRadius g = 1 / (3 * (g : ℝ)) := rfl
  have es : 1 / (20 * (g : ℝ)) = 3 / 20 * holeRadius g := by rw [hρg]; field_simp
  have e10 : 1 / (10 * (g : ℝ)) = 3 / 10 * holeRadius g := by rw [hρg]; field_simp
  have e5 : 1 / (5 * (g : ℝ)) = 3 / 5 * holeRadius g := by rw [hρg]; field_simp
  have hs0 : (0 : ℝ) < 1 / (20 * g) := by positivity
  have hfar : ∀ z ∈ starAnnulus (tripleCentre g 2)
      (bulge (tripleSide 2) (tripleInner g 2) (tripleNear g w 2))
      (bulge (tripleSide 2) (tripleOuter g 2) (tripleFar g w 2)),
      sideCentre g 1 + 16 / 5 * holeRadius g ≤ (sheetChart g (boxBend g (1 / 2) 1
        (colScale (bridgeFactor g) 1 (z, tripleLevel g 2)))) 0 := by
    intro z hz
    have h0 : planeProj (sheetChart g (boxBend g (1 / 2) 1
        (colScale (bridgeFactor g) 1 (z, tripleLevel g 2)))) =
        (colScale (bridgeFactor g) 1 (z, tripleLevel g 2)).1 := by
      rw [sheetChart, planeProj_sheet, boxBend_fst]
    have h1 : (sheetChart g (boxBend g (1 / 2) 1
        (colScale (bridgeFactor g) 1 (z, tripleLevel g 2)))) 0 = z.re := by
      have h := congrArg Complex.re h0
      exact h
    rw [h1]
    exact le_re_of_mem_far hg0 hw.le (by rw [es] at hws; linarith) hz
  have hloop : ∀ i : Fin 3, i ≠ 2 → ∀ z ∈ starAnnulus (tripleCentre g i)
      (bulge (tripleSide i) (tripleInner g i) (tripleNear g w i))
      (bulge (tripleSide i) (tripleOuter g i) (tripleFar g w i)),
      sheetChart g (boxBend g (1 / 2) 1
        (colScale (bridgeFactor g) 1 (z, tripleLevel g i))) ∈ handleSet g ε →
      sheetChart g (boxBend g (1 / 2) 1
        (colScale (bridgeFactor g) 1 (z, tripleLevel g i))) ∈
        ringChart g ε '' {p | ∀ j, ringLo g (-(a / 2)) j < p j ∧ p j < ringHi g (-(a / 2)) j} ∨
      sheetChart g (boxBend g (1 / 2) 1
        (colScale (bridgeFactor g) 1 (z, tripleLevel g i))) ∈
        bridgeModelChart g '' cyl (Icc (-δ) δ) (16 * (1 / (20 * g))) := by
    have hya : |-(a / 2)| ≤ δ := by
      rw [abs_neg, abs_of_pos (by linarith)]
      linarith
    rw [es] at hws
    intro i hi z hz hq
    obtain ⟨σ, r, h1, h2, rfl⟩ := hz
    fin_cases i
    · exact ringBand_mem_ring_or_cyl hg hε hya hδ' (r₁ := 6 / 5 * holeRadius g)
        (r₂ := 7 / 5 * holeRadius g) (d₁ := 51 / 20 * holeRadius g - w)
        (d₂ := 51 / 20 * holeRadius g + w) (ℓ := 1) le_rfl (by linarith) (by linarith)
        (by linarith) (by linarith) (by rw [sub_self, abs_zero]; positivity) h1 h2 hq
    · exact ringBand_mem_ring_or_cyl hg hε hya hδ' (r₁ := 8 / 5 * holeRadius g)
        (r₂ := 9 / 5 * holeRadius g) (d₁ := 3 * holeRadius g - w)
        (d₂ := 3 * holeRadius g + w) (ℓ := 1 - 6 / 5 * holeRadius g) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith) (by
          rw [abs_le]
          constructor <;> linarith) h1 h2 hq
    · exact absurd rfl hi
  -- every point of `K₂` lies over the cut ring or beyond the plane
  have hdich : ∀ q ∈ Subtype.val '' (K₂ : Set (handleNbhd hg ε)),
      q ∈ ringChart g ε '' {p | ∀ j, ringLo g (-(a / 2)) j < p j ∧ p j < ringHi g (-(a / 2)) j} ∨
        sideCentre g 1 + 16 / 5 * holeRadius g ≤ q 0 := by
    intro q hq
    have hqU : q ∈ handleSet g ε := by
      obtain ⟨x, -, rfl⟩ := hq
      exact x.2
    rw [hK₂] at hq
    rcases hq with ⟨hqK, hqC⟩ | ⟨p, hp, rfl⟩
    · obtain ⟨x, hx, rfl⟩ := hqK
      rw [hK, bandSet_eq_iUnion, mem_iUnion] at hx
      obtain ⟨i, hi⟩ := hx
      have hxi : (x : EuclideanSpace ℝ (Fin 3)) ∈ Subtype.val '' Skein.band β i := ⟨x, hi, rfl⟩
      rw [hplane i] at hxi
      obtain ⟨z, hz, hzx⟩ := hxi
      have hzx : sheetChart g (boxBend g (1 / 2) 1
          (colScale (bridgeFactor g) 1 (z, tripleLevel g i))) =
          (x : EuclideanSpace ℝ (Fin 3)) := hzx
      by_cases h2 : i = 2
      · subst h2
        right
        rw [← hzx]
        exact hfar z hz
      · rcases hloop i h2 z hz (by rw [hzx]; exact hqU) with h | h
        · left
          rw [← hzx]
          exact h
        · exact absurd (by rw [← hzx]; exact h) hqC
    · have hpC := picA_subset_cyl hs0 hw hws ha.le haδ.le hp
      have hp0 : |p 0| ≤ 1 / (10 * (g : ℝ)) := (abs_le.2 hpC.1).trans hδ'
      have hc0 : sideCentre g 1 = neckCentre g - 3 * holeRadius g := by
        unfold sideCentre
        ring
      rcases picA_cases hs0 hw hws ha hp with ⟨h, h'⟩ | ⟨h0, h1, h2⟩
      · right
        rw [es] at h h' hws
        have hp1 : |p 1| ≤ 1 / (5 * (g : ℝ)) := by
          rw [e5, abs_le]
          constructor <;> linarith
        have hq0 : bridgeModelChart g p 0 = neckCentre g + p 1 :=
          congrArg Complex.re (planeProj_bridgeModelChart hg hp0 hp1)
        rw [hq0, hc0]
        linarith
      · left
        rw [es] at h1 hws
        exact bridgeModelChart_mem_image_ringChart hg hε hqU hp0 h0 (by linarith) (by linarith)
  -- the points over the cut ring are on the side of the hole `0` of a nearer plane
  have hring : ∀ q ∈ ringChart g ε ''
      {p | ∀ j, ringLo g (-(a / 2)) j < p j ∧ p j < ringHi g (-(a / 2)) j},
      q 0 < sideCentre g 1 + 31 / 10 * holeRadius g := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨-, h1, -⟩ := mem_ringBox.1 hp
    exact ringChart_apply_zero_lt hg0 ε h1.1 h1.2
  have hcont : Continuous fun x : handleNbhd hg ε => (x : EuclideanSpace ℝ (Fin 3)) 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp continuous_subtype_val
  have hK₂c : IsClosed (K₂ : Set (handleNbhd hg ε)) := K₂.isCompact_coe.isClosed
  have hCeq : (K₂ : Set (handleNbhd hg ε)) ∩
      {x | (x : EuclideanSpace ℝ (Fin 3)) 0 < sideCentre g 1 + 16 / 5 * holeRadius g} =
      (K₂ : Set (handleNbhd hg ε)) ∩
        {x | (x : EuclideanSpace ℝ (Fin 3)) 0 ≤ sideCentre g 1 + 31 / 10 * holeRadius g} := by
    ext x
    constructor
    · rintro ⟨hx, hlt⟩
      refine ⟨hx, ?_⟩
      rcases hdich x ⟨x, hx, rfl⟩ with h | h
      · exact (hring _ h).le
      · exact absurd h (not_le.2 hlt)
    · rintro ⟨hx, hle⟩
      exact ⟨hx, lt_of_le_of_lt hle (by linarith :
        sideCentre g 1 + 31 / 10 * holeRadius g < sideCentre g 1 + 16 / 5 * holeRadius g)⟩
  obtain ⟨S, hS⟩ := K₂.exists_diff_of_isOpen
    (W := {x | (x : EuclideanSpace ℝ (Fin 3)) 0 < sideCentre g 1 + 16 / 5 * holeRadius g})
    (isOpen_lt hcont continuous_const)
    (hCeq ▸ hK₂c.inter (isClosed_le hcont continuous_const)) rfl
  have hSval : Subtype.val '' (S : Set (handleNbhd hg ε)) =
      Subtype.val '' (K₂ : Set (handleNbhd hg ε)) ∩
        {q | sideCentre g 1 + 16 / 5 * holeRadius g ≤ q 0} := by
    rw [hS]
    ext q
    constructor
    · rintro ⟨x, ⟨hx, hnot⟩, rfl⟩
      refine ⟨⟨x, hx, rfl⟩, ?_⟩
      show _ ≤ (x : EuclideanSpace ℝ (Fin 3)) 0
      by_contra hlt
      exact hnot ⟨hx, not_le.1 hlt⟩
    · rintro ⟨⟨x, hx, rfl⟩, hle⟩
      exact ⟨x, ⟨hx, fun h => absurd (show (x : EuclideanSpace ℝ (Fin 3)) 0 < _ from h.2)
        (not_lt.2 hle)⟩, rfl⟩
  refine ⟨S, hSval, exists_smul_mk_of_ring hg hε R A (-(a / 2)) ?_ ?_⟩
  · have hE : Subtype.val '' (K₂ : Set (handleNbhd hg ε)) ∩ ringChart g ε ''
        {p | ∀ j, ringLo g (-(a / 2)) j < p j ∧ p j < ringHi g (-(a / 2)) j} =
        Subtype.val '' (K₂ : Set (handleNbhd hg ε)) ∩
          {q | q 0 ≤ sideCentre g 1 + 31 / 10 * holeRadius g} := by
      ext q
      constructor
      · rintro ⟨hq, hr⟩
        exact ⟨hq, (hring q hr).le⟩
      · rintro ⟨hq, hle⟩
        refine ⟨hq, ?_⟩
        rcases hdich q hq with h | h
        · exact h
        · exact absurd (show q 0 ≤ _ from hle) (not_le.2 (by linarith))
    rw [hE]
    exact ((K₂.isCompact_coe.image continuous_subtype_val).isClosed).inter
      (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous continuous_const)
  · rw [hSval]
    ext q
    constructor
    · rintro ⟨hq, hle⟩
      exact ⟨hq, fun hr => not_lt.2 (show _ ≤ q 0 from hle) ((hring q hr).trans (by linarith))⟩
    · rintro ⟨hq, hnot⟩
      refine ⟨hq, ?_⟩
      rcases hdich q hq with h | h
      · exact absurd h hnot
      · exact h

end Surface.StandardModel
