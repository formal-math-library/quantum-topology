/-
Strip surgery: replacing a flat strip of a band of a framed link inside a coordinate ball.
-/
import Canon.Skein.Module
import Canon.Lemmas.Skein.BandGerm
import Canon.Lemmas.Skein.BandFamilyMap
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Strip surgery

Let a band `b i₀` of a family of bands `b` in a manifold `M` run through an oriented coordinate
ball `φ` as the flat strip `(t, s) ↦ (t, s / 4, 0)`, `(t, s) ∈ [-3, 3] × [-1, 1]`, the family
meeting the image of the standard ball in this strip only (`Skein.StripSurgery.IsWide`).  The
*surgery* (`Skein.StripSurgery.surgery`) replaces the flat strip by the image under `φ` of any
strip `S : ℝ × ℝ → ℝ³` of the standard ball which is the flat strip for `2 ≤ |t|`, and adds the
images of closed bands `ℓ j` of the standard ball.  All conditions on `S` and `ℓ` are statements
about maps into `ℝ³` (`Skein.StripSurgery.IsStripOn`), and the manifold enters through the
hypothesis `IsWide` only.

## Main results

* `Skein.StripSurgery.isBandFamily_surgery`: the surgery along pairwise disjoint embedded bands
  of the standard ball is a family of pairwise disjoint embedded annuli; its framed link is
  `Skein.StripSurgery.surgeryLink`.
* `Skein.StripSurgery.bandSet_surgery`: the surgery sweeps out the old bands outside the image of
  the standard ball and the image of the strip and the loops
  (`Skein.StripSurgery.stripSet`); `bandSet_surgery_inter` and `bandSet_surgery_diff` give its
  parts inside and outside the image of a subset of the standard ball.
* `Skein.StripSurgery.isotopic_surgery`: a smooth family of strips and loops which are germs of
  bands for every parameter in `[0, 1]`, and bands at both ends, gives isotopic framed links.
* `Skein.StripSurgery.coe_surgeryLink_flat`: the surgery along the flat strip gives back the
  framed link.
* `Skein.StripSurgery.isSkeinTriple_surgery`, `Skein.StripSurgery.isTrivialUnion_surgery`: skein
  triples and unions with a trivial framed knot from pictures in a smaller ball of `ℝ³`.
* `Skein.StripSurgery.StripIsotopic`: strips and loops of the standard ball joined by a smooth
  family of germs of bands; it is reflexive on germs, symmetric and transitive
  (`StripIsotopic.refl`, `StripIsotopic.symm`, `StripIsotopic.trans`), and gives isotopic
  surgeries (`StripIsotopic.isotopic`).
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Skein.StripSurgery

/-! ### The clamp -/

/-- A smooth odd function equal to `s` for `|s| ≤ 3/2`, with values in `[-2, 2]`. -/
def clamp (s : ℝ) : ℝ :=
  s * Real.smoothTransition ((4 - s * s) * (4 / 7))

/-- The clamp is smooth. -/
theorem contDiff_clamp : ContDiff ℝ ∞ clamp := by
  unfold clamp
  exact contDiff_id.mul (Real.smoothTransition.contDiff.comp (by fun_prop))

/-- The clamp is the identity on `[-3/2, 3/2]`. -/
theorem clamp_of_abs_le {s : ℝ} (h : |s| ≤ 3 / 2) : clamp s = s := by
  have h1 : s * s ≤ 9 / 4 := by
    have := abs_le.1 h
    nlinarith [this.1, this.2]
  rw [clamp, Real.smoothTransition.one_of_one_le (by nlinarith), mul_one]

/-- The clamp has values in `[-2, 2]`. -/
theorem abs_clamp_le (s : ℝ) : |clamp s| ≤ 2 := by
  rw [clamp, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
  by_cases h : |s| ≤ 2
  · calc |s| * Real.smoothTransition ((4 - s * s) * (4 / 7)) ≤ |s| * 1 :=
        mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one _) (abs_nonneg s)
      _ ≤ 2 := by rwa [mul_one]
  · have h1 : 4 ≤ s * s := by
      have h2 : 2 < |s| := not_le.1 h
      have h3 : |s| * |s| = s * s := abs_mul_abs_self s
      nlinarith
    rw [Real.smoothTransition.zero_of_nonpos (by nlinarith), mul_zero]
    norm_num

/-- The clamp is odd. -/
theorem clamp_neg (s : ℝ) : clamp (-s) = -clamp s := by
  simp [clamp]

/-- The clamp commutes with a change of sign. -/
theorem clamp_mul {e : ℝ} (he : |e| = 1) (s : ℝ) : clamp (e * s) = e * clamp s := by
  rcases (abs_eq (zero_le_one' ℝ)).1 he with rfl | rfl
  · simp
  · simp [clamp_neg]

/-! ### The window coordinate -/

/-- The distance of `x` to the nearest integer. -/
def gap (x : ℝ) : ℝ :=
  |x - round x|

/-- The nearest integer is at least as near as any integer. -/
theorem gap_le_abs_sub (x : ℝ) (k : ℤ) : gap x ≤ |x - k| :=
  round_le x k

/-- The distance to the nearest integer has integer periods. -/
theorem gap_add_int (x : ℝ) (k : ℤ) : gap (x + k) = gap x := by
  unfold gap
  rw [round_add_intCast]
  push_cast
  ring_nf

/-- The distance to the nearest integer has period `1`. -/
theorem gap_add_one (x : ℝ) : gap (x + 1) = gap x := by
  have := gap_add_int x 1
  simpa using this

/-- The distance to the nearest integer is `1`-Lipschitz. -/
theorem abs_gap_sub_le (x y : ℝ) : |gap x - gap y| ≤ |x - y| := by
  rw [abs_le]
  constructor
  · have h1 : gap y ≤ |y - round x| := gap_le_abs_sub y _
    have h2 : |y - round x| ≤ |y - x| + |x - round x| := by
      have := abs_add_le (y - x) (x - round x)
      simpa using this
    have h3 : |y - x| = |x - y| := abs_sub_comm y x
    unfold gap at *
    linarith
  · have h1 : gap x ≤ |x - round y| := gap_le_abs_sub x _
    have h2 : |x - round y| ≤ |x - y| + |y - round y| := by
      have := abs_add_le (x - y) (y - round y)
      simpa using this
    unfold gap at *
    linarith

/-- The distance to the nearest integer is continuous. -/
theorem continuous_gap : Continuous gap := by
  have h : LipschitzWith 1 gap := LipschitzWith.of_dist_le_mul fun x y => by
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
    exact abs_gap_sub_le x y
  exact h.continuous

/-- Near a point at distance less than `1/2` from the integer `k`, rounding gives `k`. -/
theorem round_eq_of_abs_sub_lt {x : ℝ} {k : ℤ} (h : |x - k| < 1 / 2) : round x = k := by
  rw [round_eq, Int.floor_eq_iff]
  have := abs_lt.1 h
  constructor <;> linarith [this.1, this.2]

/-- Near a point at distance less than `1/2` from the integer `k`, rounding gives `k`. -/
theorem eventually_round_eq {x : ℝ} {k : ℤ} (h : |x - k| < 1 / 2) :
    ∀ᶠ y in nhds x, round y = k := by
  have hopen : IsOpen {y : ℝ | |y - k| < 1 / 2} :=
    isOpen_lt (by fun_prop) continuous_const
  filter_upwards [hopen.mem_nhds h] with y hy
  exact round_eq_of_abs_sub_lt hy

/-- The window coordinate of the parameter `τ` along a band: `(τ - t₀ - k) / c` for the integer
`k` nearest to `τ - t₀`. -/
def coord (t₀ c τ : ℝ) : ℝ :=
  (τ - t₀ - round (τ - t₀)) / c

/-- The window coordinate has period `1`. -/
theorem coord_add_one (t₀ c τ : ℝ) : coord t₀ c (τ + 1) = coord t₀ c τ := by
  unfold coord
  rw [show τ + 1 - t₀ = τ - t₀ + 1 by ring, round_add_one]
  push_cast
  ring_nf

/-- The size of the window coordinate is the distance of `τ - t₀` to the nearest integer,
divided by `|c|`. -/
theorem abs_coord (t₀ c τ : ℝ) : |coord t₀ c τ| = gap (τ - t₀) / |c| := by
  rw [coord, abs_div, gap]

/-- The parameter `τ` is recovered from its window coordinate up to an integer. -/
theorem mul_coord {c : ℝ} (hc : c ≠ 0) (t₀ τ : ℝ) :
    t₀ + c * coord t₀ c τ + round (τ - t₀) = τ := by
  unfold coord
  field_simp
  ring

/-- The window coordinate of the parameter `t₀ + c * t + k` is `t`, for `|c * t| < 1/2` and an
integer `k`. -/
theorem coord_apply {c : ℝ} (hc : c ≠ 0) (t₀ : ℝ) {t : ℝ} (ht : |c * t| < 1 / 2) (k : ℤ) :
    coord t₀ c (t₀ + c * t + k) = t := by
  have h1 : t₀ + c * t + k - t₀ = c * t + k := by ring
  have h2 : round (c * t + (k : ℝ)) = k := by
    apply round_eq_of_abs_sub_lt
    simpa using ht
  rw [coord, h1, h2]
  field_simp
  ring

/-! ### Wide strips and the surgery -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n m : ℕ}

variable (I) in
/-- The band `b i₀` of the family `b` runs through the oriented coordinate ball `φ` as the flat
strip, and somewhat beyond the band in the transverse direction: the point
`b i₀ (t₀ + c * t, e * s)` is the image under `φ` of the point `(t, s / 4, 0)`, for
`(t, s)` in `[-3, 3] × [-1, 1]` and in `[-5/2, 5/2] × [-2, 2]`; and the family meets the image of
the standard ball only in the image of this strip. -/
structure IsWide (o : Manifold.Orientation I M)
    (b : Fin n → ℝ × ℝ → M) (φ : EuclideanSpace ℝ (Fin 3) → M) (i₀ : Fin n) (t₀ c e : ℝ) :
    Prop where
  isBandFamily : IsBandFamily I b
  isOrientedBall : IsOrientedBall o φ
  c_ne : c ≠ 0
  abs_e : |e| = 1
  wide : ∀ t ∈ Icc (-(5 / 2) : ℝ) (5 / 2), ∀ s ∈ Icc (-2 : ℝ) 2,
    b i₀ (t₀ + c * t, e * s) = φ !₂[t, s / 4, 0]
  strip : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
    b i₀ (t₀ + c * t, e * s) = φ !₂[t, s / 4, 0]
  inter : bandSet b ∩ φ '' standardBall =
    φ '' ((fun q : ℝ × ℝ => (!₂[q.1, q.2 / 4, 0] : EuclideanSpace ℝ (Fin 3))) ''
      (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1))

/-- The band family `b` with the band `b i₀` replaced, on the window `|t| ≤ 9/4` of the flat
strip, by the image under `φ` of the strip `S`; all bands are clamped in the transverse
direction. -/
def strip (b : Fin n → ℝ × ℝ → M) (φ : EuclideanSpace ℝ (Fin 3) → M) (i₀ : Fin n)
    (t₀ c e : ℝ) (S : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (i : Fin n) (p : ℝ × ℝ) : M :=
  open Classical in
  if i = i₀ ∧ |coord t₀ c p.1| ≤ 9 / 4 then φ (S (coord t₀ c p.1, e * clamp p.2))
  else b i (p.1, clamp p.2)

/-- The surgery: the band family `b` with the band `b i₀` replaced inside the coordinate ball by
the strip `S`, together with the loops `ℓ j` in the coordinate ball. -/
def surgery (b : Fin n → ℝ × ℝ → M) (φ : EuclideanSpace ℝ (Fin 3) → M) (i₀ : Fin n)
    (t₀ c e : ℝ) (S : ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
    (ℓ : Fin m → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) : Fin (n + m) → ℝ × ℝ → M :=
  Fin.append (strip b φ i₀ t₀ c e S) (fun j p => φ (ℓ j p))

section

variable {o : Manifold.Orientation I M} {b : Fin n → ℝ × ℝ → M}
  {φ : EuclideanSpace ℝ (Fin 3) → M} {i₀ : Fin n} {t₀ c e : ℝ}

/-- The sign `e` has square `1`. -/
theorem IsWide.e_mul_e (h : IsWide I o b φ i₀ t₀ c e) : e * e = 1 := by
  rcases (abs_eq (zero_le_one' ℝ)).1 h.abs_e with rfl | rfl <;> norm_num

/-- The flat strip is short in the parameter of the band: `6 |c| < 1`. -/
theorem IsWide.abs_c_lt (h : IsWide I o b φ i₀ t₀ c e) : |c| < 1 / 6 := by
  by_contra hlt
  have hlt : 1 / 6 ≤ |c| := not_lt.1 hlt
  have hc := h.c_ne
  have hcpos : 0 < |c| := abs_pos.2 hc
  have ht : |1 / (2 * c)| ≤ 3 := by
    rw [abs_div, abs_one, abs_mul, abs_two, div_le_iff₀ (by positivity)]
    linarith
  have hm : (1 / (2 * c) : ℝ) ∈ Icc (-3 : ℝ) 3 := abs_le.1 ht
  have hm' : (-(1 / (2 * c)) : ℝ) ∈ Icc (-3 : ℝ) 3 := by
    constructor <;> linarith [hm.1, hm.2]
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by constructor <;> norm_num
  have e1 := h.strip _ hm 0 h0
  have e2 := h.strip _ hm' 0 h0
  have e3 : t₀ + c * (1 / (2 * c)) = t₀ + c * -(1 / (2 * c)) + 1 := by
    field_simp
    ring
  rw [e3, h.isBandFamily.2.1] at e1
  rw [e1] at e2
  have hmem : ∀ x : ℝ, |x| ≤ 3 → (!₂[x, (0 : ℝ) / 4, 0] : EuclideanSpace ℝ (Fin 3)) ∈
      standardBall := by
    intro x hx k
    fin_cases k <;> simp [hx]
  have e4 := h.isOrientedBall.2.2 (hmem _ ht) (hmem _ (by rwa [abs_neg])) e2
  have e5 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) e4
  simp only [Matrix.cons_val_zero] at e5
  have : (1 / (2 * c) : ℝ) = 0 := by
    have : (1 / (2 * c) : ℝ) = -(1 / (2 * c)) := by simpa using e5
    linarith
  have h6 : (1 / (2 * c) : ℝ) ≠ 0 := by positivity
  exact h6 this

/-- On the part of the window where `|t| < 5/2`, the replaced band is the image of the strip
`S`, provided `S` is the flat strip for `2 ≤ |t|`. -/
theorem strip_eq_of_lt (h : IsWide I o b φ i₀ t₀ c e) {S : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hend : ∀ t s, 2 ≤ |t| → S (t, s) = !₂[t, s / 4, 0]) {τ : ℝ}
    (hτ : |coord t₀ c τ| < 5 / 2) (s : ℝ) :
    strip b φ i₀ t₀ c e S i₀ (τ, s) = φ (S (coord t₀ c τ, e * clamp s)) := by
  unfold strip
  by_cases h1 : |coord t₀ c τ| ≤ 9 / 4
  · rw [if_pos ⟨rfl, h1⟩]
  · rw [if_neg (fun hh => h1 hh.2)]
    have h2 : (9 / 4 : ℝ) < |coord t₀ c τ| := not_le.1 h1
    have hs : e * clamp s ∈ Icc (-2 : ℝ) 2 := by
      apply abs_le.1
      rw [abs_mul, h.abs_e, one_mul]
      exact abs_clamp_le s
    have e1 := h.wide (coord t₀ c τ) (abs_le.1 hτ.le) _ hs
    rw [← mul_assoc, h.e_mul_e, one_mul] at e1
    rw [hend _ _ (by linarith), ← e1]
    have e2 := apply_add_int_of_periodic (h.isBandFamily.2.1 i₀) (round (τ - t₀))
      (t₀ + c * coord t₀ c τ) (clamp s)
    rw [mul_coord h.c_ne] at e2
    exact e2

/-- Away from the part of the window where `|t| ≤ 2`, the replaced band is the band `b i₀`
clamped. -/
theorem strip_eq_of_gt (h : IsWide I o b φ i₀ t₀ c e) {S : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hend : ∀ t s, 2 ≤ |t| → S (t, s) = !₂[t, s / 4, 0]) {τ : ℝ}
    (hτ : 2 < |coord t₀ c τ|) (s : ℝ) :
    strip b φ i₀ t₀ c e S i₀ (τ, s) = b i₀ (τ, clamp s) := by
  unfold strip
  by_cases h1 : |coord t₀ c τ| ≤ 9 / 4
  · rw [if_pos ⟨rfl, h1⟩]
    have hs : e * clamp s ∈ Icc (-2 : ℝ) 2 := by
      apply abs_le.1
      rw [abs_mul, h.abs_e, one_mul]
      exact abs_clamp_le s
    have e1 := h.wide (coord t₀ c τ) (abs_le.1 (by linarith)) _ hs
    rw [← mul_assoc, h.e_mul_e, one_mul] at e1
    rw [hend _ _ hτ.le, ← e1]
    have e2 := apply_add_int_of_periodic (h.isBandFamily.2.1 i₀) (round (τ - t₀))
      (t₀ + c * coord t₀ c τ) (clamp s)
    rw [mul_coord h.c_ne] at e2
    exact e2.symm
  · rw [if_neg (fun hh => h1 hh.2)]

omit [IsManifold I ∞ M] [TopologicalSpace M] [ChartedSpace H M] in
/-- The other bands are clamped and not changed otherwise. -/
theorem strip_eq_of_ne {S : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {i : Fin n} (hi : i ≠ i₀)
    (p : ℝ × ℝ) : strip b φ i₀ t₀ c e S i p = b i (p.1, clamp p.2) := by
  unfold strip
  rw [if_neg (fun hh => hi hh.1)]

/-- The replaced bands have period `1`. -/
theorem strip_add_one (h : IsWide I o b φ i₀ t₀ c e) (S : ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
    (i : Fin n) (τ s : ℝ) :
    strip b φ i₀ t₀ c e S i (τ + 1, s) = strip b φ i₀ t₀ c e S i (τ, s) := by
  unfold strip
  simp only [coord_add_one]
  rw [h.isBandFamily.2.1]

/-- The size of the window coordinate is continuous. -/
theorem continuous_abs_coord {c : ℝ} (t₀ : ℝ) : Continuous fun τ : ℝ => |coord t₀ c τ| := by
  have h : (fun τ : ℝ => |coord t₀ c τ|) = fun τ : ℝ => gap (τ - t₀) / |c| := by
    funext τ
    exact abs_coord t₀ c τ
  rw [h]
  exact (continuous_gap.comp (continuous_id.sub continuous_const)).div_const _

/-- Near a point of the window, the window coordinate is an affine function. -/
theorem eventually_coord_eq (h : IsWide I o b φ i₀ t₀ c e) {τ₀ : ℝ}
    (hτ : |coord t₀ c τ₀| ≤ 3) :
    ∀ᶠ τ in nhds τ₀, coord t₀ c τ = (τ - t₀ - round (τ₀ - t₀)) / c := by
  have hc := h.abs_c_lt
  have hgap : gap (τ₀ - t₀) < 1 / 2 := by
    rw [abs_coord, div_le_iff₀ (abs_pos.2 h.c_ne)] at hτ
    linarith
  have hev : ∀ᶠ x in nhds (τ₀ - t₀), round x = round (τ₀ - t₀) := eventually_round_eq hgap
  have hcont : ContinuousAt (fun τ : ℝ => τ - t₀) τ₀ := by fun_prop
  filter_upwards [hcont.eventually hev] with τ hτ'
  rw [coord, hτ']

/-- The replaced bands depend smoothly on the band parameters and on the parameter of a smooth
family of strips. -/
theorem contMDiff_strip (h : IsWide I o b φ i₀ t₀ c e)
    {S : ℝ → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hS : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => S p.1 p.2)
    (hend : ∀ u t s, 2 ≤ |t| → S u (t, s) = !₂[t, s / 4, 0]) (i : Fin n) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun p : ℝ × ℝ × ℝ => strip b φ i₀ t₀ c e (S p.1) i p.2 := by
  have hclamp : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => (p.2.1, clamp p.2.2) :=
    (contDiff_fst.comp contDiff_snd).prodMk (contDiff_clamp.comp (contDiff_snd.comp contDiff_snd))
  have hbi : ∀ j, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun p : ℝ × ℝ × ℝ => b j (p.2.1, clamp p.2.2) :=
    fun j => (h.isBandFamily.1 j).comp hclamp.contMDiff
  by_cases hi : i = i₀
  · subst hi
    intro p₀
    by_cases hτ : |coord t₀ c p₀.2.1| < 5 / 2
    · -- near the window the band is the image of the strip
      set k : ℤ := round (p₀.2.1 - t₀) with hk
      have hsm : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ =>
          S p.1 ((p.2.1 - t₀ - k) / c, e * clamp p.2.2) := by
        have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ =>
            (p.1, ((p.2.1 - t₀ - k) / c, e * clamp p.2.2)) := by
          refine contDiff_fst.prodMk (ContDiff.prodMk ?_ ?_)
          · exact (((contDiff_fst.comp contDiff_snd).sub contDiff_const).sub
              contDiff_const).div_const c
          · exact contDiff_const.mul (contDiff_clamp.comp (contDiff_snd.comp contDiff_snd))
        exact hS.comp h1
      have hgoal : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (fun p : ℝ × ℝ × ℝ =>
          φ (S p.1 ((p.2.1 - t₀ - k) / c, e * clamp p.2.2))) p₀ :=
        (h.isOrientedBall.1.comp hsm.contMDiff) p₀
      refine hgoal.congr_of_eventuallyEq ?_
      have hcont : ContinuousAt (fun p : ℝ × ℝ × ℝ => p.2.1) p₀ := by fun_prop
      have hev1 : ∀ᶠ τ in nhds p₀.2.1, |coord t₀ c τ| < 5 / 2 :=
        (continuous_abs_coord t₀).continuousAt.eventually (gt_mem_nhds hτ)
      have hev2 := eventually_coord_eq h (τ₀ := p₀.2.1) (by linarith)
      filter_upwards [hcont.eventually hev1, hcont.eventually hev2] with p hp1 hp2
      rw [show p.2 = (p.2.1, p.2.2) from rfl, strip_eq_of_lt h (hend p.1) hp1, hp2]
    · -- away from the window the band is the old one, clamped
      have hτ' : (2 : ℝ) < |coord t₀ c p₀.2.1| := by linarith [not_lt.1 hτ]
      refine (hbi i p₀).congr_of_eventuallyEq ?_
      have hcont : ContinuousAt (fun p : ℝ × ℝ × ℝ => p.2.1) p₀ := by fun_prop
      have hev1 : ∀ᶠ τ in nhds p₀.2.1, 2 < |coord t₀ c τ| :=
        (continuous_abs_coord t₀).continuousAt.eventually (lt_mem_nhds hτ')
      filter_upwards [hcont.eventually hev1] with p hp1
      rw [show p.2 = (p.2.1, p.2.2) from rfl, strip_eq_of_gt h (hend p.1) hp1]
  · have : (fun p : ℝ × ℝ × ℝ => strip b φ i₀ t₀ c e (S p.1) i p.2) =
        fun p : ℝ × ℝ × ℝ => b i (p.2.1, clamp p.2.2) := by
      funext p
      exact strip_eq_of_ne hi p.2
    rw [this]
    exact hbi i

/-- A point of a band of `b` that lies in the image of the standard ball lies on the flat strip:
it is a point of the band `b i₀` with window coordinate in `[-3, 3]`. -/
theorem IsWide.of_mem_image (h : IsWide I o b φ i₀ t₀ c e) {i : Fin n} {τ s : ℝ} (hs : |s| ≤ 1)
    (hmem : b i (τ, s) ∈ φ '' standardBall) : i = i₀ ∧ |coord t₀ c τ| ≤ 3 := by
  have h1 : b i (τ, s) ∈ bandSet b ∩ φ '' standardBall := ⟨⟨i, τ, s, hs, rfl⟩, hmem⟩
  rw [h.inter] at h1
  obtain ⟨-, ⟨⟨t', s'⟩, ⟨ht', hs'⟩, rfl⟩, h2⟩ := h1
  have h3 := h.strip t' ht' s' hs'
  have hes : |e * s'| ≤ 1 := by
    rw [abs_mul, h.abs_e, one_mul]
    exact abs_le.2 hs'
  obtain ⟨hi, -, k, hk⟩ := h.isBandFamily.2.2.2.1 i i₀ τ s (t₀ + c * t') (e * s') hs hes
    (h2.symm.trans h3.symm)
  refine ⟨hi, ?_⟩
  have hct : |c * t'| < 1 / 2 := by
    rw [abs_mul]
    have := h.abs_c_lt
    have ht3 : |t'| ≤ 3 := abs_le.2 ht'
    nlinarith [abs_nonneg c, abs_nonneg t']
  have hτ : τ = t₀ + c * t' + ((-k : ℤ) : ℝ) := by
    push_cast
    linarith
  rw [hτ, coord_apply h.c_ne t₀ hct]
  exact abs_le.2 ht'

/-- On the whole window `|t| ≤ 3` and across the band, the replaced band is the image of the
strip `S`. -/
theorem strip_eq_of_le (h : IsWide I o b φ i₀ t₀ c e) {S : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hend : ∀ t s, 2 ≤ |t| → S (t, s) = !₂[t, s / 4, 0]) {τ : ℝ}
    (hτ : |coord t₀ c τ| ≤ 3) {s : ℝ} (hs : |s| ≤ 1) :
    strip b φ i₀ t₀ c e S i₀ (τ, s) = φ (S (coord t₀ c τ, e * s)) := by
  have hcl : clamp s = s := clamp_of_abs_le (by linarith)
  by_cases h1 : |coord t₀ c τ| < 5 / 2
  · rw [strip_eq_of_lt h hend h1, hcl]
  · have h2 : (5 / 2 : ℝ) ≤ |coord t₀ c τ| := not_lt.1 h1
    rw [strip_eq_of_gt h hend (by linarith), hcl, hend _ _ (by linarith)]
    have hes : e * s ∈ Icc (-1 : ℝ) 1 := by
      apply abs_le.1
      rwa [abs_mul, h.abs_e, one_mul]
    have e1 := h.strip (coord t₀ c τ) (abs_le.1 hτ) _ hes
    rw [← mul_assoc, h.e_mul_e, one_mul] at e1
    rw [← e1]
    have e2 := apply_add_int_of_periodic (h.isBandFamily.2.1 i₀) (round (τ - t₀))
      (t₀ + c * coord t₀ c τ) s
    rw [mul_coord h.c_ne] at e2
    exact e2

/-- Outside the window `|t| ≤ 3` the replaced band is the old one across the band, and it does
not meet the image of the standard ball. -/
theorem strip_eq_of_lt_abs (h : IsWide I o b φ i₀ t₀ c e)
    {S : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hend : ∀ t s, 2 ≤ |t| → S (t, s) = !₂[t, s / 4, 0]) {τ : ℝ}
    (hτ : 3 < |coord t₀ c τ|) {s : ℝ} (hs : |s| ≤ 1) :
    strip b φ i₀ t₀ c e S i₀ (τ, s) = b i₀ (τ, s) ∧ b i₀ (τ, s) ∉ φ '' standardBall := by
  refine ⟨?_, fun hmem => ?_⟩
  · rw [strip_eq_of_gt h hend (by linarith), clamp_of_abs_le (by linarith)]
  · exact absurd (h.of_mem_image hs hmem).2 (not_le.2 hτ)

/-- Across the band, the other bands are unchanged and do not meet the image of the standard
ball. -/
theorem strip_eq_of_ne_of_abs_le (h : IsWide I o b φ i₀ t₀ c e)
    {S : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {i : Fin n} (hi : i ≠ i₀) (τ : ℝ) {s : ℝ}
    (hs : |s| ≤ 1) :
    strip b φ i₀ t₀ c e S i (τ, s) = b i (τ, s) ∧ b i (τ, s) ∉ φ '' standardBall := by
  refine ⟨?_, fun hmem => hi (h.of_mem_image hs hmem).1⟩
  rw [strip_eq_of_ne hi, clamp_of_abs_le (by linarith)]

/-- The three kinds of points of the replaced bands: a point of the replaced band across the
band is either the image of a point of the strip `S`, with parameters in `[-3, 3] × [-1, 1]`, or
a point of the old bands outside the image of the standard ball. -/
theorem strip_cases (h : IsWide I o b φ i₀ t₀ c e) {S : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hend : ∀ t s, 2 ≤ |t| → S (t, s) = !₂[t, s / 4, 0]) (i : Fin n) (τ : ℝ) {s : ℝ}
    (hs : |s| ≤ 1) :
    (i = i₀ ∧ |coord t₀ c τ| ≤ 3 ∧
        strip b φ i₀ t₀ c e S i (τ, s) = φ (S (coord t₀ c τ, e * s))) ∨
      (strip b φ i₀ t₀ c e S i (τ, s) = b i (τ, s) ∧ b i (τ, s) ∉ φ '' standardBall ∧
        (i = i₀ → 3 < |coord t₀ c τ|)) := by
  by_cases hi : i = i₀
  · subst hi
    by_cases hτ : |coord t₀ c τ| ≤ 3
    · exact Or.inl ⟨rfl, hτ, strip_eq_of_le h hend hτ hs⟩
    · have h1 := strip_eq_of_lt_abs h hend (not_le.1 hτ) hs
      exact Or.inr ⟨h1.1, h1.2, fun _ => not_le.1 hτ⟩
  · have h1 := strip_eq_of_ne_of_abs_le h (S := S) hi τ hs
    exact Or.inr ⟨h1.1, h1.2, fun h' => absurd h' hi⟩

/-! ### Differentials -/

/-- The differential of an oriented coordinate ball is bijective at every point. -/
theorem bijective_mfderiv_of_isOrientedBall (hφ : IsOrientedBall o φ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    Function.Bijective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I φ x) := by
  obtain ⟨B, hB, -⟩ := hφ.2.1 x
  have : ⇑(mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I φ x) = ⇑B := funext fun v => (hB v).symm
  rw [this]
  exact B.bijective

/-- The points of an oriented coordinate ball are interior points of the manifold. -/
theorem isInteriorPoint_of_isOrientedBall (hφ : IsOrientedBall o φ)
    (x : EuclideanSpace ℝ (Fin 3)) : I.IsInteriorPoint (φ x) :=
  (hφ.1.mdifferentiableAt (by simp)).isInteriorPoint_of_surjective_mfderiv
    (bijective_mfderiv_of_isOrientedBall hφ x).2 BoundarylessManifold.isInteriorPoint

/-- The image under an oriented coordinate ball of a map of the plane to `ℝ³` has injective
differential where the map has. -/
theorem injective_mfderiv_comp_of_isOrientedBall (hφ : IsOrientedBall o φ)
    {g : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {p : ℝ × ℝ} (hg : DifferentiableAt ℝ g p)
    (hinj : Function.Injective (fderiv ℝ g p)) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q => φ (g q)) p) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I φ (g p) :=
    hφ.1.mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) g p :=
    hg.mdifferentiableAt
  have h3 : mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q => φ (g q)) p =
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I φ (g p)).comp
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) g p) :=
    mfderiv_comp p h1 h2
  rw [h3, mfderiv_eq_fderiv]
  exact (bijective_mfderiv_of_isOrientedBall hφ (g p)).1.comp hinj


/-- Parameters with the same window coordinate differ by an integer. -/
theorem exists_int_of_coord_eq {c : ℝ} (hc : c ≠ 0) {t₀ τ τ' : ℝ}
    (h : coord t₀ c τ = coord t₀ c τ') : ∃ k : ℤ, τ' = τ + k := by
  refine ⟨round (τ' - t₀) - round (τ - t₀), ?_⟩
  unfold coord at h
  have h1 := (div_left_inj' hc).1 h
  push_cast
  linarith

/-- Near a parameter of the window with `|t| < 5/2`, across the band, the replaced band is the
composite of `φ`, the strip `S` and an affine map. -/
theorem strip_eventuallyEq_of_lt (h : IsWide I o b φ i₀ t₀ c e)
    {S : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hend : ∀ t s, 2 ≤ |t| → S (t, s) = !₂[t, s / 4, 0]) {τ s : ℝ}
    (hτ : |coord t₀ c τ| < 5 / 2) (hs : |s| ≤ 1) :
    strip b φ i₀ t₀ c e S i₀ =ᶠ[nhds (τ, s)]
      fun q : ℝ × ℝ => φ (S ((q.1 - (t₀ + round (τ - t₀))) / c, e * q.2)) := by
  have hc1 : ContinuousAt (fun q : ℝ × ℝ => q.1) (τ, s) := by fun_prop
  have hc2 : ContinuousAt (fun q : ℝ × ℝ => |q.2|) (τ, s) := by fun_prop
  have hev1 : ∀ᶠ τ' in nhds τ, |coord t₀ c τ'| < 5 / 2 :=
    (continuous_abs_coord t₀).continuousAt.eventually (gt_mem_nhds hτ)
  have hev2 := eventually_coord_eq h (τ₀ := τ) (by linarith)
  have hev3 : ∀ᶠ q in nhds (τ, s), |q.2| < 3 / 2 :=
    hc2.eventually (gt_mem_nhds (show |s| < 3 / 2 by linarith))
  filter_upwards [hc1.eventually hev1, hc1.eventually hev2, hev3] with q hq1 hq2 hq3
  rw [show q = (q.1, q.2) from rfl, strip_eq_of_lt h hend hq1, hq2, clamp_of_abs_le hq3.le,
    sub_sub]

/-- Near a parameter across the band which is not in the part `|t| ≤ 2` of the window, the
replaced band is the old band. -/
theorem strip_eventuallyEq_of_gt (h : IsWide I o b φ i₀ t₀ c e)
    {S : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hend : ∀ t s, 2 ≤ |t| → S (t, s) = !₂[t, s / 4, 0]) {i : Fin n} {τ s : ℝ}
    (hτ : i = i₀ → 2 < |coord t₀ c τ|) (hs : |s| ≤ 1) :
    strip b φ i₀ t₀ c e S i =ᶠ[nhds (τ, s)] b i := by
  have hc1 : ContinuousAt (fun q : ℝ × ℝ => q.1) (τ, s) := by fun_prop
  have hc2 : ContinuousAt (fun q : ℝ × ℝ => |q.2|) (τ, s) := by fun_prop
  have hev3 : ∀ᶠ q in nhds (τ, s), |q.2| < 3 / 2 :=
    hc2.eventually (gt_mem_nhds (show |s| < 3 / 2 by linarith))
  by_cases hi : i = i₀
  · subst hi
    have hev1 : ∀ᶠ τ' in nhds τ, 2 < |coord t₀ c τ'| :=
      (continuous_abs_coord t₀).continuousAt.eventually (lt_mem_nhds (hτ rfl))
    filter_upwards [hc1.eventually hev1, hev3] with q hq1 hq3
    rw [show q = (q.1, q.2) from rfl, strip_eq_of_gt h hend hq1, clamp_of_abs_le hq3.le]
  · filter_upwards [hev3] with q hq3
    rw [strip_eq_of_ne hi, clamp_of_abs_le hq3.le]

/-- A map of the plane to a normed space composed with an invertible affine map of the plane is
differentiable with injective differential where the map is. -/
theorem injective_fderiv_comp_affine {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {S : ℝ × ℝ → W} {a c e : ℝ} (hc : c ≠ 0) (he : e ≠ 0) {p : ℝ × ℝ}
    (hS : DifferentiableAt ℝ S ((p.1 - a) / c, e * p.2))
    (hinj : Function.Injective (fderiv ℝ S ((p.1 - a) / c, e * p.2))) :
    DifferentiableAt ℝ (fun q : ℝ × ℝ => S ((q.1 - a) / c, e * q.2)) p ∧
      Function.Injective (fderiv ℝ (fun q : ℝ × ℝ => S ((q.1 - a) / c, e * q.2)) p) := by
  set A : ℝ × ℝ → ℝ × ℝ := fun q => ((q.1 - a) / c, e * q.2) with hA
  set L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (c⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (e • ContinuousLinearMap.snd ℝ ℝ ℝ) with hL
  have hAd : HasFDerivAt A L p := by
    have h1 : HasFDerivAt (fun q : ℝ × ℝ => (q.1 - a) / c)
        (c⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
      have := ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).sub_const a).const_mul c⁻¹
      simpa [div_eq_inv_mul] using this
    have h2 : HasFDerivAt (fun q : ℝ × ℝ => e * q.2)
        (e • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).const_mul e
    exact h1.prodMk h2
  have hLinj : Function.Injective L := by
    intro x y hxy
    have h1 := congrArg Prod.fst hxy
    have h2 := congrArg Prod.snd hxy
    simp only [hL, ContinuousLinearMap.prod_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul] at h1 h2
    exact Prod.ext (mul_left_cancel₀ (inv_ne_zero hc) h1) (mul_left_cancel₀ he h2)
  have hcomp : HasFDerivAt (S ∘ A) ((fderiv ℝ S (A p)).comp L) p :=
    hS.hasFDerivAt.comp p hAd
  refine ⟨hcomp.differentiableAt, ?_⟩
  have : fderiv ℝ (fun q : ℝ × ℝ => S ((q.1 - a) / c, e * q.2)) p =
      (fderiv ℝ S (A p)).comp L := hcomp.fderiv
  rw [this]
  exact hinj.comp hLinj

/-- The replaced bands are immersed at the parameters across the band where the old bands and the
strip are. -/
theorem injective_mfderiv_strip (h : IsWide I o b φ i₀ t₀ c e)
    {S : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hS : ContDiff ℝ ∞ S)
    (hend : ∀ t s, 2 ≤ |t| → S (t, s) = !₂[t, s / 4, 0]) (i : Fin n) {τ s : ℝ} (hs : |s| ≤ 1)
    (hinj : i = i₀ → |coord t₀ c τ| ≤ 3 →
      Function.Injective (fderiv ℝ S (coord t₀ c τ, e * s))) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (strip b φ i₀ t₀ c e S i) (τ, s)) := by
  by_cases hi : i = i₀ ∧ |coord t₀ c τ| < 5 / 2
  · obtain ⟨rfl, hτ⟩ := hi
    rw [(strip_eventuallyEq_of_lt h hend hτ hs).mfderiv_eq]
    have he : e ≠ 0 := by
      intro he
      have := h.abs_e
      rw [he, abs_zero] at this
      exact zero_ne_one this
    have hp : ((τ - (t₀ + round (τ - t₀))) / c, e * s) = (coord t₀ c τ, e * s) := by
      rw [coord, sub_sub]
    have h1 := injective_fderiv_comp_affine (S := S) (a := t₀ + round (τ - t₀)) h.c_ne he
      (p := (τ, s)) ((hS.differentiable (by simp)).differentiableAt)
      (by rw [hp]; exact hinj rfl (by linarith))
    exact injective_mfderiv_comp_of_isOrientedBall h.isOrientedBall h1.1 h1.2
  · have hτ : i = i₀ → 2 < |coord t₀ c τ| := by
      intro hi'
      have := not_lt.1 (fun hlt => hi ⟨hi', hlt⟩)
      linarith
    rw [(strip_eventuallyEq_of_gt h hend hτ hs).mfderiv_eq]
    exact h.isBandFamily.2.2.1 i τ s hs

end

/-! ### Strips and loops in the standard ball -/

/-- The strip `S` and the loops `ℓ j` are pieces of bands in the standard ball of `ℝ³`, at the
parameters `|s| ≤ w` across them: `S` is smooth and is the flat strip `(t, s) ↦ (t, s / 4, 0)`
for `2 ≤ |t|`; the loops are smooth with period `1` in the first variable; the rectangle
`[-3, 3] × [-w, w]` and the strips `ℝ × [-w, w]` are sent into the standard ball, with injective
differentials; and two parameters have the same image only if they are parameters of the strip
and equal, or parameters of the same loop with the same second coordinate and first coordinates
differing by an integer.  For `w = 1` these are pairwise disjoint embedded bands, for `w = 0`
germs of bands along their cores. -/
structure IsStripOn (w : ℝ) (S : ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
    (ℓ : Fin m → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) : Prop where
  contDiff : ContDiff ℝ ∞ S
  flat : ∀ t s, 2 ≤ |t| → S (t, s) = !₂[t, s / 4, 0]
  contDiff_loop : ∀ j, ContDiff ℝ ∞ (ℓ j)
  loop_add_one : ∀ j τ s, ℓ j (τ + 1, s) = ℓ j (τ, s)
  mem : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s, |s| ≤ w → S (t, s) ∈ standardBall
  inj : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ t' ∈ Icc (-3 : ℝ) 3, ∀ s s', |s| ≤ w → |s'| ≤ w →
    S (t, s) = S (t', s') → t = t' ∧ s = s'
  injective_fderiv : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s, |s| ≤ w → Function.Injective (fderiv ℝ S (t, s))
  loop_mem : ∀ j τ s, |s| ≤ w → ℓ j (τ, s) ∈ standardBall
  loop_inj : ∀ j j' τ s τ' s', |s| ≤ w → |s'| ≤ w → ℓ j (τ, s) = ℓ j' (τ', s') →
    j = j' ∧ s = s' ∧ ∃ k : ℤ, τ' = τ + k
  loop_injective_fderiv : ∀ j τ s, |s| ≤ w → Function.Injective (fderiv ℝ (ℓ j) (τ, s))
  loop_ne : ∀ j τ s, ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s', |s| ≤ w → |s'| ≤ w → ℓ j (τ, s) ≠ S (t, s')

/-- The subset of `ℝ³` swept out by the strip `S` and the loops `ℓ j`: the image of the
rectangle `[-3, 3] × [-1, 1]` under `S` and the images of the strips `ℝ × [-1, 1]` under the
loops. -/
def stripSet (S : ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
    (ℓ : Fin m → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) : Set (EuclideanSpace ℝ (Fin 3)) :=
  S '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ∪ ⋃ j, ℓ j '' {q : ℝ × ℝ | |q.2| ≤ 1}

/-- Bands at the parameters `|s| ≤ w` are bands at the parameters `|s| ≤ w'` for `w' ≤ w`. -/
theorem IsStripOn.mono {w w' : ℝ} {S : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {ℓ : Fin m → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hS : IsStripOn w S ℓ) (hw : w' ≤ w) :
    IsStripOn w' S ℓ where
  contDiff := hS.contDiff
  flat := hS.flat
  contDiff_loop := hS.contDiff_loop
  loop_add_one := hS.loop_add_one
  mem t ht s hs := hS.mem t ht s (hs.trans hw)
  inj t ht t' ht' s s' hs hs' := hS.inj t ht t' ht' s s' (hs.trans hw) (hs'.trans hw)
  injective_fderiv t ht s hs := hS.injective_fderiv t ht s (hs.trans hw)
  loop_mem j τ s hs := hS.loop_mem j τ s (hs.trans hw)
  loop_inj j j' τ s τ' s' hs hs' := hS.loop_inj j j' τ s τ' s' (hs.trans hw) (hs'.trans hw)
  loop_injective_fderiv j τ s hs := hS.loop_injective_fderiv j τ s (hs.trans hw)
  loop_ne j τ s t ht s' hs hs' := hS.loop_ne j τ s t ht s' (hs.trans hw) (hs'.trans hw)

/-- The strip and the loops of pairwise disjoint embedded bands in the standard ball sweep out a
subset of the standard ball. -/
theorem IsStripOn.stripSet_subset {S : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {ℓ : Fin m → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hS : IsStripOn 1 S ℓ) :
    stripSet S ℓ ⊆ standardBall := by
  rintro x (⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩ | hx)
  · exact hS.mem t ht s (abs_le.2 hs)
  · obtain ⟨j, ⟨τ, s⟩, hs, rfl⟩ := mem_iUnion.1 hx
    exact hS.loop_mem j τ s hs

/-! ### The surgery is a family of bands -/

section

variable {o : Manifold.Orientation I M} {b : Fin n → ℝ × ℝ → M}
  {φ : EuclideanSpace ℝ (Fin 3) → M} {i₀ : Fin n} {t₀ c e : ℝ}
  {S : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {ℓ : Fin m → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}

omit [IsManifold I ∞ M] [TopologicalSpace M] [ChartedSpace H M] in
/-- The first bands of the surgery are the replaced bands. -/
theorem surgery_castAdd (i : Fin n) :
    surgery b φ i₀ t₀ c e S ℓ (Fin.castAdd m i) = strip b φ i₀ t₀ c e S i := by
  unfold surgery
  exact Fin.append_left _ _ i

omit [IsManifold I ∞ M] [TopologicalSpace M] [ChartedSpace H M] in
/-- The last bands of the surgery are the images of the loops. -/
theorem surgery_natAdd (j : Fin m) :
    surgery b φ i₀ t₀ c e S ℓ (Fin.natAdd n j) = fun p => φ (ℓ j p) := by
  unfold surgery
  exact Fin.append_right _ _ j

/-- The points of the surgery across the bands, for `|s| ≤ w`, are of three kinds: images under
`φ` of points of the strip `S`, images under `φ` of points of the loops, both in the image of the
standard ball, and points of the old bands outside the image of the standard ball. -/
theorem surgery_cases (h : IsWide I o b φ i₀ t₀ c e) {w : ℝ} (hw : w ≤ 1)
    (hS : IsStripOn w S ℓ) (i : Fin (n + m)) (τ : ℝ) {s : ℝ} (hs : |s| ≤ w) :
    (∃ x ∈ standardBall, surgery b φ i₀ t₀ c e S ℓ i (τ, s) = φ x ∧
        ((i = Fin.castAdd m i₀ ∧ |coord t₀ c τ| ≤ 3 ∧ x = S (coord t₀ c τ, e * s)) ∨
          ∃ j, i = Fin.natAdd n j ∧ x = ℓ j (τ, s))) ∨
      ∃ i', i = Fin.castAdd m i' ∧ surgery b φ i₀ t₀ c e S ℓ i (τ, s) = b i' (τ, s) ∧
        b i' (τ, s) ∉ φ '' standardBall := by
  induction i using Fin.addCases with
  | left i =>
    rw [surgery_castAdd]
    rcases strip_cases h hS.flat i τ (hs.trans hw) with ⟨rfl, hτ, heq⟩ | ⟨heq, hnot, -⟩
    · refine Or.inl ⟨_, hS.mem _ (abs_le.1 hτ) _ ?_, heq, Or.inl ⟨rfl, hτ, rfl⟩⟩
      rwa [abs_mul, h.abs_e, one_mul]
    · exact Or.inr ⟨i, rfl, heq, hnot⟩
  | right j =>
    rw [surgery_natAdd]
    exact Or.inl ⟨_, hS.loop_mem j τ s hs, rfl, Or.inr ⟨j, rfl, rfl⟩⟩

/-- The surgery is a family of bands at the parameters `|s| ≤ w` across the bands: smooth maps
with period `1`, immersed and injective modulo the period there, into the interior. -/
theorem isBandOn_surgery (h : IsWide I o b φ i₀ t₀ c e) {w : ℝ} (hw : w ≤ 1)
    (hS : IsStripOn w S ℓ) :
    (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (surgery b φ i₀ t₀ c e S ℓ i)) ∧
    (∀ i τ s, surgery b φ i₀ t₀ c e S ℓ i (τ + 1, s) = surgery b φ i₀ t₀ c e S ℓ i (τ, s)) ∧
    (∀ i τ s, |s| ≤ w →
      Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (surgery b φ i₀ t₀ c e S ℓ i) (τ, s))) ∧
    (∀ i j τ s τ' s', |s| ≤ w → |s'| ≤ w →
      surgery b φ i₀ t₀ c e S ℓ i (τ, s) = surgery b φ i₀ t₀ c e S ℓ j (τ', s') →
      i = j ∧ s = s' ∧ ∃ k : ℤ, τ' = τ + k) ∧
    ∀ i τ s, |s| ≤ w → I.IsInteriorPoint (surgery b φ i₀ t₀ c e S ℓ i (τ, s)) := by
  have he : e ≠ 0 := by
    intro he
    have := h.abs_e
    rw [he, abs_zero] at this
    exact zero_ne_one this
  refine ⟨fun i => ?_, fun i τ s => ?_, fun i τ s hs => ?_, fun i j τ s τ' s' hs hs' heq => ?_,
    fun i τ s hs => ?_⟩
  · induction i using Fin.addCases with
    | left i =>
      rw [surgery_castAdd]
      have h1 := contMDiff_strip h (S := fun _ => S)
        (hS.contDiff.comp (contDiff_snd : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2))
        (fun _ => hS.flat) i
      have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ => ((0 : ℝ), q) := contDiff_const.prodMk contDiff_id
      exact h1.comp h2.contMDiff
    | right j =>
      rw [surgery_natAdd]
      exact h.isOrientedBall.1.comp (hS.contDiff_loop j).contMDiff
  · induction i using Fin.addCases with
    | left i =>
      rw [surgery_castAdd]
      exact strip_add_one h S i τ s
    | right j =>
      rw [surgery_natAdd]
      simp only [hS.loop_add_one]
  · induction i using Fin.addCases with
    | left i =>
      rw [surgery_castAdd]
      refine injective_mfderiv_strip h hS.contDiff hS.flat i (hs.trans hw) fun _ hτ => ?_
      refine hS.injective_fderiv _ (abs_le.1 hτ) _ ?_
      rwa [abs_mul, h.abs_e, one_mul]
    | right j =>
      rw [surgery_natAdd]
      exact injective_mfderiv_comp_of_isOrientedBall h.isOrientedBall
        ((hS.contDiff_loop j).differentiable (by simp)).differentiableAt
        (hS.loop_injective_fderiv j τ s hs)
  · rcases surgery_cases h hw hS i τ hs with ⟨x, hx, hix, hkind⟩ | ⟨i', rfl, hib, hnot⟩
    · rcases surgery_cases h hw hS j τ' hs' with ⟨x', hx', hjx, hkind'⟩ | ⟨j', rfl, hjb, hnot'⟩
      · have hxx : x = x' := h.isOrientedBall.2.2 hx hx' (by rw [← hix, ← hjx, heq])
        rcases hkind with ⟨rfl, hτ, rfl⟩ | ⟨k, rfl, rfl⟩
        · rcases hkind' with ⟨rfl, hτ', rfl⟩ | ⟨k', rfl, rfl⟩
          · have hes : |e * s| ≤ w := by rwa [abs_mul, h.abs_e, one_mul]
            have hes' : |e * s'| ≤ w := by rwa [abs_mul, h.abs_e, one_mul]
            obtain ⟨h1, h2⟩ := hS.inj _ (abs_le.1 hτ) _ (abs_le.1 hτ') _ _ hes hes' hxx
            exact ⟨rfl, mul_left_cancel₀ he h2, exists_int_of_coord_eq h.c_ne h1⟩
          · have hes : |e * s| ≤ w := by rwa [abs_mul, h.abs_e, one_mul]
            exact absurd hxx.symm (hS.loop_ne k' τ' s' _ (abs_le.1 hτ) _ hs' hes)
        · rcases hkind' with ⟨rfl, hτ', rfl⟩ | ⟨k', rfl, rfl⟩
          · have hes' : |e * s'| ≤ w := by rwa [abs_mul, h.abs_e, one_mul]
            exact absurd hxx (hS.loop_ne k τ s _ (abs_le.1 hτ') _ hs hes')
          · obtain ⟨h1, h2, h3⟩ := hS.loop_inj k k' τ s τ' s' hs hs' hxx
            exact ⟨by rw [h1], h2, h3⟩
      · exact absurd ⟨x, hx, by rw [← hix, heq, hjb]⟩ hnot'
    · rcases surgery_cases h hw hS j τ' hs' with ⟨x', hx', hjx, -⟩ | ⟨j', rfl, hjb, hnot'⟩
      · exact absurd ⟨x', hx', by rw [← hjx, ← heq, hib]⟩ hnot
      · obtain ⟨h1, h2, h3⟩ := h.isBandFamily.2.2.2.1 i' j' τ s τ' s' (hs.trans hw)
          (hs'.trans hw) (by rw [← hib, ← hjb, heq])
        exact ⟨by rw [h1], h2, h3⟩
  · rcases surgery_cases h hw hS i τ hs with ⟨x, hx, hix, -⟩ | ⟨i', rfl, hib, -⟩
    · rw [hix]
      exact isInteriorPoint_of_isOrientedBall h.isOrientedBall x
    · rw [hib]
      exact h.isBandFamily.2.2.2.2 i' τ s (hs.trans hw)

/-- The surgery along pairwise disjoint embedded bands of the standard ball is a family of
pairwise disjoint embedded annuli. -/
theorem isBandFamily_surgery (h : IsWide I o b φ i₀ t₀ c e) (hS : IsStripOn 1 S ℓ) :
    IsBandFamily I (surgery b φ i₀ t₀ c e S ℓ) :=
  isBandOn_surgery h le_rfl hS

/-- The surgery along germs of bands of the standard ball is a family of germs of bands. -/
theorem isBandGerm_surgery (h : IsWide I o b φ i₀ t₀ c e) (hS : IsStripOn 0 S ℓ) :
    IsBandGerm I (surgery b φ i₀ t₀ c e S ℓ) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := isBandOn_surgery h zero_le_one hS
  have h0 : |(0 : ℝ)| ≤ 0 := by simp
  refine ⟨h1, h2, fun i τ => h3 i τ 0 h0, fun i j τ τ' heq => ?_, fun i τ => h5 i τ 0 h0⟩
  obtain ⟨hij, -, hk⟩ := h4 i j τ 0 τ' 0 h0 h0 heq
  exact ⟨hij, hk⟩

/-- On the window the band `i₀` of the surgery is the image of the strip. -/
theorem surgery_strip_apply (h : IsWide I o b φ i₀ t₀ c e)
    (hend : ∀ t s, 2 ≤ |t| → S (t, s) = !₂[t, s / 4, 0]) {t s : ℝ} (ht : t ∈ Icc (-3 : ℝ) 3)
    (hs : s ∈ Icc (-1 : ℝ) 1) :
    surgery b φ i₀ t₀ c e S ℓ (Fin.castAdd m i₀) (t₀ + c * t, e * s) = φ (S (t, s)) := by
  have hct : |c * t| < 1 / 2 := by
    rw [abs_mul]
    have := h.abs_c_lt
    have ht3 : |t| ≤ 3 := abs_le.2 ht
    nlinarith [abs_nonneg c, abs_nonneg t]
  have hco : coord t₀ c (t₀ + c * t) = t := by
    have := coord_apply h.c_ne t₀ hct 0
    simpa using this
  have hes : |e * s| ≤ 1 := by
    rw [abs_mul, h.abs_e, one_mul]
    exact abs_le.2 hs
  rw [surgery_castAdd, strip_eq_of_le h hend (by rw [hco]; exact abs_le.2 ht) hes, hco,
    ← mul_assoc, h.e_mul_e, one_mul]

/-- The points of the old band on the window are the images of the points of the flat strip. -/
theorem IsWide.apply_eq (h : IsWide I o b φ i₀ t₀ c e) {τ s : ℝ} (hτ : |coord t₀ c τ| ≤ 3)
    (hs : |s| ≤ 1) : b i₀ (τ, s) = φ !₂[coord t₀ c τ, e * s / 4, 0] := by
  have hes : e * s ∈ Icc (-1 : ℝ) 1 := by
    apply abs_le.1
    rwa [abs_mul, h.abs_e, one_mul]
  have e1 := h.strip (coord t₀ c τ) (abs_le.1 hτ) _ hes
  rw [← mul_assoc, h.e_mul_e, one_mul] at e1
  rw [← e1]
  have e2 := apply_add_int_of_periodic (h.isBandFamily.2.1 i₀) (round (τ - t₀))
    (t₀ + c * coord t₀ c τ) s
  rw [mul_coord h.c_ne] at e2
  exact e2

omit [IsManifold I ∞ M] [TopologicalSpace M] [ChartedSpace H M] in
/-- The points of the flat strip lie in the standard ball. -/
theorem flat_mem_standardBall {t s : ℝ} (ht : |t| ≤ 3) (hs : |s| ≤ 1) :
    (!₂[t, s / 4, 0] : EuclideanSpace ℝ (Fin 3)) ∈ standardBall := by
  intro k
  have h1 : |s / 4| ≤ 3 := by
    rw [abs_div, abs_of_pos (show (0 : ℝ) < 4 by norm_num)]
    linarith
  fin_cases k <;> simp [ht, h1]

/-- The subset swept out by the surgery: the old bands outside the image of the standard ball,
and the image of the strip and the loops. -/
theorem bandSet_surgery (h : IsWide I o b φ i₀ t₀ c e) (hS : IsStripOn 1 S ℓ) :
    bandSet (surgery b φ i₀ t₀ c e S ℓ) =
      (bandSet b \ φ '' standardBall) ∪ φ '' stripSet S ℓ := by
  ext x
  constructor
  · rintro ⟨i, τ, s, hs, rfl⟩
    rcases surgery_cases h le_rfl hS i τ hs with ⟨x, -, hix, hkind⟩ | ⟨i', rfl, hib, hnot⟩
    · refine Or.inr ⟨x, ?_, hix.symm⟩
      rcases hkind with ⟨-, hτ, rfl⟩ | ⟨j, -, rfl⟩
      · refine Or.inl ⟨_, ⟨abs_le.1 hτ, abs_le.1 ?_⟩, rfl⟩
        rwa [abs_mul, h.abs_e, one_mul]
      · exact Or.inr (mem_iUnion.2 ⟨j, (τ, s), hs, rfl⟩)
    · rw [hib]
      exact Or.inl ⟨⟨i', τ, s, hs, rfl⟩, hnot⟩
  · rintro (⟨⟨i, τ, s, hs, rfl⟩, hnot⟩ | ⟨x, hx, rfl⟩)
    · refine ⟨Fin.castAdd m i, τ, s, hs, ?_⟩
      rw [surgery_castAdd]
      rcases strip_cases h hS.flat i τ hs with ⟨rfl, hτ, -⟩ | ⟨heq, -, -⟩
      · have hes : |e * s| ≤ 1 := by rwa [abs_mul, h.abs_e, one_mul]
        exact absurd ⟨_, flat_mem_standardBall hτ hes, (h.apply_eq hτ hs).symm⟩ hnot
      · exact heq
    · rcases hx with ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩ | hx
      · have hes : |e * s| ≤ 1 := by
          rw [abs_mul, h.abs_e, one_mul]
          exact abs_le.2 hs
        exact ⟨Fin.castAdd m i₀, t₀ + c * t, e * s, hes, surgery_strip_apply h hS.flat ht hs⟩
      · obtain ⟨j, ⟨τ, s⟩, hs, rfl⟩ := mem_iUnion.1 hx
        refine ⟨Fin.natAdd n j, τ, s, hs, ?_⟩
        rw [surgery_natAdd]

/-- The part of the surgery in the image of a subset of the standard ball. -/
theorem bandSet_surgery_inter (h : IsWide I o b φ i₀ t₀ c e) (hS : IsStripOn 1 S ℓ)
    {T : Set (EuclideanSpace ℝ (Fin 3))} (hT : T ⊆ standardBall) :
    bandSet (surgery b φ i₀ t₀ c e S ℓ) ∩ φ '' T = φ '' (stripSet S ℓ ∩ T) := by
  rw [bandSet_surgery h hS]
  ext x
  constructor
  · rintro ⟨⟨-, hnot⟩ | ⟨y, hy, rfl⟩, ⟨z, hz, hzx⟩⟩
    · exact absurd ⟨z, hT hz, hzx⟩ hnot
    · have hyz : z = y := h.isOrientedBall.2.2 (hT hz) (hS.stripSet_subset hy) hzx
      exact ⟨y, ⟨hy, hyz ▸ hz⟩, rfl⟩
  · rintro ⟨y, ⟨hy, hyT⟩, rfl⟩
    exact ⟨Or.inr ⟨y, hy, rfl⟩, y, hyT, rfl⟩

/-- The part of the surgery outside the image of a subset of the standard ball. -/
theorem bandSet_surgery_diff (h : IsWide I o b φ i₀ t₀ c e) (hS : IsStripOn 1 S ℓ)
    {T : Set (EuclideanSpace ℝ (Fin 3))} (hT : T ⊆ standardBall) :
    bandSet (surgery b φ i₀ t₀ c e S ℓ) \ φ '' T =
      (bandSet b \ φ '' standardBall) ∪ φ '' (stripSet S ℓ \ T) := by
  rw [bandSet_surgery h hS]
  ext x
  constructor
  · rintro ⟨hx | ⟨y, hy, rfl⟩, hnot⟩
    · exact Or.inl hx
    · exact Or.inr ⟨y, ⟨hy, fun hyT => hnot ⟨y, hyT, rfl⟩⟩, rfl⟩
  · rintro (⟨hx, hnot⟩ | ⟨y, ⟨hy, hyT⟩, rfl⟩)
    · exact ⟨Or.inl ⟨hx, hnot⟩, fun ⟨z, hz, hzx⟩ => hnot ⟨z, hT hz, hzx⟩⟩
    · refine ⟨Or.inr ⟨y, hy, rfl⟩, fun ⟨z, hz, hzy⟩ => hyT ?_⟩
      have hyz : z = y := h.isOrientedBall.2.2 (hT hz) (hS.stripSet_subset hy) hzy
      exact hyz ▸ hz

/-- The framed link swept out by the surgery along pairwise disjoint embedded bands of the
standard ball. -/
def surgeryLink [T2Space M] (h : IsWide I o b φ i₀ t₀ c e) (hS : IsStripOn 1 S ℓ) : FramedLink I
    M :=
  ⟨bandSet (surgery b φ i₀ t₀ c e S ℓ), n + m, _, isBandFamily_surgery h hS, rfl⟩

/-- The subset swept out by the framed link of a surgery. -/
theorem coe_surgeryLink [T2Space M] (h : IsWide I o b φ i₀ t₀ c e) (hS : IsStripOn 1 S ℓ) :
    (surgeryLink h hS : Set M) = (bandSet b \ φ '' standardBall) ∪ φ '' stripSet S ℓ :=
  bandSet_surgery h hS

/-- The surgery depends smoothly on the band parameters and on the parameter of a smooth family
of strips and loops. -/
theorem contMDiff_surgery (h : IsWide I o b φ i₀ t₀ c e)
    {S : ℝ → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {ℓ : ℝ → Fin m → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hS : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => S p.1 p.2)
    (hend : ∀ u t s, 2 ≤ |t| → S u (t, s) = !₂[t, s / 4, 0])
    (hℓ : ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => ℓ p.1 j p.2) (i : Fin (n + m)) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun p : ℝ × ℝ × ℝ =>
      surgery b φ i₀ t₀ c e (S p.1) (ℓ p.1) i p.2 := by
  induction i using Fin.addCases with
  | left i =>
    simp only [surgery_castAdd]
    exact contMDiff_strip h hS hend i
  | right j =>
    simp only [surgery_natAdd]
    exact h.isOrientedBall.1.comp (hℓ j).contMDiff

/-- **Isotopy of surgeries.**  Let `S u`, `ℓ u` be a smooth family of strips and loops in the
standard ball which are germs of bands for every `u ∈ [0, 1]` and pairwise disjoint embedded
bands for `u = 0` and for `u = 1`.  Then the framed links swept out by the surgeries along
`S 0`, `ℓ 0` and along `S 1`, `ℓ 1` are isotopic. -/
theorem isotopic_surgery [T2Space M] (h : IsWide I o b φ i₀ t₀ c e)
    {S : ℝ → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {ℓ : ℝ → Fin m → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hS : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => S p.1 p.2)
    (hend : ∀ u t s, 2 ≤ |t| → S u (t, s) = !₂[t, s / 4, 0])
    (hℓ : ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => ℓ p.1 j p.2)
    (hgerm : ∀ u ∈ Icc (0 : ℝ) 1, IsStripOn 0 (S u) (ℓ u))
    (h0 : IsStripOn 1 (S 0) (ℓ 0)) (h1 : IsStripOn 1 (S 1) (ℓ 1)) :
    (surgeryLink h h0).IsotopicB (surgeryLink h h1) :=
  FramedLink.isotopic_of_isBandGerm_family (contMDiff_surgery h hS hend hℓ)
    (fun u hu => isBandGerm_surgery h (hgerm u hu)) (isBandFamily_surgery h h0)
    (isBandFamily_surgery h h1) rfl rfl

/-! ### The flat strip -/

omit [IsManifold I ∞ M] [TopologicalSpace M] [ChartedSpace H M] in
/-- The flat strip, without loops, is an embedded band of the standard ball. -/
theorem isStripOn_flat (ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsStripOn 1 (fun q : ℝ × ℝ => (!₂[q.1, q.2 / 4, 0] : EuclideanSpace ℝ (Fin 3))) ℓ where
  contDiff := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · simpa using (contDiff_fst : ContDiff ℝ ∞ fun q : ℝ × ℝ => q.1)
    · simpa using (contDiff_snd.div_const 4 : ContDiff ℝ ∞ fun q : ℝ × ℝ => q.2 / 4)
    · simpa using (contDiff_const : ContDiff ℝ ∞ fun _ : ℝ × ℝ => (0 : ℝ))
  flat _ _ _ := rfl
  contDiff_loop j := j.elim0
  loop_add_one j := j.elim0
  mem t ht s hs := flat_mem_standardBall (abs_le.2 ht) hs
  inj t _ t' _ s s' _ _ heq := by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) heq
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) heq
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    exact ⟨h0, by linarith⟩
  injective_fderiv t _ s _ := by
    set F : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun q => !₂[q.1, q.2 / 4, 0] with hF
    set G : EuclideanSpace ℝ (Fin 3) → ℝ × ℝ := fun v => (v 0, 4 * v 1) with hG
    have hFd : ContDiff ℝ ∞ F := by
      rw [contDiff_euclidean]
      intro i
      fin_cases i
      · simpa [hF] using (contDiff_fst : ContDiff ℝ ∞ fun q : ℝ × ℝ => q.1)
      · simpa [hF] using (contDiff_snd.div_const 4 : ContDiff ℝ ∞ fun q : ℝ × ℝ => q.2 / 4)
      · simpa [hF] using (contDiff_const : ContDiff ℝ ∞ fun _ : ℝ × ℝ => (0 : ℝ))
    have hGd : Differentiable ℝ G := by
      have h0 : Differentiable ℝ fun v : EuclideanSpace ℝ (Fin 3) => v 0 :=
        (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).differentiable
      have h1 : Differentiable ℝ fun v : EuclideanSpace ℝ (Fin 3) => v 1 :=
        (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).differentiable
      exact h0.prodMk (h1.const_mul 4)
    have hGF : ∀ q, G (F q) = q := by
      intro q
      simp only [hG, hF, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact Prod.ext rfl (by simp; ring)
    have key := injective_mfderiv_of_leftInverse (I := 𝓘(ℝ, ℝ × ℝ))
      (J := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (f := F) (g := G) (x := (t, s))
      ((hFd.differentiable (by simp)).differentiableAt.mdifferentiableAt)
      (hGd.differentiableAt.mdifferentiableAt) hGF
    rwa [mfderiv_eq_fderiv] at key
  loop_mem j := j.elim0
  loop_inj j := j.elim0
  loop_injective_fderiv j := j.elim0
  loop_ne j := j.elim0

/-- The surgery along the flat strip gives back the framed link. -/
theorem coe_surgeryLink_flat [T2Space M] (h : IsWide I o b φ i₀ t₀ c e)
    (ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) :
    (surgeryLink h (isStripOn_flat ℓ) : Set M) = bandSet b := by
  rw [coe_surgeryLink, stripSet, iUnion_of_empty, union_empty, ← h.inter]
  exact sdiff_union_inter _ _

/-! ### Skein triples and trivial components inside the ball -/

/-- **Skein triples by surgery.**  Let `Sp`, `S0`, `Si` (with loops) be pairwise disjoint
embedded bands of the standard ball which, in a smaller oriented ball `α`, are the standard
crossing and its two smoothings, agree outside it, and such that the two bands of the crossing
are pieces of the strip `Sp` run through lengthwise.  Then the surgeries along them form a skein
triple. -/
theorem isSkeinTriple_surgery [T2Space M] (h : IsWide I o b φ i₀ t₀ c e) {mp m0 mi : ℕ}
    {Sp S0 Si : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {ℓp : Fin mp → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {ℓ0 : Fin m0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {ℓi : Fin mi → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hp : IsStripOn 1 Sp ℓp) (h0 : IsStripOn 1 S0 ℓ0) (hi : IsStripOn 1 Si ℓi)
    {α : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hα : IsOrientedBall o fun p => φ (α p)) (hsub : α '' standardBall ⊆ standardBall)
    (hover : ∃ t₁ c₁ e₁ : ℝ, c₁ ≠ 0 ∧ |e₁| = 1 ∧ ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      t₁ + c₁ * t ∈ Icc (-3 : ℝ) 3 ∧ Sp (t₁ + c₁ * t, e₁ * s) = α (overStrip (t, s)))
    (hunder : ∃ t₁ c₁ e₁ : ℝ, c₁ ≠ 0 ∧ |e₁| = 1 ∧ ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      t₁ + c₁ * t ∈ Icc (-3 : ℝ) 3 ∧ Sp (t₁ + c₁ * t, e₁ * s) = α (underStrip (t, s)))
    (hpin : stripSet Sp ℓp ∩ α '' standardBall = α '' (crossingTangle ∩ standardBall))
    (h0in : stripSet S0 ℓ0 ∩ α '' standardBall = α '' (zeroSmoothing ∩ standardBall))
    (hiin : stripSet Si ℓi ∩ α '' standardBall = α '' (inftySmoothing ∩ standardBall))
    (hp0 : stripSet Sp ℓp \ α '' standardBall = stripSet S0 ℓ0 \ α '' standardBall)
    (hpi : stripSet Sp ℓp \ α '' standardBall = stripSet Si ℓi \ α '' standardBall) :
    IsSkeinTriple o (surgeryLink h hp) (surgeryLink h h0) (surgeryLink h hi) := by
  have hcross : ∀ σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3),
      (∃ t₁ c₁ e₁ : ℝ, c₁ ≠ 0 ∧ |e₁| = 1 ∧ ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
        t₁ + c₁ * t ∈ Icc (-3 : ℝ) 3 ∧ Sp (t₁ + c₁ * t, e₁ * s) = α (σ (t, s))) →
      IsCrossStrip (surgery b φ i₀ t₀ c e Sp ℓp) (fun p => φ (α p)) σ := by
    rintro σ ⟨t₁, c₁, e₁, hc₁, he₁, hov⟩
    refine ⟨Fin.castAdd mp i₀, t₀ + c * t₁, c * c₁, e * e₁, mul_ne_zero h.c_ne hc₁, ?_,
      fun t ht s hs => ?_⟩
    · rw [abs_mul, h.abs_e, he₁, one_mul]
    · obtain ⟨hmem, heq⟩ := hov t ht s hs
      have hes : e₁ * s ∈ Icc (-1 : ℝ) 1 := by
        apply abs_le.1
        rw [abs_mul, he₁, one_mul]
        exact abs_le.2 hs
      have key := surgery_strip_apply h hp.flat (ℓ := ℓp) hmem hes
      change _ = φ (α (σ (t, s)))
      rw [← heq, ← key]
      congr 2 <;> ring
  have hin : ∀ {k : ℕ} {S' : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
      {ℓ' : Fin k → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hS' : IsStripOn 1 S' ℓ')
      {P : Set (EuclideanSpace ℝ (Fin 3))},
      stripSet S' ℓ' ∩ α '' standardBall = α '' P →
      (surgeryLink h hS' : Set M) ∩ (fun p => φ (α p)) '' standardBall =
        (fun p => φ (α p)) '' P := by
    intro k S' ℓ' hS' P hP
    rw [← image_image φ α, ← image_image φ α, ← hP]
    exact bandSet_surgery_inter h hS' hsub
  have hout : ∀ {k : ℕ} {S' : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
      {ℓ' : Fin k → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hS' : IsStripOn 1 S' ℓ'),
      (surgeryLink h hS' : Set M) \ (fun p => φ (α p)) '' standardBall =
        (bandSet b \ φ '' standardBall) ∪ φ '' (stripSet S' ℓ' \ α '' standardBall) := by
    intro k S' ℓ' hS'
    rw [← image_image φ α]
    exact bandSet_surgery_diff h hS' hsub
  refine ⟨fun p => φ (α p), hα, ⟨n + mp, surgery b φ i₀ t₀ c e Sp ℓp,
    isBandFamily_surgery h hp, rfl, hcross _ hover, hcross _ hunder⟩, hin hp hpin,
    hin h0 h0in, hin hi hiin, ?_, ?_⟩
  · rw [hout hp, hout h0, hp0]
  · rw [hout hp, hout hi, hpi]

/-- **Trivial components by surgery.**  If the loops and strip `S'`, `ℓ'` sweep out the subset
swept out by `S`, `ℓ` together with the standard flat annulus of a smaller oriented ball `β`
missing it, then the surgery along `S'`, `ℓ'` is the union of the surgery along `S`, `ℓ` and a
trivial framed knot. -/
theorem isTrivialUnion_surgery [T2Space M] (h : IsWide I o b φ i₀ t₀ c e) {m' : ℕ}
    {S' : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {ℓ' : Fin m' → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hS : IsStripOn 1 S ℓ) (hS' : IsStripOn 1 S' ℓ')
    {β : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hβ : IsOrientedBall o fun p => φ (β p)) (hsub : β '' standardBall ⊆ standardBall)
    (hdisj : Disjoint (β '' standardBall) (stripSet S ℓ))
    (hunion : stripSet S' ℓ' = stripSet S ℓ ∪ β '' standardAnnulus) :
    IsTrivialUnion o (surgeryLink h hS) (surgeryLink h hS') := by
  refine ⟨fun p => φ (β p), hβ, ?_, ?_⟩
  · rw [Set.disjoint_iff_inter_eq_empty, inter_comm, ← image_image φ β]
    have := bandSet_surgery_inter h hS hsub
    rw [inter_comm (stripSet S ℓ), Set.disjoint_iff_inter_eq_empty.1 hdisj, image_empty] at this
    exact this
  · rw [coe_surgeryLink, coe_surgeryLink, hunion, image_union, ← union_assoc, image_image]

/-- The framed link of a surgery depends only on the subset swept out by the strip and the
loops. -/
theorem surgeryLink_congr [T2Space M] (h : IsWide I o b φ i₀ t₀ c e) {m' : ℕ}
    {S S' : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {ℓ : Fin m → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {ℓ' : Fin m' → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hS : IsStripOn 1 S ℓ)
    (hS' : IsStripOn 1 S' ℓ') (heq : stripSet S ℓ = stripSet S' ℓ') :
    surgeryLink h hS = surgeryLink h hS' :=
  FramedLink.ext (by rw [coe_surgeryLink, coe_surgeryLink, heq])

end

/-! ### One loop -/

/-- The subset swept out by a strip and one loop. -/
theorem stripSet_loop (S : ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
    (ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (L : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) :
    stripSet S (fun _ : Fin 1 => L) = stripSet S ℓ ∪ L '' {q : ℝ × ℝ | |q.2| ≤ 1} := by
  simp only [stripSet, iUnion_of_empty, union_empty, iUnion_const]

/-- A strip without loops and one closed band disjoint from it, at the parameters `|s| ≤ w`. -/
theorem IsStripOn.loop {w : ℝ} {S : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hS : IsStripOn w S ℓ)
    {L : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hL : ContDiff ℝ ∞ L)
    (hper : ∀ τ s, L (τ + 1, s) = L (τ, s))
    (hmem : ∀ τ s, |s| ≤ w → L (τ, s) ∈ standardBall)
    (hinj : ∀ τ s τ' s', |s| ≤ w → |s'| ≤ w → L (τ, s) = L (τ', s') →
      s = s' ∧ ∃ k : ℤ, τ' = τ + k)
    (hfd : ∀ τ s, |s| ≤ w → Function.Injective (fderiv ℝ L (τ, s)))
    (hne : ∀ τ s, ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s', |s| ≤ w → |s'| ≤ w → L (τ, s) ≠ S (t, s')) :
    IsStripOn w S (fun _ : Fin 1 => L) where
  contDiff := hS.contDiff
  flat := hS.flat
  contDiff_loop _ := hL
  loop_add_one _ := hper
  mem := hS.mem
  inj := hS.inj
  injective_fderiv := hS.injective_fderiv
  loop_mem _ := hmem
  loop_inj j j' τ s τ' s' hs hs' heq :=
    ⟨Subsingleton.elim j j', hinj τ s τ' s' hs hs' heq⟩
  loop_injective_fderiv _ := hfd
  loop_ne _ := hne

/-! ### Families of germs of strips -/

/-- The strips and loops `S₀`, `ℓ₀` and `S₁`, `ℓ₁` of the standard ball are joined by a smooth
family of strips and loops, flat for `2 ≤ |t|`, which are germs of bands for every parameter in
`[0, 1]`. -/
def StripIsotopic (S₀ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
    (ℓ₀ : Fin m → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (S₁ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
    (ℓ₁ : Fin m → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∃ (S : ℝ → ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
    (ℓ : ℝ → Fin m → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)),
    ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => S p.1 p.2) ∧
    (∀ u t s, 2 ≤ |t| → S u (t, s) = !₂[t, s / 4, 0]) ∧
    (∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => ℓ p.1 j p.2) ∧
    (∀ u ∈ Icc (0 : ℝ) 1, IsStripOn 0 (S u) (ℓ u)) ∧
    S 0 = S₀ ∧ ℓ 0 = ℓ₀ ∧ S 1 = S₁ ∧ ℓ 1 = ℓ₁

variable {S₀ S₁ S₂ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
  {ℓ₀ ℓ₁ ℓ₂ : Fin m → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}

/-- A germ of bands is joined to itself by the constant family. -/
theorem StripIsotopic.refl (h : IsStripOn 0 S₀ ℓ₀) : StripIsotopic S₀ ℓ₀ S₀ ℓ₀ :=
  ⟨fun _ => S₀, fun _ => ℓ₀, h.contDiff.comp contDiff_snd, fun _ => h.flat,
    fun j => (h.contDiff_loop j).comp contDiff_snd, fun _ _ => h, rfl, rfl, rfl, rfl⟩

/-- The family run backwards. -/
theorem StripIsotopic.symm (h : StripIsotopic S₀ ℓ₀ S₁ ℓ₁) : StripIsotopic S₁ ℓ₁ S₀ ℓ₀ := by
  obtain ⟨S, ℓ, hS, hend, hℓ, hgerm, rfl, rfl, rfl, rfl⟩ := h
  have hrev : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => (1 - p.1, p.2) :=
    (contDiff_const.sub contDiff_fst).prodMk contDiff_snd
  refine ⟨fun u => S (1 - u), fun u => ℓ (1 - u), hS.comp hrev, fun u => hend (1 - u),
    fun j => (hℓ j).comp hrev, fun u hu => hgerm (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩,
    ?_, ?_, ?_, ?_⟩ <;> simp

/-- Two families, the second starting where the first ends, joined into one. -/
theorem StripIsotopic.trans (h : StripIsotopic S₀ ℓ₀ S₁ ℓ₁) (h' : StripIsotopic S₁ ℓ₁ S₂ ℓ₂) :
    StripIsotopic S₀ ℓ₀ S₂ ℓ₂ := by
  obtain ⟨S, ℓ, hS, hend, hℓ, hgerm, rfl, rfl, rfl, rfl⟩ := h
  obtain ⟨S', ℓ', hS', hend', hℓ', hgerm', e1, e2, rfl, rfl⟩ := h'
  have hτ : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hp1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => (Real.smoothTransition (2 * p.1), p.2) :=
    (hτ.comp (contDiff_const.mul contDiff_fst)).prodMk contDiff_snd
  have hp2 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => (Real.smoothTransition (2 * p.1 - 1), p.2) :=
    (hτ.comp ((contDiff_const.mul contDiff_fst).sub contDiff_const)).prodMk contDiff_snd
  have hp3 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => ((1 : ℝ), p.2) := contDiff_const.prodMk contDiff_snd
  -- the two halves of the parameter interval
  have hlow : ∀ u : ℝ, u ≤ 1 / 2 → Real.smoothTransition (2 * u - 1) = 0 := fun u hu =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hhigh : ∀ u : ℝ, 1 / 2 ≤ u → Real.smoothTransition (2 * u) = 1 := fun u hu =>
    Real.smoothTransition.one_of_one_le (by linarith)
  have hmem : ∀ x : ℝ, Real.smoothTransition x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨Real.smoothTransition.nonneg x, Real.smoothTransition.le_one x⟩
  refine ⟨fun u q => S (Real.smoothTransition (2 * u)) q +
      S' (Real.smoothTransition (2 * u - 1)) q - S 1 q,
    fun u j q => ℓ (Real.smoothTransition (2 * u)) j q +
      ℓ' (Real.smoothTransition (2 * u - 1)) j q - ℓ 1 j q,
    ((hS.comp hp1).add (hS'.comp hp2)).sub (hS.comp hp3), fun u t s ht => ?_,
    fun j => (((hℓ j).comp hp1).add ((hℓ' j).comp hp2)).sub ((hℓ j).comp hp3),
    fun u hu => ?_, ?_, ?_, ?_, ?_⟩
  · change S _ (t, s) + S' _ (t, s) - S 1 (t, s) = _
    rw [hend _ t s ht, hend' _ t s ht, hend 1 t s ht, add_sub_cancel_right]
  · rcases le_total u (1 / 2) with hu' | hu'
    · have eS : (fun q => S (Real.smoothTransition (2 * u)) q +
          S' (Real.smoothTransition (2 * u - 1)) q - S 1 q) =
          S (Real.smoothTransition (2 * u)) := by
        funext q
        rw [hlow u hu', e1, add_sub_cancel_right]
      have eℓ : (fun j q => ℓ (Real.smoothTransition (2 * u)) j q +
          ℓ' (Real.smoothTransition (2 * u - 1)) j q - ℓ 1 j q) =
          ℓ (Real.smoothTransition (2 * u)) := by
        funext j q
        rw [hlow u hu', e2, add_sub_cancel_right]
      have key := hgerm _ (hmem (2 * u))
      rw [← eS, ← eℓ] at key
      exact key
    · have eS : (fun q => S (Real.smoothTransition (2 * u)) q +
          S' (Real.smoothTransition (2 * u - 1)) q - S 1 q) =
          S' (Real.smoothTransition (2 * u - 1)) := by
        funext q
        rw [hhigh u hu', add_sub_cancel_left]
      have eℓ : (fun j q => ℓ (Real.smoothTransition (2 * u)) j q +
          ℓ' (Real.smoothTransition (2 * u - 1)) j q - ℓ 1 j q) =
          ℓ' (Real.smoothTransition (2 * u - 1)) := by
        funext j q
        rw [hhigh u hu', add_sub_cancel_left]
      have key := hgerm' _ (hmem (2 * u - 1))
      rw [← eS, ← eℓ] at key
      exact key
  · funext q
    have h0 : Real.smoothTransition (2 * (0 : ℝ)) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by norm_num)
    change S _ q + S' _ q - S 1 q = _
    rw [hlow 0 (by norm_num), h0, e1, add_sub_cancel_right]
  · funext j q
    have h0 : Real.smoothTransition (2 * (0 : ℝ)) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by norm_num)
    change ℓ _ j q + ℓ' _ j q - ℓ 1 j q = _
    rw [hlow 0 (by norm_num), h0, e2, add_sub_cancel_right]
  · funext q
    have h1 : Real.smoothTransition (2 * (1 : ℝ) - 1) = 1 :=
      Real.smoothTransition.one_of_one_le (by norm_num)
    change S _ q + S' _ q - S 1 q = _
    rw [hhigh 1 (by norm_num), h1, add_sub_cancel_left]
  · funext j q
    have h1 : Real.smoothTransition (2 * (1 : ℝ) - 1) = 1 :=
      Real.smoothTransition.one_of_one_le (by norm_num)
    change ℓ _ j q + ℓ' _ j q - ℓ 1 j q = _
    rw [hhigh 1 (by norm_num), h1, add_sub_cancel_left]

section

variable {o : Manifold.Orientation I M} {b : Fin n → ℝ × ℝ → M}
  {φ : EuclideanSpace ℝ (Fin 3) → M} {i₀ : Fin n} {t₀ c e : ℝ}

/-- Strips and loops joined by a family of germs of bands give isotopic surgeries. -/
theorem StripIsotopic.isotopic [T2Space M] (h : IsWide I o b φ i₀ t₀ c e)
    {S₀ S₁ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {ℓ₀ ℓ₁ : Fin m → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hiso : StripIsotopic S₀ ℓ₀ S₁ ℓ₁)
    (h0 : IsStripOn 1 S₀ ℓ₀) (h1 : IsStripOn 1 S₁ ℓ₁) :
    (surgeryLink h h0).IsotopicB (surgeryLink h h1) := by
  obtain ⟨S, ℓ, hS, hend, hℓ, hgerm, rfl, rfl, rfl, rfl⟩ := hiso
  exact isotopic_surgery h hS hend hℓ hgerm h0 h1

end

end Skein.StripSurgery
