/-
The `0`-smoothing of the kink: two annuli around an axis, and its class in the skein module.
-/
import Canon.Lemmas.Skein.Kink.Chart
import Canon.Lemmas.Skein.Kink.Zigzag
import Canon.Lemmas.Skein.GraphBand
import Canon.Lemmas.Skein.ModuleLift
import Canon.Lemmas.Skein.OrientedBall
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# The `0`-smoothing of the kink

Smoothing the crossing of the kink in the `0` direction gives two closed curves around the third
axis of `ℝ³`.  In the source of the exponential polar covering they are the graphs
`x - y = ± ridge (x + y)`, and the two bands about them are moved by a straight-line isotopy to
two flat strips, whose images are the flat annuli between the circles of radii `1` and `2`, and
`5` and `10`.  Removing these two trivial components one after the other gives the class
`(A² + A⁻²)² [∅]` of the `0`-smoothing in the skein module of `ℝ³`.

## Main definitions and results

* `Skein.Kink.coverZero`: the `0`-smoothing in the source of the covering.
* `Skein.Kink.zeroBands`: the two bands and their isotopy to flat strips.
* `Skein.Kink.kinkZero`: the `0`-smoothing of the kink, a framed link in `ℝ³`.
* `Skein.Kink.cover_image_slab`: the covering maps slabs to flat annuli.
* `Skein.Kink.mk_kinkZero`: its class in the skein module.
-/

open scoped Manifold ContDiff
open Set Real

noncomputable section

namespace Skein.Kink

/-- The identity of a normed space is a covering with trivial lattice. -/
theorem isLatticeCover_id {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] :
    IsLatticeCover 𝓘(ℝ, V) (id : V → V) ⊥ := by
  refine ⟨contMDiff_id, fun x => ?_, fun x => BoundarylessManifold.isInteriorPoint, fun x y => ?_⟩
  · rw [mfderiv_id]
    exact Function.injective_id
  · rw [AddSubgroup.mem_bot, sub_eq_zero]
    rfl

/-- The distance from the axis of the two bands of the `0`-smoothing of the kink: the rounded
absolute value of the zigzag. -/
def ridge (v : ℝ) : ℝ :=
  smoothAbs (zig v)

/-- The ridge is smooth. -/
theorem contDiff_ridge : ContDiff ℝ ∞ ridge :=
  contDiff_smoothAbs.comp contDiff_zig

/-- The ridge is at least `1`. -/
theorem one_le_ridge (v : ℝ) : 1 ≤ ridge v :=
  one_le_smoothAbs _

/-- The ridge is at most `97`. -/
theorem ridge_le (v : ℝ) : ridge v ≤ 97 := by
  have h := smoothAbs_le (zig v)
  have h2 := abs_zig_le_period v
  unfold ridge
  linarith

/-- The ridge has period `192`. -/
theorem ridge_add_int (v : ℝ) (k : ℤ) : ridge (v + 192 * k) = ridge v := by
  unfold ridge
  rw [zig_add_int]
  rcases Int.even_or_odd k with hk | hk
  · rw [hk.neg_one_zpow, one_mul]
  · rw [hk.neg_one_zpow, neg_one_mul, smoothAbs_neg]

/-- The signs of the two bands of the `0`-smoothing of the kink. -/
def zeroSign : Fin 2 → ℝ :=
  ![1, -1]

/-- The two bands of the `0`-smoothing of the kink at the time `u` of their isotopy to flat
bands.  In the coordinates `x - y`, `x + y` of the source of the exponential polar covering the
band `i` is, at the time `0`, the strip of half-width `1/2` about the graph
`x - y = ± ridge (x + y)`, and at the time `1` the strip `|x - y - m i| ≤ w i`; in between the
graphs and the half-widths are interpolated linearly. -/
def zeroBands (m w : Fin 2 → ℝ) (u : ℝ) (i : Fin 2) : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) :=
  graphBand 96 96 (1 / 2) (-1 / 2)
    (fun τ => (1 - u) * (zeroSign i * ridge (192 * τ)) + u * m i) (fun _ => 0)
    ((1 - u) / 2 + u * w i) 0

/-- The coordinate `x - y` of a point of a band of the `0`-smoothing at the time `u`. -/
theorem zeroBands_apply_sub (m w : Fin 2 → ℝ) (u : ℝ) (i : Fin 2) (τ s : ℝ) :
    zeroBands m w u i (τ, s) 0 - zeroBands m w u i (τ, s) 1 =
      (1 - u) * (zeroSign i * ridge (192 * τ)) + u * m i + ((1 - u) / 2 + u * w i) * s := by
  simp [zeroBands, graphBand]
  ring

/-- The coordinate `x + y` of a point of a band of the `0`-smoothing at the time `u`. -/
theorem zeroBands_apply_add (m w : Fin 2 → ℝ) (u : ℝ) (i : Fin 2) (τ s : ℝ) :
    zeroBands m w u i (τ, s) 0 + zeroBands m w u i (τ, s) 1 = 192 * τ := by
  simp [zeroBands, graphBand]
  ring

/-- The bands of the `0`-smoothing lie in the plane `z = 0` at every time. -/
theorem zeroBands_apply_two (m w : Fin 2 → ℝ) (u : ℝ) (i : Fin 2) (q : ℝ × ℝ) :
    zeroBands m w u i q 2 = 0 := by
  simp [zeroBands, graphBand]

/-- The family of the two bands of the `0`-smoothing is jointly smooth in the time and the
variables of the bands. -/
theorem contDiff_zeroBands (m w : Fin 2 → ℝ) (i : Fin 2) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => zeroBands m w p.1 i p.2 := by
  unfold zeroBands
  refine contDiff_graphBand_family
    (g := fun u τ => (1 - u) * (zeroSign i * ridge (192 * τ)) + u * m i) (h := fun _ _ => 0)
    (α := fun u => (1 - u) / 2 + u * w i) (β := fun _ => 0) ?_ contDiff_const ?_ contDiff_const
  · exact ((contDiff_const.sub contDiff_fst).mul (contDiff_const.mul
      (contDiff_ridge.comp (contDiff_const.mul contDiff_snd)))).add
      (contDiff_fst.mul contDiff_const)
  · exact ((contDiff_const.sub contDiff_id).div_const 2).add (contDiff_id.mul contDiff_const)

/-- An element of the lattice which is a combination of `(96, 96, 0)` and `(1/2, -1/2, 0)` is an
integer multiple of the former. -/
theorem lattice_slab (W : ℝ) (γ : EuclideanSpace ℝ (Fin 3)) (hγ : γ ∈ lattice) (τ σ : ℝ)
    (_ : |σ| ≤ W) (h0 : γ 0 = τ * 96 + σ * (1 / 2)) (h1 : γ 1 = τ * 96 + σ * (-1 / 2)) :
    σ = 0 ∧ ∃ k : ℤ, τ = k := by
  obtain ⟨k, hk0, hk1, -⟩ := (mem_lattice_iff γ).1 hγ
  have hσ : σ = 0 := by linarith
  refine ⟨hσ, k, ?_⟩
  rw [hσ] at h0
  linarith

/-- For every time in `[0, 1]` the two bands of the `0`-smoothing form a family of bands modulo
the lattice, provided the two flat strips at the time `1` have positive widths and the second
lies below the first. -/
theorem isBandFamilyMod_zeroBands {m w : Fin 2 → ℝ} (hw : ∀ i, 0 < w i)
    (hsep : m 1 + w 1 < m 0 - w 0) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    IsBandFamilyMod lattice (zeroBands m w u) := by
  have hα : ∀ i, 0 < (1 - u) / 2 + u * w i := by
    intro i
    rcases hu.1.eq_or_lt with h | h
    · rw [← h]
      norm_num
    · have := mul_pos h (hw i)
      linarith [hu.2]
  have hα' : ∀ i, (1 - u) / 2 + u * w i ≤ 1 / 2 + w i := by
    intro i
    have := mul_le_mul_of_nonneg_right hu.2 (hw i).le
    linarith [hu.1]
  apply isBandFamilyMod_of_forall_single
  · intro i
    refine isBandFamilyMod_graphBand (W := 96 + 2 * (1 / 2 + w i)) (by norm_num)
      (fun γ hγ => ?_) ?_ (lattice_slab _) ?_ contDiff_const ?_ (fun _ => rfl)
      (Or.inl (hα i).ne') ?_
    · obtain ⟨k, -, -, h2⟩ := (mem_lattice_iff γ).1 hγ
      exact h2
    · exact AddSubgroup.mem_zmultiples period
    · exact (contDiff_const.mul (contDiff_const.mul
        (contDiff_ridge.comp (contDiff_const.mul contDiff_id)))).add contDiff_const
    · intro τ
      simp only
      have e : 192 * (τ + 1) = 192 * τ + 192 * ((1 : ℤ) : ℝ) := by push_cast; ring
      rw [e, ridge_add_int]
    · intro t t'
      rw [abs_of_pos (hα i)]
      have h1 := one_le_ridge (192 * t)
      have h2 := ridge_le (192 * t)
      have h1' := one_le_ridge (192 * t')
      have h2' := ridge_le (192 * t')
      have e : (1 - u) * (zeroSign i * ridge (192 * t)) + u * m i -
          ((1 - u) * (zeroSign i * ridge (192 * t')) + u * m i) =
          (1 - u) * zeroSign i * (ridge (192 * t) - ridge (192 * t')) := by ring
      rw [e, abs_mul, abs_mul]
      have hs : |zeroSign i| = 1 := by
        fin_cases i <;> simp [zeroSign]
      rw [hs, mul_one, abs_of_nonneg (by linarith [hu.2] : (0 : ℝ) ≤ 1 - u)]
      have hr : |ridge (192 * t) - ridge (192 * t')| ≤ 96 := by
        rw [abs_le]
        constructor <;> linarith
      have : (1 - u) * |ridge (192 * t) - ridge (192 * t')| ≤ 1 * 96 :=
        mul_le_mul (by linarith [hu.1]) hr (abs_nonneg _) (by norm_num)
      linarith [hα' i]
  · intro i j hij s t s' t' ht ht' hmem
    obtain ⟨k, hk0, hk1, -⟩ := (mem_lattice_iff _).1 hmem
    simp only [PiLp.sub_apply] at hk0 hk1
    have hU : zeroBands m w u i (s, t) 0 - zeroBands m w u i (s, t) 1 =
        zeroBands m w u j (s', t') 0 - zeroBands m w u j (s', t') 1 := by linarith
    rw [zeroBands_apply_sub, zeroBands_apply_sub] at hU
    have hr := one_le_ridge (192 * s)
    have hr' := one_le_ridge (192 * s')
    have ht1 := abs_le.1 ht
    have ht2 := abs_le.1 ht'
    have hu1 : 0 ≤ 1 - u := by linarith [hu.2]
    -- the first strip lies above the second one
    have key : ∀ a b x y : ℝ, 1 ≤ a → 1 ≤ b → -1 ≤ x → y ≤ 1 →
        (1 - u) * (1 * a) + u * m 0 + ((1 - u) / 2 + u * w 0) * x ≠
          (1 - u) * (-1 * b) + u * m 1 + ((1 - u) / 2 + u * w 1) * y := by
      intro a b x y ha hb hx hy heq
      have h1 : ((1 - u) / 2 + u * w 0) * x ≥ ((1 - u) / 2 + u * w 0) * (-1) :=
        mul_le_mul_of_nonneg_left hx (hα 0).le
      have h2 : ((1 - u) / 2 + u * w 1) * y ≤ ((1 - u) / 2 + u * w 1) * 1 :=
        mul_le_mul_of_nonneg_left hy (hα 1).le
      have h3 : (1 - u) * (1 * a) ≥ (1 - u) * 1 := by nlinarith
      have h4 : (1 - u) * (-1 * b) ≤ (1 - u) * (-1) := by nlinarith
      have h5 : 0 ≤ u * (m 0 - w 0 - (m 1 + w 1)) := mul_nonneg hu.1 (by linarith)
      rcases hu.1.eq_or_lt with h | h
      · rw [← h] at heq h1 h2 h3 h4
        linarith
      · have : 0 < u * (m 0 - w 0 - (m 1 + w 1)) := mul_pos h (by linarith)
        nlinarith
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact key _ _ _ _ hr hr' ht1.1 ht2.2 (by simpa [zeroSign] using hU)
    · exact key _ _ _ _ hr' hr ht2.1 ht1.2 (by simpa [zeroSign] using hU.symm)
    · exact absurd rfl hij

/-- The `0`-smoothing of the crossing in the source of the exponential polar covering: the two
strips of half-width `1/2` about the graphs `x - y = ± ridge (x + y)` in the plane `z = 0`. -/
def coverZero : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 2 = 0 ∧ |(|p 0 - p 1|) - smoothAbs (zig (p 0 + p 1))| ≤ 1 / 2}

/-- At the time `0` the two bands of the `0`-smoothing sweep out the `0`-smoothing of the
crossing in the source of the covering. -/
theorem bandSet_zeroBands_zero (m w : Fin 2 → ℝ) : bandSet (zeroBands m w 0) = coverZero := by
  ext p
  constructor
  · rintro ⟨i, τ, s, hs, rfl⟩
    refine ⟨zeroBands_apply_two _ _ _ _ _, ?_⟩
    rw [zeroBands_apply_sub, zeroBands_apply_add]
    have hr := one_le_ridge (192 * τ)
    have hs' := abs_le.1 hs
    fin_cases i
    · have e : (1 - 0) * (zeroSign 0 * ridge (192 * τ)) + 0 * m 0 + ((1 - 0) / 2 + 0 * w 0) * s =
          ridge (192 * τ) + s / 2 := by
        simp [zeroSign]
        ring
      simp only [Fin.zero_eta]
      have e2 : |ridge (192 * τ) + s / 2| = ridge (192 * τ) + s / 2 := abs_of_pos (by linarith)
      rw [e, e2]
      show |ridge (192 * τ) + s / 2 - ridge (192 * τ)| ≤ 1 / 2
      rw [abs_le]
      constructor <;> linarith
    · have e : (1 - 0) * (zeroSign 1 * ridge (192 * τ)) + 0 * m 1 + ((1 - 0) / 2 + 0 * w 1) * s =
          -ridge (192 * τ) + s / 2 := by
        simp [zeroSign]
        ring
      simp only [Fin.mk_one]
      have e2 : |-ridge (192 * τ) + s / 2| = -(-ridge (192 * τ) + s / 2) :=
        abs_of_neg (by linarith)
      rw [e, e2]
      show |-(-ridge (192 * τ) + s / 2) - ridge (192 * τ)| ≤ 1 / 2
      rw [abs_le]
      constructor <;> linarith
  · rintro ⟨h2, h⟩
    have hr := one_le_ridge (p 0 + p 1)
    have e192 : 192 * ((p 0 + p 1) / 192) = p 0 + p 1 := by ring
    rcases le_or_gt 0 (p 0 - p 1) with hU | hU
    · rw [abs_of_nonneg hU] at h
      refine ⟨0, (p 0 + p 1) / 192, 2 * (p 0 - p 1 - ridge (p 0 + p 1)), ?_, ?_⟩
      · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        unfold ridge
        linarith
      · have hsub := zeroBands_apply_sub m w 0 0 ((p 0 + p 1) / 192)
          (2 * (p 0 - p 1 - ridge (p 0 + p 1)))
        have hadd := zeroBands_apply_add m w 0 0 ((p 0 + p 1) / 192)
          (2 * (p 0 - p 1 - ridge (p 0 + p 1)))
        rw [e192] at hsub hadd
        have e : (1 - 0) * (zeroSign 0 * ridge (p 0 + p 1)) + 0 * m 0 +
            ((1 - 0) / 2 + 0 * w 0) * (2 * (p 0 - p 1 - ridge (p 0 + p 1))) = p 0 - p 1 := by
          simp [zeroSign]
        rw [e] at hsub
        ext i
        fin_cases i
        · simp only [Fin.zero_eta]; linarith
        · simp only [Fin.mk_one]; linarith
        · simp only [Fin.reduceFinMk]; rw [zeroBands_apply_two, h2]
    · rw [abs_of_neg hU] at h
      refine ⟨1, (p 0 + p 1) / 192, 2 * (p 0 - p 1 + ridge (p 0 + p 1)), ?_, ?_⟩
      · have h' : |p 0 - p 1 + ridge (p 0 + p 1)| ≤ 1 / 2 := by
          have := abs_le.1 h
          unfold ridge
          rw [abs_le]
          constructor <;> linarith
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      · have hsub := zeroBands_apply_sub m w 0 1 ((p 0 + p 1) / 192)
          (2 * (p 0 - p 1 + ridge (p 0 + p 1)))
        have hadd := zeroBands_apply_add m w 0 1 ((p 0 + p 1) / 192)
          (2 * (p 0 - p 1 + ridge (p 0 + p 1)))
        rw [e192] at hsub hadd
        have e : (1 - 0) * (zeroSign 1 * ridge (p 0 + p 1)) + 0 * m 1 +
            ((1 - 0) / 2 + 0 * w 1) * (2 * (p 0 - p 1 + ridge (p 0 + p 1))) = p 0 - p 1 := by
          simp [zeroSign]
        rw [e] at hsub
        ext i
        fin_cases i
        · simp only [Fin.zero_eta]; linarith
        · simp only [Fin.mk_one]; linarith
        · simp only [Fin.reduceFinMk]; rw [zeroBands_apply_two, h2]

/-- The slab `a ≤ x - y ≤ b` of the plane `z = 0`. -/
def slab (a b : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 2 = 0 ∧ a ≤ p 0 - p 1 ∧ p 0 - p 1 ≤ b}

/-- At the time `1` each band of the `0`-smoothing sweeps out a slab. -/
theorem bandSet_zeroBands_one (m w : Fin 2 → ℝ) (hw : ∀ i, 0 < w i) (i : Fin 2) :
    bandSet (fun _ : Fin 1 => zeroBands m w 1 i) = slab (m i - w i) (m i + w i) := by
  have e : ∀ τ s, zeroBands m w 1 i (τ, s) 0 - zeroBands m w 1 i (τ, s) 1 = m i + w i * s := by
    intro τ s
    rw [zeroBands_apply_sub]
    ring
  ext p
  constructor
  · rintro ⟨-, τ, s, hs, rfl⟩
    have hs' := abs_le.1 hs
    refine ⟨zeroBands_apply_two _ _ _ _ _, ?_, ?_⟩
    · rw [e]
      nlinarith [hw i]
    · rw [e]
      nlinarith [hw i]
  · rintro ⟨h2, ha, hb⟩
    refine ⟨0, (p 0 + p 1) / 192, (p 0 - p 1 - m i) / w i, ?_, ?_⟩
    · rw [abs_div, abs_of_pos (hw i), div_le_iff₀ (hw i), abs_le]
      constructor <;> linarith
    · have hsub := e ((p 0 + p 1) / 192) ((p 0 - p 1 - m i) / w i)
      have hadd := zeroBands_apply_add m w 1 i ((p 0 + p 1) / 192) ((p 0 - p 1 - m i) / w i)
      have e2 : w i * ((p 0 - p 1 - m i) / w i) = p 0 - p 1 - m i := by
        field_simp [(hw i).ne']
      rw [e2] at hsub
      have e192 : 192 * ((p 0 + p 1) / 192) = p 0 + p 1 := by ring
      rw [e192] at hadd
      ext j
      fin_cases j
      · simp only [Fin.zero_eta]; linarith
      · simp only [Fin.mk_one]; linarith
      · simp only [Fin.reduceFinMk]; rw [zeroBands_apply_two, h2]

/-- The flat annulus of the plane `z = 0` between the circles of radii `r` and `R` about the
origin. -/
def flatAnnulus (r R : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {q | q 2 = 0 ∧ r ^ 2 ≤ q 0 * q 0 + q 1 * q 1 ∧ q 0 * q 0 + q 1 * q 1 ≤ R ^ 2}

/-- The exponential polar covering maps the slab `96 log r / π ≤ x - y ≤ 96 log R / π` onto the
flat annulus between the circles of radii `r` and `R`. -/
theorem cover_image_slab {r R : ℝ} (hr : 0 < r) (hR : 0 < R) :
    cover '' slab (96 * log r / π) (96 * log R / π) = flatAnnulus r R := by
  have hpi := pi_pos
  have er : ∀ x : ℝ, 0 < x → rexp (π / 96 * (96 * log x / π)) = x := by
    intro x hx
    have : π / 96 * (96 * log x / π) = log x := by field_simp
    rw [this, exp_log hx]
  ext q
  constructor
  · rintro ⟨p, ⟨h2, ha, hb⟩, rfl⟩
    refine ⟨by rw [cover_apply_two, h2], ?_, ?_⟩
    · rw [cover_apply_zero, cover_apply_one]
      have hcs := sin_sq_add_cos_sq (π / 96 * (p 0 + p 1))
      have : rexp (π / 96 * (p 0 - p 1)) * cos (π / 96 * (p 0 + p 1)) *
          (rexp (π / 96 * (p 0 - p 1)) * cos (π / 96 * (p 0 + p 1))) +
          rexp (π / 96 * (p 0 - p 1)) * sin (π / 96 * (p 0 + p 1)) *
          (rexp (π / 96 * (p 0 - p 1)) * sin (π / 96 * (p 0 + p 1))) =
          rexp (π / 96 * (p 0 - p 1)) ^ 2 := by
        linear_combination (rexp (π / 96 * (p 0 - p 1)) ^ 2) * hcs
      rw [this]
      have hle : r ≤ rexp (π / 96 * (p 0 - p 1)) := by
        rw [← er r hr]
        apply exp_le_exp.2
        exact mul_le_mul_of_nonneg_left ha (by positivity)
      exact pow_le_pow_left₀ hr.le hle 2
    · rw [cover_apply_zero, cover_apply_one]
      have hcs := sin_sq_add_cos_sq (π / 96 * (p 0 + p 1))
      have : rexp (π / 96 * (p 0 - p 1)) * cos (π / 96 * (p 0 + p 1)) *
          (rexp (π / 96 * (p 0 - p 1)) * cos (π / 96 * (p 0 + p 1))) +
          rexp (π / 96 * (p 0 - p 1)) * sin (π / 96 * (p 0 + p 1)) *
          (rexp (π / 96 * (p 0 - p 1)) * sin (π / 96 * (p 0 + p 1))) =
          rexp (π / 96 * (p 0 - p 1)) ^ 2 := by
        linear_combination (rexp (π / 96 * (p 0 - p 1)) ^ 2) * hcs
      rw [this]
      have hle : rexp (π / 96 * (p 0 - p 1)) ≤ R := by
        rw [← er R hR]
        apply exp_le_exp.2
        exact mul_le_mul_of_nonneg_left hb (by positivity)
      exact pow_le_pow_left₀ (exp_pos _).le hle 2
  · rintro ⟨h2, ha, hb⟩
    set z : ℂ := ⟨q 0, q 1⟩ with hz
    have hnorm : ‖z‖ ^ 2 = q 0 * q 0 + q 1 * q 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hzpos : 0 < ‖z‖ := by
      rcases (norm_nonneg z).lt_or_eq with h' | h'
      · exact h'
      · exfalso
        have h3 : (0 : ℝ) < ‖z‖ ^ 2 := by
          rw [hnorm]
          exact lt_of_lt_of_le (by positivity) ha
        rw [← h'] at h3
        norm_num at h3
    have hz0 : z ≠ 0 := norm_pos_iff.1 hzpos
    have hrz : r ≤ ‖z‖ := by
      have : r ^ 2 ≤ ‖z‖ ^ 2 := by rw [hnorm]; exact ha
      exact (pow_le_pow_iff_left₀ hr.le hzpos.le two_ne_zero).1 this
    have hzR : ‖z‖ ≤ R := by
      have : ‖z‖ ^ 2 ≤ R ^ 2 := by rw [hnorm]; exact hb
      exact (pow_le_pow_iff_left₀ hzpos.le hR.le two_ne_zero).1 this
    refine ⟨!₂[(96 * log ‖z‖ / π + 96 * Complex.arg z / π) / 2,
      (96 * Complex.arg z / π - 96 * log ‖z‖ / π) / 2, 0], ⟨by simp, ?_, ?_⟩, ?_⟩
    · have e : (!₂[(96 * log ‖z‖ / π + 96 * Complex.arg z / π) / 2,
          (96 * Complex.arg z / π - 96 * log ‖z‖ / π) / 2, 0] : EuclideanSpace ℝ (Fin 3)) 0 -
          (!₂[(96 * log ‖z‖ / π + 96 * Complex.arg z / π) / 2,
          (96 * Complex.arg z / π - 96 * log ‖z‖ / π) / 2, 0] : EuclideanSpace ℝ (Fin 3)) 1 =
          96 * log ‖z‖ / π := by
        simp
        ring
      rw [e]
      have := log_le_log hr hrz
      gcongr
    · have e : (!₂[(96 * log ‖z‖ / π + 96 * Complex.arg z / π) / 2,
          (96 * Complex.arg z / π - 96 * log ‖z‖ / π) / 2, 0] : EuclideanSpace ℝ (Fin 3)) 0 -
          (!₂[(96 * log ‖z‖ / π + 96 * Complex.arg z / π) / 2,
          (96 * Complex.arg z / π - 96 * log ‖z‖ / π) / 2, 0] : EuclideanSpace ℝ (Fin 3)) 1 =
          96 * log ‖z‖ / π := by
        simp
        ring
      rw [e]
      have := log_le_log hzpos hzR
      gcongr
    · have eU : π / 96 * ((96 * log ‖z‖ / π + 96 * Complex.arg z / π) / 2 -
          (96 * Complex.arg z / π - 96 * log ‖z‖ / π) / 2) = log ‖z‖ := by
        field_simp
        ring
      have eV : π / 96 * ((96 * log ‖z‖ / π + 96 * Complex.arg z / π) / 2 +
          (96 * Complex.arg z / π - 96 * log ‖z‖ / π) / 2) = Complex.arg z := by
        field_simp
        ring
      ext i
      fin_cases i
      · simp only [Fin.zero_eta, cover_apply_zero]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [eU, eV, exp_log hzpos, Complex.cos_arg hz0]
        field_simp
        rfl
      · simp only [Fin.mk_one, cover_apply_one]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [eU, eV, exp_log hzpos, Complex.sin_arg]
        field_simp
        rfl
      · simp only [Fin.reduceFinMk, cover_apply_two]
        simp [h2]

/-- Scaling the standard flat annulus by `l > 0` gives the flat annulus between the circles of
radii `l` and `2 l`. -/
theorem image_smul_standardAnnulus {l : ℝ} (hl : 0 < l) :
    (fun p : EuclideanSpace ℝ (Fin 3) => (0 : EuclideanSpace ℝ (Fin 3)) + l • p) ''
        standardAnnulus =
      flatAnnulus l (2 * l) := by
  ext q
  constructor
  · rintro ⟨p, ⟨h2, ha, hb⟩, rfl⟩
    refine ⟨by simp [h2], ?_, ?_⟩
    · simp only [zero_add, PiLp.smul_apply, smul_eq_mul]
      nlinarith [sq_nonneg l]
    · simp only [zero_add, PiLp.smul_apply, smul_eq_mul]
      nlinarith [sq_nonneg l]
  · rintro ⟨h2, ha, hb⟩
    refine ⟨l⁻¹ • q, ⟨by simp [h2], ?_, ?_⟩, ?_⟩
    · simp only [PiLp.smul_apply, smul_eq_mul]
      have e : l⁻¹ * q 0 * (l⁻¹ * q 0) + l⁻¹ * q 1 * (l⁻¹ * q 1) =
          (q 0 * q 0 + q 1 * q 1) / l ^ 2 := by
        field_simp
      rw [e, le_div_iff₀ (by positivity)]
      linarith
    · simp only [PiLp.smul_apply, smul_eq_mul]
      have e : l⁻¹ * q 0 * (l⁻¹ * q 0) + l⁻¹ * q 1 * (l⁻¹ * q 1) =
          (q 0 * q 0 + q 1 * q 1) / l ^ 2 := by
        field_simp
      rw [e, div_le_iff₀ (by positivity)]
      nlinarith
    · simp only [zero_add]
      rw [smul_smul, mul_inv_cancel₀ hl.ne', one_smul]

/-- The standard flat annulus is the flat annulus between the circles of radii `1` and `2`. -/
theorem standardAnnulus_eq_flatAnnulus : standardAnnulus = flatAnnulus 1 2 := by
  ext q
  simp only [standardAnnulus, flatAnnulus, mem_ofPred_eq]
  norm_num

/-- The centres of the two flat strips to which the bands of the `0`-smoothing are moved. -/
def zeroCentre : Fin 2 → ℝ :=
  ![48 * (log 5 + log 10) / π, 48 * log 2 / π]

/-- The half-widths of the two flat strips to which the bands of the `0`-smoothing are moved. -/
def zeroWidth : Fin 2 → ℝ :=
  ![48 * (log 10 - log 5) / π, 48 * log 2 / π]

/-- The half-widths of the two flat strips are positive. -/
theorem zeroWidth_pos (i : Fin 2) : 0 < zeroWidth i := by
  have hpi := pi_pos
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have h5 : log 5 < log 10 := log_lt_log (by norm_num) (by norm_num)
  fin_cases i
  · simp only [zeroWidth, Fin.zero_eta, Matrix.cons_val_zero]
    have : 0 < log 10 - log 5 := by linarith
    exact div_pos (mul_pos (by norm_num) this) hpi
  · show 0 < 48 * log 2 / π
    exact div_pos (mul_pos (by norm_num) h2) hpi

/-- The two flat strips are disjoint: the second one lies below the first one. -/
theorem zeroCentre_sep : zeroCentre 1 + zeroWidth 1 < zeroCentre 0 - zeroWidth 0 := by
  have hpi := pi_pos
  have h25 : log 2 < log 5 := log_lt_log (by norm_num) (by norm_num)
  show 48 * log 2 / π + 48 * log 2 / π < 48 * (log 5 + log 10) / π - 48 * (log 10 - log 5) / π
  have e1 : 48 * log 2 / π + 48 * log 2 / π = 96 * log 2 / π := by ring
  have e2 : 48 * (log 5 + log 10) / π - 48 * (log 10 - log 5) / π = 96 * log 5 / π := by ring
  rw [e1, e2]
  gcongr

/-- The lower edge of the first flat strip, which the covering maps to the circle of radius
`5`. -/
theorem zeroCentre_zero_sub : zeroCentre 0 - zeroWidth 0 = 96 * log 5 / π := by
  show 48 * (log 5 + log 10) / π - 48 * (log 10 - log 5) / π = 96 * log 5 / π
  ring

/-- The upper edge of the first flat strip, which the covering maps to the circle of radius
`10`. -/
theorem zeroCentre_zero_add : zeroCentre 0 + zeroWidth 0 = 96 * log 10 / π := by
  show 48 * (log 5 + log 10) / π + 48 * (log 10 - log 5) / π = 96 * log 10 / π
  ring

/-- The lower edge of the second flat strip, which the covering maps to the circle of radius
`1`. -/
theorem zeroCentre_one_sub : zeroCentre 1 - zeroWidth 1 = 96 * log 1 / π := by
  show 48 * log 2 / π - 48 * log 2 / π = 96 * log 1 / π
  rw [log_one]
  ring

/-- The upper edge of the second flat strip, which the covering maps to the circle of radius
`2`. -/
theorem zeroCentre_one_add : zeroCentre 1 + zeroWidth 1 = 96 * log 2 / π := by
  show 48 * log 2 / π + 48 * log 2 / π = 96 * log 2 / π
  ring

/-- The `0`-smoothing of the kink: the framed link in `ℝ³` which is the image under the
exponential polar covering of the two strips about the graphs `x - y = ± ridge (x + y)`.  It is
made of two annuli around the third axis. -/
def kinkZero : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) :=
  isLatticeCover_cover.link
    (isBandFamilyMod_zeroBands zeroWidth_pos zeroCentre_sep (u := 0) ⟨le_rfl, zero_le_one⟩)

/-- The carrier of the `0`-smoothing of the kink is the image under the covering of the
`0`-smoothing in its source. -/
theorem coe_kinkZero : (kinkZero : Set (EuclideanSpace ℝ (Fin 3))) = cover '' coverZero := by
  show cover '' bandSet (zeroBands zeroCentre zeroWidth 0) = _
  rw [bandSet_zeroBands_zero]

/-- The framed link made of the two flat annuli between the circles of radii `1` and `2`, and
`5` and `10`, in the plane `z = 0`. -/
def twoAnnuli : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) :=
  isLatticeCover_cover.link
    (isBandFamilyMod_zeroBands zeroWidth_pos zeroCentre_sep (u := 1) ⟨zero_le_one, le_rfl⟩)

/-- At the time `1` the covering maps the first band of the `0`-smoothing onto the flat annulus
between the circles of radii `5` and `10`. -/
theorem bandSet_zeroBands_one_zero :
    cover '' bandSet (fun _ : Fin 1 => zeroBands zeroCentre zeroWidth 1 0) = flatAnnulus 5 10 := by
  rw [bandSet_zeroBands_one _ _ zeroWidth_pos, zeroCentre_zero_sub, zeroCentre_zero_add,
    cover_image_slab (by norm_num) (by norm_num)]

/-- At the time `1` the covering maps the second band of the `0`-smoothing onto the flat annulus
between the circles of radii `1` and `2`. -/
theorem bandSet_zeroBands_one_one :
    cover '' bandSet (fun _ : Fin 1 => zeroBands zeroCentre zeroWidth 1 1) = flatAnnulus 1 2 := by
  rw [bandSet_zeroBands_one _ _ zeroWidth_pos, zeroCentre_one_sub, zeroCentre_one_add,
    cover_image_slab (by norm_num) (by norm_num)]

/-- The carrier of the framed link `twoAnnuli` is the union of the two flat annuli. -/
theorem coe_twoAnnuli :
    (twoAnnuli : Set (EuclideanSpace ℝ (Fin 3))) = flatAnnulus 5 10 ∪ flatAnnulus 1 2 := by
  show cover '' bandSet (zeroBands zeroCentre zeroWidth 1) = _
  have e : bandSet (zeroBands zeroCentre zeroWidth 1) =
      bandSet (fun _ : Fin 1 => zeroBands zeroCentre zeroWidth 1 0) ∪
        bandSet (fun _ : Fin 1 => zeroBands zeroCentre zeroWidth 1 1) := by
    ext p
    constructor
    · rintro ⟨i, s, t, ht, rfl⟩
      fin_cases i
      · exact Or.inl ⟨0, s, t, ht, rfl⟩
      · exact Or.inr ⟨0, s, t, ht, rfl⟩
    · rintro (⟨_, s, t, ht, h⟩ | ⟨_, s, t, ht, h⟩)
      · exact ⟨0, s, t, ht, h⟩
      · exact ⟨1, s, t, ht, h⟩
  rw [e, image_union, bandSet_zeroBands_one_zero, bandSet_zeroBands_one_one]

/-- The framed knot which is the flat annulus between the circles of radii `5` and `10` in the
plane `z = 0`. -/
def bigAnnulus : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) :=
  isLatticeCover_cover.link (b := fun _ : Fin 1 => zeroBands zeroCentre zeroWidth 1 0) (by
    have h := isBandFamilyMod_zeroBands zeroWidth_pos zeroCentre_sep (u := 1) ⟨zero_le_one, le_rfl⟩
    exact ⟨fun _ => h.1 0, fun _ => h.2.1 0, fun _ => h.2.2.1 0,
      fun i j s t s' t' ht ht' hm =>
        ⟨Subsingleton.elim _ _, (h.2.2.2 0 0 s t s' t' ht ht' hm).2⟩⟩)

/-- The carrier of the framed knot `bigAnnulus` is the flat annulus between the circles of
radii `5` and `10`. -/
theorem coe_bigAnnulus : (bigAnnulus : Set (EuclideanSpace ℝ (Fin 3))) = flatAnnulus 5 10 :=
  bandSet_zeroBands_one_zero

/-- The `0`-smoothing of the kink is isotopic to the two flat annuli. -/
theorem isotopic_kinkZero : kinkZero.IsotopicB twoAnnuli :=
  (isLatticeCover_cover.bandIsotopic (F := zeroBands zeroCentre zeroWidth)
    (fun i => contDiff_zeroBands zeroCentre zeroWidth i)
    (fun _ hu => isBandFamilyMod_zeroBands zeroWidth_pos zeroCentre_sep hu) rfl rfl).isotopic

/-- The larger flat annulus is a trivial framed knot. -/
theorem isTrivialUnion_bigAnnulus :
    IsTrivialUnion (Manifold.Orientation.euclidean 3) ∅ bigAnnulus := by
  refine (isLatticeCover_id (V := EuclideanSpace ℝ (Fin 3))).isTrivialUnion
    (Manifold.Orientation.Preserves.id _) 0 (l := 5) (by norm_num) ?_ ?_ ?_
  · intro γ hγ h0
    exact absurd ((AddSubgroup.mem_bot).1 hγ) h0
  · simp
  · rw [image_id, image_smul_standardAnnulus (by norm_num), coe_bigAnnulus]
    norm_num

/-- The two flat annuli are the larger one together with a trivial framed knot. -/
theorem isTrivialUnion_twoAnnuli :
    IsTrivialUnion (Manifold.Orientation.euclidean 3) bigAnnulus twoAnnuli := by
  refine ⟨id, isOrientedBall_id, ?_, ?_⟩
  · rw [image_id, coe_bigAnnulus, Set.disjoint_left]
    rintro p hp ⟨-, h, -⟩
    have h0 := abs_le.1 (hp 0)
    have h1 := abs_le.1 (hp 1)
    nlinarith
  · rw [image_id, coe_bigAnnulus, coe_twoAnnuli, standardAnnulus_eq_flatAnnulus]

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The class of the `0`-smoothing of the kink in the skein module of `ℝ³` is
`(A² + A⁻²)² [∅]`. -/
theorem mk_kinkZero :
    SkeinModule.mk (Manifold.Orientation.euclidean 3) R A kinkZero =
      ((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
        ((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
          SkeinModule.mk (Manifold.Orientation.euclidean 3) R A ∅ := by
  rw [SkeinModule.mk_eq_of_isotopic _ R A isotopic_kinkZero,
    SkeinModule.mk_trivialUnion _ R A isTrivialUnion_twoAnnuli,
    SkeinModule.mk_trivialUnion _ R A isTrivialUnion_bigAnnulus, smul_neg, neg_neg]

end Skein.Kink
