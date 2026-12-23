/-
A strip and a loop beside it: from the rounded square band to the round loop.
-/
import Canon.Lemmas.Skein.LoopBand
import Canon.Lemmas.Skein.StripLoop

/-!
# A strip and the rounded square loop beside it

The bands `Skein.loopBandParam l κ u c` join the rounded square band of scale `l` about the point
`c` (`u = 0`) to the round band of radius `3 κ / 2` about `c` (`u = 1`).  This file rescales them
by a factor `lam` and puts them beside a strip of the standard ball of `ℝ³`, as the loops of a
strip surgery (`Canon.Lemmas.Skein.StripSurgery`).

## Main results

* `Skein.Curl.smul_loopBandParam_mem_diamond`: the rescaled bands stay in the open diamond
  `|x - lam c₀| + |y - lam c₁| < lam` of the horizontal plane through `lam • c`.
* `Skein.Curl.isStripOn_smul_loopBandParam`: a strip and a rescaled band which misses it are
  bands (or germs of bands) of the standard ball.
* `Skein.Curl.stripIsotopic_smul_loopBandParam`: if the core of the strip misses the diamond,
  the strip with the rounded square loop and the strip with the round loop are joined by a family
  of germs of bands.
* `Skein.Curl.smul_loopBandParam_one`, `Skein.Curl.image_smul_loopBandParam_zero`: the two ends
  of the family are the round loop `Skein.StripSurgery.roundLoop (lam • c) (lam * κ)` and a band
  sweeping out the rescaled rounded square band `Skein.loopBand l c`.
* `Skein.Curl.stripSet_smul_loopBandParam_one`, `Skein.Curl.stripSet_smul_loopBandParam_zero`:
  the subsets swept out by the strip with the loop at the two ends of the family.
* `Skein.Curl.isStripOn_smul_loopBandParam_of_diamond`,
  `Skein.Curl.stripIsotopic_smul_loopBandParam_of_diamond`,
  `Skein.Curl.disjoint_loopChart_of_diamond`: the same for a strip whose whole band misses the
  open diamond.
* `Skein.Curl.curlLoop`: the loops beside the strand of the `0`-smoothing of the curl on the grid
  of spacing `1 / 2`, with `Skein.Curl.isStripOn_curlLoop`, `Skein.Curl.stripIsotopic_curlLoop`,
  `Skein.Curl.disjoint_curlLoopChart`, `Skein.Curl.stripSet_curlLoop_one` and
  `Skein.Curl.stripSet_curlLoop_zero` for every strip which misses the open diamond
  `|x + 1/4| + |y + 1/4| < 1/2`.
-/

open Set
open scoped ContDiff
open Skein.StripSurgery

noncomputable section

namespace Skein.Curl

variable {l κ u lam : ℝ}

/-- The bands from the rounded square band to the round band have period `1`. -/
theorem loopBandParam_add_one (l κ u : ℝ) (c : EuclideanSpace ℝ (Fin 3)) (τ s : ℝ) :
    loopBandParam l κ u c (τ + 1, s) = loopBandParam l κ u c (τ, s) := by
  unfold loopBandParam
  rw [annulusParam_add_one]

/-- Each band from the rounded square band to the round band is smooth. -/
theorem contDiff_loopBandParam_apply (l κ u : ℝ) (c : EuclideanSpace ℝ (Fin 3)) :
    ContDiff ℝ ∞ (loopBandParam l κ u c) := by
  have hpair : ContDiff ℝ ∞ fun p : ℝ × ℝ => (u, p) := contDiff_const.prodMk contDiff_id
  have h := (contDiff_loopBandParam l κ c).comp hpair
  exact h

/-- The differential of a band from the rounded square band to the round band is injective on
the band. -/
theorem injective_fderiv_loopBandParam (hl : 0 < l) (hl' : l < 1 / 6) (hκ : 0 < κ)
    (hκ' : κ ≤ 1 / 3) (hu : u ∈ Icc (0 : ℝ) 1) (c : EuclideanSpace ℝ (Fin 3)) (τ : ℝ) {s : ℝ}
    (hs : |s| ≤ 1) : Function.Injective (fderiv ℝ (loopBandParam l κ u c) (τ, s)) :=
  (isBandFamilyMod_loopBandParam hl hl' hκ hκ' hu c).2.2.1 0 τ s hs

/-- Two parameters of a band from the rounded square band to the round band with the same image
have the same second coordinate, and first coordinates differing by an integer. -/
theorem loopBandParam_eq_imp (hl : 0 < l) (hl' : l < 1 / 6) (hκ : 0 < κ) (hκ' : κ ≤ 1 / 3)
    (hu : u ∈ Icc (0 : ℝ) 1) (c : EuclideanSpace ℝ (Fin 3)) {τ s τ' s' : ℝ} (hs : |s| ≤ 1)
    (hs' : |s'| ≤ 1) (h : loopBandParam l κ u c (τ, s) = loopBandParam l κ u c (τ', s')) :
    s = s' ∧ ∃ k : ℤ, τ' = τ + k := by
  have hmem : loopBandParam l κ u c (τ, s) - loopBandParam l κ u c (τ', s') ∈ checkerLattice := by
    rw [h, sub_self]
    exact checkerLattice.zero_mem
  exact ((isBandFamilyMod_loopBandParam hl hl' hκ hκ' hu c).2.2.2 0 0 τ s τ' s' hs hs' hmem).2

/-- The bands from the rounded square band to the round band stay in the open diamond of radius
`1` about `c` in the horizontal plane through `c`. -/
theorem loopBandParam_mem_diamond (hl : 0 < l) (hl' : l < 1 / 6) (hκ : 0 < κ) (hκ' : κ ≤ 1 / 3)
    (hu : u ∈ Icc (0 : ℝ) 1) (c : EuclideanSpace ℝ (Fin 3)) (τ : ℝ) {s : ℝ} (hs : |s| ≤ 1) :
    |loopBandParam l κ u c (τ, s) 0 - c 0| + |loopBandParam l κ u c (τ, s) 1 - c 1| < 1 ∧
      loopBandParam l κ u c (τ, s) 2 = c 2 := by
  have hr := annulusParam_sq_mem (p := (τ, s)) hs
  have b1 := abs_lt.1 (abs_loopMap_fst_lt hl hl' hκ hκ' hu hr.2)
  have b2 := abs_lt.1 (abs_loopMap_snd_lt hl hl' hκ hκ' hu hr.2)
  have e0 : loopBandParam l κ u c (τ, s) 0 - c 0 =
      ((loopMap l κ u (annulusParam (τ, s))).1 + (loopMap l κ u (annulusParam (τ, s))).2) / 2 := by
    simp [loopBandParam]
  have e1 : loopBandParam l κ u c (τ, s) 1 - c 1 =
      ((loopMap l κ u (annulusParam (τ, s))).2 - (loopMap l κ u (annulusParam (τ, s))).1) / 2 := by
    simp [loopBandParam]
  refine ⟨?_, by simp [loopBandParam]⟩
  rw [e0, e1]
  rcases abs_cases (((loopMap l κ u (annulusParam (τ, s))).1 +
      (loopMap l κ u (annulusParam (τ, s))).2) / 2) with h | h <;>
    rcases abs_cases (((loopMap l κ u (annulusParam (τ, s))).2 -
      (loopMap l κ u (annulusParam (τ, s))).1) / 2) with h' | h' <;>
    linarith [b1.1, b1.2, b2.1, b2.2]

/-- The rescaled bands stay in the open diamond of radius `lam` about `lam • c` in the
horizontal plane through `lam • c`. -/
theorem smul_loopBandParam_mem_diamond (hlam : 0 < lam) (hl : 0 < l) (hl' : l < 1 / 6)
    (hκ : 0 < κ) (hκ' : κ ≤ 1 / 3) (hu : u ∈ Icc (0 : ℝ) 1) (c : EuclideanSpace ℝ (Fin 3))
    (τ : ℝ) {s : ℝ} (hs : |s| ≤ 1) :
    |(lam • loopBandParam l κ u c (τ, s)) 0 - lam * c 0| +
        |(lam • loopBandParam l κ u c (τ, s)) 1 - lam * c 1| < lam ∧
      (lam • loopBandParam l κ u c (τ, s)) 2 = lam * c 2 := by
  obtain ⟨h1, h2⟩ := loopBandParam_mem_diamond hl hl' hκ hκ' hu c τ hs
  simp only [PiLp.smul_apply, smul_eq_mul]
  rw [h2, ← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_of_pos hlam, ← mul_add]
  exact ⟨by nlinarith, rfl⟩

/-- The differential of a rescaled band is injective on the band. -/
theorem injective_fderiv_smul_loopBandParam (hlam : lam ≠ 0) (hl : 0 < l) (hl' : l < 1 / 6)
    (hκ : 0 < κ) (hκ' : κ ≤ 1 / 3) (hu : u ∈ Icc (0 : ℝ) 1) (c : EuclideanSpace ℝ (Fin 3))
    (τ : ℝ) {s : ℝ} (hs : |s| ≤ 1) :
    Function.Injective (fderiv ℝ (fun q => lam • loopBandParam l κ u c q) (τ, s)) := by
  have hd : HasFDerivAt (fun q => lam • loopBandParam l κ u c q)
      (lam • fderiv ℝ (loopBandParam l κ u c) (τ, s)) (τ, s) :=
    (((contDiff_loopBandParam_apply l κ u c).differentiable (by simp)
      (τ, s)).hasFDerivAt).const_smul lam
  rw [hd.fderiv]
  intro v w hvw
  exact injective_fderiv_loopBandParam hl hl' hκ hκ' hu c τ hs (smul_right_injective _ hlam hvw)

/-- A strip without loops and a rescaled band from the rounded square band to the round band
which lies in the standard ball and misses the strip, at the parameters `|s| ≤ w` across them,
are bands of the standard ball at these parameters. -/
theorem isStripOn_smul_loopBandParam {w : ℝ} (hw : w ≤ 1)
    {Z : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hZ : IsStripOn w Z ℓ) (hlam : lam ≠ 0) (hl : 0 < l) (hl' : l < 1 / 6) (hκ : 0 < κ)
    (hκ' : κ ≤ 1 / 3) (hu : u ∈ Icc (0 : ℝ) 1) {c : EuclideanSpace ℝ (Fin 3)}
    (hball : ∀ τ s, |s| ≤ w → lam • loopBandParam l κ u c (τ, s) ∈ standardBall)
    (hne : ∀ τ s, ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s', |s| ≤ w → |s'| ≤ w →
      lam • loopBandParam l κ u c (τ, s) ≠ Z (t, s')) :
    IsStripOn w Z (fun _ : Fin 1 => fun q => lam • loopBandParam l κ u c q) :=
  hZ.loop ((contDiff_loopBandParam_apply l κ u c).const_smul lam)
    (fun τ s => congrArg (lam • ·) (loopBandParam_add_one l κ u c τ s)) hball
    (fun _ _ _ _ hs hs' h => loopBandParam_eq_imp hl hl' hκ hκ' hu c (hs.trans hw)
      (hs'.trans hw) (smul_right_injective _ hlam h))
    (fun τ _ hs => injective_fderiv_smul_loopBandParam hlam hl hl' hκ hκ' hu c τ (hs.trans hw))
    hne

/-- A strip whose core misses the open diamond of radius `lam` about `lam • c`, with the
rescaled rounded square band as a loop, is joined by a family of germs of bands to the same strip
with the rescaled round band as a loop. -/
theorem stripIsotopic_smul_loopBandParam {Z : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hZ : IsStripOn 0 Z ℓ) (hlam : 0 < lam)
    (hl : 0 < l) (hl' : l < 1 / 6) (hκ : 0 < κ) (hκ' : κ ≤ 1 / 3)
    {c : EuclideanSpace ℝ (Fin 3)}
    (hball : ∀ p : EuclideanSpace ℝ (Fin 3), |p 0 - lam * c 0| + |p 1 - lam * c 1| < lam →
      p 2 = lam * c 2 → p ∈ standardBall)
    (hmiss : ∀ t ∈ Icc (-3 : ℝ) 3, Z (t, 0) 2 = lam * c 2 →
      lam ≤ |Z (t, 0) 0 - lam * c 0| + |Z (t, 0) 1 - lam * c 1|) :
    StripIsotopic Z (fun _ : Fin 1 => fun q => lam • loopBandParam l κ 0 c q) Z
      (fun _ : Fin 1 => fun q => lam • loopBandParam l κ 1 c q) := by
  refine ⟨fun _ => Z, fun u _ q => lam • loopBandParam l κ u c q, hZ.contDiff.comp contDiff_snd,
    fun _ => hZ.flat, fun _ => (contDiff_loopBandParam l κ c).const_smul lam, fun u hu => ?_,
    rfl, rfl, rfl, rfl⟩
  have hd := fun τ : ℝ => smul_loopBandParam_mem_diamond hlam hl hl' hκ hκ' hu c τ
    (s := 0) (by norm_num)
  refine isStripOn_smul_loopBandParam zero_le_one hZ hlam.ne' hl hl' hκ hκ' hu
    (fun τ s hs => ?_) (fun τ s t ht s' hs hs' heq => ?_)
  · obtain rfl := abs_nonpos_iff.1 hs
    exact hball _ (hd τ).1 (hd τ).2
  · obtain rfl := abs_nonpos_iff.1 hs
    obtain rfl := abs_nonpos_iff.1 hs'
    have h1 := hmiss t ht (by rw [← heq]; exact (hd τ).2)
    rw [← heq] at h1
    exact absurd (hd τ).1 (not_lt.2 h1)

/-- The last rescaled band is the round loop of centre `lam • c` and scale `lam * κ`. -/
theorem smul_loopBandParam_one (lam l κ : ℝ) (c : EuclideanSpace ℝ (Fin 3)) (q : ℝ × ℝ) :
    lam • loopBandParam l κ 1 c q = roundLoop (lam • c) (lam * κ) q := by
  rw [loopBandParam_one, roundLoop_eq, smul_add, smul_smul]
  rfl

/-- A strip and the last rescaled band sweep out the strip together with the standard flat
annulus of a small cube. -/
theorem stripSet_smul_loopBandParam_one (Z : ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
    (ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (lam l κ : ℝ)
    (c : EuclideanSpace ℝ (Fin 3)) :
    stripSet Z (fun _ : Fin 1 => fun q => lam • loopBandParam l κ 1 c q) =
      stripSet Z ℓ ∪ loopChart (lam • c) (lam * κ) '' standardAnnulus := by
  rw [show (fun q => lam • loopBandParam l κ 1 c q) = roundLoop (lam • c) (lam * κ) from
    funext (smul_loopBandParam_one lam l κ c)]
  exact stripSet_roundLoop Z ℓ (lam • c) (lam * κ)

/-- The first rescaled band sweeps out the rescaled rounded square band. -/
theorem image_smul_loopBandParam_zero (lam : ℝ) (hl : 0 < l) (hl' : l < 1 / 6) (κ : ℝ)
    (c : EuclideanSpace ℝ (Fin 3)) :
    (fun q => lam • loopBandParam l κ 0 c q) '' {q : ℝ × ℝ | |q.2| ≤ 1} =
      (fun p : EuclideanSpace ℝ (Fin 3) => lam • p) '' loopBand l c := by
  rw [← bandSet_loopBandParam_zero hl hl' κ c]
  ext x
  constructor
  · rintro ⟨⟨τ, s⟩, hs, rfl⟩
    exact ⟨_, ⟨0, τ, s, hs, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨i, τ, s, hs, rfl⟩, rfl⟩
    fin_cases i
    exact ⟨(τ, s), hs, rfl⟩

/-- A strip and the first rescaled band sweep out the strip together with the rescaled rounded
square band. -/
theorem stripSet_smul_loopBandParam_zero (Z : ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
    (ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (lam : ℝ) (hl : 0 < l) (hl' : l < 1 / 6)
    (κ : ℝ) (c : EuclideanSpace ℝ (Fin 3)) :
    stripSet Z (fun _ : Fin 1 => fun q => lam • loopBandParam l κ 0 c q) =
      stripSet Z ℓ ∪ (fun p : EuclideanSpace ℝ (Fin 3) => lam • p) '' loopBand l c := by
  rw [stripSet_loop Z ℓ, image_smul_loopBandParam_zero lam hl hl' κ c]

/-! ### Strips which miss the diamond -/

/-- A strip without loops which misses the open diamond of radius `lam` about `lam • c`, and a
rescaled band from the rounded square band to the round band, are disjoint embedded bands of the
standard ball. -/
theorem isStripOn_smul_loopBandParam_of_diamond {Z : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hZ : IsStripOn 1 Z ℓ) (hlam : 0 < lam)
    (hl : 0 < l) (hl' : l < 1 / 6) (hκ : 0 < κ) (hκ' : κ ≤ 1 / 3) (hu : u ∈ Icc (0 : ℝ) 1)
    {c : EuclideanSpace ℝ (Fin 3)}
    (hball : ∀ p : EuclideanSpace ℝ (Fin 3), |p 0 - lam * c 0| + |p 1 - lam * c 1| < lam →
      p 2 = lam * c 2 → p ∈ standardBall)
    (hdia : ∀ p ∈ stripSet Z ℓ, lam ≤ |p 0 - lam * c 0| + |p 1 - lam * c 1|) :
    IsStripOn 1 Z (fun _ : Fin 1 => fun q => lam • loopBandParam l κ u c q) := by
  refine isStripOn_smul_loopBandParam le_rfl hZ hlam.ne' hl hl' hκ hκ' hu (fun τ s hs => ?_)
    (fun τ s t ht s' hs hs' heq => ?_)
  · obtain ⟨h1, h2⟩ := smul_loopBandParam_mem_diamond hlam hl hl' hκ hκ' hu c τ hs
    exact hball _ h1 h2
  · have h1 := (smul_loopBandParam_mem_diamond hlam hl hl' hκ hκ' hu c τ hs).1
    have h2 := hdia (Z (t, s')) (Or.inl (mem_image_of_mem _ ⟨ht, abs_le.1 hs'⟩))
    rw [← heq] at h2
    exact absurd h1 (not_lt.2 h2)

/-- A strip without loops which misses the open diamond of radius `lam` about `lam • c`, with the
rescaled rounded square band as a loop, is joined by a family of germs of bands to the same strip
with the rescaled round band as a loop. -/
theorem stripIsotopic_smul_loopBandParam_of_diamond {Z : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hZ : IsStripOn 1 Z ℓ) (hlam : 0 < lam)
    (hl : 0 < l) (hl' : l < 1 / 6) (hκ : 0 < κ) (hκ' : κ ≤ 1 / 3)
    {c : EuclideanSpace ℝ (Fin 3)}
    (hball : ∀ p : EuclideanSpace ℝ (Fin 3), |p 0 - lam * c 0| + |p 1 - lam * c 1| < lam →
      p 2 = lam * c 2 → p ∈ standardBall)
    (hdia : ∀ p ∈ stripSet Z ℓ, lam ≤ |p 0 - lam * c 0| + |p 1 - lam * c 1|) :
    StripIsotopic Z (fun _ : Fin 1 => fun q => lam • loopBandParam l κ 0 c q) Z
      (fun _ : Fin 1 => fun q => lam • loopBandParam l κ 1 c q) :=
  stripIsotopic_smul_loopBandParam (hZ.mono zero_le_one) hlam hl hl' hκ hκ' hball
    fun t ht _ => hdia (Z (t, 0))
      (Or.inl (mem_image_of_mem _ ⟨ht, ⟨by norm_num, by norm_num⟩⟩))

/-- The small cube of the round loop misses every strip which misses the open diamond of radius
`lam` about `lam • c`. -/
theorem disjoint_loopChart_of_diamond {Z : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hlam : 0 < lam) (hκ : 0 < κ)
    (hκ' : κ < 1 / 6) {c : EuclideanSpace ℝ (Fin 3)}
    (hdia : ∀ p ∈ stripSet Z ℓ, lam ≤ |p 0 - lam * c 0| + |p 1 - lam * c 1|) :
    Disjoint (loopChart (lam • c) (lam * κ) '' standardBall) (stripSet Z ℓ) := by
  rw [Set.disjoint_left]
  rintro _ ⟨q, hq, rfl⟩ hmem
  have h := hdia _ hmem
  have h0 := abs_loopChart_sub_le (lam • c) (mul_pos hlam hκ) hq 0
  have h1 := abs_loopChart_sub_le (lam • c) (mul_pos hlam hκ) hq 1
  simp only [PiLp.smul_apply, smul_eq_mul] at h0 h1
  have h2 : lam * κ < lam * (1 / 6) := mul_lt_mul_of_pos_left hκ' hlam
  linarith

/-! ### The loop of the `0`-smoothing of the curl -/

/-- The loops beside the strand of the `0`-smoothing of the curl on the grid of spacing `1 / 2`:
the bands from the rounded square band of scale `1 / 16` about the centre `(-1/2, -1/2)` of a
face of the grid (`u = 0`) to the round band of radius `3 / 16` (`u = 1`), in grid units, scaled
by `1 / 2`. -/
def curlLoop (u : ℝ) (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (1 / 2 : ℝ) • loopBandParam (1 / 16) (1 / 8) u !₂[-(1 / 2), -(1 / 2), 0] q

/-- The centre of the loops of the curl. -/
theorem half_smul_center : (1 / 2 : ℝ) • (!₂[-(1 / 2), -(1 / 2), 0] : EuclideanSpace ℝ (Fin 3)) =
    !₂[-(1 / 4), -(1 / 4), 0] := by
  ext k
  fin_cases k <;> simp <;> norm_num

/-- The diamond of the loops of the curl, in coordinates. -/
theorem curlLoop_diamond (p : EuclideanSpace ℝ (Fin 3)) :
    |p 0 - 1 / 2 * (!₂[-(1 / 2), -(1 / 2), 0] : EuclideanSpace ℝ (Fin 3)) 0| +
      |p 1 - 1 / 2 * (!₂[-(1 / 2), -(1 / 2), 0] : EuclideanSpace ℝ (Fin 3)) 1| =
        |p 0 + 1 / 4| + |p 1 + 1 / 4| := by
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  congr 2 <;> ring

/-- The open diamond of the loops of the curl lies in the standard ball. -/
theorem curlLoop_ball {p : EuclideanSpace ℝ (Fin 3)}
    (h1 : |p 0 - 1 / 2 * (!₂[-(1 / 2), -(1 / 2), 0] : EuclideanSpace ℝ (Fin 3)) 0| +
      |p 1 - 1 / 2 * (!₂[-(1 / 2), -(1 / 2), 0] : EuclideanSpace ℝ (Fin 3)) 1| < 1 / 2)
    (h2 : p 2 = 1 / 2 * (!₂[-(1 / 2), -(1 / 2), 0] : EuclideanSpace ℝ (Fin 3)) 2) :
    p ∈ standardBall := by
  rw [curlLoop_diamond] at h1
  have h2' : p 2 = 0 := by simpa using h2
  have a0 := abs_nonneg (p 0 + 1 / 4)
  have a1 := abs_nonneg (p 1 + 1 / 4)
  have b0 : |p 0 + 1 / 4| < 1 / 2 := by linarith
  have b1 : |p 1 + 1 / 4| < 1 / 2 := by linarith
  rw [abs_lt] at b0 b1
  intro k
  fin_cases k
  · show |p 0| ≤ 3
    exact abs_le.2 ⟨by linarith [b0.1], by linarith [b0.2]⟩
  · show |p 1| ≤ 3
    exact abs_le.2 ⟨by linarith [b1.1], by linarith [b1.2]⟩
  · show |p 2| ≤ 3
    rw [h2']
    norm_num

variable {Z : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}

/-- A strip which misses the open diamond of the loops of the curl and a loop of the curl are
disjoint embedded bands of the standard ball. -/
theorem isStripOn_curlLoop (hZ : IsStripOn 1 Z ℓ)
    (hdia : ∀ p ∈ stripSet Z ℓ, 1 / 2 ≤ |p 0 + 1 / 4| + |p 1 + 1 / 4|) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) : IsStripOn 1 Z (fun _ : Fin 1 => curlLoop u) :=
  isStripOn_smul_loopBandParam_of_diamond hZ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hu (fun _ => curlLoop_ball)
    (fun p hp => by rw [curlLoop_diamond]; exact hdia p hp)

/-- Beside a strip which misses the open diamond of the loops of the curl, the rounded square
loop is joined to the round loop by a family of germs of bands. -/
theorem stripIsotopic_curlLoop (hZ : IsStripOn 1 Z ℓ)
    (hdia : ∀ p ∈ stripSet Z ℓ, 1 / 2 ≤ |p 0 + 1 / 4| + |p 1 + 1 / 4|) :
    StripIsotopic Z (fun _ : Fin 1 => curlLoop 0) Z (fun _ : Fin 1 => curlLoop 1) :=
  stripIsotopic_smul_loopBandParam_of_diamond hZ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (fun _ => curlLoop_ball)
    (fun p hp => by rw [curlLoop_diamond]; exact hdia p hp)

/-- The small cube of the round loop of the curl is an oriented coordinate ball. -/
theorem isOrientedBall_curlLoopChart :
    IsOrientedBall (Manifold.Orientation.euclidean 3)
      (loopChart !₂[-(1 / 4), -(1 / 4), 0] (1 / 16)) :=
  isOrientedBall_loopChart _ (by norm_num)

/-- The small cube of the round loop of the curl lies in the standard ball. -/
theorem curlLoopChart_image_subset :
    loopChart !₂[-(1 / 4), -(1 / 4), 0] (1 / 16) '' standardBall ⊆ standardBall :=
  loopChart_image_subset (by norm_num) (by norm_num [abs_of_pos]) (by norm_num [abs_of_pos])
    (by simp; norm_num)

/-- The small cube of the round loop of the curl misses every strip which misses the open
diamond of the loops of the curl. -/
theorem disjoint_curlLoopChart
    (hdia : ∀ p ∈ stripSet Z ℓ, 1 / 2 ≤ |p 0 + 1 / 4| + |p 1 + 1 / 4|) :
    Disjoint (loopChart !₂[-(1 / 4), -(1 / 4), 0] (1 / 16) '' standardBall) (stripSet Z ℓ) := by
  have h := disjoint_loopChart_of_diamond (lam := 1 / 2) (κ := 1 / 8) (Z := Z) (ℓ := ℓ)
    (c := !₂[-(1 / 2), -(1 / 2), 0]) (by norm_num) (by norm_num) (by norm_num)
    (fun p hp => by rw [curlLoop_diamond]; exact hdia p hp)
  rwa [half_smul_center, show (1 / 2 : ℝ) * (1 / 8) = 1 / 16 by norm_num] at h

/-- A strip and the round loop of the curl sweep out the strip together with the standard flat
annulus of the small cube. -/
theorem stripSet_curlLoop_one (Z : ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
    (ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) :
    stripSet Z (fun _ : Fin 1 => curlLoop 1) =
      stripSet Z ℓ ∪ loopChart !₂[-(1 / 4), -(1 / 4), 0] (1 / 16) '' standardAnnulus := by
  have h := stripSet_smul_loopBandParam_one Z ℓ (1 / 2) (1 / 16) (1 / 8)
    !₂[-(1 / 2), -(1 / 2), 0]
  rwa [half_smul_center, show (1 / 2 : ℝ) * (1 / 8) = 1 / 16 by norm_num] at h

/-- A strip and the rounded square loop of the curl sweep out the strip together with the
rounded square band, scaled by `1 / 2`. -/
theorem stripSet_curlLoop_zero (Z : ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
    (ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) :
    stripSet Z (fun _ : Fin 1 => curlLoop 0) =
      stripSet Z ℓ ∪ (fun p : EuclideanSpace ℝ (Fin 3) => (1 / 2 : ℝ) • p) ''
        loopBand (1 / 16) !₂[-(1 / 2), -(1 / 2), 0] :=
  stripSet_smul_loopBandParam_zero Z ℓ (1 / 2) (by norm_num) (by norm_num) (1 / 8) _

end Skein.Curl
