/-
The picture chart of an affine ball of the thickened strip.
-/
import Canon.Lemmas.Skein.BigonPicture
import Canon.Lemmas.Skein.BigonRules.BoxChart

/-!
# The picture chart of an affine ball

For a ball `φ` of the thickened strip which is affine on the standard cube
(`Skein.Bigon.IsAffineBall`), the chart `Skein.Bigon.boxChart φ` of the box is, on the cube, a
product of three maps of the line in the coordinates `Skein.Bigon.boxRot` of the cube turned by
`45` degrees: a picture chart in the sense of `Skein.Bigon.pictureChart`.  A framed tangle of
the box which is known inside the image of the cube in terms of `boxChart φ` is then known over
the square of half side `5/2` of this picture chart.

## Main definitions

* `Skein.Bigon.boxRot`: the coordinates `(ξ, θ, ζ)` of a picture chart in terms of the
  coordinates of the cube.
* `Skein.Bigon.affF`, `Skein.Bigon.affG`: the first two functions of the picture chart of an
  affine ball.
* `Skein.Bigon.IsExactPictureOn f g Z₀ κ l P B`: over the square of half side `5/2` of the
  chart, the framed set of `B` is exactly the set of the points of the curves `P` with the
  vectors `l ∂/∂θ`.

## Main results

* `Skein.Bigon.boxChart_eq_pictureChart`, `Skein.Bigon.isPictureChart_affine`: the chart of the
  box of an affine ball is, on the cube, a picture chart of the box of width `1` and height `1`.
* `Skein.Bigon.isExactPictureOn_of_affine`: an exact description inside the image of the cube,
  with a free column, is an exact picture over the square of the chart.
* `Skein.Bigon.eqOff_of_affine`: framed tangles which agree outside the image of the cube, and
  whose curves inside it agree off a square, are the same framed set off the column over that
  square.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

namespace Bigon

/-! ### The vocabulary -/

/-- The coordinates `(ξ, θ, ζ)` of a picture chart in terms of the coordinates of the cube:
`ξ = q₁ - q₀` across, `θ = q₂` the depth, `ζ = q₀ + q₁` along the box. -/
def boxRot (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (x.2.1 - x.1, x.2.2, x.1 + x.2.1)

/-- The first function of the picture chart of an affine ball. -/
def affF (y₀ ρ ξ : ℝ) : ℝ :=
  boxSigmoid (y₀ + ρ * ξ)

/-- The second function of the picture chart of an affine ball. -/
def affG (h₀ ρ θ : ℝ) : ℝ :=
  -boxTanh (h₀ + ρ * θ)

/-- Over the square of half side `5/2` of the chart the framed set of `B` is EXACTLY the set of
the points of the curves `P` with the vectors `(0, l g'(θ), 0)` (towards the viewer for `l > 0`,
the image of `l ∂/∂θ`). -/
def IsExactPictureOn (f g : ℝ → ℝ) (Z₀ κ l : ℝ) (P : Set (ℝ × ℝ × ℝ)) {a c : ℕ}
    (B : FramedTangleB a c) : Prop :=
  ∀ q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), q.1 ∈ pictureColumn f Z₀ κ (5 / 2) →
    (q ∈ B.framing ↔ ∃ x ∈ P, |x.1| ≤ 5 / 2 ∧ |x.2.2| ≤ 5 / 2 ∧
      q = (pictureChart f g Z₀ κ x, ((0 : ℝ), l * deriv g x.2.1, (0 : ℝ))))

/-! ### The two functions of the chart -/

/-- The first function of the picture chart of an affine ball is smooth. -/
theorem contDiff_affF (y₀ ρ : ℝ) : ContDiff ℝ ∞ (affF y₀ ρ) :=
  contDiff_boxSigmoid.comp (contDiff_const.add (contDiff_const.mul contDiff_id))

/-- The second function of the picture chart of an affine ball is smooth. -/
theorem contDiff_affG (h₀ ρ : ℝ) : ContDiff ℝ ∞ (affG h₀ ρ) :=
  (contDiff_boxTanh.comp (contDiff_const.add (contDiff_const.mul contDiff_id))).neg

/-- The derivative of the first function of the picture chart of an affine ball. -/
theorem hasDerivAt_affF (y₀ ρ ξ : ℝ) :
    HasDerivAt (affF y₀ ρ) (deriv boxSigmoid (y₀ + ρ * ξ) * ρ) ξ := by
  have h1 : HasDerivAt (fun t : ℝ => y₀ + ρ * t) ρ ξ := by
    simpa using ((hasDerivAt_id ξ).const_mul ρ).const_add y₀
  exact ((contDiff_boxSigmoid.differentiable (by simp)) (y₀ + ρ * ξ)).hasDerivAt.comp ξ h1

/-- The derivative of the second function of the picture chart of an affine ball. -/
theorem hasDerivAt_affG (h₀ ρ θ : ℝ) :
    HasDerivAt (affG h₀ ρ) (-(deriv boxTanh (h₀ + ρ * θ) * ρ)) θ := by
  have h1 : HasDerivAt (fun t : ℝ => h₀ + ρ * t) ρ θ := by
    simpa using ((hasDerivAt_id θ).const_mul ρ).const_add h₀
  exact (((contDiff_boxTanh.differentiable (by simp)) (h₀ + ρ * θ)).hasDerivAt.comp θ h1).neg

/-- The first function of the picture chart of an affine ball is increasing. -/
theorem deriv_affF_pos (y₀ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (ξ : ℝ) : 0 < deriv (affF y₀ ρ) ξ := by
  rw [(hasDerivAt_affF y₀ ρ ξ).deriv]
  exact mul_pos (deriv_boxSigmoid_pos _) hρ

/-- The second function of the picture chart of an affine ball is decreasing. -/
theorem deriv_affG_neg (h₀ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (θ : ℝ) : deriv (affG h₀ ρ) θ < 0 := by
  rw [(hasDerivAt_affG h₀ ρ θ).deriv]
  exact neg_neg_of_pos (mul_pos (deriv_boxTanh_pos _) hρ)

/-- The first function of the picture chart of an affine ball is injective. -/
theorem affF_injective (y₀ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) : Function.Injective (affF y₀ ρ) := by
  intro s t h
  have h1 : y₀ + ρ * s = y₀ + ρ * t := strictMono_boxSigmoid.injective h
  exact mul_left_cancel₀ hρ.ne' (add_left_cancel h1)

/-! ### The chart of the box of an affine ball -/

variable {x₀ y₀ h₀ ρ : ℝ} {φ : EuclideanSpace ℝ (Fin 3) → (Icc (0 : ℝ) 1 × ℝ) × ℝ}

/-- The points `x₀ + ρ ζ`, `|ζ| ≤ 3`, are first coordinates of points of an affine ball. -/
theorem IsAffineBall.exists_mem_standardBall (haff : IsAffineBall x₀ y₀ h₀ ρ φ) {ζ : ℝ}
    (hζ : |ζ| ≤ 3) : ∃ u ∈ standardBall, ((φ u).1.1 : ℝ) = x₀ + ρ * ζ := by
  have hu : ∀ k, |(!₂[ζ / 2, ζ / 2, 0] : EuclideanSpace ℝ (Fin 3)) k| ≤ 3 := by
    intro k
    have h2 : |ζ / 2| ≤ 3 := by
      rw [abs_div, abs_two]
      linarith [abs_nonneg ζ]
    fin_cases k
    · exact h2
    · exact h2
    · simp
  refine ⟨!₂[ζ / 2, ζ / 2, 0], hu, ?_⟩
  rw [(haff.2 _ hu).1]
  simp

/-- On the cube, the chart of the box of an affine ball is a picture chart in the
coordinates `boxRot`. -/
theorem boxChart_eq_pictureChart (haff : IsAffineBall x₀ y₀ h₀ ρ φ) {x : ℝ × ℝ × ℝ}
    (hx : x ∈ FramedTangleB.pictureCube) :
    boxChart φ x = pictureChart (affF y₀ ρ) (affG h₀ ρ) ((x₀ + 1) / 3) (ρ / 3) (boxRot x) := by
  obtain ⟨h1, h2, h3⟩ := haff.2 !₂[x.1, x.2.1, x.2.2] (mem_standardBall_of_mem_pictureCube hx)
  rw [boxChart_eq]
  simp only [boxStdPoint, squeezeMap, squeeze, coords, pictureChart, affF, affG, boxRot]
  rw [h1, h2, h3]
  simp
  ring

/-- The picture chart of an affine ball is a picture chart of the box of width `1`
and height `1`.  (The points `φ q`, `q` in the cube, are points of the strip: `0 ≤ x₀ + ρ ζ ≤ 1`
for `|ζ| ≤ 6`.) -/
theorem isPictureChart_affine (haff : IsAffineBall x₀ y₀ h₀ ρ φ) :
    IsPictureChart 1 1 (affF y₀ ρ) (affG h₀ ρ) ((x₀ + 1) / 3) (ρ / 3) := by
  have hρ := haff.1
  refine ⟨contDiff_affF y₀ ρ, contDiff_affG h₀ ρ, deriv_affF_pos y₀ hρ, deriv_affG_neg h₀ hρ,
    by positivity, fun q _ h3 => ?_⟩
  obtain ⟨u, -, hu⟩ := haff.exists_mem_standardBall h3
  have h01 := (φ u).1.1.2
  rw [hu] at h01
  have ht := abs_lt.1 (abs_boxTanh_lt_one (h₀ + ρ * q.2.1))
  refine ⟨(boxSigmoid_mem_Ioo _).1, (boxSigmoid_mem_Ioo _).2, ?_, ?_, ?_, ?_⟩
  · show -1 < -boxTanh (h₀ + ρ * q.2.1)
    linarith [ht.2]
  · show -boxTanh (h₀ + ρ * q.2.1) < 1
    linarith [ht.1]
  · show 0 < (x₀ + 1) / 3 + ρ / 3 * q.2.2
    linarith [h01.1]
  · show (x₀ + 1) / 3 + ρ / 3 * q.2.2 < 1
    linarith [h01.2]

/-- The cube of the pictures is a product of three segments: it has the unique
differentiability property. -/
theorem uniqueDiffOn_pictureCube : UniqueDiffOn ℝ FramedTangleB.pictureCube := by
  have h : FramedTangleB.pictureCube =
      Icc (-3 : ℝ) 3 ×ˢ (Icc (-3 : ℝ) 3 ×ˢ Icc (-3 : ℝ) 3) := by
    ext p
    simp only [FramedTangleB.pictureCube, mem_ofPred_eq, mem_prod, mem_Icc, abs_le]
  rw [h]
  have hI : UniqueDiffOn ℝ (Icc (-3 : ℝ) 3) := uniqueDiffOn_Icc (by norm_num)
  exact hI.prod (hI.prod hI)

/-- On the cube, the derivative of the chart of the box of an affine ball in the third direction
of the cube is the derivative of the picture chart in the direction of the depth.  (The two
maps agree on the cube, which has the unique differentiability property.) -/
theorem fderiv_boxChart_affine (hφ : IsOrientedBall (thickenedOrientation orientation) φ)
    (haff : IsAffineBall x₀ y₀ h₀ ρ φ) {x : ℝ × ℝ × ℝ} (hx : x ∈ FramedTangleB.pictureCube) :
    fderiv ℝ (boxChart φ) x (0, 0, 1) = (0, deriv (affG h₀ ρ) x.2.2, 0) := by
  have h1 : HasFDerivAt (fun y : ℝ × ℝ × ℝ => y.1) (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) x :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt
  have h2 : HasFDerivAt (fun y : ℝ × ℝ × ℝ => y.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) x :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
  have h3 : HasFDerivAt (fun y : ℝ × ℝ × ℝ => y.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) x :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
  have hf := (hasDerivAt_affF y₀ ρ (x.2.1 - x.1)).comp_hasFDerivAt x (h2.sub h1)
  have hg := (hasDerivAt_affG h₀ ρ x.2.2).comp_hasFDerivAt x h3
  have hz := ((h1.add h2).const_mul (ρ / 3)).const_add ((x₀ + 1) / 3)
  have hΨ : HasFDerivAt (fun y : ℝ × ℝ × ℝ =>
      pictureChart (affF y₀ ρ) (affG h₀ ρ) ((x₀ + 1) / 3) (ρ / 3) (boxRot y)) _ x :=
    hf.prodMk (hg.prodMk hz)
  have hd : DifferentiableAt ℝ (boxChart φ) x :=
    ((contDiff_boxChart hφ.1).differentiable (by simp)) x
  have hu := uniqueDiffOn_pictureCube x hx
  rw [← hd.fderivWithin hu, fderivWithin_congr (fun y hy => boxChart_eq_pictureChart haff hy)
    (boxChart_eq_pictureChart haff hx), hΨ.differentiableAt.fderivWithin hu, hΨ.fderiv,
    (hasDerivAt_affG h₀ ρ x.2.2).deriv]
  simp

/-- **The exact picture.**  A framed tangle of the box which is, inside the image of the cube
of an affine ball, exactly the curves `P` with the vectors `l • fderiv (boxChart φ) x e₃`, and
whose framed points in the middle zone come from a set `T` of the strip with a free column, is
exactly the picture `boxRot '' P` over the square of half side `5/2` of the picture chart.
(A framed point over the square is in the middle zone since `ξ ≤ x₀ + ρ ζ ≤ 1 - ξ` for
`|ζ| ≤ 5/2`; it is `boxMap (collarPt p)` with `p ∈ T` over the square of the strip, so `p` is in
the ball.) -/
theorem isExactPictureOn_of_affine (hφ : IsOrientedBall (thickenedOrientation orientation) φ)
    (haff : IsAffineBall x₀ y₀ h₀ ρ φ) {ξ : ℝ}
    (hball : ∀ p ∈ φ '' standardBall, ξ ≤ (p.1.1 : ℝ) ∧ (p.1.1 : ℝ) ≤ 1 - ξ)
    {P : Set (ℝ × ℝ × ℝ)} (hP : ∀ x ∈ P, |x.2.2| ≤ 3) {l : ℝ} {a c : ℕ} {B : FramedTangleB a c}
    {T : Set ((Icc (0 : ℝ) 1 × ℝ) × ℝ)}
    (hpic : ∀ q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), q.1 ∈ boxChart φ '' FramedTangleB.pictureCube →
      (q ∈ B.framing ↔ ∃ x ∈ P ∩ FramedTangleB.pictureCube,
        q = (boxChart φ x, l • fderiv ℝ (boxChart φ) x (0, 0, 1))))
    (hcore : ∀ q ∈ B.framing, 1 / 3 + ξ / 3 ≤ q.1.2.2 → q.1.2.2 ≤ 2 / 3 - ξ / 3 →
      ∃ p ∈ T, q.1 = boxMap (collarPt p))
    (hfree : ∀ p ∈ T, |(p.1.1 : ℝ) - x₀| ≤ 5 / 2 * ρ → |p.1.2 - y₀| ≤ 5 / 2 * ρ →
      p ∈ φ '' standardBall) :
    IsExactPictureOn (affF y₀ ρ) (affG h₀ ρ) ((x₀ + 1) / 3) (ρ / 3) l (boxRot '' P) B := by
  have hρ := haff.1
  rintro q ⟨ξ', ζ, hξ', hζ, hq1, hq3⟩
  constructor
  · intro hq
    obtain ⟨u, hu, hu1⟩ := haff.exists_mem_standardBall (le_trans hζ (by norm_num))
    have hb := hball _ ⟨u, hu, rfl⟩
    rw [hu1] at hb
    obtain ⟨p, hpT, hp⟩ := hcore q hq (by rw [hq3]; linarith [hb.1]) (by rw [hq3]; linarith [hb.2])
    have hp1 : q.1.1 = boxSigmoid p.1.2 := by
      rw [hp, ← boxStd_collarPt]
      rfl
    have hp3 : q.1.2.2 = ((p.1.1 : ℝ) + 1) / 3 := by
      rw [hp, ← boxStd_collarPt]
      exact coords_collarPt_fst p
    have hy : p.1.2 = y₀ + ρ * ξ' := strictMono_boxSigmoid.injective (hp1.symm.trans hq1)
    have hx : (p.1.1 : ℝ) = x₀ + ρ * ζ := by linarith
    have hpb : p ∈ φ '' standardBall := by
      refine hfree p hpT ?_ ?_
      · rw [hx, add_sub_cancel_left, abs_mul, abs_of_pos hρ]
        nlinarith
      · rw [hy, add_sub_cancel_left, abs_mul, abs_of_pos hρ]
        nlinarith
    have hqc : q.1 ∈ boxChart φ '' FramedTangleB.pictureCube := by
      rw [image_boxChart_pictureCube]
      exact ⟨_, ⟨p, hpb, rfl⟩, hp.symm⟩
    obtain ⟨x, ⟨hxP, hxc⟩, hqx⟩ := (hpic q hqc).1 hq
    have hchart := boxChart_eq_pictureChart haff hxc
    have hq' : q.1 = pictureChart (affF y₀ ρ) (affG h₀ ρ) ((x₀ + 1) / 3) (ρ / 3) (boxRot x) := by
      rw [hqx, hchart]
    have e1 : (boxRot x).1 = ξ' := by
      refine affF_injective y₀ hρ ?_
      rw [← hq1, hq']
      rfl
    have e3 : (boxRot x).2.2 = ζ := by
      have h : (x₀ + 1) / 3 + ρ / 3 * (boxRot x).2.2 = (x₀ + 1) / 3 + ρ / 3 * ζ := by
        rw [← hq3, hq']
        rfl
      exact mul_left_cancel₀ (by positivity : ρ / 3 ≠ 0) (add_left_cancel h)
    refine ⟨boxRot x, ⟨x, hxP, rfl⟩, by rw [e1]; exact hξ', by rw [e3]; exact hζ, ?_⟩
    rw [hqx, hchart, fderiv_boxChart_affine hφ haff hxc]
    simp [boxRot]
  · rintro ⟨_, ⟨x, hxP, rfl⟩, h1, h3, rfl⟩
    have h1' : |x.2.1 - x.1| ≤ 5 / 2 := h1
    have h3' : |x.1 + x.2.1| ≤ 5 / 2 := h3
    rw [abs_le] at h1' h3'
    have hxc : x ∈ FramedTangleB.pictureCube :=
      ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩, hP x hxP⟩
    have hchart := boxChart_eq_pictureChart haff hxc
    refine (hpic _ ⟨x, hxc, hchart⟩).2 ⟨x, ⟨hxP, hxc⟩, ?_⟩
    rw [hchart, fderiv_boxChart_affine hφ haff hxc]
    simp [boxRot]

/-- **The same off the small column.**  Two framed tangles of the box of width and height `1`
which are the same framed set outside the image of the cube of an affine ball, and inside it
exactly the curves `P`, `P'` with the same vectors, are the same framed set off the column over
the square of half side `r` of the picture chart if `P` and `P'` agree off this square. -/
theorem eqOff_of_affine (haff : IsAffineBall x₀ y₀ h₀ ρ φ) {P P' : Set (ℝ × ℝ × ℝ)} {l r : ℝ}
    {a c a' c' : ℕ} {B : FramedTangleB a c} {B' : FramedTangleB a' c'}
    (hw : B.width = B'.width) (hh : B.height = B'.height)
    (hpic : ∀ q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), q.1 ∈ boxChart φ '' FramedTangleB.pictureCube →
      (q ∈ B.framing ↔ ∃ x ∈ P ∩ FramedTangleB.pictureCube,
        q = (boxChart φ x, l • fderiv ℝ (boxChart φ) x (0, 0, 1))))
    (hpic' : ∀ q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), q.1 ∈ boxChart φ '' FramedTangleB.pictureCube →
      (q ∈ B'.framing ↔ ∃ x ∈ P' ∩ FramedTangleB.pictureCube,
        q = (boxChart φ x, l • fderiv ℝ (boxChart φ) x (0, 0, 1))))
    (hout : ∀ q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), q.1 ∉ boxChart φ '' FramedTangleB.pictureCube →
      (q ∈ B.framing ↔ q ∈ B'.framing))
    (hPP' : ∀ x ∈ FramedTangleB.pictureCube, ¬ (|x.2.1 - x.1| ≤ r ∧ |x.1 + x.2.1| ≤ r) →
      (x ∈ P ↔ x ∈ P')) :
    EqOff B B' (pictureColumn (affF y₀ ρ) ((x₀ + 1) / 3) (ρ / 3) r) := by
  refine ⟨hw, hh, fun q hq => ?_⟩
  by_cases hqc : q.1 ∈ boxChart φ '' FramedTangleB.pictureCube
  · have key : ∀ x ∈ FramedTangleB.pictureCube, q.1 = boxChart φ x → (x ∈ P ↔ x ∈ P') := by
      intro x hxc hqx
      refine hPP' x hxc fun h => hq ⟨x.2.1 - x.1, x.1 + x.2.1, h.1, h.2, ?_, ?_⟩
      · rw [hqx, boxChart_eq_pictureChart haff hxc]
        rfl
      · rw [hqx, boxChart_eq_pictureChart haff hxc]
        rfl
    rw [hpic q hqc, hpic' q hqc]
    constructor
    · rintro ⟨x, ⟨hxP, hxc⟩, hqx⟩
      exact ⟨x, ⟨(key x hxc (congrArg Prod.fst hqx)).1 hxP, hxc⟩, hqx⟩
    · rintro ⟨x, ⟨hxP, hxc⟩, hqx⟩
      exact ⟨x, ⟨(key x hxc (congrArg Prod.fst hqx)).2 hxP, hxc⟩, hqx⟩
  · exact hout q hqc

end Bigon

end Skein
