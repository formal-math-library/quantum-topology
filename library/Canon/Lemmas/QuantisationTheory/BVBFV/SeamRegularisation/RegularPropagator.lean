/-
The regularised propagators of a glued manifold.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.SeamGerm
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.RegularFamily
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.TimeIntegral

/-!
# The regularised propagators

Near the diagonal of a seam a joined propagator is the mean of the charge less the mean of the
image charge, up to a form regular along the seam.  The regularised propagator of a width keeps
the charge, regularises the heights of the image, squashes the rest with its base form at the
corner and adds the integrals of the differentials of charge and image along the squashing, so
that its differential is squashed as a whole.  Near the diagonal away from the seam the singular
summand is a given form.

## Main definitions

* `QuantisationTheory.BVBFV.SeamRegularisation.chargePart`: the summand singular on the diagonal.
* `QuantisationTheory.BVBFV.SeamRegularisation.imagePart`: the regularised image.
* `QuantisationTheory.BVBFV.SeamRegularisation.imageLimit`: the image off the seam.
* `QuantisationTheory.BVBFV.SeamRegularisation.imageHeightForm`: the image at any two heights.
* `QuantisationTheory.BVBFV.SeamRegularisation.squashShift`, `imageShift`: the integrals along the
  squashing.
* `QuantisationTheory.BVBFV.SeamRegularisation.regularPropagator`: the sum with the rest.

## Main results

* `QuantisationTheory.BVBFV.SeamRegularisation.eventually_imagePart_eq_imageLimit`
* `QuantisationTheory.BVBFV.SeamRegularisation.imageShift_eq_zero`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology
open BVBFV
open FieldTheoryResults.BVBFV (angularPullback transposeForm transposeForm_apply)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.SeamRegularisation

section Shift

variable {k q : ℕ} {S : Type*} {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (k + 1)) M]

open scoped Classical in
/-- The squashing reached along the straight segment of heights at the time `s`. -/
def squashPath (V : Set M) (B : S × ℝ → M) (p : M → S) (t : M → ℝ) (ε : ℝ) (z : M × ℝ) : M :=
  if z.1 ∈ V then
    B (p z.1, t z.1 + (signedSquash ε (t z.1) - t z.1) * Real.smoothTransition z.2)
  else z.1

/-- The squashing of both points along the segments of heights. -/
def squashPairPath (V : Set M) (B : S × ℝ → M) (p : M → S) (t : M → ℝ) (ε : ℝ)
    (z : (M × M) × ℝ) : M × M :=
  (squashPath V B p t ε (z.1.1, z.2), squashPath V B p t ε (z.1.2, z.2))

/-- **The integral of a form along the squashing.** -/
def squashShift (V : Set M) (B : S × ℝ → M) (p : M → S) (t : M → ℝ)
    (T : (x : M × M) → TangentSpace ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) x [⋀^Fin (q + 1)]→L[ℝ] ℝ)
    (ε : ℝ) :
    (x : M × M) → TangentSpace ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) x [⋀^Fin q]→L[ℝ] ℝ :=
  Manifold.timeIntegral (Manifold.pullback (((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))).prod 𝓘(ℝ))
    ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) (squashPairPath V B p t ε) T) 0 1

/-- The height along the segment from the regularised absolute height to the squashed one. -/
def imageHeightPath (t : M → ℝ) (ε : ℝ) (z : M × ℝ) : ℝ :=
  profile ε (t z.1) + (squashHeight ε (t z.1) 0 + squashHeight ε (-t z.1) 0 - profile ε (t z.1)) *
    Real.smoothTransition z.2

/-- The squashing of both points with the heights of their images. -/
def imagePairPath (V : Set M) (B : S × ℝ → M) (p : M → S) (t : M → ℝ) (ε : ℝ)
    (z : (M × M) × ℝ) : (M × M) × (ℝ × ℝ) :=
  (squashPairPath V B p t ε z,
    (imageHeightPath t ε (z.1.1, z.2), imageHeightPath t ε (z.1.2, z.2)))

/-- **The integral of a form of pairs and two heights along the squashing.** -/
def imageShift (V : Set M) (B : S × ℝ → M) (p : M → S) (t : M → ℝ)
    (G : (x : (M × M) × (ℝ × ℝ)) →
      TangentSpace (((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))).prod 𝓘(ℝ, ℝ × ℝ)) x
        [⋀^Fin (q + 1)]→L[ℝ] ℝ)
    (ε : ℝ) :
    (x : M × M) → TangentSpace ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) x [⋀^Fin q]→L[ℝ] ℝ :=
  Manifold.timeIntegral (Manifold.pullback (((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))).prod 𝓘(ℝ))
    (((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))).prod 𝓘(ℝ, ℝ × ℝ)) (imagePairPath V B p t ε) G) 0 1

omit [TopologicalSpace M] in
/-- Beyond one width from the seam the squashing is the identity at all times. -/
theorem squashPath_of_le_abs {V : Set M} {B : S × ℝ → M} {p : M → S} {t : M → ℝ} {δ ε : ℝ}
    (hinv : ∀ x ∈ V, |t x| < δ ∧ B (p x, t x) = x) (hε : 0 < ε) {y : M} (hy : ε ≤ |t y|) (s : ℝ) :
    squashPath V B p t ε (y, s) = y := by
  unfold squashPath
  split_ifs with hV
  · rw [signedSquash_of_le_abs hε hy, sub_self, zero_mul, add_zero]
    exact (hinv y hV).2
  · rfl

omit [TopologicalSpace M] in
/-- Beyond one width from the seam the height of the image is the absolute height at all times. -/
theorem imageHeightPath_of_le_abs {t : M → ℝ} {ε : ℝ} (hε : 0 < ε) {y : M} (hy : ε ≤ |t y|)
    (s : ℝ) : imageHeightPath t ε (y, s) = |t y| := by
  have h : squashHeight ε (t y) 0 + squashHeight ε (-t y) 0 = |t y| := by
    rcases le_total 0 (t y) with h0 | h0
    · rw [abs_of_nonneg h0] at hy ⊢
      rw [squashHeight_of_nonpos hε (neg_nonpos.2 h0), squashHeight_of_width_le hε hy, add_zero]
    · rw [abs_of_nonpos h0] at hy ⊢
      rw [squashHeight_of_nonpos hε h0, squashHeight_of_width_le hε hy, zero_add]
  rw [imageHeightPath, h, profile_of_le_abs hε hy, sub_self, zero_mul, add_zero]

variable {V : Set M} {B : S × ℝ → M} {p : M → S} {t : M → ℝ} {δ ε : ℝ}
  (hinv : ∀ x ∈ V, |t x| < δ ∧ B (p x, t x) = x) (ht : Continuous t) (hε : 0 < ε) {x : M × M}
  (h₁ : ε < |t x.1|) (h₂ : ε < |t x.2|)

include ht h₁ h₂ in
/-- Near a pair beyond one width from the seam both heights exceed it at all times. -/
theorem eventually_lt_abs_heights (s : ℝ) :
    ∀ᶠ z in 𝓝 (x, s), ε < |t z.1.1| ∧ ε < |t z.1.2| :=
  (((ht.comp (continuous_fst.comp continuous_fst)).abs.continuousAt
      (x := (x, s))).eventually (lt_mem_nhds h₁)).and
    (((ht.comp (continuous_snd.comp continuous_fst)).abs.continuousAt
      (x := (x, s))).eventually (lt_mem_nhds h₂))

include hinv ht hε h₁ h₂ in
/-- **Nor are the heights of the images.** -/
theorem imageShift_eq_zero
    (G : (x : (M × M) × (ℝ × ℝ)) →
      TangentSpace (((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))).prod 𝓘(ℝ, ℝ × ℝ)) x
        [⋀^Fin (q + 1)]→L[ℝ] ℝ) :
    imageShift V B p t G ε x = 0 := by
  refine timeIntegral_eq_zero_of_insertion fun s _ => ContinuousAlternatingMap.ext fun v => ?_
  rw [Manifold.timeInsertion_apply]
  refine (Manifold.pullback_apply _ _ _ _).trans ?_
  refine ContinuousAlternatingMap.map_coord_zero _ (0 : Fin (q + 1)) ?_
  have hev : imagePairPath V B p t ε =ᶠ[𝓝 (x, s)] fun z => (z.1, (|t z.1.1|, |t z.1.2|)) :=
    (eventually_lt_abs_heights ht h₁ h₂ s).mono fun z hz =>
      Prod.ext (Prod.ext (squashPath_of_le_abs hinv hε hz.1.le z.2)
          (squashPath_of_le_abs hinv hε hz.2.le z.2))
        (Prod.ext (imageHeightPath_of_le_abs hε hz.1.le z.2)
          (imageHeightPath_of_le_abs hε hz.2.le z.2))
  rw [hev.mfderiv_eq]
  set F : (M × M) × ℝ → (M × M) × (ℝ × ℝ) := fun z => (z.1, (|t z.1.1|, |t z.1.2|))
  set II := ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))).prod 𝓘(ℝ)
  set J := ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))).prod 𝓘(ℝ, ℝ × ℝ)
  by_cases hF : MDifferentiableAt II J F (x, s)
  · have hd : MDifferentiableAt 𝓘(ℝ) II (fun s' : ℝ => (x, s')) s :=
      mdifferentiableAt_const.prodMk mdifferentiableAt_id
    have hc := mfderiv_comp s hF hd
    rw [show (F ∘ fun s' : ℝ => (x, s')) = fun _ => (x, (|t x.1|, |t x.2|)) from rfl,
      mfderiv_const, mfderiv_prod_right] at hc
    exact (DFunLike.congr_fun hc (1 : ℝ)).symm
  · rw [mfderiv_zero_of_not_mdifferentiableAt hF]
    rfl

end Shift

variable {n N : ℕ} {P : PolarisedManifold (n + 1)} (A : AngularForm.Data (𝓡∂ (n + 2)) P.M N)
  (es : P.M → EuclideanSpace ℝ (Fin N)) (t : P.M → ℝ) (ν : EuclideanSpace ℝ (Fin N))
  (χ : P.M × P.M → ℝ)

open scoped Classical in
/-- **The summand singular on the diagonal**, zero on it: the mean of the charge with the weight
`χ` and the form `η` with the weight `ψ`. -/
def chargePart (ψ : P.M × P.M → ℝ) (η : P.PairForm (n + 1)) : P.PairForm (n + 1) :=
  fun x => if x.1 = x.2 then 0 else χ x • meanPullback A A.e A.e x + ψ x • η x

/-- **The regularised image** of a width, cut off by `χ`: the mean of the images at the heights
with the profile of that width. -/
def imagePart (ε : ℝ) : P.PairForm (n + 1) :=
  fun x => χ x • meanPullback A (profileMap es t ν ε) (profileMap es t (-ν) ε) x

/-- **The image off the seam**: the mean at the absolute heights, cut off by `χ`. -/
def imageLimit : P.PairForm (n + 1) :=
  fun x => χ x •
    meanPullback A (fun y => es y + |t y| • ν) (fun y => es y - |t y| • ν) x

/-- The difference of the images of two points at two heights. -/
def heightDifference (ν : EuclideanSpace ℝ (Fin N)) (z : (P.M × P.M) × (ℝ × ℝ)) :
    P.M × EuclideanSpace ℝ (Fin N) :=
  (z.1.2, es z.1.1 + z.2.1 • ν - (es z.1.2 - z.2.2 • ν))

/-- **The mean image at any two heights**, cut off by `χ`. -/
def imageHeightForm : (z : (P.M × P.M) × (ℝ × ℝ)) →
    TangentSpace (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ, ℝ × ℝ)) z
      [⋀^Fin (n + 1)]→L[ℝ] ℝ :=
  fun z => χ z.1 • ((2⁻¹ : ℝ) • (Manifold.pullback _ ((𝓡∂ (n + 2)).prod 𝓘(ℝ, EuclideanSpace ℝ
      (Fin N))) (heightDifference es ν) A.angular z +
    (-1 : ℝ) ^ (n + 1 + 1) • Manifold.pullback _ ((𝓡∂ (n + 2)).prod 𝓘(ℝ, EuclideanSpace ℝ
      (Fin N))) (fun z : (P.M × P.M) × (ℝ × ℝ) => heightDifference es (-ν) (z.1.swap, z.2.swap))
        A.angular z))

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) S]

/-- **The regularised propagator** at the width `ε` of a rest `R` with base form `Ψ`, for the
differentials `T` of the charge and `G` of the image at all heights. -/
def regularPropagator (ψ : P.M × P.M → ℝ) (η : P.PairForm (n + 1)) (V : Set P.M)
    (B : S × ℝ → P.M) (p : P.M → S) (R : P.PairForm (n + 1))
    (Ψ : (z : (S × S) × (ℝ × ℝ × ℝ)) →
      TangentSpace (((𝓡 (n + 1)).prod (𝓡 (n + 1))).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) z
        [⋀^Fin (n + 1)]→L[ℝ] ℝ)
    (T : P.PairForm (n + 2))
    (G : (z : (P.M × P.M) × (ℝ × ℝ)) →
      TangentSpace (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ, ℝ × ℝ)) z
        [⋀^Fin (n + 2)]→L[ℝ] ℝ)
    (ε : ℝ) : P.PairForm (n + 1) :=
  chargePart A χ ψ η - imagePart A es t ν χ ε + regularisedAt V B p t R Ψ ε +
    squashShift V B p t T ε - imageShift V B p t G ε

variable {A es t ν χ}

/-- **Off the seam the regularised image is the image for all small widths.** -/
theorem eventually_imagePart_eq_imageLimit (ht : Continuous t) {x : P.M × P.M}
    (h₁ : t x.1 ≠ 0) (h₂ : t x.2 ≠ 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ y in 𝓝 x, imagePart A es t ν χ ε y = imageLimit A es t ν χ y := by
  filter_upwards [Ioo_mem_nhdsGT (show 0 < min |t x.1| |t x.2| by positivity)] with ε hε
  have hlt₁ := ((ht.comp continuous_fst).abs.continuousAt (x := x)).eventually
    (lt_mem_nhds (hε.2.trans_le (min_le_left _ _)))
  have hlt₂ := ((ht.comp continuous_snd).abs.continuousAt (x := x)).eventually
    (lt_mem_nhds (hε.2.trans_le (min_le_right _ _)))
  filter_upwards [hlt₁.eventually_nhds, hlt₂.eventually_nhds] with y hy₁ hy₂
  have hmap : ∀ (μ : EuclideanSpace ℝ (Fin N)) {f : P.M × P.M → P.M}, Continuous f →
      ε < |t (f y)| → profileMap es t μ ε =ᶠ[𝓝 (f y)] fun z => es z + |t z| • μ :=
    fun μ f _ hf => by
      filter_upwards [(ht.abs.continuousAt (x := f y)).eventually (lt_mem_nhds hf)] with z hz
      exact profileMap_of_le_abs hε.1 hz.le
  rw [imagePart, imageLimit, meanPullback_congr A (b' := fun z => es z - |t z| • ν)
    (hmap ν continuous_fst hy₁.self_of_nhds)
    ((hmap (-ν) continuous_snd hy₂.self_of_nhds).trans
      (Eventually.of_forall fun z => by simp [sub_eq_add_neg]))]

end QuantisationTheory.BVBFV.SeamRegularisation
