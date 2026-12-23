/-
The 0-smoothing of the new crossing of the corner model is the ∞-smoothing with one curl.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.CurlArcs
import Canon.Lemmas.Skein.ChebyshevFrobenius.CurlChain
import Canon.Lemmas.Skein.ChebyshevFrobenius.CurlOutside
import Canon.Lemmas.Skein.ChebyshevFrobenius.CurlPicture
import Canon.Lemmas.Skein.ChebyshevFrobenius.CurlStrandOne
import Canon.Lemmas.Skein.ChebyshevFrobenius.CurlStrandTwo

/-!
# The `0`-smoothing of the corner model is the `∞`-smoothing of the crossing with one curl

In the corner model of the finger move (`Canon.Lemmas.Skein.ChebyshevFrobenius.CornerModel`) the
`0`-smoothing of the new crossing, `Skein.KCF.cornerSmoothing zeroSmoothing`, consists inside
the cube of two strands: `Skein.KCF.curlStrandOne` from the western to the southern face, and
`Skein.KCF.curlStrandTwo` from the eastern to the northern face with one full turn on its way.
The `∞`-smoothing of the standard crossing consists of the two bands `Skein.KCF.curlArcOne` and
`Skein.KCF.curlArcTwo` around the south-western and the north-eastern corner.  So a framed link
which is `L₊` outside the ball of a skein triple and the `0`-smoothing of the corner model
inside is, up to isotopy, `L∞` with one curl.  The two moves are made inside the two cells of
`Canon.Lemmas.Skein.ChebyshevFrobenius.CurlModel`:

1. the south-western band is moved to the first strand, in the first cell, which the
   north-eastern band misses;
2. the north-eastern band is moved to the second strand up to one curl, in the second cell,
   which the first strand misses.

The chain of the two moves is `Skein.KCF.IsSkeinTripleAt.exists_isFramingTwist_of_strands`.

## Main statement

* `Skein.KCF.exists_isFramingTwist_of_coe_eq_cornerSmoothing_zero`: a framed link which is `L₊`
  outside the ball and the `0`-smoothing of the corner model inside is, up to isotopy, a framed
  link of which `L∞` is, up to isotopy, a positive twist of the framing.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.KCF

open Skein.StripSurgery Skein.StripSlide

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {φ : EuclideanSpace ℝ (Fin 3) → M} {n : ℕ}
  {b : Fin n → ℝ × ℝ → M} [T2Space M] {i₁ i₂ : Fin n} {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ}
  {Lp L0 Li : FramedLink I M}

/-- **CURL, corner model.**  The `0`-smoothing of the crossing of the corner model is `L∞` with
one curl: a framed link which is `L₊` outside the ball and the image of
`cornerSmoothing zeroSmoothing` inside is, up to isotopy, a framed link of which `L∞` is, up to
isotopy, a positive twist of the framing. -/
theorem exists_isFramingTwist_of_coe_eq_cornerSmoothing_zero
    (h : IsSkeinTripleAt o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ Lp L0 Li) {X : FramedLink I M}
    (hX : (X : Set M) = (Lp : Set M) \ φ '' standardBall ∪
      φ '' (cornerSmoothing zeroSmoothing ∩ standardBall)) :
    ∃ X' Li' : FramedLink I M, X'.IsotopicB X ∧ Li'.IsotopicB Li ∧ IsFramingTwist o X' Li' := by
  obtain ⟨τ₁, τ₂, hσ₂⟩ := exists_isCurlStrand_curlStrandTwo
  have hW : ∀ t ∈ Icc (-3 : ℝ) (-2), -(57 / 20) + 1 / 20 * t ∈ Icc (-3 : ℝ) (-(13 / 5)) :=
    fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hS : ∀ t ∈ Icc (2 : ℝ) 3, -(57 / 20) + -(1 / 20) * t ∈ Icc (-3 : ℝ) (-(13 / 5)) :=
    fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hE : ∀ t ∈ Icc (-3 : ℝ) (-2), 57 / 20 + -(1 / 20) * t ∈ Icc (13 / 5 : ℝ) 3 :=
    fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hN : ∀ t ∈ Icc (2 : ℝ) 3, 57 / 20 + 1 / 20 * t ∈ Icc (13 / 5 : ℝ) 3 :=
    fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine h.exists_isFramingTwist_of_strands contDiff_curlPlanOne contDiff_curlHeight
    injective_curlPlanOne curlPlanOne_det_pos fderiv_curlHeight_pos curlCellOne_image_subset
    contDiff_curlPlanTwo contDiff_curlHeight injective_curlPlanTwo curlPlanTwo_det_pos
    fderiv_curlHeight_pos curlCellTwo_image_subset
    (aW := -(57 / 20)) (wW := 1 / 20) (εW := 1) (aS := -(57 / 20)) (wS := -(1 / 20)) (εS := 1)
    (aE := 57 / 20) (wE := -(1 / 20)) (εE := -1) (aN := 57 / 20) (wN := 1 / 20) (εN := -1)
    (by norm_num) (by norm_num) hW (fun t ht s hs => curlCellOne_entry ht hs) (by norm_num)
    (by norm_num) hS (fun t ht s hs => curlCellOne_exit ht hs) (by norm_num) (by norm_num) hE
    (fun t ht s hs => curlCellTwo_entry ht hs) (by norm_num) (by norm_num) hN
    (fun t ht s hs => curlCellTwo_exit ht hs) isPlanStrand_curlArcOne
    (fun t ht s hs => curlArcOne_mem_open ht hs) isPlanStrand_curlArcTwo
    (fun t ht s hs => curlArcTwo_mem_open ht hs) inftySmoothing_inter_standardBall_eq_curlArcs
    disjoint_curlArcTwo_curlCellOne isPlanStrand_curlStrandOne hσ₂
    disjoint_curlStrandOne_curlCellTwo ?_
  rw [hX, cornerSmoothing_zeroSmoothing_eq_curlStrands]

end Skein.KCF
