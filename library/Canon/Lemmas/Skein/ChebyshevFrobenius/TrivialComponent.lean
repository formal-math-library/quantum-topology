/-
Threading a polynomial along a framed link with a trivial component.
-/
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.OrientationPreserves
import Canon.Lemmas.Skein.BallCompress
import Canon.Lemmas.Skein.ChebyshevFrobenius.ThreadLink
import Canon.Lemmas.Skein.ChebyshevFrobenius.ThreadSpectators
import Canon.Lemmas.Skein.FlatUnknot
import Canon.Lemmas.Skein.TrivialKnot

/-!
# Threading along a trivial component

Let `L'` be the union of a framed link `L` of an oriented 3-manifold and a trivial framed knot.
Threading a polynomial `p` along every component of `L'` gives the value of `p` at
`-(A² + A⁻²)`, the value of a loop, times the threading of `p` along `L`.

The trivial knot is the image of the standard flat annulus under an oriented coordinate ball
`φ`.  The ball is only controlled on the standard cube, so it is precomposed with a compression
of `ℝ³` into the open cube which is the identity near the annulus.  The resulting embedding of
`ℝ³` misses `L`, and threading along its images with the components of `L` as spectators is a
linear map from the skein module of `ℝ³`.  In `ℝ³` the flat annulus is tilted to a vertical
cylinder, whose parallel cables are unlinks.

## Main definitions and results

* `Skein.ballShrink`: a smooth injective orientation-preserving map of `ℝ³` into the open
  standard cube which is the identity on the cube of half-side `9/4`.
* `Skein.thread_tiltedBand_zero`: threading a polynomial along the standard flat annulus of
  `ℝ³`.
* `Skein.KCF.threadLink_of_isTrivialUnion`: threading along a framed link with a trivial
  component.
-/

open scoped Manifold ContDiff
open Polynomial Set

noncomputable section

namespace Skein

/-! ### A compression of `ℝ³` into the open standard cube -/

/-- The compression `x ↦ (3/4) • ballCompress 1 ((4/3) • x)` of `ℝ³`: a smooth injective map
into the open cube of half-side `3` which is the identity on the cube of half-side `9/4`. -/
def ballShrink (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (3 / 4 : ℝ) • ballCompress 1 ((4 / 3 : ℝ) • x)

/-- The compression is smooth. -/
theorem contDiff_ballShrink : ContDiff ℝ ∞ ballShrink :=
  ((contDiff_ballCompress 1).comp (contDiff_id.const_smul (4 / 3 : ℝ))).const_smul (3 / 4 : ℝ)

/-- The compression is the identity on the cube of half-side `9/4`. -/
theorem ballShrink_of_abs_le {x : EuclideanSpace ℝ (Fin 3)} (hx : ∀ k, |x k| ≤ 9 / 4) :
    ballShrink x = x := by
  have h : (4 / 3 : ℝ) • x ∈ standardBall := fun k => by
    show |(4 / 3 : ℝ) * x k| ≤ 3
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 3)]
    linarith [hx k]
  rw [ballShrink, ballCompress_of_mem_standardBall one_pos h, smul_smul]
  norm_num

/-- The points of the standard flat annulus lie in the cube of half-side `9/4`. -/
theorem abs_le_of_mem_standardAnnulus {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ standardAnnulus)
    (k : Fin 3) : |x k| ≤ 9 / 4 := by
  obtain ⟨h2, -, h4⟩ := hx
  fin_cases k
  · show |x 0| ≤ 9 / 4
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (x 1), sq_nonneg (x 0 - 2), sq_nonneg (x 0 + 2)]
  · show |x 1| ≤ 9 / 4
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1 - 2), sq_nonneg (x 1 + 2)]
  · show |x 2| ≤ 9 / 4
    rw [h2]
    norm_num

/-- The compression takes its values in the standard cube. -/
theorem ballShrink_mem_standardBall (x : EuclideanSpace ℝ (Fin 3)) :
    ballShrink x ∈ standardBall := fun k => by
  show |(3 / 4 : ℝ) * ballCompress 1 ((4 / 3 : ℝ) • x) k| ≤ 3
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]
  linarith [abs_ballCompress_lt one_pos ((4 / 3 : ℝ) • x) k]

/-- The compression is injective. -/
theorem injective_ballShrink : Function.Injective ballShrink := by
  have hmono : StrictMono (compressLine 1) :=
    strictMono_of_deriv_pos fun t => deriv_compressLine_pos one_pos t
  intro x y hxy
  have h1 : ballCompress 1 ((4 / 3 : ℝ) • x) = ballCompress 1 ((4 / 3 : ℝ) • y) :=
    smul_right_injective _ (by norm_num : (3 / 4 : ℝ) ≠ 0) hxy
  refine smul_right_injective _ (by norm_num : (4 / 3 : ℝ) ≠ 0) ?_
  ext k
  exact hmono.injective (congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z k) h1)

/-- Multiplication by a positive number preserves the standard orientation of `ℝ³`. -/
theorem preserves_smul_euclidean {c : ℝ} (hc : 0 < c) :
    (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3)
      fun x : EuclideanSpace ℝ (Fin 3) => c • x := by
  let A : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin 3)) c hc.ne').toContinuousLinearEquiv
  have hlin : (A.toLinearEquiv : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
      c • LinearMap.id := by
    ext x : 1
    rfl
  have hA : (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3)
      A := by
    rw [Manifold.Orientation.euclidean_preserves_continuousLinearEquiv_iff, hlin,
      LinearMap.det_smul, LinearMap.det_id, mul_one]
    exact pow_pos hc _
  exact hA

/-- The compression preserves the standard orientation of `ℝ³`. -/
theorem preserves_ballShrink :
    (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3)
      ballShrink := by
  have hd : ∀ c : ℝ, MDifferentiable (𝓡 3) (𝓡 3) fun x : EuclideanSpace ℝ (Fin 3) => c • x :=
    fun c => ((contDiff_id.const_smul c).contMDiff (n := ∞)).mdifferentiable (by simp)
  have hd2 : MDifferentiable (𝓡 3) (𝓡 3) (ballCompress 1) :=
    (contDiff_ballCompress 1).contMDiff.mdifferentiable (by simp)
  exact (preserves_smul_euclidean (by norm_num : (0 : ℝ) < 3 / 4)).comp
    ((preserves_ballCompress one_pos).comp
      (preserves_smul_euclidean (by norm_num : (0 : ℝ) < 4 / 3)) hd2 (hd _)) (hd _)
    (hd2.comp (hd _))

/-! ### Threading along the standard flat annulus of `ℝ³` -/

/-- Threading a polynomial `p` along the standard flat annulus of `ℝ³` gives the value of `p`
at `-(A² + A⁻²)` times the class of the empty link: the annulus is tilted to the vertical
cylinder, the middle half of the band of the flat unknot, whose parallel cables are unlinks. -/
theorem thread_tiltedBand_zero {R : Type*} [CommRing R] (A : Rˣ) (p : R[X]) :
    threadFamily (Manifold.Orientation.euclidean 3) A (fun _ : Fin 1 => p)
        (fun _ : Fin 1 => tiltedBand 0) =
      p.eval (-((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R))) •
        SkeinModule.mk (Manifold.Orientation.euclidean 3) R A ∅ := by
  -- tilting the annulus to the vertical cylinder
  have hF : ∀ _ : Fin 1, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞
      fun q : ℝ × ℝ × ℝ => tiltedBand (q.1 * (Real.pi / 2)) q.2 := fun _ =>
    (contDiff_tiltedBand.comp
      ((contDiff_fst.mul contDiff_const).prodMk contDiff_snd)).contMDiff
  have h1 := thread_const_eq_of_family (Manifold.Orientation.euclidean 3) A p
    (F := fun u (_ : Fin 1) => tiltedBand (u * (Real.pi / 2))) hF
    fun u _ => isBandFamily_tiltedBand (u * (Real.pi / 2))
  simp only [zero_mul, one_mul] at h1
  -- the vertical cylinder is the middle half of the band of the flat unknot
  have h2 : (fun _ : Fin 1 => tiltedBand (Real.pi / 2)) = fun (i : Fin 1) (q : ℝ × ℝ) =>
      flatUnknotBand i (q.1, (fun _ : Fin 1 => (1 / 2 : ℝ)) i * q.2) := by
    funext i q
    rw [tiltedBand_pi_div_two]
    simp only [flatUnknotBand]
    congr 2
    ring_nf
  rw [h1, h2, KCF.thread_comp_mul_snd isBandFamily_flatUnknotBand (fun _ => by norm_num)
    (fun _ => by norm_num), thread_eq_threadSum, threadSum_mk_cable_flatUnknotBand, pow_two,
    pow_two]

/-! ### A trivial component in an oriented 3-manifold -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

namespace KCF

/-- **Threading along a trivial component.**  Let `L'` be the union of the framed link `L` of
the oriented 3-manifold `M` and a trivial framed knot.  Threading a polynomial `p` along every
component of `L'` gives the value of `p` at `-(A² + A⁻²)` times the threading of `p` along
`L`. -/
theorem threadLink_of_isTrivialUnion {R : Type*} [CommRing R] (o : Manifold.Orientation I M)
    (A : Rˣ) (p : R[X]) {L L' : FramedLink I M} (h : IsTrivialUnion o L L') :
    threadLink o A p L' =
      p.eval (-((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R))) •
        threadLink o A p L := by
  obtain ⟨φ, hφ, hdisjL, hL'⟩ := h
  obtain ⟨n, b, hb, hL⟩ : ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → M), IsBandFamily I b ∧
      (L : Set M) = bandSet b := L.exists_bands
  -- the ball, compressed to an embedding of `ℝ³` which misses `L`
  have hj : ContMDiff (𝓡 3) I ∞ fun x => φ (ballShrink x) :=
    hφ.1.comp contDiff_ballShrink.contMDiff
  have hinj : Function.Injective fun x => φ (ballShrink x) := fun x y hxy =>
    injective_ballShrink
      (hφ.2.2 (ballShrink_mem_standardBall x) (ballShrink_mem_standardBall y) hxy)
  have ho : (Manifold.Orientation.euclidean 3).Preserves o fun x => φ (ballShrink x) := fun x =>
    (hφ.2.1 (ballShrink x)).comp (preserves_ballShrink x) (hφ.1.mdifferentiableAt (by simp))
      (contDiff_ballShrink.contMDiff.mdifferentiableAt (by simp))
  have hdisj : Disjoint (range fun x => φ (ballShrink x)) (bandSet b) := by
    rw [← hL]
    refine hdisjL.mono_left ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨_, ballShrink_mem_standardBall x, rfl⟩
  -- threading with the components of `L` as spectators
  obtain ⟨Λ, hΛ⟩ := exists_linearMap_thread_append (R := R) (A := A) hj hinj ho hb hdisj
    fun _ => p
  -- the empty link of `ℝ³` goes to `L`
  have h0 : IsBandFamily (𝓡 3)
      (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → EuclideanSpace ℝ (Fin 3))) :=
    ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  have hP0 : Fin.append (fun i : Fin 0 => (i.elim0 : R[X])) (fun _ : Fin n => p) =
      fun _ => p := by
    funext i
    induction i using Fin.addCases with
    | left i => exact i.elim0
    | right i => rw [Fin.append_right]
  have e0 := hΛ 0 (fun i => i.elim0) (fun i => i.elim0) h0
  rw [thread_fin_zero, hP0] at e0
  obtain ⟨hB0, hS0⟩ := h0.comp_append hj hinj ho hb hdisj
  have hset0 : (L : Set M) =
      bandSet (Fin.append (fun (i : Fin 0) (q : ℝ × ℝ) =>
        φ (ballShrink ((i.elim0 : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) q))) b) := by
    rw [hS0, hL]
    have hempty :
        bandSet (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → EuclideanSpace ℝ (Fin 3))) = ∅ := by
      ext x
      simp only [bandSet, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨i, -⟩
      exact i.elim0
    rw [hempty, image_empty, empty_union]
  rw [← threadLink_eq o A p hB0 hset0] at e0
  -- the flat annulus of `ℝ³` goes to `L'`
  have hP1 : Fin.append (fun _ : Fin 1 => p) (fun _ : Fin n => p) = fun _ => p := by
    funext i
    induction i using Fin.addCases with
    | left i => rw [Fin.append_left]
    | right i => rw [Fin.append_right]
  have e1 := hΛ 1 (fun _ => tiltedBand 0) (fun _ => p) (isBandFamily_tiltedBand 0)
  rw [hP1] at e1
  obtain ⟨hB1, hS1⟩ := (isBandFamily_tiltedBand 0).comp_append hj hinj ho hb hdisj
  have hset1 : (L' : Set M) =
      bandSet
        (Fin.append (fun (_ : Fin 1) (q : ℝ × ℝ) => φ (ballShrink (tiltedBand 0 q))) b) := by
    rw [hS1, hL', hL, bandSet_tiltedBand_zero, union_comm]
    congr 1
    refine image_congr fun x hx => ?_
    rw [ballShrink_of_abs_le (abs_le_of_mem_standardAnnulus hx)]
  rw [← threadLink_eq o A p hB1 hset1, thread_tiltedBand_zero, map_smul, e0] at e1
  exact e1.symm

end KCF

end Skein
