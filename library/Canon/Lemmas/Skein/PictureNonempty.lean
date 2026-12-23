/-
The subsets presented by the standard pictures of the skein relations are not empty.
-/
import Canon.Lemmas.Skein.Pictures
import Canon.Skein.AmbientIsotopyB
import Canon.Skein.Kauffman

/-!
# The standard pictures are not empty

A subset of a manifold which a coordinate ball presents as one of the standard pictures of the
skein relations, the crossing, its two smoothings, a strip along the first axis or the flat
annulus, is not empty; and ambient isotopy does not change whether a subset is empty.  So the
function which is `1` on the empty subset and `0` on the others, and its variants, are functions
of ambient isotopy classes whose values on the links of a skein relation are known.

## Main results

* `Skein.AmbientIsotopic.eq_empty_iff`: of two ambient isotopic subsets, one is empty exactly
  when the other is.
* `Skein.nonempty_of_inter_image_eq`: a subset whose part in a ball is the image of a non-empty
  picture is not empty.
* `Skein.crossingTangle_inter_standardBall_nonempty` and its companions: the standard pictures
  meet the standard ball.
-/

open scoped Manifold ContDiff

open Set

namespace Skein

/-- Of two ambient isotopic subsets of a manifold, one is empty exactly when the other is. -/
theorem AmbientIsotopic.eq_empty_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] {S T : Set M} (h : AmbientIsotopic I S T) :
    S = ∅ ↔ T = ∅ := by
  obtain ⟨Φ, -, -, -, rfl⟩ := h
  exact image_eq_empty.symm

/-- A subset whose part inside the image of a ball is the image of a non-empty picture is not
empty. -/
theorem nonempty_of_inter_image_eq {M : Type*} {S : Set M} {φ : EuclideanSpace ℝ (Fin 3) → M}
    {B P : Set (EuclideanSpace ℝ (Fin 3))} (h : S ∩ φ '' B = φ '' P) (hP : P.Nonempty) :
    S.Nonempty := by
  obtain ⟨p, hp⟩ := hP
  have h1 : φ p ∈ φ '' P := mem_image_of_mem φ hp
  rw [← h] at h1
  exact ⟨_, h1.1⟩

/-- The standard crossing meets the standard ball. -/
theorem crossingTangle_inter_standardBall_nonempty : (crossingTangle ∩ standardBall).Nonempty := by
  rw [crossingTangle_inter_standardBall]
  exact ⟨_, Or.inl ⟨(0, 0), ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩, rfl⟩⟩

/-- The `0`-smoothing of the standard crossing meets the standard ball. -/
theorem zeroSmoothing_inter_standardBall_nonempty : (zeroSmoothing ∩ standardBall).Nonempty := by
  rw [zeroSmoothing_inter_standardBall]
  exact ⟨_, Or.inl (overStrip_mem_smoothingArc (s := 0) (by rw [abs_neg, abs_one]) abs_one
    ⟨by norm_num, by norm_num⟩)⟩

/-- The `∞`-smoothing of the standard crossing meets the standard ball. -/
theorem inftySmoothing_inter_standardBall_nonempty :
    (inftySmoothing ∩ standardBall).Nonempty := by
  rw [inftySmoothing_inter_standardBall]
  exact ⟨_, Or.inl (overStrip_mem_smoothingArc (s := 0) abs_one abs_one
    ⟨by norm_num, by norm_num⟩)⟩

/-- A strip which passes through the origin meets the standard ball. -/
theorem strip_inter_standardBall_nonempty {σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : σ (0, 0) = 0) : (σ '' stripDomain ∩ standardBall).Nonempty :=
  ⟨σ (0, 0), ⟨(0, 0), by simp [stripDomain], rfl⟩, by
    rw [h]
    intro k
    simp⟩

/-- The flat strip passes through the origin. -/
theorem flatStrip_zero : flatStrip (0, 0) = 0 := by
  ext k
  fin_cases k <;> simp [flatStrip]

/-- The standard flat annulus is not empty. -/
theorem standardAnnulus_nonempty : standardAnnulus.Nonempty := by
  rw [standardAnnulus_eq_image]
  exact ⟨_, (1, 0), ⟨⟨le_refl 1, one_le_two⟩, ⟨neg_nonpos.2 Real.pi_pos.le, Real.pi_pos.le⟩⟩,
    rfl⟩

end Skein
