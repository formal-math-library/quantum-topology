/-
Changing a crossing of a family of bands by the crossing flip.
-/
import Canon.Lemmas.Skein.CrossingFlipMap
import Canon.Lemmas.Skein.Pictures
import Canon.Lemmas.Skein.Curl.Mirror
import Canon.Lemmas.Skein.Stack
import Canon.Lemmas.Skein.ComponentCount
import Canon.Lemmas.Skein.EdgeLinking
import Canon.Lemmas.Skein.SqrtSign
import Canon.Lemmas.Skein.Kauffman.Code

/-!
# Changing a crossing of a family of bands

Let a family of bands `b` of `ℝ³` cross in a coordinate ball `φ`: two lengthwise pieces of its
bands are the images of the two bands of the standard crossing, and the family meets the ball in
these only (`Skein.IsCrossingAt`).  Let `Ψ u` be the crossing flips of the ball
(`Skein.IsCrossingFlip`).  Then `Ψ (-1) ∘ b` is again a family of bands; it sweeps out the set
with the crossing replaced by the crossing with the other strand on top.

## Main definitions and results

* `Skein.IsCrossingFlip φ Ψ`: the maps `Ψ u` are the crossing flips of the coordinate ball `φ`.
* `Skein.IsCrossingAt b φ i₁ t₁ c₁ e₁ i₂ t₂ c₂ e₂`: the family `b` crosses in the ball `φ`.
* `Skein.IsCrossingAt.isBandFamily_flip`, `Skein.IsCrossingAt.bandSet_flip`: the family with
  the crossing changed.
* `Skein.IsCrossingAt.flip_of_disjoint`: changing a crossing in one ball keeps the crossing in
  a ball disjoint from it.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

open KauffmanSphere (E3)
open Curl (reflect)

/-! ### The crossing flip -/

/-- The cutoff is `1` on `[-3/2, 3/2]`. -/
theorem flipCutoff_of_abs_le {x : ℝ} (h : |x| ≤ 3 / 2) : flipCutoff x = 1 := by
  have h1 : x * x ≤ 9 / 4 := by
    have := abs_le.1 h
    nlinarith [this.1, this.2]
  rw [flipCutoff, Real.smoothTransition.one_of_one_le (by nlinarith)]

/-- The cutoff is nonnegative. -/
theorem flipCutoff_nonneg (x : ℝ) : 0 ≤ flipCutoff x :=
  Real.smoothTransition.nonneg _

/-- The cutoff is at most `1`. -/
theorem flipCutoff_le_one (x : ℝ) : flipCutoff x ≤ 1 :=
  Real.smoothTransition.le_one _

/-- First coordinate of the crossing flip. -/
@[simp]
theorem crossingFlip_apply_zero (u : ℝ) (p : E3) : crossingFlip u p 0 = p 0 := by
  simp [crossingFlip]

/-- Second coordinate of the crossing flip. -/
@[simp]
theorem crossingFlip_apply_one (u : ℝ) (p : E3) : crossingFlip u p 1 = p 1 := by
  simp [crossingFlip]

/-- Third coordinate of the crossing flip. -/
@[simp]
theorem crossingFlip_apply_two (u : ℝ) (p : E3) : crossingFlip u p 2 = p 2 * flipFactor u p := by
  simp [crossingFlip]

/-- The factor of the crossing flip lies between `u` and `1`, for `u ≤ 1`. -/
theorem flipFactor_mem {u : ℝ} (hu : u ≤ 1) (p : E3) : u ≤ flipFactor u p ∧ flipFactor u p ≤ 1 := by
  have h0 : 0 ≤ flipCutoff (p 0) * flipCutoff (p 1) * flipCutoff (p 2) :=
    mul_nonneg (mul_nonneg (flipCutoff_nonneg _) (flipCutoff_nonneg _)) (flipCutoff_nonneg _)
  have h1 : flipCutoff (p 0) * flipCutoff (p 1) * flipCutoff (p 2) ≤ 1 := by
    have a := flipCutoff_le_one (p 0)
    have b := flipCutoff_le_one (p 1)
    have c := flipCutoff_le_one (p 2)
    have a0 := flipCutoff_nonneg (p 0)
    have b0 := flipCutoff_nonneg (p 1)
    have c0 := flipCutoff_nonneg (p 2)
    calc flipCutoff (p 0) * flipCutoff (p 1) * flipCutoff (p 2) ≤ 1 * 1 * 1 := by gcongr
      _ = 1 := by norm_num
  unfold flipFactor
  constructor <;> nlinarith

/-- The crossing flip with parameter `1` is the identity. -/
@[simp]
theorem crossingFlip_one (p : E3) : crossingFlip 1 p = p := by
  ext k
  fin_cases k <;> simp [flipFactor]

/-- The crossing flips with parameter in `[-1, 1]` preserve the standard ball. -/
theorem crossingFlip_mem_standardBall {u : ℝ} (hu : |u| ≤ 1) {p : E3} (hp : p ∈ standardBall) :
    crossingFlip u p ∈ standardBall := by
  rw [mem_standardBall_iff] at hp ⊢
  obtain ⟨h0, h1, h2⟩ := hp
  have hu' := abs_le.1 hu
  obtain ⟨hf1, hf2⟩ := flipFactor_mem hu'.2 p
  refine ⟨by simpa using h0, by simpa using h1, ?_⟩
  rw [crossingFlip_apply_two, abs_mul]
  have hf : |flipFactor u p| ≤ 1 := abs_le.2 ⟨by linarith, hf2⟩
  calc |p 2| * |flipFactor u p| ≤ 3 * 1 := by gcongr
    _ = 3 := by norm_num

/-- Where all coordinates have size at most `3/2`, the crossing flip is the map
`(x, y, z) ↦ (x, y, u z)`. -/
theorem crossingFlip_of_abs_le (u : ℝ) {p : E3} (h0 : |p 0| ≤ 3 / 2) (h1 : |p 1| ≤ 3 / 2)
    (h2 : |p 2| ≤ 3 / 2) : crossingFlip u p = !₂[p 0, p 1, u * p 2] := by
  have hf : flipFactor u p = u := by
    unfold flipFactor
    rw [flipCutoff_of_abs_le h0, flipCutoff_of_abs_le h1, flipCutoff_of_abs_le h2]
    ring
  ext k
  fin_cases k
  · simp
  · simp
  · simp [hf, mul_comm]

/-- The crossing flip fixes the points of the plane `z = 0`. -/
theorem crossingFlip_of_apply_two_eq_zero (u : ℝ) {p : E3} (h : p 2 = 0) :
    crossingFlip u p = p := by
  ext k
  fin_cases k <;> simp [h]

/-- The crossing flip on the upper band of the standard crossing: the band at the height
`u * hill t`. -/
theorem crossingFlip_overStrip (u : ℝ) {t s : ℝ} (hs : |s| ≤ 1) :
    crossingFlip u (overStrip (t, s)) = !₂[t, s / 4, u * hill t] := by
  by_cases ht : |t| < 1
  · rw [crossingFlip_of_abs_le u]
    · simp
    · simpa using by linarith
    · simp only [overStrip_apply_one]
      rw [abs_div, abs_of_pos (show (0 : ℝ) < 4 by norm_num)]
      linarith
    · simp only [overStrip_apply_two]
      rw [abs_of_nonneg (hill_nonneg t)]
      linarith [hill_le_one t]
  · have hh : hill t = 0 := hill_eq_zero_iff.2 (not_lt.1 ht)
    rw [crossingFlip_of_apply_two_eq_zero u (by simp [hh]), hh, mul_zero]
    ext k
    fin_cases k <;> simp [overStrip, hh]

/-- The crossing flip on the lower band of the standard crossing: the band at the height
`-(u * hill t)`. -/
theorem crossingFlip_underStrip (u : ℝ) {t s : ℝ} (hs : |s| ≤ 1) :
    crossingFlip u (underStrip (t, s)) = !₂[s / 4, t, -(u * hill t)] := by
  by_cases ht : |t| < 1
  · rw [crossingFlip_of_abs_le u]
    · simp
    · simp only [underStrip_apply_zero]
      rw [abs_div, abs_of_pos (show (0 : ℝ) < 4 by norm_num)]
      linarith
    · simpa using by linarith
    · simp only [underStrip_apply_two]
      rw [abs_neg, abs_of_nonneg (hill_nonneg t)]
      linarith [hill_le_one t]
  · have hh : hill t = 0 := hill_eq_zero_iff.2 (not_lt.1 ht)
    rw [crossingFlip_of_apply_two_eq_zero u (by simp [hh]), hh, mul_zero]
    ext k
    fin_cases k <;> simp [underStrip, hh]

/-- At the parameter `-1` the crossing flip is the reflection in the plane `z = 0` on the
standard crossing. -/
theorem crossingFlip_neg_one {p : E3} (hp : p ∈ crossingTangle ∩ standardBall) :
    crossingFlip (-1) p = reflect p := by
  rw [crossingTangle_inter_standardBall] at hp
  rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
  · rw [crossingFlip_overStrip (-1) (abs_le.2 hq.2)]
    ext k
    fin_cases k <;> simp [reflect]
  · rw [crossingFlip_underStrip (-1) (abs_le.2 hq.2)]
    ext k
    fin_cases k <;> simp [reflect]

/-! ### Crossing flips of a coordinate ball -/

/-- The maps `Ψ u` are the crossing flips of the coordinate ball `φ` of `ℝ³`: they are smooth
in `(u, x)`, the identity outside the image of the standard ball, and the crossing flips in the
coordinates of the ball. -/
def IsCrossingFlip (φ : E3 → E3) (Ψ : ℝ → E3 → E3) : Prop :=
  IsCoordinateBall 𝓘(ℝ, E3) φ ∧ ContDiff ℝ ∞ (fun q : ℝ × E3 => Ψ q.1 q.2) ∧
    (∀ u, ∀ x ∉ φ '' standardBall, Ψ u x = x) ∧
    ∀ u, ∀ p ∈ standardBall, Ψ u (φ p) = φ (crossingFlip u p)

/-- Every coordinate ball of `ℝ³` has crossing flips. -/
theorem IsCoordinateBall.exists_isCrossingFlip {φ : E3 → E3}
    (hφ : IsCoordinateBall 𝓘(ℝ, E3) φ) : ∃ Ψ : ℝ → E3 → E3, IsCrossingFlip φ Ψ := by
  obtain ⟨Ψ, h1, h2, h3⟩ := exists_crossingFlip hφ
  exact ⟨Ψ, hφ, h1, h2, h3⟩

/-- A coordinate ball of `ℝ³` is a smooth map. -/
theorem IsCoordinateBall.contDiff {φ : E3 → E3} (hφ : IsCoordinateBall 𝓘(ℝ, E3) φ) :
    ContDiff ℝ ∞ φ :=
  contMDiff_iff_contDiff.1 hφ.1

/-- The derivative of a coordinate ball of `ℝ³` is injective at every point. -/
theorem IsCoordinateBall.injective_fderiv {φ : E3 → E3} (hφ : IsCoordinateBall 𝓘(ℝ, E3) φ)
    (x : E3) : Function.Injective (fderiv ℝ φ x) := by
  have h := (hφ.2.1 x).1
  rwa [mfderiv_eq_fderiv] at h

/-- The image of the standard ball under a coordinate ball of `ℝ³` is closed. -/
theorem IsCoordinateBall.isClosed_image {φ : E3 → E3} (hφ : IsCoordinateBall 𝓘(ℝ, E3) φ) :
    IsClosed (φ '' standardBall) :=
  (isCompact_standardBall.image hφ.contDiff.continuous).isClosed

namespace IsCrossingFlip

variable {φ : E3 → E3} {Ψ : ℝ → E3 → E3}

/-- Each crossing flip is a smooth map. -/
theorem contDiff_apply (h : IsCrossingFlip φ Ψ) (u : ℝ) : ContDiff ℝ ∞ (Ψ u) :=
  h.2.1.comp (contDiff_const.prodMk contDiff_id)

/-- The crossing flip with parameter `1` is the identity. -/
theorem apply_one (h : IsCrossingFlip φ Ψ) (x : E3) : Ψ 1 x = x := by
  by_cases hx : x ∈ φ '' standardBall
  · obtain ⟨p, hp, rfl⟩ := hx
    rw [h.2.2.2 1 p hp, crossingFlip_one]
  · exact h.2.2.1 1 x hx

/-- The crossing flips with parameter in `[-1, 1]` preserve the ball and its complement. -/
theorem mem_image_iff (h : IsCrossingFlip φ Ψ) {u : ℝ} (hu : |u| ≤ 1) {x : E3} :
    Ψ u x ∈ φ '' standardBall ↔ x ∈ φ '' standardBall := by
  by_cases hx : x ∈ φ '' standardBall
  · obtain ⟨p, hp, rfl⟩ := hx
    rw [h.2.2.2 u p hp]
    exact ⟨fun _ => mem_image_of_mem φ hp,
      fun _ => mem_image_of_mem φ (crossingFlip_mem_standardBall hu hp)⟩
  · rw [h.2.2.1 u x hx]

/-- At the parameter `-1` the crossing flip is the reflection in the plane `z = 0`, in the
coordinates of the ball, on the standard crossing. -/
theorem apply_neg_one (h : IsCrossingFlip φ Ψ) {p : E3}
    (hp : p ∈ crossingTangle ∩ standardBall) : Ψ (-1) (φ p) = φ (reflect p) := by
  rw [h.2.2.2 (-1) p hp.2, crossingFlip_neg_one hp]

end IsCrossingFlip

/-! ### A crossing of a family of bands -/

/-- The family of bands `b` of `ℝ³` crosses in the coordinate ball `φ`: the piece of the band
`b i₁` about the parameter `t₁` is the image of the upper band of the standard crossing, the
piece of the band `b i₂` about `t₂` is the image of the lower band (both run through lengthwise,
with speeds `c₁`, `c₂` and signs `e₁`, `e₂` as in `Skein.IsCrossStrip`), and the family meets the
image of the standard ball in the image of the standard crossing only. -/
def IsCrossingAt {n : ℕ} (b : Fin n → ℝ × ℝ → E3) (φ : E3 → E3) (i₁ : Fin n) (t₁ c₁ e₁ : ℝ)
    (i₂ : Fin n) (t₂ c₂ e₂ : ℝ) : Prop :=
  IsBandFamily 𝓘(ℝ, E3) b ∧ (c₁ ≠ 0 ∧ |e₁| = 1) ∧ (c₂ ≠ 0 ∧ |e₂| = 1) ∧
    (∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₁ (t₁ + c₁ * t, e₁ * s) = φ (overStrip (t, s))) ∧
    (∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₂ (t₂ + c₂ * t, e₂ * s) = φ (underStrip (t, s))) ∧
    bandSet b ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall)

/-- A family of bands of which the two bands of the standard crossing in a ball are lengthwise
pieces, and which meets the ball in the standard crossing only, crosses in the ball. -/
theorem exists_isCrossingAt {n : ℕ} {b : Fin n → ℝ × ℝ → E3} {φ : E3 → E3}
    (hb : IsBandFamily 𝓘(ℝ, E3) b) (hover : IsCrossStrip b φ overStrip)
    (hunder : IsCrossStrip b φ underStrip)
    (hinter : bandSet b ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall)) :
    ∃ (i₁ : Fin n) (t₁ c₁ e₁ : ℝ) (i₂ : Fin n) (t₂ c₂ e₂ : ℝ),
      IsCrossingAt b φ i₁ t₁ c₁ e₁ i₂ t₂ c₂ e₂ := by
  obtain ⟨i₁, t₁, c₁, e₁, hc₁, he₁, h₁⟩ := hover
  obtain ⟨i₂, t₂, c₂, e₂, hc₂, he₂, h₂⟩ := hunder
  exact ⟨i₁, t₁, c₁, e₁, i₂, t₂, c₂, e₂, hb, ⟨hc₁, he₁⟩, ⟨hc₂, he₂⟩, h₁, h₂, hinter⟩

/-- A sign times itself is `1`. -/
theorem mul_self_of_abs_eq_one {e : ℝ} (he : |e| = 1) : e * e = 1 := by
  rcases (abs_eq (zero_le_one' ℝ)).1 he with rfl | rfl <;> norm_num

/-- A sign times a number of size at most `1` has size at most `1`. -/
theorem abs_mul_le_one_of_abs_eq_one {e s : ℝ} (he : |e| = 1) (hs : s ∈ Icc (-1 : ℝ) 1) :
    |e * s| ≤ 1 := by
  rw [abs_mul, he, one_mul]
  exact abs_le.2 hs

namespace IsCrossingAt

variable {n : ℕ} {b : Fin n → ℝ × ℝ → E3} {φ : E3 → E3} {i₁ i₂ : Fin n}
  {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ}

/-- A point of a band which lies in the ball lies on one of the two pieces of the crossing. -/
theorem cases (h : IsCrossingAt b φ i₁ t₁ c₁ e₁ i₂ t₂ c₂ e₂) {i : Fin n} {τ σ : ℝ}
    (hσ : |σ| ≤ 1) (hmem : b i (τ, σ) ∈ φ '' standardBall) :
    (i = i₁ ∧ ∃ t ∈ Icc (-3 : ℝ) 3, ∃ s ∈ Icc (-1 : ℝ) 1, ∃ k : ℤ,
        τ = t₁ + c₁ * t + k ∧ σ = e₁ * s) ∨
      (i = i₂ ∧ ∃ t ∈ Icc (-3 : ℝ) 3, ∃ s ∈ Icc (-1 : ℝ) 1, ∃ k : ℤ,
        τ = t₂ + c₂ * t + k ∧ σ = e₂ * s) := by
  obtain ⟨hb, ⟨-, he₁⟩, ⟨-, he₂⟩, h₁, h₂, hinter⟩ := h
  have hx : b i (τ, σ) ∈ bandSet b ∩ φ '' standardBall := ⟨⟨i, τ, σ, hσ, rfl⟩, hmem⟩
  rw [hinter, crossingTangle_inter_standardBall, image_union] at hx
  rcases hx with ⟨_, ⟨q, hq, rfl⟩, hq2⟩ | ⟨_, ⟨q, hq, rfl⟩, hq2⟩
  · left
    have e := h₁ q.1 hq.1 q.2 hq.2
    obtain ⟨hi, hs, k, hk⟩ := hb.2.2.2.1 i i₁ τ σ (t₁ + c₁ * q.1) (e₁ * q.2) hσ
      (abs_mul_le_one_of_abs_eq_one he₁ hq.2) (hq2.symm.trans e.symm)
    exact ⟨hi, q.1, hq.1, q.2, hq.2, -k, by push_cast; linarith, hs⟩
  · right
    have e := h₂ q.1 hq.1 q.2 hq.2
    obtain ⟨hi, hs, k, hk⟩ := hb.2.2.2.1 i i₂ τ σ (t₂ + c₂ * q.1) (e₂ * q.2) hσ
      (abs_mul_le_one_of_abs_eq_one he₂ hq.2) (hq2.symm.trans e.symm)
    exact ⟨hi, q.1, hq.1, q.2, hq.2, -k, by push_cast; linarith, hs⟩

variable {Ψ : ℝ → E3 → E3}

/-- The changed crossing on the piece of the upper band. -/
theorem flip_over (h : IsCrossingAt b φ i₁ t₁ c₁ e₁ i₂ t₂ c₂ e₂) (hΨ : IsCrossingFlip φ Ψ)
    (u : ℝ) {t s : ℝ} (ht : t ∈ Icc (-3 : ℝ) 3) (hs : s ∈ Icc (-1 : ℝ) 1) (k : ℤ) :
    Ψ u (b i₁ (t₁ + c₁ * t + k, e₁ * s)) = φ (crossingFlip u (overStrip (t, s))) := by
  rw [h.1.apply_add_int, h.2.2.2.1 t ht s hs, hΨ.2.2.2 u _ (overStrip_mem_standardBall ⟨ht, hs⟩)]

/-- The changed crossing on the piece of the lower band. -/
theorem flip_under (h : IsCrossingAt b φ i₁ t₁ c₁ e₁ i₂ t₂ c₂ e₂) (hΨ : IsCrossingFlip φ Ψ)
    (u : ℝ) {t s : ℝ} (ht : t ∈ Icc (-3 : ℝ) 3) (hs : s ∈ Icc (-1 : ℝ) 1) (k : ℤ) :
    Ψ u (b i₂ (t₂ + c₂ * t + k, e₂ * s)) = φ (crossingFlip u (underStrip (t, s))) := by
  rw [h.1.apply_add_int, h.2.2.2.2.1 t ht s hs,
    hΨ.2.2.2 u _ (underStrip_mem_standardBall ⟨ht, hs⟩)]

/-- The crossing flip with parameter `-1` is injective on the set swept out by the bands. -/
theorem injOn_flip (h : IsCrossingAt b φ i₁ t₁ c₁ e₁ i₂ t₂ c₂ e₂) (hΨ : IsCrossingFlip φ Ψ) :
    InjOn (Ψ (-1)) (bandSet b) := by
  have hu : |(-1 : ℝ)| ≤ 1 := by norm_num
  intro x hx y hy hxy
  by_cases hx' : x ∈ φ '' standardBall
  · have hy' : y ∈ φ '' standardBall := by
      rw [← hΨ.mem_image_iff hu, ← hxy, hΨ.mem_image_iff hu]
      exact hx'
    have hxT : x ∈ φ '' (crossingTangle ∩ standardBall) := by
      rw [← h.2.2.2.2.2]
      exact ⟨hx, hx'⟩
    have hyT : y ∈ φ '' (crossingTangle ∩ standardBall) := by
      rw [← h.2.2.2.2.2]
      exact ⟨hy, hy'⟩
    obtain ⟨p, hp, rfl⟩ := hxT
    obtain ⟨q, hq, rfl⟩ := hyT
    rw [hΨ.apply_neg_one hp, hΨ.apply_neg_one hq] at hxy
    have hrp : reflect p ∈ standardBall := by
      rw [← Curl.reflect_image_standardBall]
      exact mem_image_of_mem _ hp.2
    have hrq : reflect q ∈ standardBall := by
      rw [← Curl.reflect_image_standardBall]
      exact mem_image_of_mem _ hq.2
    rw [Curl.reflect_injective (hΨ.1.2.2 hrp hrq hxy)]
  · have hy' : y ∉ φ '' standardBall := by
      rw [← hΨ.mem_image_iff hu, ← hxy, hΨ.mem_image_iff hu]
      exact hx'
    rwa [hΨ.2.2.1 _ x hx', hΨ.2.2.1 _ y hy'] at hxy

/-- The changed family agrees with the old one near a point which is not sent into the
ball. -/
theorem flip_eventuallyEq (h : IsCrossingAt b φ i₁ t₁ c₁ e₁ i₂ t₂ c₂ e₂)
    (hΨ : IsCrossingFlip φ Ψ) (u : ℝ) {i : Fin n} {p : ℝ × ℝ}
    (hp : b i p ∉ φ '' standardBall) :
    (fun q => Ψ u (b i q)) =ᶠ[nhds p] b i := by
  have hopen : IsOpen {q : ℝ × ℝ | b i q ∉ φ '' standardBall} :=
    (hΨ.1.isClosed_image.isOpen_compl).preimage (h.1.continuous i)
  filter_upwards [hopen.mem_nhds hp] with q hq
  exact hΨ.2.2.1 u _ hq

end IsCrossingAt

/-! ### The differential on a rectangle -/

/-- The rectangle `[-3, 3] × [-1, 1]` has unique differentials. -/
theorem uniqueDiffOn_crossRect : UniqueDiffOn ℝ (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) :=
  (uniqueDiffOn_Icc (by norm_num)).prod (uniqueDiffOn_Icc (by norm_num))

/-- If a differentiable map `F` of the plane is, on the rectangle
`{(t₀ + c t, e s) | (t, s) ∈ [-3, 3] × [-1, 1]}`, the map `G` in the coordinates `(t, s)`, and
the differential of `G` at a point of `[-3, 3] × [-1, 1]` is injective, then so is the
differential of `F` at the corresponding point. -/
theorem injective_fderiv_of_eqOn_rect {F G : ℝ × ℝ → E3} (hF : Differentiable ℝ F)
    (hG : Differentiable ℝ G) {t₀ c e : ℝ} (hc : c ≠ 0) (he : e ≠ 0)
    (hFG : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1, F (t₀ + c * t, e * s) = G (t, s))
    {t s : ℝ} (ht : t ∈ Icc (-3 : ℝ) 3) (hs : s ∈ Icc (-1 : ℝ) 1)
    (hinj : Function.Injective (fderiv ℝ G (t, s))) :
    Function.Injective (fderiv ℝ F (t₀ + c * t, e * s)) := by
  set A : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (c • ContinuousLinearMap.id ℝ ℝ).prodMap (e • ContinuousLinearMap.id ℝ ℝ) with hA
  have hAapp : ∀ q : ℝ × ℝ, A q = (c * q.1, e * q.2) := fun q => by
    simp [hA, Prod.map]
  set a : ℝ × ℝ → ℝ × ℝ := fun q => (t₀, (0 : ℝ)) + A q with ha
  have haapp : ∀ q : ℝ × ℝ, a q = (t₀ + c * q.1, e * q.2) := fun q => by
    simp [ha, hAapp]
  have hda : ∀ q, HasFDerivAt a A q := fun q => (A.hasFDerivAt).const_add _
  have hcomp : HasFDerivAt (F ∘ a) ((fderiv ℝ F (a (t, s))).comp A) (t, s) :=
    (hF (a (t, s))).hasFDerivAt.comp (t, s) (hda (t, s))
  have hmem : ((t, s) : ℝ × ℝ) ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1 := ⟨ht, hs⟩
  have hud := uniqueDiffOn_crossRect (t, s) hmem
  have heq : EqOn (F ∘ a) G (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) := by
    rintro ⟨t', s'⟩ ⟨ht', hs'⟩
    show F (a (t', s')) = G (t', s')
    rw [haapp]
    exact hFG t' ht' s' hs'
  have h1 : fderivWithin ℝ (F ∘ a) (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) (t, s) =
      fderivWithin ℝ G (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) (t, s) :=
    fderivWithin_congr heq (heq hmem)
  rw [hcomp.differentiableAt.fderivWithin hud, (hG (t, s)).fderivWithin hud, hcomp.fderiv]
    at h1
  have h2 : Function.Injective ((fderiv ℝ F (a (t, s))).comp A) := by
    rw [h1]
    exact hinj
  have hAsurj : Function.Surjective A := by
    intro q
    refine ⟨(q.1 / c, q.2 / e), ?_⟩
    rw [hAapp]
    ext
    · simp only; field_simp
    · simp only; field_simp
  rw [← haapp (t, s)]
  intro v w hvw
  obtain ⟨v', rfl⟩ := hAsurj v
  obtain ⟨w', rfl⟩ := hAsurj w
  have := h2 (a₁ := v') (a₂ := w') (by simpa using hvw)
  rw [this]

/-- A differentiable map of the plane into `ℝ³` with a differentiable left inverse has injective
differential. -/
theorem injective_fderiv_of_leftInverse {S : ℝ × ℝ → E3} {g : E3 → ℝ × ℝ} {q : ℝ × ℝ}
    (hS : DifferentiableAt ℝ S q) (hg : DifferentiableAt ℝ g (S q)) (h : ∀ y, g (S y) = y) :
    Function.Injective (fderiv ℝ S q) := by
  have h3 : fderiv ℝ (g ∘ S) q = (fderiv ℝ g (S q)).comp (fderiv ℝ S q) := fderiv_comp q hg hS
  have h4 : g ∘ S = id := funext h
  rw [h4, fderiv_id] at h3
  have key : ∀ v, fderiv ℝ g (S q) (fderiv ℝ S q v) = v := fun v =>
    (DFunLike.congr_fun h3 v).symm
  intro v w hvw
  rw [← key v, ← key w, hvw]

/-- The lower band of the crossing with the other strand on top is a smooth map. -/
theorem contDiff_oppositeUnderStrip : ContDiff ℝ ∞ oppositeUnderStrip := by
  unfold oppositeUnderStrip
  refine (contDiff_euclidean (𝕜 := ℝ)).mpr fun k => ?_
  fin_cases k
  · exact contDiff_fst
  · exact contDiff_snd.div_const (4 : ℝ)
  · exact (contDiff_hill.comp contDiff_fst).neg

/-- The upper band of the crossing with the other strand on top is a smooth map. -/
theorem contDiff_oppositeOverStrip : ContDiff ℝ ∞ oppositeOverStrip := by
  unfold oppositeOverStrip
  refine (contDiff_euclidean (𝕜 := ℝ)).mpr fun k => ?_
  fin_cases k
  · exact contDiff_snd.div_const (4 : ℝ)
  · exact contDiff_fst
  · exact contDiff_hill.comp contDiff_fst

/-- The lower band of the crossing with the other strand on top has injective differential. -/
theorem injective_fderiv_oppositeUnderStrip (q : ℝ × ℝ) :
    Function.Injective (fderiv ℝ oppositeUnderStrip q) := by
  have hg : Differentiable ℝ fun p : E3 => ((p 0, 4 * p 1) : ℝ × ℝ) := by fun_prop
  refine injective_fderiv_of_leftInverse
    (contDiff_oppositeUnderStrip.differentiable (by simp) q) (hg _) fun y => ?_
  ext
  · simp [oppositeUnderStrip]
  · simp only [oppositeUnderStrip]
    simp
    ring

/-- The upper band of the crossing with the other strand on top has injective differential. -/
theorem injective_fderiv_oppositeOverStrip (q : ℝ × ℝ) :
    Function.Injective (fderiv ℝ oppositeOverStrip q) := by
  have hg : Differentiable ℝ fun p : E3 => ((p 1, 4 * p 0) : ℝ × ℝ) := by fun_prop
  refine injective_fderiv_of_leftInverse
    (contDiff_oppositeOverStrip.differentiable (by simp) q) (hg _) fun y => ?_
  ext
  · simp [oppositeOverStrip]
  · simp only [oppositeOverStrip]
    simp
    ring

/-- A sign is not zero. -/
theorem ne_zero_of_abs_eq_one {e : ℝ} (he : |e| = 1) : e ≠ 0 := by
  rintro rfl
  simp at he

/-- At the parameter `-1` the crossing flip carries the upper band of the standard crossing to
the lower band of the crossing with the other strand on top. -/
theorem crossingFlip_neg_one_overStrip {t s : ℝ} (hs : |s| ≤ 1) :
    crossingFlip (-1) (overStrip (t, s)) = oppositeUnderStrip (t, s) := by
  rw [crossingFlip_overStrip (-1) hs]
  ext k
  fin_cases k <;> simp [oppositeUnderStrip]

/-- At the parameter `-1` the crossing flip carries the lower band of the standard crossing to
the upper band of the crossing with the other strand on top. -/
theorem crossingFlip_neg_one_underStrip {t s : ℝ} (hs : |s| ≤ 1) :
    crossingFlip (-1) (underStrip (t, s)) = oppositeOverStrip (t, s) := by
  rw [crossingFlip_underStrip (-1) hs]
  ext k
  fin_cases k <;> simp [oppositeOverStrip]

namespace IsCrossingAt

variable {n : ℕ} {b : Fin n → ℝ × ℝ → E3} {φ : E3 → E3} {i₁ i₂ : Fin n}
  {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ} {Ψ : ℝ → E3 → E3}

/-- The changed family has injective differential on the bands. -/
theorem injective_fderiv_flip (h : IsCrossingAt b φ i₁ t₁ c₁ e₁ i₂ t₂ c₂ e₂)
    (hΨ : IsCrossingFlip φ Ψ) (i : Fin n) {τ σ : ℝ} (hσ : |σ| ≤ 1) :
    Function.Injective (fderiv ℝ (fun q => Ψ (-1) (b i q)) (τ, σ)) := by
  have hF : ∀ j, Differentiable ℝ (fun q => Ψ (-1) (b j q)) := fun j =>
    ((hΨ.contDiff_apply (-1)).comp (h.1.contDiff j)).differentiable (by simp)
  have hφd : Differentiable ℝ φ := hΨ.1.contDiff.differentiable (by simp)
  by_cases hmem : b i (τ, σ) ∈ φ '' standardBall
  · rcases h.cases hσ hmem with ⟨rfl, t, ht, s, hs, k, rfl, rfl⟩ |
      ⟨rfl, t, ht, s, hs, k, rfl, rfl⟩
    · have hSd : Differentiable ℝ oppositeUnderStrip :=
        contDiff_oppositeUnderStrip.differentiable (by simp)
      have e : t₁ + c₁ * t + (k : ℝ) = (t₁ + k) + c₁ * t := by ring
      rw [e]
      refine injective_fderiv_of_eqOn_rect (G := fun q => φ (oppositeUnderStrip q)) (hF i)
        (hφd.comp hSd) h.2.1.1 (ne_zero_of_abs_eq_one h.2.1.2) (fun t' ht' s' hs' => ?_) ht hs ?_
      · have e' : t₁ + (k : ℝ) + c₁ * t' = t₁ + c₁ * t' + k := by ring
        rw [e', h.flip_over hΨ (-1) ht' hs' k, crossingFlip_neg_one_overStrip (abs_le.2 hs')]
      · have hc : fderiv ℝ (fun q => φ (oppositeUnderStrip q)) (t, s) =
            (fderiv ℝ φ (oppositeUnderStrip (t, s))).comp (fderiv ℝ oppositeUnderStrip (t, s)) :=
          fderiv_comp (t, s) (hφd _) (hSd _)
        rw [hc]
        exact (hΨ.1.injective_fderiv _).comp (injective_fderiv_oppositeUnderStrip _)
    · have hSd : Differentiable ℝ oppositeOverStrip :=
        contDiff_oppositeOverStrip.differentiable (by simp)
      have e : t₂ + c₂ * t + (k : ℝ) = (t₂ + k) + c₂ * t := by ring
      rw [e]
      refine injective_fderiv_of_eqOn_rect (G := fun q => φ (oppositeOverStrip q)) (hF i)
        (hφd.comp hSd) h.2.2.1.1 (ne_zero_of_abs_eq_one h.2.2.1.2) (fun t' ht' s' hs' => ?_)
        ht hs ?_
      · have e' : t₂ + (k : ℝ) + c₂ * t' = t₂ + c₂ * t' + k := by ring
        rw [e', h.flip_under hΨ (-1) ht' hs' k, crossingFlip_neg_one_underStrip (abs_le.2 hs')]
      · have hc : fderiv ℝ (fun q => φ (oppositeOverStrip q)) (t, s) =
            (fderiv ℝ φ (oppositeOverStrip (t, s))).comp (fderiv ℝ oppositeOverStrip (t, s)) :=
          fderiv_comp (t, s) (hφd _) (hSd _)
        rw [hc]
        exact (hΨ.1.injective_fderiv _).comp (injective_fderiv_oppositeOverStrip _)
  · rw [(h.flip_eventuallyEq hΨ (-1) hmem).fderiv_eq]
    have := h.1.2.2.1 i τ σ hσ
    rwa [mfderiv_eq_fderiv] at this

/-- **Changing a crossing of a family of bands.**  The family of bands with the crossing flip
of parameter `-1` applied is a family of bands. -/
theorem isBandFamily_flip (h : IsCrossingAt b φ i₁ t₁ c₁ e₁ i₂ t₂ c₂ e₂)
    (hΨ : IsCrossingFlip φ Ψ) : IsBandFamily 𝓘(ℝ, E3) (fun i q => Ψ (-1) (b i q)) := by
  have hb := h.1
  refine ⟨fun i => contMDiff_iff_contDiff.2 ((hΨ.contDiff_apply (-1)).comp (hb.contDiff i)),
    fun i s t => ?_, fun i s t ht => ?_, fun i j s t s' t' ht ht' heq => ?_,
    fun i s t ht => BoundarylessManifold.isInteriorPoint⟩
  · show Ψ (-1) (b i (s + 1, t)) = Ψ (-1) (b i (s, t))
    rw [hb.2.1]
  · rw [mfderiv_eq_fderiv]
    exact h.injective_fderiv_flip hΨ i ht
  · exact hb.2.2.2.1 i j s t s' t' ht ht'
      (h.injOn_flip hΨ ⟨i, s, t, ht, rfl⟩ ⟨j, s', t', ht', rfl⟩ heq)

/-- The family with the crossing changed sweeps out the old set outside the ball and the
crossing with the other strand on top inside. -/
theorem bandSet_flip (h : IsCrossingAt b φ i₁ t₁ c₁ e₁ i₂ t₂ c₂ e₂) (hΨ : IsCrossingFlip φ Ψ) :
    bandSet (fun i q => Ψ (-1) (b i q)) =
      (bandSet b \ φ '' standardBall) ∪ φ '' (oppositeCrossingTangle ∩ standardBall) := by
  have hsplit : Ψ (-1) '' bandSet b = Ψ (-1) '' ((bandSet b \ φ '' standardBall) ∪
      φ '' (crossingTangle ∩ standardBall)) := by
    rw [← h.2.2.2.2.2, sdiff_union_inter]
  rw [bandSet_comp, hsplit, image_union]
  congr 1
  · have he : EqOn (Ψ (-1)) id (bandSet b \ φ '' standardBall) := fun x hx =>
      hΨ.2.2.1 _ x hx.2
    rw [he.image_eq, image_id]
  · rw [image_image]
    have he : EqOn (fun p => Ψ (-1) (φ p)) (fun p => φ (reflect p))
        (crossingTangle ∩ standardBall) := fun p hp => hΨ.apply_neg_one hp
    rw [he.image_eq, ← image_image φ reflect, image_inter Curl.reflect_injective,
      Curl.reflect_image_crossingTangle, Curl.reflect_image_standardBall]

/-- Changing the crossing in one ball keeps the crossing in a ball disjoint from it. -/
theorem flip_of_disjoint {φ' : E3 → E3} {j₁ j₂ : Fin n} {s₁ d₁ f₁ s₂ d₂ f₂ : ℝ}
    (h : IsCrossingAt b φ i₁ t₁ c₁ e₁ i₂ t₂ c₂ e₂) (hΨ : IsCrossingFlip φ Ψ)
    (h' : IsCrossingAt b φ' j₁ s₁ d₁ f₁ j₂ s₂ d₂ f₂)
    (hd : Disjoint (φ '' standardBall) (φ' '' standardBall)) :
    IsCrossingAt (fun i q => Ψ (-1) (b i q)) φ' j₁ s₁ d₁ f₁ j₂ s₂ d₂ f₂ := by
  refine ⟨h.isBandFamily_flip hΨ, h'.2.1, h'.2.2.1, fun t ht s hs => ?_, fun t ht s hs => ?_, ?_⟩
  · show Ψ (-1) (b j₁ (s₁ + d₁ * t, f₁ * s)) = φ' (overStrip (t, s))
    rw [h'.2.2.2.1 t ht s hs]
    exact hΨ.2.2.1 _ _ (disjoint_right.1 hd
      (mem_image_of_mem _ (overStrip_mem_standardBall ⟨ht, hs⟩)))
  · show Ψ (-1) (b j₂ (s₂ + d₂ * t, f₂ * s)) = φ' (underStrip (t, s))
    rw [h'.2.2.2.2.1 t ht s hs]
    exact hΨ.2.2.1 _ _ (disjoint_right.1 hd
      (mem_image_of_mem _ (underStrip_mem_standardBall ⟨ht, hs⟩)))
  · rw [h.bandSet_flip hΨ, ← h'.2.2.2.2.2]
    ext x
    constructor
    · rintro ⟨hx | hx, hx'⟩
      · exact ⟨hx.1, hx'⟩
      · exact absurd (image_mono inter_subset_right hx) (disjoint_right.1 hd hx')
    · rintro ⟨hx, hx'⟩
      exact ⟨Or.inl ⟨hx, disjoint_right.1 hd hx'⟩, hx'⟩

end IsCrossingAt

end Skein
