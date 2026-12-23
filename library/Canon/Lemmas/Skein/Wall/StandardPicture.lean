/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.StandardRibbon

/-!
# The standard pictures at the boundary in coordinates

The standard half-ball, the two standard strands and the standard cap of the pictures of the
boundary relations of the stated skein module (`Canon/Skein/Stated.lean`) are sets of the
thickened half-plane.  Here they are read in the coordinates `((x₀, x₁), h)`: their images under
a chart `ψ × f` are the images under `Skein.KRel.halfChart ψ f` of a box, of the two rectangles
of the strands (`Skein.KRel.upperStrandCurve`, `Skein.KRel.lowerStrandCurve`) and of the
rectangle of the cap (`Skein.KRel.capCurve`).

## Main results

* `Skein.KRel.image_prodMap_eq_image_halfChart`: the image of a set under `ψ × f` is the image
  of its coordinates under `halfChart ψ f`.
* `Skein.KRel.halfZoneCoord_image_standardHalfBall`, `halfZoneCoord_image_halfBall_le`,
  `halfZoneCoord_image_endStrands`, `halfZoneCoord_image_endCap`: the standard sets in
  coordinates.
* `Skein.KRel.injOn_halfChart`: `halfChart ψ f` is injective on the box of the half-ball.
* `Skein.KRel.image_standardHalfBall_eq`, `Skein.KRel.image_halfBall_le_eq`: the image of the
  half-ball, and of its part `x₀ ≤ β`, under `ψ × f`.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

variable {S : Type*}

/-- The standard half-ball in the coordinates `((x₀, x₁), h)`: the box
`[0, 3] × [-3, 3] × [-3, 3]`. -/
def halfBox : Set ((ℝ × ℝ) × ℝ) :=
  {z | 0 ≤ z.1.1 ∧ z.1.1 ≤ 3 ∧ |z.1.2| ≤ 3 ∧ z.2 ∈ Icc (-3 : ℝ) 3}

/-- The rectangle of parameters of a standard strand inside the half-ball. -/
def strandRect : Set (ℝ × ℝ) :=
  Icc (0 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1

/-- The rectangle of parameters of the standard cap inside the half-ball. -/
def capRect : Set (ℝ × ℝ) :=
  Icc (-√(3 / 2)) (√(3 / 2)) ×ˢ Icc (-1 : ℝ) 1

theorem halfBox_subset_halfZone : halfBox ⊆ halfZone := fun _ hz => hz.1

/-- A point lies in the coordinates of a set of the thickened half-plane iff it has a
nonnegative first coordinate and is a point of the set. -/
theorem mem_image_halfZoneCoord {X : Set (EuclideanHalfSpace 2 × ℝ)} {z : (ℝ × ℝ) × ℝ} :
    z ∈ halfZoneCoord '' X ↔ z ∈ halfZone ∧ halfZonePt z ∈ X := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨y.1.2, ?_⟩
    rwa [halfZonePt_halfZoneCoord]
  · rintro ⟨hz, hX⟩
    exact ⟨_, hX, halfZoneCoord_halfZonePt hz⟩

/-- The image of a set under the chart `ψ × f` is the image of its coordinates under
`halfChart ψ f`. -/
theorem image_prodMap_eq_image_halfChart (ψ : EuclideanHalfSpace 2 → S) (f : ℝ → ℝ)
    (X : Set (EuclideanHalfSpace 2 × ℝ)) :
    Prod.map ψ f '' X = halfChart ψ f '' (halfZoneCoord '' X) := by
  rw [image_image]
  refine image_congr fun y _ => ?_
  rw [halfChart_eq, halfZonePt_halfZoneCoord]

theorem halfZonePt_mem_standardHalfBall_iff {z : (ℝ × ℝ) × ℝ} (hz : z ∈ halfZone) :
    halfZonePt z ∈ standardHalfBall ↔ z ∈ halfBox := by
  have hz' : (0 : ℝ) ≤ z.1.1 := hz
  constructor
  · rintro ⟨h1, h2⟩
    have h10 := h1 0
    have h11 := h1 1
    change |(halfPlanePt z.1.1 z.1.2).val 0| ≤ 3 at h10
    change |(halfPlanePt z.1.1 z.1.2).val 1| ≤ 3 at h11
    rw [halfPlanePt_val_zero, max_eq_left hz', abs_of_nonneg hz'] at h10
    rw [halfPlanePt_val_one] at h11
    exact ⟨hz', h10, h11, h2⟩
  · rintro ⟨-, h1, h2, h3⟩
    exact ⟨halfPlanePt_mem_standardHalfDisc h1 h2, h3⟩

/-- The standard half-ball in coordinates. -/
theorem halfZoneCoord_image_standardHalfBall : halfZoneCoord '' standardHalfBall = halfBox := by
  ext z
  rw [mem_image_halfZoneCoord]
  constructor
  · rintro ⟨hz, h⟩
    exact (halfZonePt_mem_standardHalfBall_iff hz).1 h
  · intro h
    exact ⟨halfBox_subset_halfZone h, (halfZonePt_mem_standardHalfBall_iff
      (halfBox_subset_halfZone h)).2 h⟩

/-- The part `x₀ ≤ β` of the standard half-ball in coordinates. -/
theorem halfZoneCoord_image_halfBall_le (β : ℝ) :
    halfZoneCoord '' (standardHalfBall ∩ {p | p.1.1 0 ≤ β}) = halfBox ∩ {z | z.1.1 ≤ β} := by
  ext z
  rw [mem_image_halfZoneCoord]
  constructor
  · rintro ⟨hz, h, hβ⟩
    have hz' : (0 : ℝ) ≤ z.1.1 := hz
    refine ⟨(halfZonePt_mem_standardHalfBall_iff hz).1 h, ?_⟩
    change (halfPlanePt z.1.1 z.1.2).val 0 ≤ β at hβ
    rwa [halfPlanePt_val_zero, max_eq_left hz'] at hβ
  · rintro ⟨h, hβ⟩
    have hz := halfBox_subset_halfZone h
    have hz' : (0 : ℝ) ≤ z.1.1 := hz
    refine ⟨hz, (halfZonePt_mem_standardHalfBall_iff hz).2 h, ?_⟩
    change (halfPlanePt z.1.1 z.1.2).val 0 ≤ β
    rwa [halfPlanePt_val_zero, max_eq_left hz']

theorem upperStrandCurve_mem_halfBox {p : ℝ × ℝ} (hp : p ∈ strandRect) :
    upperStrandCurve p ∈ halfBox := by
  obtain ⟨⟨h0, h3⟩, hs1, hs2⟩ := hp
  have ht0 := Real.smoothTransition.nonneg (1 - p.1)
  have ht1 := Real.smoothTransition.le_one (1 - p.1)
  refine ⟨h0, h3, ?_, ?_, ?_⟩
  · change |(-1 : ℝ)| ≤ 3
    norm_num
  · change (-3 : ℝ) ≤ Real.smoothTransition (1 - p.1) + p.2 / 4
    linarith
  · change Real.smoothTransition (1 - p.1) + p.2 / 4 ≤ 3
    linarith

theorem lowerStrandCurve_mem_halfBox {p : ℝ × ℝ} (hp : p ∈ strandRect) :
    lowerStrandCurve p ∈ halfBox := by
  obtain ⟨⟨h0, h3⟩, hs1, hs2⟩ := hp
  refine ⟨h0, h3, ?_, ?_, ?_⟩
  · change |(1 : ℝ)| ≤ 3
    norm_num
  · change (-3 : ℝ) ≤ p.2 / 4
    linarith
  · change p.2 / 4 ≤ 3
    linarith

/-- The standard strands inside the standard half-ball in coordinates. -/
theorem halfZoneCoord_image_endStrands :
    halfZoneCoord '' (endStrands ∩ standardHalfBall) =
      upperStrandCurve '' strandRect ∪ lowerStrandCurve '' strandRect := by
  ext z
  rw [mem_image_halfZoneCoord]
  constructor
  · rintro ⟨hz, hs, hB⟩
    have hz' : (0 : ℝ) ≤ z.1.1 := hz
    obtain ⟨-, h3, -, -⟩ := (halfZonePt_mem_standardHalfBall_iff hz).1 hB
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      change (halfPlanePt z.1.1 z.1.2).val 1 = -1 at h1
      change |z.2 - Real.smoothTransition (1 - (halfPlanePt z.1.1 z.1.2).val 0)| ≤ 1 / 4 at h2
      rw [halfPlanePt_val_one] at h1
      rw [halfPlanePt_val_zero, max_eq_left hz'] at h2
      have h2' := abs_le.1 h2
      refine ⟨(z.1.1, 4 * (z.2 - Real.smoothTransition (1 - z.1.1))),
        ⟨⟨hz', h3⟩, by linarith [h2'.1], by linarith [h2'.2]⟩, ?_⟩
      refine Prod.ext (Prod.ext rfl h1.symm) ?_
      change Real.smoothTransition (1 - z.1.1) +
        4 * (z.2 - Real.smoothTransition (1 - z.1.1)) / 4 = z.2
      ring
    · right
      change (halfPlanePt z.1.1 z.1.2).val 1 = 1 at h1
      change |z.2| ≤ 1 / 4 at h2
      rw [halfPlanePt_val_one] at h1
      have h2' := abs_le.1 h2
      refine ⟨(z.1.1, 4 * z.2), ⟨⟨hz', h3⟩, by linarith [h2'.1], by linarith [h2'.2]⟩, ?_⟩
      refine Prod.ext (Prod.ext rfl h1.symm) ?_
      change 4 * z.2 / 4 = z.2
      ring
  · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · have hb := upperStrandCurve_mem_halfBox hp
      have hz := halfBox_subset_halfZone hb
      refine ⟨hz, ?_, (halfZonePt_mem_standardHalfBall_iff hz).2 hb⟩
      left
      refine ⟨rfl, ?_⟩
      change |Real.smoothTransition (1 - p.1) + p.2 / 4 -
        Real.smoothTransition (1 - (halfPlanePt p.1 (-1)).val 0)| ≤ 1 / 4
      rw [halfPlanePt_val_zero, max_eq_left hp.1.1, abs_le]
      constructor <;> linarith [hp.2.1, hp.2.2]
    · have hb := lowerStrandCurve_mem_halfBox hp
      have hz := halfBox_subset_halfZone hb
      refine ⟨hz, ?_, (halfZonePt_mem_standardHalfBall_iff hz).2 hb⟩
      right
      refine ⟨rfl, ?_⟩
      change |p.2 / 4| ≤ 1 / 4
      rw [abs_le]
      constructor <;> linarith [hp.2.1, hp.2.2]

/-- The standard cap inside the standard half-ball in coordinates. -/
theorem halfZoneCoord_image_endCap :
    halfZoneCoord '' (endCap ∩ standardHalfBall) = capCurve '' capRect := by
  rw [endCap_inter_standardHalfBall_eq, image_image]
  ext z
  constructor
  · rintro ⟨⟨q, h⟩, ⟨hq, hh⟩, rfl⟩
    refine ⟨(q, 4 * h), ⟨hq, by linarith [hh.1], by linarith [hh.2]⟩, ?_⟩
    have h0 : (halfPlanePt (3 / 2 + q ^ 2) (capCoord q)).val 0 = 3 / 2 + q ^ 2 := by
      rw [halfPlanePt_val_zero, max_eq_left (by positivity)]
    refine Prod.ext (Prod.ext h0.symm rfl) ?_
    change 4 * h / 4 = h
    ring
  · rintro ⟨⟨q, s⟩, ⟨hq, hs⟩, rfl⟩
    refine ⟨(q, s / 4), ⟨hq, by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
    have h0 : (halfPlanePt (3 / 2 + q ^ 2) (capCoord q)).val 0 = 3 / 2 + q ^ 2 := by
      rw [halfPlanePt_val_zero, max_eq_left (by positivity)]
    exact Prod.ext (Prod.ext h0 rfl) rfl

/-- `halfChart ψ f` is injective on the box of the half-ball. -/
theorem injOn_halfChart {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ}
    (hψ : InjOn ψ standardHalfDisc) (hf' : ∀ h, 0 < deriv f h) :
    InjOn (halfChart ψ f) halfBox := by
  intro z hz w hw e
  have hz' := halfBox_subset_halfZone hz
  have hw' := halfBox_subset_halfZone hw
  have h1 := injOn_prodMap_standardHalfBall hψ hf'
    ((halfZonePt_mem_standardHalfBall_iff hz').2 hz)
    ((halfZonePt_mem_standardHalfBall_iff hw').2 hw) e
  rw [← halfZoneCoord_halfZonePt hz', ← halfZoneCoord_halfZonePt hw', h1]

/-- The coordinates of the part of a set where `x₀` has a property. -/
theorem halfZoneCoord_image_inter (X : Set (EuclideanHalfSpace 2 × ℝ)) (P : ℝ → Prop) :
    halfZoneCoord '' (X ∩ {p | P (p.1.1 0)}) = halfZoneCoord '' X ∩ {z | P z.1.1} := by
  ext z
  simp only [mem_image_halfZoneCoord, mem_inter_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨hz, hX, hP⟩
    have hz' : (0 : ℝ) ≤ z.1.1 := hz
    refine ⟨⟨hz, hX⟩, ?_⟩
    change P ((halfPlanePt z.1.1 z.1.2).val 0) at hP
    rwa [halfPlanePt_val_zero, max_eq_left hz'] at hP
  · rintro ⟨⟨hz, hX⟩, hP⟩
    have hz' : (0 : ℝ) ≤ z.1.1 := hz
    refine ⟨hz, hX, ?_⟩
    change P ((halfPlanePt z.1.1 z.1.2).val 0)
    rwa [halfPlanePt_val_zero, max_eq_left hz']

theorem capCurve_mem_halfBox_of_sq_le {p : ℝ × ℝ} (hp : p.1 ^ 2 ≤ 3 / 2)
    (hp2 : p.2 ∈ Icc (-1 : ℝ) 1) :
    capCurve p ∈ halfBox := by
  have h1 : capCoord p.1 ^ 2 ≤ 1 := by
    rw [capCoord_sq]
    exact capProfile_le_one _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change (0 : ℝ) ≤ 3 / 2 + p.1 ^ 2
    positivity
  · change 3 / 2 + p.1 ^ 2 ≤ 3
    linarith
  · change |capCoord p.1| ≤ 3
    exact abs_le_three_of_sq_le_one h1
  · change (-3 : ℝ) ≤ p.2 / 4
    linarith [hp2.1]
  · change p.2 / 4 ≤ 3
    linarith [hp2.2]

variable (ψ : EuclideanHalfSpace 2 → S) (f : ℝ → ℝ)

/-- Where `x₀ ≥ 2` the upper strand is the cap. -/
theorem upperStrand_eq_capRibbon {x : ℝ} (hx : 2 ≤ x) (s : ℝ) :
    upperStrand ψ f (x, s) = capRibbon ψ f (-√(x - 3 / 2), s) := by
  have h0 : (0 : ℝ) ≤ x - 3 / 2 := by linarith
  have hpos : 0 < √(x - 3 / 2) := Real.sqrt_pos.2 (by linarith)
  have hsq : (-√(x - 3 / 2)) ^ 2 = x - 3 / 2 := by rw [neg_sq, Real.sq_sqrt h0]
  rw [capRibbon_eq_upperStrand ψ f (by linarith) (by rw [hsq]; linarith), hsq]
  congr 2
  ring

/-- Where `x₀ ≥ 2` the lower strand is the cap. -/
theorem lowerStrand_eq_capRibbon {x : ℝ} (hx : 2 ≤ x) (s : ℝ) :
    lowerStrand ψ f (x, s) = capRibbon ψ f (√(x - 3 / 2), s) := by
  have h0 : (0 : ℝ) ≤ x - 3 / 2 := by linarith
  have hpos : 0 < √(x - 3 / 2) := Real.sqrt_pos.2 (by linarith)
  have hsq : √(x - 3 / 2) ^ 2 = x - 3 / 2 := Real.sq_sqrt h0
  rw [capRibbon_eq_lowerStrand ψ f hpos (by rw [hsq]; linarith), hsq]
  congr 2
  ring

/-- The image of the upper end is the end of the upper strand. -/
theorem image_upperEnd_eq_upperStrand :
    Prod.map ψ f '' upperEnd = (fun s => upperStrand ψ f (0, s)) '' Icc (-1 : ℝ) 1 := by
  rw [image_upperEnd]
  ext y
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨4 * (t - 1), ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
    change (ψ (halfPlanePt 0 (-1)), f (Real.smoothTransition (1 - 0) + 4 * (t - 1) / 4)) = _
    rw [sub_zero, Real.smoothTransition.one_of_one_le le_rfl]
    congr 2
    ring
  · rintro ⟨s, hs, rfl⟩
    refine ⟨1 + s / 4, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
    change _ = (ψ (halfPlanePt 0 (-1)), f (Real.smoothTransition (1 - 0) + s / 4))
    rw [sub_zero, Real.smoothTransition.one_of_one_le le_rfl]

/-- The image of the lower end is the end of the lower strand. -/
theorem image_lowerEnd_eq_lowerStrand :
    Prod.map ψ f '' lowerEnd = (fun s => lowerStrand ψ f (0, s)) '' Icc (-1 : ℝ) 1 := by
  rw [image_lowerEnd]
  ext y
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨4 * t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
    change (ψ (halfPlanePt 0 1), f (4 * t / 4)) = _
    congr 2
    ring
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s / 4, ⟨by linarith [hs.1], by linarith [hs.2]⟩, rfl⟩

/-- The image of the standard half-ball under the chart, in coordinates. -/
theorem image_standardHalfBall_eq (ψ : EuclideanHalfSpace 2 → S) (f : ℝ → ℝ) :
    Prod.map ψ f '' standardHalfBall = halfChart ψ f '' halfBox := by
  rw [image_prodMap_eq_image_halfChart, halfZoneCoord_image_standardHalfBall]

/-- The image of the part `x₀ ≤ β` of the standard half-ball under the chart, in coordinates. -/
theorem image_halfBall_le_eq (ψ : EuclideanHalfSpace 2 → S) (f : ℝ → ℝ) (β : ℝ) :
    Prod.map ψ f '' (standardHalfBall ∩ {p | p.1.1 0 ≤ β}) =
      halfChart ψ f '' (halfBox ∩ {z | z.1.1 ≤ β}) := by
  rw [image_prodMap_eq_image_halfChart, halfZoneCoord_image_halfBall_le]

end Skein.KRel
