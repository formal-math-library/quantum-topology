/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.StrandParam
import Canon.Lemmas.Skein.Wall.Ends
import Canon.Lemmas.Skein.Wall.Basic

/-!
# The zones of a parametrisation with standard strands

Let `(c, a)` be a parametrisation with standard strands in the picture `(ψ, f)`
(`Skein.KRel.IsStrandParam`).  Inside the zone `x₀ ≤ 5/2` of the half-ball of the picture the
points of its bands are the points of the two strands, and their parameters are known: this
file reads off the consequences which the surgery at the cap uses.

## Main results

* `Skein.KRel.IsStrandParam.eq_of_eq_halfChart`: a point of a rectangle in the zone is a point
  of a strand, with its parameters.
* `Skein.KRel.IsStrandParam.closed_ne_halfChart`: the closed bands do not meet the zone.
* `Skein.KRel.IsStrandParam.ne_and_lt`: the two strands end in different ends, the speeds are
  larger than `5/2`, and two strands on one rectangle have disjoint zones.
* `Skein.KRel.IsStrandParam.eq_diff_union_cap`: the bands of the third tangle of the picture.
* `Skein.KRel.IsStrandParam.transversal_mem`: transversals through the zone lie in the zone.
* `Skein.KRel.IsStrandParam.ends_eq`: the states of the third tangle of the picture.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ} {n m : ℕ}
  {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ} {ju jl : Fin m} {eu el : Bool}
  {μu μl : ℝ}

namespace IsStrandParam

section

variable (h : IsStrandParam o ψ f c a ju jl eu el μu μl)
include h

theorem injOn_chart : InjOn ψ standardHalfDisc :=
  h.chart.2.2.1

theorem speed_upper_pos : 0 < μu :=
  lt_of_lt_of_le (by norm_num) h.speed_upper

theorem speed_lower_pos : 0 < μl :=
  lt_of_lt_of_le (by norm_num) h.speed_lower

/-- A point of the bands in the half-ball is a point of one of the two strands. -/
theorem exists_strandCurve {y : S × ℝ} (hy : y ∈ bandSystemSet c a) {z : (ℝ × ℝ) × ℝ}
    (hz : z ∈ halfBox) (he : y = halfChart ψ f z) :
    (∃ p ∈ strandRect, z = upperStrandCurve p) ∨ ∃ p ∈ strandRect, z = lowerStrandCurve p := by
  have hmem : y ∈ bandSystemSet c a ∩ Prod.map ψ f '' standardHalfBall := by
    refine ⟨hy, ?_⟩
    rw [image_standardHalfBall_eq]
    exact ⟨z, hz, he.symm⟩
  rw [h.inter, image_prodMap_eq_image_halfChart, halfZoneCoord_image_endStrands] at hmem
  obtain ⟨z', hz', he'⟩ := hmem
  have hinj := injOn_halfChart h.injOn_chart h.height.2
  rcases hz' with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
  · exact Or.inl ⟨p, hp, (hinj (upperStrandCurve_mem_halfBox hp) hz (he'.trans he)).symm⟩
  · exact Or.inr ⟨p, hp, (hinj (lowerStrandCurve_mem_halfBox hp) hz (he'.trans he)).symm⟩

/-- The rectangle `ju` at the distance `x / μu` from its end `eu` is the upper strand over
`x₀ = x`, for `x ≤ 5/2`. -/
theorem upper' {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (5 / 2)) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    a ju (fromEnd eu (x / μu), s) = upperStrand ψ f (x, s) := by
  have hμ := h.speed_upper_pos
  have h1 := h.upper (x / μu) ⟨div_nonneg hx.1 hμ.le, div_le_div_of_nonneg_right hx.2 hμ.le⟩ s hs
  rwa [mul_div_cancel₀ _ hμ.ne'] at h1

/-- The rectangle `jl` at the distance `x / μl` from its end `el` is the lower strand over
`x₀ = x`, for `x ≤ 5/2`. -/
theorem lower' {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (5 / 2)) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    a jl (fromEnd el (x / μl), s) = lowerStrand ψ f (x, s) := by
  have hμ := h.speed_lower_pos
  have h1 := h.lower (x / μl) ⟨div_nonneg hx.1 hμ.le, div_le_div_of_nonneg_right hx.2 hμ.le⟩ s hs
  rwa [mul_div_cancel₀ _ hμ.ne'] at h1

theorem fromEnd_upper_mem {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (5 / 2)) {s : ℝ}
    (hs : s ∈ Icc (-1 : ℝ) 1) : (fromEnd eu (x / μu), s) ∈ bandRect := by
  have hμ := h.speed_upper_pos
  exact ⟨fromEnd_mem_Icc eu ⟨div_nonneg hx.1 hμ.le,
    (div_le_one hμ).2 (hx.2.trans h.speed_upper)⟩, hs⟩

theorem fromEnd_lower_mem {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (5 / 2)) {s : ℝ}
    (hs : s ∈ Icc (-1 : ℝ) 1) : (fromEnd el (x / μl), s) ∈ bandRect := by
  have hμ := h.speed_lower_pos
  exact ⟨fromEnd_mem_Icc el ⟨div_nonneg hx.1 hμ.le,
    (div_le_one hμ).2 (hx.2.trans h.speed_lower)⟩, hs⟩

/-- **The points of the rectangles in the zone `x₀ ≤ 5/2` of the half-ball** are the points of
the two standard strands, with their parameters. -/
theorem eq_of_eq_halfChart {j : Fin m} {p : ℝ × ℝ} (hp : p ∈ bandRect) {z : (ℝ × ℝ) × ℝ}
    (hz : z ∈ halfBox) (hz52 : z.1.1 ≤ 5 / 2) (he : a j p = halfChart ψ f z) :
    (j = ju ∧ p.1 = fromEnd eu (z.1.1 / μu) ∧ z = upperStrandCurve (z.1.1, p.2)) ∨
      (j = jl ∧ p.1 = fromEnd el (z.1.1 / μl) ∧ z = lowerStrandCurve (z.1.1, p.2)) := by
  have hy : a j p ∈ bandSystemSet c a :=
    Or.inr (mem_iUnion.2 ⟨j, p, hp, rfl⟩)
  have hinj := h.param.1.2.2.2.1
  rcases h.exists_strandCurve hy hz he with ⟨⟨x, s⟩, hq, rfl⟩ | ⟨⟨x, s⟩, hq, rfl⟩
  · left
    have hx : x ∈ Icc (0 : ℝ) (5 / 2) := ⟨hq.1.1, hz52⟩
    have h1 : a j p = a ju (fromEnd eu (x / μu), s) := by rw [h.upper' hx hq.2, he]; rfl
    obtain ⟨rfl, rfl⟩ := hinj j ju p hp _ (h.fromEnd_upper_mem hx hq.2) h1
    exact ⟨rfl, rfl, rfl⟩
  · right
    have hx : x ∈ Icc (0 : ℝ) (5 / 2) := ⟨hq.1.1, hz52⟩
    have h1 : a j p = a jl (fromEnd el (x / μl), s) := by rw [h.lower' hx hq.2, he]; rfl
    obtain ⟨rfl, rfl⟩ := hinj j jl p hp _ (h.fromEnd_lower_mem hx hq.2) h1
    exact ⟨rfl, rfl, rfl⟩

/-- The closed bands do not meet the zone `x₀ ≤ 5/2` of the half-ball. -/
theorem closed_ne_halfChart (i : Fin n) (s : ℝ) {t : ℝ} (ht : |t| ≤ 1) {z : (ℝ × ℝ) × ℝ}
    (hz : z ∈ halfBox) (hz52 : z.1.1 ≤ 5 / 2) : c i (s, t) ≠ halfChart ψ f z := by
  intro he
  have hc : c i (s, t) ∈ bandSet c := ⟨i, s, t, ht, rfl⟩
  have hdisj := h.param.1.2.2.2.2.2
  rcases h.exists_strandCurve (Or.inl hc) hz he with ⟨⟨x, s'⟩, hq, rfl⟩ | ⟨⟨x, s'⟩, hq, rfl⟩
  · have hx : x ∈ Icc (0 : ℝ) (5 / 2) := ⟨hq.1.1, hz52⟩
    refine Set.disjoint_left.1 hdisj hc (mem_iUnion.2 ⟨ju, _, h.fromEnd_upper_mem hx hq.2, ?_⟩)
    rw [h.upper' hx hq.2, he]
    rfl
  · have hx : x ∈ Icc (0 : ℝ) (5 / 2) := ⟨hq.1.1, hz52⟩
    refine Set.disjoint_left.1 hdisj hc (mem_iUnion.2 ⟨jl, _, h.fromEnd_lower_mem hx hq.2, ?_⟩)
    rw [h.lower' hx hq.2, he]
    rfl

/-- The points of the upper strand in the half-ball are points of the bands. -/
theorem upperStrand_mem {p : ℝ × ℝ} (hp : p ∈ strandRect) :
    upperStrand ψ f p ∈ bandSystemSet c a := by
  have h1 : upperStrand ψ f p ∈ Prod.map ψ f '' (endStrands ∩ standardHalfBall) := by
    rw [image_prodMap_eq_image_halfChart, halfZoneCoord_image_endStrands]
    exact ⟨_, Or.inl ⟨p, hp, rfl⟩, rfl⟩
  rw [← h.inter] at h1
  exact h1.1

/-- The points of the lower strand in the half-ball are points of the bands. -/
theorem lowerStrand_mem {p : ℝ × ℝ} (hp : p ∈ strandRect) :
    lowerStrand ψ f p ∈ bandSystemSet c a := by
  have h1 : lowerStrand ψ f p ∈ Prod.map ψ f '' (endStrands ∩ standardHalfBall) := by
    rw [image_prodMap_eq_image_halfChart, halfZoneCoord_image_endStrands]
    exact ⟨_, Or.inr ⟨p, hp, rfl⟩, rfl⟩
  rw [← h.inter] at h1
  exact h1.1

/-- A point of the upper strand is not a point of the lower strand. -/
theorem upperStrand_ne_lowerStrand {p p' : ℝ × ℝ} (hp : p ∈ strandRect) (hp' : p' ∈ strandRect) :
    upperStrand ψ f p ≠ lowerStrand ψ f p' := by
  intro e
  have h1 := injOn_halfChart h.injOn_chart h.height.2 (upperStrandCurve_mem_halfBox hp)
    (lowerStrandCurve_mem_halfBox hp') e
  have h2 : (-1 : ℝ) = 1 := congrArg (fun z : (ℝ × ℝ) × ℝ => z.1.2) h1
  norm_num at h2

/-- The two strands end in two different ends; the speeds are larger than `5/2`; two strands
on one rectangle have disjoint zones. -/
theorem ne_and_lt : (ju, eu) ≠ (jl, el) ∧ 5 / 2 < μu ∧ 5 / 2 < μl ∧
    (ju = jl → el = !eu ∧ 5 / 2 / μu + 5 / 2 / μl < 1) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) (5 / 2) := ⟨le_rfl, by norm_num⟩
  have h52 : (5 / 2 : ℝ) ∈ Icc (0 : ℝ) (5 / 2) := ⟨by norm_num, le_rfl⟩
  have hs0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hμu := h.speed_upper_pos
  have hμl := h.speed_lower_pos
  have hne : (ju, eu) ≠ (jl, el) := by
    intro e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    have h1 := h.upper' h0 hs0
    have h2 := h.lower' h0 hs0
    rw [zero_div] at h1 h2
    rw [h1] at h2
    exact h.upperStrand_ne_lowerStrand (p := (0, 0)) (p' := (0, 0))
      ⟨⟨le_rfl, by norm_num⟩, hs0⟩ ⟨⟨le_rfl, by norm_num⟩, hs0⟩ h2
  -- a strand point over `x₀ = 5/2` is not over the boundary
  have hnb : ∀ b : ℝ, ψ (halfPlanePt (5 / 2) b) ∉ I.boundary S := by
    intro b hb
    have h1 := (h.chart.2.2.2 _).1 hb
    rw [halfPlanePt_val_zero, max_eq_left (by norm_num)] at h1
    norm_num at h1
  have hbd := h.param.1.2.2.2.2.1
  have hends : ∀ e : Bool, fromEnd e 1 = 0 ∨ fromEnd e 1 = 1 := by
    intro e
    cases e
    · exact Or.inr rfl
    · exact Or.inl (by simp)
  have hu : 5 / 2 < μu := by
    refine lt_of_le_of_ne h.speed_upper fun e => ?_
    have h1 := h.upper' h52 hs0
    have hone : 5 / 2 / μu = 1 := by rw [← e]; norm_num
    rw [hone] at h1
    have hp1 : (fromEnd eu 1, (0 : ℝ)) ∈ bandRect :=
      ⟨fromEnd_mem_Icc eu ⟨zero_le_one, le_rfl⟩, hs0⟩
    have h2 : a ju (fromEnd eu 1, 0) ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) :=
      (hbd ju (fromEnd eu 1, 0) hp1).2 (hends eu)
    have h3 : (a ju (fromEnd eu 1, 0)).1 ∈ I.boundary S := (mem_boundary_prod_iff _).1 h2
    rw [h1, upperStrand_apply] at h3
    exact hnb (-1) h3
  have hl : 5 / 2 < μl := by
    refine lt_of_le_of_ne h.speed_lower fun e => ?_
    have h1 := h.lower' h52 hs0
    have hone : 5 / 2 / μl = 1 := by rw [← e]; norm_num
    rw [hone] at h1
    have hp1 : (fromEnd el 1, (0 : ℝ)) ∈ bandRect :=
      ⟨fromEnd_mem_Icc el ⟨zero_le_one, le_rfl⟩, hs0⟩
    have h2 : a jl (fromEnd el 1, 0) ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) :=
      (hbd jl (fromEnd el 1, 0) hp1).2 (hends el)
    have h3 : (a jl (fromEnd el 1, 0)).1 ∈ I.boundary S := (mem_boundary_prod_iff _).1 h2
    rw [h1, lowerStrand_apply] at h3
    exact hnb 1 h3
  refine ⟨hne, hu, hl, fun hj => ?_⟩
  have hel : el = !eu := by
    cases eu <;> cases el <;> simp_all
  refine ⟨hel, ?_⟩
  by_contra hcon
  rw [not_lt] at hcon
  -- the point of the upper strand over `x₀ = 5/2` would be a point of the lower strand
  set x : ℝ := μl * (1 - 5 / 2 / μu) with hx
  have hτ : 5 / 2 / μu ≤ 1 := (div_le_one hμu).2 h.speed_upper
  have hx0 : 0 ≤ x := mul_nonneg hμl.le (by linarith)
  have hx52 : x ≤ 5 / 2 := by
    have h1 : 1 - 5 / 2 / μu ≤ 5 / 2 / μl := by linarith
    calc x ≤ μl * (5 / 2 / μl) := mul_le_mul_of_nonneg_left h1 hμl.le
      _ = 5 / 2 := mul_div_cancel₀ _ hμl.ne'
  have h1 := h.upper' h52 hs0
  have h2 := h.lower' ⟨hx0, hx52⟩ hs0
  have h3 : fromEnd el (x / μl) = fromEnd eu (5 / 2 / μu) := by
    rw [hel, fromEnd_not, hx, mul_div_cancel_left₀ _ hμl.ne']
    congr 1
    ring
  rw [h3, ← hj, h1] at h2
  exact h.upperStrand_ne_lowerStrand (p := (5 / 2, 0)) (p' := (x, 0))
    ⟨⟨by norm_num, by norm_num⟩, hs0⟩ ⟨⟨hx0, by linarith⟩, hs0⟩ h2

/-- The transversals of a parametrisation with standard strands through the points of the zone
`x₀ ≤ 5/2` of the half-ball lie in this zone. -/
theorem transversal_mem (x : Fin n ⊕ Fin m) {s : ℝ} (hs : s ∈ coreDom (n := n) (m := m) x)
    {t t' : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) (ht' : t' ∈ Icc (-1 : ℝ) 1)
    (hmem : Sum.elim c a x (s, t) ∈
      Prod.map ψ f '' (standardHalfBall ∩ {p | p.1.1 0 ≤ 5 / 2})) :
    Sum.elim c a x (s, t') ∈ Prod.map ψ f '' (standardHalfBall ∩ {p | p.1.1 0 ≤ 5 / 2}) := by
  rw [image_halfBall_le_eq] at hmem ⊢
  obtain ⟨z, ⟨hz, hz52⟩, he⟩ := hmem
  have hz52' : z.1.1 ≤ 5 / 2 := hz52
  rcases x with i | j
  · exact absurd he.symm (h.closed_ne_halfChart i s (abs_le.2 ht) hz hz52')
  · have hs' : s ∈ Icc (0 : ℝ) 1 := hs
    have hx : z.1.1 ∈ Icc (0 : ℝ) (5 / 2) := ⟨hz.1, hz52'⟩
    have hq : (z.1.1, t') ∈ strandRect := ⟨⟨hz.1, hz.2.1⟩, ht'⟩
    rcases h.eq_of_eq_halfChart (p := (s, t)) ⟨hs', ht⟩ hz hz52' he.symm with
      ⟨rfl, h1, -⟩ | ⟨rfl, h1, -⟩
    · refine ⟨upperStrandCurve (z.1.1, t'), ⟨upperStrandCurve_mem_halfBox hq, hz52⟩, ?_⟩
      change upperStrand ψ f (z.1.1, t') = a j (s, t')
      rw [← h.upper' hx ht', ← h1]
    · refine ⟨lowerStrandCurve (z.1.1, t'), ⟨lowerStrandCurve_mem_halfBox hq, hz52⟩, ?_⟩
      change lowerStrand ψ f (z.1.1, t') = a j (s, t')
      rw [← h.lower' hx ht', ← h1]

/-- The third tangle of the picture: the bands of the first outside the neck `x₀ < 9/4`, and
the part `x₀ ≤ 9/4` of the cap. -/
theorem eq_diff_union_cap {B₃ : Set (S × ℝ)}
    (h₃ : B₃ ∩ Prod.map ψ f '' standardHalfBall = Prod.map ψ f '' (endCap ∩ standardHalfBall))
    (hout : bandSystemSet c a \ Prod.map ψ f '' standardHalfBall =
      B₃ \ Prod.map ψ f '' standardHalfBall) :
    B₃ = bandSystemSet c a \ Prod.map ψ f '' (standardHalfBall ∩ {p | p.1.1 0 < 9 / 4}) ∪
      Prod.map ψ f '' (endCap ∩ standardHalfBall ∩ {p | p.1.1 0 ≤ 9 / 4}) := by
  have hinj := injOn_halfChart h.injOn_chart h.height.2
  have hN : Prod.map ψ f '' (standardHalfBall ∩ {p | p.1.1 0 < 9 / 4}) =
      halfChart ψ f '' (halfBox ∩ {z | z.1.1 < 9 / 4}) := by
    rw [image_prodMap_eq_image_halfChart, halfZoneCoord_image_inter _ fun x => x < 9 / 4,
      halfZoneCoord_image_standardHalfBall]
  have hC : Prod.map ψ f '' (endCap ∩ standardHalfBall ∩ {p | p.1.1 0 ≤ 9 / 4}) =
      halfChart ψ f '' (capCurve '' capRect ∩ {z | z.1.1 ≤ 9 / 4}) := by
    rw [image_prodMap_eq_image_halfChart, halfZoneCoord_image_inter _ fun x => x ≤ 9 / 4,
      halfZoneCoord_image_endCap]
  have hcap : B₃ ∩ halfChart ψ f '' halfBox = halfChart ψ f '' (capCurve '' capRect) := by
    rw [← image_standardHalfBall_eq, h₃, image_prodMap_eq_image_halfChart,
      halfZoneCoord_image_endCap]
  rw [image_standardHalfBall_eq] at hout
  rw [hN, hC]
  ext y
  constructor
  · intro hy
    by_cases hB : y ∈ halfChart ψ f '' halfBox
    · have h1 : y ∈ halfChart ψ f '' (capCurve '' capRect) := hcap ▸ ⟨hy, hB⟩
      obtain ⟨_, ⟨⟨q, s⟩, hqs, rfl⟩, rfl⟩ := h1
      have hq2 : q ^ 2 ≤ 3 / 2 := (Real.sq_le (by norm_num)).2 hqs.1
      by_cases hq : q ^ 2 ≤ 3 / 4
      · right
        refine ⟨_, ⟨⟨(q, s), hqs, rfl⟩, ?_⟩, rfl⟩
        change 3 / 2 + q ^ 2 ≤ 9 / 4
        linarith
      · left
        rw [not_le] at hq
        refine ⟨?_, ?_⟩
        · have hmem : (3 / 2 + q ^ 2, s) ∈ strandRect := ⟨⟨by positivity, by linarith⟩, hqs.2⟩
          rcases lt_trichotomy q 0 with hq0 | hq0 | hq0
          · have h2 := capRibbon_eq_upperStrand ψ f hq0 (by linarith) s
            change capRibbon ψ f (q, s) ∈ _
            rw [h2]
            exact h.upperStrand_mem hmem
          · rw [hq0] at hq
            norm_num at hq
          · have h2 := capRibbon_eq_lowerStrand ψ f hq0 (by linarith) s
            change capRibbon ψ f (q, s) ∈ _
            rw [h2]
            exact h.lowerStrand_mem hmem
        · rintro ⟨z, ⟨hz, hz94⟩, he⟩
          have h2 := hinj hz (capCurve_mem_halfBox_of_sq_le hq2 hqs.2) he
          have hz94' : z.1.1 < 9 / 4 := hz94
          rw [h2] at hz94'
          have h3 : 3 / 2 + q ^ 2 < 9 / 4 := hz94'
          linarith
    · left
      have h1 : y ∈ B₃ \ halfChart ψ f '' halfBox := ⟨hy, hB⟩
      rw [← hout] at h1
      exact ⟨h1.1, fun ⟨z, hz, he⟩ => hB ⟨z, hz.1, he⟩⟩
  · rintro (⟨hy, hN'⟩ | hy)
    · by_cases hB : y ∈ halfChart ψ f '' halfBox
      · obtain ⟨z, hz, rfl⟩ := hB
        have hz94 : 9 / 4 ≤ z.1.1 := by
          by_contra hcon
          exact hN' ⟨z, ⟨hz, not_le.1 hcon⟩, rfl⟩
        have hsub : halfChart ψ f z ∈ B₃ ∩ halfChart ψ f '' halfBox := by
          rw [hcap]
          rcases h.exists_strandCurve hy hz rfl with ⟨⟨x, s⟩, hp, rfl⟩ | ⟨⟨x, s⟩, hp, rfl⟩
          · have hx : 9 / 4 ≤ x := hz94
            have hle : √(x - 3 / 2) ≤ √(3 / 2) := Real.sqrt_le_sqrt (by linarith [hp.1.2])
            refine ⟨capCurve (-√(x - 3 / 2), s), ⟨(-√(x - 3 / 2), s), ⟨⟨by linarith, ?_⟩, hp.2⟩,
              rfl⟩, (upperStrand_eq_capRibbon ψ f (by linarith) s).symm⟩
            linarith [Real.sqrt_nonneg (x - 3 / 2), Real.sqrt_nonneg (3 / 2 : ℝ)]
          · have hx : 9 / 4 ≤ x := hz94
            have hle : √(x - 3 / 2) ≤ √(3 / 2) := Real.sqrt_le_sqrt (by linarith [hp.1.2])
            refine ⟨capCurve (√(x - 3 / 2), s), ⟨(√(x - 3 / 2), s), ⟨⟨?_, hle⟩, hp.2⟩,
              rfl⟩, (lowerStrand_eq_capRibbon ψ f (by linarith) s).symm⟩
            linarith [Real.sqrt_nonneg (x - 3 / 2), Real.sqrt_nonneg (3 / 2 : ℝ)]
        exact hsub.1
      · have h1 : y ∈ bandSystemSet c a \ halfChart ψ f '' halfBox := ⟨hy, hB⟩
        rw [hout] at h1
        exact h1.1
    · obtain ⟨z, ⟨hz, -⟩, rfl⟩ := hy
      have h1 : halfChart ψ f z ∈ B₃ ∩ halfChart ψ f '' halfBox := by
        rw [hcap]
        exact ⟨z, hz, rfl⟩
      exact h1.1

/-- The states of the third tangle of the picture: the ends of the first with their labels,
without the two ends of the strands. -/
theorem ends_eq {B₃ : Set (S × ℝ)} {e₃ : ℤˣ → Set (S × ℝ)} (he₃ : ∀ l, e₃ l ⊆ B₃)
    (h₃ : B₃ ∩ Prod.map ψ f '' standardHalfBall = Prod.map ψ f '' (endCap ∩ standardHalfBall))
    {σ : Fin m → Bool → ℤˣ} {μ ν : ℤˣ}
    (hσ : bandEnds a σ =
      addEnds e₃ (Prod.map ψ f '' upperEnd) (Prod.map ψ f '' lowerEnd) μ ν) (l : ℤˣ) :
    e₃ l = {y | ∃ j, ∃ e : Bool, (j, e) ≠ (ju, eu) ∧ (j, e) ≠ (jl, el) ∧ σ j e = l ∧
      ∃ s ∈ Icc (-1 : ℝ) 1, a j (endParam e, s) = y} := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) (5 / 2) := ⟨le_rfl, by norm_num⟩
  have hinj := h.param.1.2.2.2.1
  -- the two ends of the strands
  have hU : ∀ s ∈ Icc (-1 : ℝ) 1, a ju (endParam eu, s) = upperStrand ψ f (0, s) := by
    intro s hs
    have h1 := h.upper' h0 hs
    rwa [zero_div, fromEnd_zero] at h1
  have hL : ∀ s ∈ Icc (-1 : ℝ) 1, a jl (endParam el, s) = lowerStrand ψ f (0, s) := by
    intro s hs
    have h1 := h.lower' h0 hs
    rwa [zero_div, fromEnd_zero] at h1
  have hmemR : ∀ (e : Bool) {s : ℝ}, s ∈ Icc (-1 : ℝ) 1 → (endParam e, s) ∈ bandRect := by
    intro e s hs
    refine ⟨?_, hs⟩
    cases e
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
  -- the ends in terms of `endParam`
  have hbe : ∀ y, y ∈ bandEnds a σ l ↔
      ∃ j, ∃ e : Bool, σ j e = l ∧ ∃ s ∈ Icc (-1 : ℝ) 1, a j (endParam e, s) = y := by
    intro y
    constructor
    · rintro ⟨j, s, hs, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact ⟨j, false, h1, s, hs, h2⟩
      · exact ⟨j, true, h1, s, hs, h2⟩
    · rintro ⟨j, e, h1, s, hs, h2⟩
      cases e
      · exact ⟨j, s, hs, Or.inl ⟨h1, h2⟩⟩
      · exact ⟨j, s, hs, Or.inr ⟨h1, h2⟩⟩
  ext y
  constructor
  · intro hy
    have h1 : y ∈ bandEnds a σ l := by
      rw [hσ]
      exact Or.inl (Or.inl hy)
    obtain ⟨j, e, hl, s, hs, rfl⟩ := (hbe y).1 h1
    refine ⟨j, e, ?_, ?_, hl, s, hs, rfl⟩
    · intro heq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      have h2 := he₃ l hy
      rw [hU s hs, upperStrand_apply, sub_zero, Real.smoothTransition.one_of_one_le le_rfl] at h2
      exact notMem_of_inter_eq_image_endCap h.injOn_chart h₃ (by norm_num)
        ⟨by linarith [hs.1], by linarith [hs.2]⟩ h2
    · intro heq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      have h2 := he₃ l hy
      rw [hL s hs, lowerStrand_apply] at h2
      exact notMem_of_inter_eq_image_endCap h.injOn_chart h₃ (by norm_num)
        ⟨by linarith [hs.1], by linarith [hs.2]⟩ h2
  · rintro ⟨j, e, hneu, hnel, hl, s, hs, rfl⟩
    have h1 : a j (endParam e, s) ∈ bandEnds a σ l := (hbe _).2 ⟨j, e, hl, s, hs, rfl⟩
    rw [hσ] at h1
    rcases h1 with (h1 | ⟨h1, -⟩) | ⟨h1, -⟩
    · exact h1
    · rw [image_upperEnd_eq_upperStrand] at h1
      obtain ⟨s', hs', he⟩ := h1
      replace he : upperStrand ψ f (0, s') = a j (endParam e, s) := he
      rw [← hU s' hs'] at he
      obtain ⟨rfl, hp⟩ := hinj ju j _ (hmemR eu hs') _ (hmemR e hs) he
      have hee : e = eu := (endParam_injective (congrArg Prod.fst hp)).symm
      exact absurd (by rw [hee]) hneu
    · rw [image_lowerEnd_eq_lowerStrand] at h1
      obtain ⟨s', hs', he⟩ := h1
      replace he : lowerStrand ψ f (0, s') = a j (endParam e, s) := he
      rw [← hL s' hs'] at he
      obtain ⟨rfl, hp⟩ := hinj jl j _ (hmemR el hs') _ (hmemR e hs) he
      have hee : e = el := (endParam_injective (congrArg Prod.fst hp)).symm
      exact absurd (by rw [hee]) hnel

end

end IsStrandParam

end Skein.KRel
