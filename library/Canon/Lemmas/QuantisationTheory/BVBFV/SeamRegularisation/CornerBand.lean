/-
The band between a form and its pushed form around the corner of a seam.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.CornerPaths

/-!
# The band around a corner

Where both heights are below eight widths a closed form smooth off the corner is replaced by its
pull-back to the pushed heights, where one exceeds fifteen widths it is kept, and between them it
is changed by the differential of a cut-off multiple of the route integrals.  On the quadrant of
two wrong sides these are joined by a closed form which is the loop next to one end and zero next
to the other.

## Main definitions

* `QuantisationTheory.BVBFV.SeamRegularisation.bandCut`: the cut-off.
* `QuantisationTheory.BVBFV.SeamRegularisation.IsLoopCorrection`: the joining form.
* `QuantisationTheory.BVBFV.SeamRegularisation.bandPrimitive`: the joined route integrals.
* `QuantisationTheory.BVBFV.SeamRegularisation.regularisedCorner`: the changed form.

## Main results

* `QuantisationTheory.BVBFV.SeamRegularisation.bandPrimitive_properties`
* `QuantisationTheory.BVBFV.SeamRegularisation.regularisedCorner_properties`
* `QuantisationTheory.BVBFV.SeamRegularisation.regularisedCorner_of_far`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function Manifold
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.SeamRegularisation

/-- One up to ten, zero from fifteen on, in absolute value. -/
def plateau (x : ℝ) : ℝ :=
  Real.smoothTransition ((15 - x) / 5) * Real.smoothTransition ((15 + x) / 5)

theorem contDiff_plateau : ContDiff ℝ ∞ plateau :=
  (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const 5)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.add contDiff_id).div_const 5))

theorem plateau_of_abs_le {x : ℝ} (hx : |x| ≤ 10) : plateau x = 1 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  rw [plateau, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), one_mul]

theorem plateau_of_le_abs {x : ℝ} (hx : 15 ≤ |x|) : plateau x = 0 := by
  rcases le_abs'.1 hx with h | h
  · rw [plateau, Real.smoothTransition.zero_of_nonpos (x := (15 + x) / 5) (by linarith), mul_zero]
  · rw [plateau, Real.smoothTransition.zero_of_nonpos (x := (15 - x) / 5) (by linarith), zero_mul]

/-- The cut-off: one where both heights are at most ten widths, zero where one is fifteen. -/
def bandCut (h : ℝ × ℝ × ℝ) : ℝ :=
  plateau (h.1 / h.2.2) * plateau (h.2.1 / h.2.2)

variable {h : ℝ × ℝ × ℝ}

theorem contDiffAt_bandCut (hw : 0 < h.2.2) : ContDiffAt ℝ ∞ bandCut h :=
  (contDiff_plateau.contDiffAt.comp h (contDiffAt_fst.div contDiffAt_snd.snd hw.ne')).mul
    (contDiff_plateau.contDiffAt.comp h (contDiffAt_snd.fst.div contDiffAt_snd.snd hw.ne'))

theorem bandCut_eq_one (hw : 0 < h.2.2) (ha : |h.1| ≤ 10 * h.2.2) (hb : |h.2.1| ≤ 10 * h.2.2) :
    bandCut h = 1 := by
  rw [bandCut, plateau_of_abs_le (by rwa [abs_div, abs_of_pos hw, div_le_iff₀ hw]),
    plateau_of_abs_le (by rwa [abs_div, abs_of_pos hw, div_le_iff₀ hw]), one_mul]

theorem bandCut_eq_zero (hw : 0 < h.2.2) (hab : 15 * h.2.2 ≤ |h.1| ∨ 15 * h.2.2 ≤ |h.2.1|) :
    bandCut h = 0 := by
  rcases hab with ha | hb
  · rw [bandCut, plateau_of_le_abs (by rwa [abs_div, abs_of_pos hw, le_div_iff₀ hw]), zero_mul]
  · rw [bandCut, plateau_of_le_abs (x := h.2.1 / h.2.2)
      (by rwa [abs_div, abs_of_pos hw, le_div_iff₀ hw]), mul_zero]

variable {k q : ℕ} {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin k)) S]
  [IsManifold (𝓡 k) ∞ S] {δ : ℝ}
  {Φ : (z : (S × S) × (ℝ × ℝ × ℝ)) →
    TangentSpace (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) z [⋀^Fin (q + 1)]→L[ℝ] ℝ}
  {J : (z : (S × S) × (ℝ × ℝ × ℝ)) →
    TangentSpace (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) z [⋀^Fin q]→L[ℝ] ℝ}

/-- Both heights more than four widths on their wrong sides. -/
def wrongQuadrant (S : Type) (δ : ℝ) : Set ((S × S) × (ℝ × ℝ × ℝ)) :=
  {z | z.2 ∈ heightDomain δ ∧ 4 * z.2.2.2 < z.2.1 ∧ z.2.2.1 < -(4 * z.2.2.2)}

/-- A closed form on the wrong quadrant which is the loop next to one end of the band and zero
next to the other. -/
structure IsLoopCorrection (δ : ℝ) (Φ : (z : (S × S) × (ℝ × ℝ × ℝ)) →
    TangentSpace (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) z [⋀^Fin (q + 1)]→L[ℝ] ℝ)
    (J : (z : (S × S) × (ℝ × ℝ × ℝ)) →
      TangentSpace (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) z [⋀^Fin q]→L[ℝ] ℝ) : Prop where
  smooth : IsSmoothFormOn (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) (wrongQuadrant S δ) J
  closed : ∀ z ∈ wrongQuadrant S δ,
    Manifold.extDeriv (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) J z = 0
  eq_loop : ∀ z ∈ wrongQuadrant S δ, z.2.1 < 6 * z.2.2.2 → z.2.2.1 < -(6 * z.2.2.2) →
    J z = loopIntegral Φ z
  eq_zero : ∀ z ∈ wrongQuadrant S δ, 6 * z.2.2.2 < z.2.1 → -(5 * z.2.2.2) < z.2.2.1 → J z = 0

/-- The route integrals joined around the band. -/
def bandPrimitive (Φ : (z : (S × S) × (ℝ × ℝ × ℝ)) →
    TangentSpace (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) z [⋀^Fin (q + 1)]→L[ℝ] ℝ)
    (J : (z : (S × S) × (ℝ × ℝ × ℝ)) →
      TangentSpace (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) z [⋀^Fin q]→L[ℝ] ℝ)
    (z : (S × S) × (ℝ × ℝ × ℝ)) :
    TangentSpace (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) z [⋀^Fin q]→L[ℝ] ℝ :=
  if |z.2.1| ≤ 5 * z.2.2.2 then routeFirstSecond Φ z
  else if 5 * z.2.2.2 < z.2.1 ∧ z.2.2.1 < -(4 * z.2.2.2) then routeSecondFirst Φ z - J z
  else routeSecondFirst Φ z

/-- Where the band is. -/
def bandDomain (S : Type) (δ : ℝ) : Set ((S × S) × (ℝ × ℝ × ℝ)) :=
  {z | z.2 ∈ heightDomain δ ∧ (6 * z.2.2.2 < |z.2.1| ∨ 6 * z.2.2.2 < |z.2.2.1|)}

omit [ChartedSpace (EuclideanSpace ℝ (Fin k)) S] [IsManifold (𝓡 k) ∞ S] in
theorem isOpen_bandDomain (δ : ℝ) : IsOpen (bandDomain S δ) := by
  show IsOpen ({z : (S × S) × (ℝ × ℝ × ℝ) | z.2 ∈ heightDomain δ} ∩
    ({z | 6 * z.2.2.2 < |z.2.1|} ∪ {z | 6 * z.2.2.2 < |z.2.2.1|}))
  exact ((isOpen_heightDomain δ).preimage continuous_snd).inter
    ((isOpen_lt (by fun_prop) (by fun_prop)).union (isOpen_lt (by fun_prop) (by fun_prop)))

variable [T2Space S]

omit [T2Space S] in
/-- On a neighbourhood of each point of the band the joined integrals are one of three forms. -/
theorem exists_nhds_bandPrimitive_eq (hJ : IsLoopCorrection δ Φ J)
    {z : (S × S) × (ℝ × ℝ × ℝ)} (hz : z ∈ bandDomain S δ) :
    ∃ O, IsOpen O ∧ z ∈ O ∧ O ⊆ {z | z.2 ∈ heightDomain δ} ∧
      ((O ⊆ {z | z.2.2.2 < |z.2.2.1|} ∧ ∀ y ∈ O, bandPrimitive Φ J y = routeFirstSecond Φ y) ∨
      (O ⊆ {z | z.2.2.2 < |z.2.1|} ∩ wrongQuadrant S δ ∧
        ∀ y ∈ O, bandPrimitive Φ J y = routeSecondFirst Φ y - J y) ∨
      (O ⊆ {z | z.2.2.2 < |z.2.1|} ∧ ∀ y ∈ O, bandPrimitive Φ J y = routeSecondFirst Φ y)) := by
  obtain ⟨hzD, hz'⟩ := hz
  have hD : IsOpen {y : (S × S) × (ℝ × ℝ × ℝ) | y.2 ∈ heightDomain δ} :=
    (isOpen_heightDomain δ).preimage continuous_snd
  have hw := hzD.2.2.1
  by_cases h1 : |z.2.1| < 6 * z.2.2.2
  · have h2 : 6 * z.2.2.2 < |z.2.2.1| := hz'.resolve_left (not_lt.2 h1.le)
    refine ⟨{y | y.2 ∈ heightDomain δ} ∩ ({y | |y.2.1| < 6 * y.2.2.2} ∩
        {y | 6 * y.2.2.2 < |y.2.2.1|}), hD.inter ((isOpen_lt (by fun_prop) (by fun_prop)).inter
        (isOpen_lt (by fun_prop) (by fun_prop))), ⟨hzD, h1, h2⟩, fun y hy => hy.1,
      Or.inl ⟨fun y hy => ?_, fun y hy => ?_⟩⟩
    · show y.2.2.2 < |y.2.2.1|
      linarith [hy.1.2.2.1, show 6 * y.2.2.2 < |y.2.2.1| from hy.2.2]
    obtain ⟨hyD, hya : |y.2.1| < 6 * y.2.2.2, hyb : 6 * y.2.2.2 < |y.2.2.1|⟩ := hy
    have hyw := hyD.2.2.1
    have hl := loopIntegral_eq_zero (Φ := Φ) (z := y) hyw
    rw [bandPrimitive]
    split_ifs with c1 c2
    · rfl
    · rw [abs_of_neg (by linarith [c2.2] : y.2.2.1 < 0)] at hyb
      rw [hJ.eq_loop y ⟨hyD, by linarith [c2.1], c2.2⟩
        (by linarith [le_abs_self y.2.1]) (by linarith), loopIntegral, Pi.sub_apply]
      abel
    · refine eq_of_sub_eq_zero (hl ?_)
      rcases le_or_gt y.2.1 0 with ha | ha
      · rw [abs_of_nonpos ha] at c1
        exact Or.inl (by linarith)
      · rw [abs_of_pos ha] at c1
        rw [not_and] at c2
        have hb := not_lt.1 (c2 (not_le.1 c1))
        rcases le_or_gt y.2.2.1 0 with hb' | hb'
        · rw [abs_of_nonpos hb'] at hyb
          linarith
        · rw [abs_of_pos hb'] at hyb
          exact Or.inr (by linarith)
  have h6 : 6 * z.2.2.2 ≤ |z.2.1| := not_lt.1 h1
  rcases le_or_gt z.2.1 0 with ha | ha
  · rw [abs_of_nonpos ha] at h6
    refine ⟨{y | y.2 ∈ heightDomain δ} ∩ {y | y.2.1 < -(5 * y.2.2.2)},
      hD.inter (isOpen_lt (by fun_prop) (by fun_prop)),
      ⟨hzD, show z.2.1 < -(5 * z.2.2.2) by linarith⟩, fun y hy => hy.1,
      Or.inr (Or.inr ⟨fun y hy => ?_, fun y hy => ?_⟩)⟩
    · show y.2.2.2 < |y.2.1|
      linarith [hy.1.2.2.1, show y.2.1 < -(5 * y.2.2.2) from hy.2, neg_le_abs y.2.1]
    obtain ⟨hyD, hya : y.2.1 < -(5 * y.2.2.2)⟩ := hy
    rw [bandPrimitive, if_neg (by rw [abs_of_neg (by linarith [hyD.2.2.1])]; linarith),
      if_neg fun hc => by linarith [hc.1, hyD.2.2.1]]
  rw [abs_of_pos ha] at h6
  by_cases hb : z.2.2.1 < -(4 * z.2.2.2)
  · refine ⟨{y | y.2 ∈ heightDomain δ} ∩ ({y | 5 * y.2.2.2 < y.2.1} ∩
        {y | y.2.2.1 < -(4 * y.2.2.2)}), hD.inter ((isOpen_lt (by fun_prop) (by fun_prop)).inter
        (isOpen_lt (by fun_prop) (by fun_prop))),
      ⟨hzD, show 5 * z.2.2.2 < z.2.1 by linarith, hb⟩, fun y hy => hy.1,
      Or.inr (Or.inl ⟨fun y hy => ?_, fun y hy => ?_⟩)⟩
    · obtain ⟨hyD, hya : 5 * y.2.2.2 < y.2.1, hyb : y.2.2.1 < -(4 * y.2.2.2)⟩ := hy
      exact ⟨show y.2.2.2 < |y.2.1| by linarith [hyD.2.2.1, le_abs_self y.2.1],
        hyD, by linarith [hyD.2.2.1], hyb⟩
    obtain ⟨hyD, hya : 5 * y.2.2.2 < y.2.1, hyb : y.2.2.1 < -(4 * y.2.2.2)⟩ := hy
    rw [bandPrimitive, if_neg (by linarith [le_abs_self y.2.1]), if_pos ⟨hya, hyb⟩]
  · rw [not_lt] at hb
    refine ⟨{y | y.2 ∈ heightDomain δ} ∩ ({y | 5 * y.2.2.2 < y.2.1} ∩
        (({y | 6 * y.2.2.2 < y.2.1} ∩ {y | -(5 * y.2.2.2) < y.2.2.1}) ∪
          {y | 4 * y.2.2.2 < y.2.2.1})), hD.inter ((isOpen_lt (by fun_prop) (by fun_prop)).inter
        (((isOpen_lt (by fun_prop) (by fun_prop)).inter
          (isOpen_lt (by fun_prop) (by fun_prop))).union (isOpen_lt (by fun_prop) (by fun_prop)))),
      ⟨hzD, show 5 * z.2.2.2 < z.2.1 by linarith, ?_⟩, fun y hy => hy.1,
      Or.inr (Or.inr ⟨fun y hy => ?_, fun y hy => ?_⟩)⟩
    · rcases hz' with hz' | hz'
      · rw [abs_of_pos ha] at hz'
        exact Or.inl ⟨hz', show -(5 * z.2.2.2) < z.2.2.1 by linarith⟩
      · rcases le_or_gt z.2.2.1 0 with hb' | hb'
        · rw [abs_of_nonpos hb'] at hz'
          linarith
        · rw [abs_of_pos hb'] at hz'
          exact Or.inr (show 4 * z.2.2.2 < z.2.2.1 by linarith)
    · show y.2.2.2 < |y.2.1|
      linarith [hy.1.2.2.1, show 5 * y.2.2.2 < y.2.1 from hy.2.1, le_abs_self y.2.1]
    obtain ⟨hyD, hya : 5 * y.2.2.2 < y.2.1, hy'⟩ := hy
    rw [bandPrimitive, if_neg (by linarith [le_abs_self y.2.1])]
    split_ifs with c
    · rcases hy' with ⟨hy6 : 6 * y.2.2.2 < y.2.1, hy5 : -(5 * y.2.2.2) < y.2.2.1⟩ |
        (hy4 : 4 * y.2.2.2 < y.2.2.1)
      · rw [hJ.eq_zero y ⟨hyD, by linarith [hyD.2.2.1], c.2⟩ hy6 hy5, sub_zero]
      · linarith [c.2, hyD.2.2.1]
    · rfl

/-- **The joined integrals** are a primitive of the change on the band. -/
theorem bandPrimitive_properties (hΦ : IsClosedOffCorner δ Φ) (hJ : IsLoopCorrection δ Φ J) :
    IsSmoothFormOn (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) (bandDomain S δ)
        (bandPrimitive Φ J) ∧
      ∀ z ∈ bandDomain S δ,
        Manifold.extDeriv (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) (bandPrimitive Φ J) z =
          cornerEnd Φ z - Φ z := by
  obtain ⟨hs₁, hd₁⟩ := routeSecondFirst_properties hΦ
  obtain ⟨hs₂, hd₂⟩ := routeFirstSecond_properties hΦ
  suffices hloc : ∀ z ∈ bandDomain S δ, ∃ O, IsOpen O ∧ z ∈ O ∧
      IsSmoothFormOn (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) O (bandPrimitive Φ J) ∧
      Manifold.extDeriv (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) (bandPrimitive Φ J) z =
          cornerEnd Φ z - Φ z from
    ⟨fun z hz => let ⟨_, _, hzO, hs, _⟩ := hloc z hz; hs z hzO,
      fun z hz => let ⟨_, _, _, _, hd⟩ := hloc z hz; hd⟩
  intro z hz
  obtain ⟨O, hO, hzO, hOD, hcase⟩ := exists_nhds_bandPrimitive_eq hJ hz
  refine ⟨O, hO, hzO, ?_⟩
  rcases hcase with ⟨hsub, he⟩ | ⟨hsub, he⟩ | ⟨hsub, he⟩
  · refine ⟨(hs₂.mono fun y hy => ⟨hOD hy, hsub hy⟩).congr hO he, ?_⟩
    rw [extDeriv_congr_of_eqOn hO he hzO, hd₂ z (hOD hzO) (hsub hzO)]
  · have h1 := hs₁.mono (V := O) fun y hy => ⟨hOD hy, (hsub hy).1⟩
    have h2 := hJ.smooth.mono (V := O) fun y hy => (hsub hy).2
    refine ⟨(h1.sub h2).congr hO he, ?_⟩
    rw [extDeriv_congr_of_eqOn (η' := routeSecondFirst Φ - J) hO he hzO, h1.extDeriv_sub h2 hzO,
      hd₁ z (hOD hzO) (hsub hzO).1, hJ.closed z (hsub hzO).2, sub_zero]
  · refine ⟨(hs₁.mono fun y hy => ⟨hOD hy, hsub hy⟩).congr hO he, ?_⟩
    rw [extDeriv_congr_of_eqOn hO he hzO, hd₁ z (hOD hzO) (hsub hzO)]

/-- **The changed form.** -/
def regularisedCorner (Φ : (z : (S × S) × (ℝ × ℝ × ℝ)) →
    TangentSpace (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) z [⋀^Fin (q + 1)]→L[ℝ] ℝ)
    (J : (z : (S × S) × (ℝ × ℝ × ℝ)) →
      TangentSpace (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) z [⋀^Fin q]→L[ℝ] ℝ)
    (z : (S × S) × (ℝ × ℝ × ℝ)) :
    TangentSpace (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) z [⋀^Fin (q + 1)]→L[ℝ] ℝ :=
  if |z.2.1| ≤ 8 * z.2.2.2 ∧ |z.2.2.1| ≤ 8 * z.2.2.2 then cornerEnd Φ z
  else Φ z + Manifold.extDeriv (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ))
    (fun y => bandCut y.2 • bandPrimitive Φ J y) z

omit [T2Space S] in
/-- Where both heights are at most eight widths it is the pushed form. -/
theorem regularisedCorner_of_near {z : (S × S) × (ℝ × ℝ × ℝ)} (ha : |z.2.1| ≤ 8 * z.2.2.2)
    (hb : |z.2.2.1| ≤ 8 * z.2.2.2) : regularisedCorner Φ J z = cornerEnd Φ z :=
  if_pos ⟨ha, hb⟩

omit [T2Space S] in
/-- **Where a height exceeds fifteen widths it is the form.** -/
theorem regularisedCorner_of_far {z : (S × S) × (ℝ × ℝ × ℝ)} (hw : 0 < z.2.2.2)
    (hz : 15 * z.2.2.2 < |z.2.1| ∨ 15 * z.2.2.2 < |z.2.2.1|) :
    regularisedCorner Φ J z = Φ z := by
  rw [regularisedCorner, if_neg fun hc => by rcases hz with h | h <;> linarith [hc.1, hc.2],
    extDeriv_smul_fun_of_eventually (c := 0), zero_smul, add_zero]
  have hopen : IsOpen ({y : (S × S) × (ℝ × ℝ × ℝ) | 0 < y.2.2.2} ∩
      ({y | 15 * y.2.2.2 < |y.2.1|} ∪ {y | 15 * y.2.2.2 < |y.2.2.1|})) :=
    (isOpen_lt (by fun_prop) (by fun_prop)).inter
      ((isOpen_lt (by fun_prop) (by fun_prop)).union (isOpen_lt (by fun_prop) (by fun_prop)))
  filter_upwards [hopen.mem_nhds ⟨hw, hz⟩] with y hy
  exact bandCut_eq_zero hy.1 (hy.2.imp (fun h => le_of_lt h) fun h => le_of_lt h)

/-- **The changed form is smooth and closed**, at the corner too. -/
theorem regularisedCorner_properties (hΦ : IsClosedOffCorner δ Φ)
    (hJ : IsLoopCorrection δ Φ J) :
    IsSmoothFormOn (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ))
        {z : (S × S) × (ℝ × ℝ × ℝ) | z.2 ∈ heightDomain δ} (regularisedCorner Φ J) ∧
      ∀ z : (S × S) × (ℝ × ℝ × ℝ), z.2 ∈ heightDomain δ →
        Manifold.extDeriv (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ))
          (regularisedCorner Φ J) z = 0 := by
  obtain ⟨hP, hdP⟩ := bandPrimitive_properties hΦ hJ
  obtain ⟨hC, hdC⟩ := cornerEnd_properties hΦ
  have hD : IsOpen {y : (S × S) × (ℝ × ℝ × ℝ) | y.2 ∈ heightDomain δ} :=
    (isOpen_heightDomain δ).preimage continuous_snd
  have hB := isOpen_bandDomain (S := S) δ
  have hcut : ∀ y ∈ bandDomain S δ,
      ContMDiffAt (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun y : (S × S) × (ℝ × ℝ × ℝ) => bandCut y.2) y := fun y hy =>
    (contDiffAt_bandCut hy.1.2.2.1).contMDiffAt.comp y contMDiffAt_snd
  have hcP := hP.smul_fun_at hcut
  have hin : IsSmoothFormOn (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) (bandDomain S δ) Φ :=
    hΦ.1.mono fun y hy => ⟨hy.1, Or.inr (hy.2.imp (fun h => by linarith [hy.1.2.2.1])
      fun h => by linarith [hy.1.2.2.1])⟩
  set O₁ : Set ((S × S) × (ℝ × ℝ × ℝ)) := {y | y.2 ∈ heightDomain δ} ∩
    ({y | |y.2.1| < 9 * y.2.2.2} ∩ {y | |y.2.2.1| < 9 * y.2.2.2})
  set O₂ : Set ((S × S) × (ℝ × ℝ × ℝ)) := {y | y.2 ∈ heightDomain δ} ∩
    ({y | 8 * y.2.2.2 < |y.2.1|} ∪ {y | 8 * y.2.2.2 < |y.2.2.1|})
  have hO₁ : IsOpen O₁ := hD.inter
    ((isOpen_lt (by fun_prop) (by fun_prop)).inter (isOpen_lt (by fun_prop) (by fun_prop)))
  have hO₂ : IsOpen O₂ := hD.inter
    ((isOpen_lt (by fun_prop) (by fun_prop)).union (isOpen_lt (by fun_prop) (by fun_prop)))
  have h2B : O₂ ⊆ bandDomain S δ := fun y hy => ⟨hy.1, hy.2.imp
    (fun (h : 8 * y.2.2.2 < |y.2.1|) => by linarith [hy.1.2.2.1])
    fun (h : 8 * y.2.2.2 < |y.2.2.1|) => by linarith [hy.1.2.2.1]⟩
  have e1 : ∀ y ∈ O₁, regularisedCorner Φ J y = cornerEnd Φ y := fun y hy => by
    by_cases hc : |y.2.1| ≤ 8 * y.2.2.2 ∧ |y.2.2.1| ≤ 8 * y.2.2.2
    · exact if_pos hc
    · have hyB : y ∈ bandDomain S δ := h2B ⟨hy.1, by
        simpa only [not_and_or, not_le, mem_union, mem_ofPred_eq] using hc⟩
      rw [regularisedCorner, if_neg hc, extDeriv_smul_fun_of_eventually (c := 1), one_smul,
        hdP y hyB, add_sub_cancel]
      filter_upwards [hO₁.mem_nhds hy] with x hx
      exact bandCut_eq_one hx.1.2.2.1
        (by linarith [hx.1.2.2.1, show |x.2.1| < 9 * x.2.2.2 from hx.2.1])
        (by linarith [hx.1.2.2.1, show |x.2.2.1| < 9 * x.2.2.2 from hx.2.2])
  have e2 : ∀ y ∈ O₂, regularisedCorner Φ J y =
      (Φ + Manifold.extDeriv (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ))
        (fun x : (S × S) × (ℝ × ℝ × ℝ) => bandCut x.2 • bandPrimitive Φ J x)) y := fun y hy =>
    if_neg fun hc => by
      rcases hy.2 with (h : 8 * y.2.2.2 < |y.2.1|) | (h : 8 * y.2.2.2 < |y.2.2.1|) <;>
        linarith [hc.1, hc.2]
  have hs2 := (hin.add (hcP.extDeriv hB)).mono h2B
  suffices hloc : ∀ z : (S × S) × (ℝ × ℝ × ℝ), z.2 ∈ heightDomain δ → ∃ O, IsOpen O ∧ z ∈ O ∧
      IsSmoothFormOn (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) O (regularisedCorner Φ J) ∧
      Manifold.extDeriv (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ))
          (regularisedCorner Φ J) z = 0 from
    ⟨fun z hz => let ⟨_, _, hzO, hs, _⟩ := hloc z hz; hs z hzO,
      fun z hz => let ⟨_, _, _, _, hd⟩ := hloc z hz; hd⟩
  intro z hz
  by_cases hzO : z ∈ O₁
  · refine ⟨O₁, hO₁, hzO, (hC.mono fun y hy => hy.1).congr hO₁ e1, ?_⟩
    rw [extDeriv_congr_of_eqOn hO₁ e1 hzO, hdC z hz]
  · have hz2 : z ∈ O₂ := by
      refine ⟨hz, ?_⟩
      by_contra hc
      simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hc
      exact hzO ⟨hz, show |z.2.1| < 9 * z.2.2.2 by linarith [hz.2.2.1],
        show |z.2.2.1| < 9 * z.2.2.2 by linarith [hz.2.2.1]⟩
    refine ⟨O₂, hO₂, hz2, hs2.congr hO₂ e2, ?_⟩
    rw [extDeriv_congr_of_eqOn hO₂ e2 hz2, hin.extDeriv_add (hcP.extDeriv hB) (h2B hz2),
      extDeriv_extDeriv_apply hB hcP (h2B hz2), add_zero]
    exact hΦ.2 z ⟨hz, Or.inr ((h2B hz2).2.imp (fun h => by linarith [hz.2.2.1])
      fun h => by linarith [hz.2.2.1])⟩

end QuantisationTheory.BVBFV.SeamRegularisation
