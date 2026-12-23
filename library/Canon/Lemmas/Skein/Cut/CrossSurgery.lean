/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Cut.CrossSmoothings
import Canon.Lemmas.Skein.Wall.SmoothingExists
import Canon.Lemmas.Skein.Wall.StandardStrands

/-!
# The surgery at the crossing of two strands at the boundary

A stated tangle which is the crossed strands `Skein.crossStrands` in a half-disc chart, and whose
two crossed strands are end windows of a parametrisation, is the first member of a skein triple:
the chart of the crossing `Skein.crossModel` reads the two strands as the standard crossing of
two ribbons, run through lengthwise, and the two smoothings are, in the half-disc chart, the cap
with the returning arc, and the standard strands.

## Main statements

* `Skein.StatedTangle.exists_isSkeinTriple_crossStrands`: the skein triple.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ}

namespace StatedTangle

variable {L : Type}

/-- **The surgery at the crossing of two strands at the boundary.**  Let the bands of a
parametrisation be the crossed strands `crossStrands` in the box of the half-disc chart `ψ × f`,
the two crossed strands being end windows of the parametrisation, run through at the speed `20`
with the vertical transversals upwards.  Then the stated tangle of the parametrisation, with any
states, is the first member of a skein triple: there are stated tangles `TA` and `TB`, with the
same bands outside the box and with the same ends and states, which in the box are the cap with
the returning arc (the `A`-smoothing of the crossing, read in the chart of the crossing) and the
standard strands (the `B`-smoothing). -/
theorem exists_isSkeinTriple_crossStrands [T2Space S] (hψ : IsOrientedHalfDisc o ψ)
    (hf : IsHeightChange f) {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
    (h : IsTangleParam I (I.boundary S) c a) (σ : Fin m → Bool → L) {j : Fin 2 → Fin m}
    {e : Fin 2 → Bool}
    (hpic : bandSystemSet c a ∩ Prod.map ψ f '' standardHalfBall =
      Prod.map ψ f '' (crossStrands ∩ standardHalfBall))
    (hup : ∀ τ ∈ Icc (0 : ℝ) (1 / 8), ∀ s ∈ Icc (-1 : ℝ) 1, a (j 0) (KRel.fromEnd (e 0) τ, s) =
      KRel.halfChart ψ f ((20 * τ, crossUpperY (20 * τ)), crossUpperZ (20 * τ) + s / 4))
    (hlo : ∀ τ ∈ Icc (0 : ℝ) (1 / 8), ∀ s ∈ Icc (-1 : ℝ) 1, a (j 1) (KRel.fromEnd (e 1) τ, s) =
      KRel.halfChart ψ f ((20 * τ, crossLowerY (20 * τ)), crossLowerZ (20 * τ) + s / 4)) :
    ∃ TA TB : StatedTangle I (I.boundary S) L,
      TA.1.1 = bandSystemSet c a \ Prod.map ψ f '' standardHalfBall ∪
        Prod.map ψ f '' ((crossCap ∪ crossArc) ∩ standardHalfBall) ∧
      TB.1.1 = bandSystemSet c a \ Prod.map ψ f '' standardHalfBall ∪
        Prod.map ψ f '' (endStrands ∩ standardHalfBall) ∧
      TA.1.2 = (StatedTangle.ofParam h σ).1.2 ∧ TB.1.2 = (StatedTangle.ofParam h σ).1.2 ∧
      StatedTangle.IsSkeinTriple o (StatedTangle.ofParam h σ) TA TB := by
  have hφ : IsOrientedBall (thickenedOrientation o) fun p => Prod.map ψ f (crossModel p) :=
    hψ.isOrientedBall_crossModel hf
  -- the two strips: the lengthwise parameters of the crossing in the two windows
  set so : ℝ := KRel.fromEnd (e 0) (11 / 160) with hso
  set co : ℝ := if e 0 then -(1 / 320) else 1 / 320 with hco
  set su : ℝ := KRel.fromEnd (e 1) (11 / 160) with hsu
  set cu : ℝ := if e 1 then 1 / 320 else -(1 / 320) with hcu
  have hco0 : co ≠ 0 := by
    rw [hco]
    split_ifs <;> norm_num
  have hcu0 : cu ≠ 0 := by
    rw [hcu]
    split_ifs <;> norm_num
  have hso' : ∀ x : ℝ, so + co * x = KRel.fromEnd (e 0) (11 / 160 + x / 320) := by
    intro x
    rw [hso, hco]
    cases e 0
    · rw [KRel.fromEnd_false, KRel.fromEnd_false]
      simp only [Bool.false_eq_true, if_false]
      ring
    · rw [KRel.fromEnd_true, KRel.fromEnd_true]
      simp only [if_true]
      ring
  have hsu' : ∀ y : ℝ, su + cu * y = KRel.fromEnd (e 1) (11 / 160 - y / 320) := by
    intro y
    rw [hsu, hcu]
    cases e 1
    · rw [KRel.fromEnd_false, KRel.fromEnd_false]
      simp only [Bool.false_eq_true, if_false]
      ring
    · rw [KRel.fromEnd_true, KRel.fromEnd_true]
      simp only [if_true]
      ring
  have hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      so + co * x ∈ KRel.coreDom (n := n) (m := m) (Sum.inr (j 0)) ∧
        Sum.elim c a (Sum.inr (j 0)) (so + co * x, 1 * s) =
          Prod.map ψ f (crossModel (overRibbon (x, s))) := by
    intro x hx s hs
    have hτ : 11 / 160 + x / 320 ∈ Icc (0 : ℝ) (1 / 8) :=
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hτ' : 11 / 160 + x / 320 ∈ Icc (0 : ℝ) 1 := ⟨hτ.1, by linarith [hτ.2]⟩
    rw [hso' x, one_mul]
    refine ⟨KRel.fromEnd_mem_Icc _ hτ', ?_⟩
    have h20 : 20 * (11 / 160 + x / 320) = 11 / 8 + x / 16 := by ring
    change a (j 0) (KRel.fromEnd (e 0) (11 / 160 + x / 320), s) =
      Prod.map ψ f (crossModel (overRibbon (x, s)))
    rw [hup _ hτ s hs, h20,
      crossModel_overRibbon (abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩) s,
      KRel.halfChart, KRel.halfPlanePt_eq_pt]
    rfl
  have hunder : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      su + cu * y ∈ KRel.coreDom (n := n) (m := m) (Sum.inr (j 1)) ∧
        Sum.elim c a (Sum.inr (j 1)) (su + cu * y, 1 * s) =
          Prod.map ψ f (crossModel (underRibbon (y, s))) := by
    intro y hy s hs
    have hτ : 11 / 160 - y / 320 ∈ Icc (0 : ℝ) (1 / 8) :=
      ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have hτ' : 11 / 160 - y / 320 ∈ Icc (0 : ℝ) 1 := ⟨hτ.1, by linarith [hτ.2]⟩
    rw [hsu' y, one_mul]
    refine ⟨KRel.fromEnd_mem_Icc _ hτ', ?_⟩
    have h20 : 20 * (11 / 160 - y / 320) = 11 / 8 - y / 16 := by ring
    change a (j 1) (KRel.fromEnd (e 1) (11 / 160 - y / 320), s) =
      Prod.map ψ f (crossModel (underRibbon (y, s)))
    rw [hlo _ hτ s hs, h20,
      crossModel_underRibbon (abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩) s,
      KRel.halfChart, KRel.halfPlanePt_eq_pt]
    rfl
  -- the surgery
  obtain ⟨TA, TB, hTA, hTB, hTA2, hTB2, htriple⟩ :=
    StatedTangle.exists_isSkeinTriple_of_strips (o := o) (Tp := StatedTangle.ofParam h σ) h rfl
      hφ hco0 hcu0 abs_one hover hunder (hψ.inter_image_crossModel hf hpic)
  refine ⟨TA, TB, ?_, ?_, hTA2, hTB2, htriple⟩
  · rw [hTA]
    exact hψ.diff_union_image_aSmoothing hf hpic
  · rw [hTB]
    exact hψ.diff_union_image_bSmoothing hf hpic

end StatedTangle

end Skein
