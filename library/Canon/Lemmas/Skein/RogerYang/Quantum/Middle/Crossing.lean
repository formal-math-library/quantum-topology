/-
The crossing relation between the loose join, the low join and the join around the middle strand.
-/
import Canon.Lemmas.Skein.RogerYang.Quantum.CrossingExists
import Canon.Lemmas.Skein.RogerYang.Quantum.Motion
import Canon.Lemmas.Skein.RogerYang.Quantum.Middle.Loose
import Canon.Lemmas.Skein.RogerYang.Quantum.Middle.Low
import Canon.Lemmas.Skein.RogerYang.Quantum.Middle.Around
import Canon.Lemmas.Skein.RogerYang.Quantum.Middle.Strips

/-!
# The crossing of the middle congruence

A link whose content in a ball around a line over a puncture is `loose` moves to one with the
crossing in the chart.  Its smoothings move to links whose contents are `joinedLow` and
`joinedAround`, so the three links satisfy a crossing relation.

## Main statements

* `Skein.RogerYang.Quantum.IsLineBall.comp_chartPoint`: the chart in a ball.
* `Skein.RogerYang.Quantum.Middle.exists_crossing_relation`: the relation.
-/

open scoped Manifold ContDiff
open Set Function Skein.RibbonSurgery

noncomputable section

namespace Skein.RogerYang.Quantum

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] {V : Set Sbar} {o : Manifold.Orientation (𝓡 2) Sbar} {v : Sbar}
  {φ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ}

/-- The chart of the crossing in a ball around a line over a puncture. -/
theorem IsLineBall.comp_chartPoint (hφ : IsLineBall o V v φ) :
    IsOrientedBall (thickenedOrientation o) (φ ∘ Middle.chartPoint) ∧
      ∀ p ∈ standardBall, ((φ ∘ Middle.chartPoint) p).1 ∉ V :=
  ⟨⟨hφ.isOrientedBall.1.comp Middle.contDiff_chartPoint.contMDiff,
      fun x => Manifold.Orientation.PreservesAt.comp (f := Middle.chartPoint) (g := φ)
        (hφ.isOrientedBall.2.1 (Middle.chartPoint x)) (Middle.chartPoint_preserves x)
        (hφ.isOrientedBall.1.mdifferentiableAt (by simp))
        (Middle.contDiff_chartPoint.contMDiff.mdifferentiableAt (by simp)),
      (hφ.injective.comp Middle.chartPoint_injective).injOn⟩,
    fun p _ hV => Middle.chartPoint_zero_ne p ((hφ.mem_iff _).1 hV).1⟩

namespace Middle

/-- **The chart reads the crossing inside the crossing position.** -/
theorem crossed_inter_chart : crossed ∩ chartPoint '' standardBall =
    chartPoint '' (ribbonCrossing ∩ standardBall) := by
  ext p
  constructor
  · rintro ⟨hp, q, hq, rfl⟩
    exact ⟨q, ⟨(chartPoint_mem_crossed_iff hq).1 hp, hq⟩, rfl⟩
  · rintro ⟨q, ⟨hq, hqb⟩, rfl⟩
    exact ⟨(chartPoint_mem_crossed_iff hqb).2 hq, q, hqb, rfl⟩

/-- Two sets with the same part in `B` and the same part outside it are equal. -/
theorem eq_of_inter_eq_of_sdiff_eq {M : Type*} {X Y B : Set M} (h₁ : X ∩ B = Y ∩ B)
    (h₂ : X \ B = Y \ B) : X = Y := by
  rw [← inter_union_sdiff X B, h₁, h₂, inter_union_sdiff]

variable [T2Space Sbar]

/-- **The crossing relation.**  If a link is `loose` in the ball with two bands along the pieces
of the crossing, then together with the link which is `joinedLow` and one which is `joinedAround`
in the ball, and equal to it outside, it satisfies the crossing relation. -/
theorem exists_crossing_relation [SigmaCompactSpace Sbar] (hV : V.Finite)
    (hφ : IsLineBall o V v φ) {L LA : Link V} {n m : ℕ} {c : Fin n → ℝ × ℝ → Sbar × ℝ}
    {a : Fin m → ℝ × ℝ → Sbar × ℝ} (hP : IsLinkParam V c a) (hL : L.1 = bandSystemSet c a)
    {e : ℝ} (he : |e| = 1) (hs : HasLooseStrips φ e c a) {N : ℕ} (hN : HasArcsBelow N L)
    (hin : L.1 ∩ φ '' standardBall = φ '' loose)
    (hA : LA.1 ∩ φ '' standardBall = φ '' joinedLow)
    (hout : LA.1 \ φ '' standardBall = L.1 \ φ '' standardBall)
    (R : Type*) [CommRing R] (s : Rˣ) :
    ∃ B : Link V, B.1 ∩ φ '' standardBall = φ '' joinedAround ∧
      B.1 \ φ '' standardBall = L.1 \ φ '' standardBall ∧
      Finsupp.single (LinkClass.mk L) 1 -
          ((s ^ 2 : Rˣ) : R) • Finsupp.single (LinkClass.mk LA) 1 -
          ((s⁻¹ ^ 2 : Rˣ) : R) • Finsupp.single (LinkClass.mk B) 1 ∈
        crossingRelatorsBelow o R s N := by
  -- into the position of the crossing
  obtain ⟨D, hD, hDset, hover, hunder⟩ := exists_loose_move
  obtain ⟨Ξ, L₁, hΞ, hL₁, hval, -, hin₁, hout₁, hmk₁, harcs₁⟩ :=
    hφ.exists_link_motion hD.isCompactIsotopy subset_rfl hD.axis_iff L hin hDset
  have hP₁ := IsLinkParam.comp_motion hP hΞ 1
  have hset₁ : L₁.1 = bandSystemSet (fun i => Ξ 1 ∘ c i) (fun j => Ξ 1 ∘ a j) := by
    rw [hL₁, hL, TangleStack.bandSystemSet_comp]
  obtain ⟨ko, ku, so, wo, su, wu, hwo, hwu, hstrip⟩ := hs
  have hcomp : ∀ k q, Sum.elim (fun i => Ξ 1 ∘ c i) (fun j => Ξ 1 ∘ a j) k q =
      Ξ 1 (Sum.elim c a k q) := fun k q => by cases k <;> rfl
  -- the two pieces make the crossing in the chart
  obtain ⟨hψ, hoff⟩ := hφ.comp_chartPoint
  have hcentre : ∀ t ∈ Icc (-3 : ℝ) 3,
      -(1 / 8) + t / 128 ∈ Icc (-(3 / 16) : ℝ) (-(1 / 16)) ∧
      bump (-(1 / 8) + t / 128) = 1 ∧ step (-(1 / 8) + t / 128) = 0 := fun t ht =>
    ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, profiles_of_abs_cornerTime_le
      (by simp only [cornerTime]; rw [abs_le]; constructor <;> linarith [ht.1, ht.2])⟩
  have hσ : ∀ {r : ℝ}, r ∈ Icc (-1 : ℝ) 1 → r / 4 ∈ Icc (-(1 / 4) : ℝ) (1 / 4) := fun hr =>
    ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hball : L₁.1 ∩ (φ ∘ chartPoint) '' standardBall =
      (φ ∘ chartPoint) '' (ribbonCrossing ∩ standardBall) := by
    have hsub : φ '' (chartPoint '' standardBall) ⊆ φ '' standardBall :=
      image_mono (image_subset_iff.2 fun q _ => chartPoint_mem_standardBall q)
    rw [image_comp, image_comp, ← crossed_inter_chart, image_inter hφ.injective, ← hin₁,
      inter_assoc, inter_eq_right.2 hsub]
  obtain ⟨LA₁, LB₁, hLA₁, hLB₁, htriple⟩ := exists_isCrossingTriple hV hP₁ hset₁ hψ hoff
    (ko := ko) (ku := ku) (so := so - wo / 8) (co := wo / 128) (su := su - wu / 8)
    (cu := wu / 128) (div_ne_zero hwo (by norm_num)) (div_ne_zero hwu (by norm_num)) he
    (fun t ht r hr => by
      obtain ⟨hx, hb, hs0⟩ := hcentre t ht
      obtain ⟨⟨hdom, hv⟩, -⟩ := hstrip _ hx r hr
      rw [show so - wo / 8 + wo / 128 * t = so + wo * (-(1 / 8) + t / 128) by ring]
      refine ⟨hdom, ?_⟩
      rw [hcomp, hv, hval, hover _ _ (hσ hr), hb, hs0, comp_apply, overRibbon]
      congr 1
      ext k
      fin_cases k <;> simp [chartPoint, compressLine_of_abs_le one_pos (abs_le.2 ht),
        compressLine_of_abs_le one_pos (show |(0 : ℝ)| ≤ 3 by norm_num), hill_zero]
      rw [squeeze_of_abs_le (abs_le.2 ⟨by linarith [hr.1, hr.2], by linarith [hr.1, hr.2]⟩)]
      ring)
    (fun t ht r hr => by
      obtain ⟨hx, hb, -⟩ := hcentre t ht
      obtain ⟨-, hdom, hv⟩ := hstrip _ hx r hr
      rw [show su - wu / 8 + wu / 128 * t = su + wu * (-(1 / 8) + t / 128) by ring]
      refine ⟨hdom, ?_⟩
      rw [hcomp, hv, hval, hunder _ _ (hσ hr), hb, mul_one, comp_apply, underRibbon]
      congr 1
      ext k
      fin_cases k <;> simp [chartPoint, compressLine_of_abs_le one_pos (abs_le.2 ht),
        compressLine_of_abs_le one_pos (show |(0 : ℝ)| ≤ 3 by norm_num), hill_zero]
      rw [squeeze_of_abs_le (abs_le.2 ⟨by linarith [hr.1, hr.2], by linarith [hr.1, hr.2]⟩)]
      ring)
    hball
  -- the contents of the two smoothings
  have hpart : ∀ {P : Set (EuclideanSpace ℝ (Fin 3))} {X : Set (Sbar × ℝ)},
      X = L₁.1 \ (φ ∘ chartPoint) '' standardBall ∪ (φ ∘ chartPoint) '' (P ∩ standardBall) →
      X ∩ φ '' standardBall =
          φ '' (crossed \ chartPoint '' standardBall ∪ chartPoint '' (P ∩ standardBall)) ∧
        X \ φ '' standardBall = L.1 \ φ '' standardBall := by
    intro P X hX
    have hsub : φ '' (chartPoint '' (P ∩ standardBall)) ⊆ φ '' standardBall :=
      image_mono (image_subset_iff.2 fun q _ => chartPoint_mem_standardBall q)
    have hsub' : φ '' (chartPoint '' standardBall) ⊆ φ '' standardBall :=
      image_mono (image_subset_iff.2 fun q _ => chartPoint_mem_standardBall q)
    rw [image_comp, image_comp] at hX
    constructor
    · rw [hX, union_inter_distrib_right, inter_eq_left.2 hsub, image_union,
        image_sdiff hφ.injective, ← hin₁, inter_sdiff_assoc]
      congr 1
      ext x
      simp only [mem_inter_iff, mem_sdiff]
      tauto
    · rw [hX, union_sdiff_distrib, sdiff_eq_empty.2 hsub, union_empty, ← hout₁]
      ext x
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun h' => h.2 (hsub' h')⟩, h.2⟩⟩
  obtain ⟨hinA, houtA⟩ := hpart hLA₁
  obtain ⟨hinB, houtB⟩ := hpart hLB₁
  rw [smoothedA_eq] at hinA
  rw [smoothedB_eq] at hinB
  obtain ⟨DA, hDA, hDAset⟩ := moves_smoothedA
  obtain ⟨DB, hDB, hDBset⟩ := moves_smoothedB
  obtain ⟨-, LA₂, -, -, -, -, hinA₂, houtA₂, hmkA, -⟩ :=
    hφ.exists_link_motion hDA.isCompactIsotopy subset_rfl hDA.axis_iff LA₁ hinA hDAset
  obtain ⟨-, B, -, -, -, -, hinB₂, houtB₂, hmkB, -⟩ :=
    hφ.exists_link_motion hDB.isCompactIsotopy subset_rfl hDB.axis_iff LB₁ hinB hDBset
  have hLA : LA₂ = LA := Subtype.ext (eq_of_inter_eq_of_sdiff_eq (hinA₂.trans hA.symm)
    ((houtA₂.trans houtA).trans hout.symm))
  refine ⟨B, hinB₂, houtB₂.trans houtB, L₁, LA₁, LB₁, htriple, harcs₁ N hN, ?_⟩
  rw [hmk₁, hmkA, hmkB, hLA]

end Middle

end Skein.RogerYang.Quantum
