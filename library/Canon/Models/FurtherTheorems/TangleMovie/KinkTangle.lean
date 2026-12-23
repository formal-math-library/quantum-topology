/-
The diagram of a strand with a kink.
-/
import Canon.Models.FurtherTheorems.TangleMovie.KinkCurve
import Canon.Models.FurtherTheorems.TangleMovie.PlainFrame
import Canon.Models.FurtherTheorems.TangleMovie.StrandFrame
import Canon.Lemmas.Tangle.OfStrands
import Canon.Lemmas.Tangle.SmallCodes

/-!
# Strands with a kink

The tangles `kinkTangle κ` of the strands `kinkCurve κ`: for `κ < 1` they are in general position
and have no crossings, for `κ = 1` they are not in general position, and for `1 < κ` they are in
general position and have one crossing.
-/

open Set
open scoped ContDiff

namespace FurtherTheorems.TangleMovie

/-- The strand that makes a kink, in the box of width `2` and height `1`. -/
noncomputable def kinkTangle (κ : Icc (0 : ℝ) 2) : TangleB 1 0 :=
  TangleB.ofStrands 2 1 two_pos one_pos (fun _ => kinkCurve κ)
    (fun _ => ContDiff.comp (f := fun u : ℝ => ((κ : ℝ), u)) contDiff_kinkCurve
      (contDiff_const.prodMk contDiff_id))
    (fun _ u _ h => by
      rw [(hasDerivAt_kinkCurve κ u).deriv] at h
      obtain ⟨h1, h23⟩ := Prod.ext_iff.1 h
      obtain ⟨h2, h3⟩ := Prod.ext_iff.1 h23
      simp only [Prod.fst_zero, Prod.snd_zero] at h2 h3
      rw [h2, mul_zero, sub_zero] at h3
      exact one_ne_zero h3)
    (fun _ _ u _ v _ h => ⟨Subsingleton.elim _ _, kinkCurve_injective κ h⟩)
    (fun _ u hu => by
      have h0 := kinkBump_nonneg (4 * u - 2)
      have h1 := kinkBump_le_one (4 * u - 2)
      have hκ := κ.2
      show 0 < 1 + kinkBump (4 * u - 2) / 4 ∧ 1 + kinkBump (4 * u - 2) / 4 < 2 ∧
        -1 < (4 * u - 2) * kinkBump (4 * u - 2) / 4 ∧ (4 * u - 2) * kinkBump (4 * u - 2) / 4 < 1 ∧
        0 < 1 / 2 + (4 * u - 2) * (1 - κ * kinkBump (4 * u - 2)) / 4 ∧
        1 / 2 + (4 * u - 2) * (1 - κ * kinkBump (4 * u - 2)) / 4 < 1
      have h2 : 0 ≤ κ * kinkBump (4 * u - 2) := mul_nonneg hκ.1 h0
      have h3 : κ * kinkBump (4 * u - 2) ≤ 2 := by nlinarith [hκ.2]
      have hu1 := hu.1
      have hu2 := hu.2
      generalize kinkBump (4 * u - 2) = b at h0 h1 h2 h3
      generalize (κ : ℝ) * b = c at h2 h3
      have h4 : |(4 * u - 2) * (1 - c)| < 2 := by
        rw [abs_mul]
        have h5 : |4 * u - 2| < 2 := abs_lt.2 ⟨by linarith, by linarith⟩
        have h6 : |1 - c| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
        exact (mul_le_of_le_one_right (abs_nonneg _) h6).trans_lt h5
      rw [abs_lt] at h4
      exact ⟨by linarith, by linarith, by nlinarith, by nlinarith, by linarith [h4.1],
        by linarith [h4.2]⟩)
    (fun _ => by
      rw [kinkCurve_of_ge κ (Or.inl (by norm_num))]
      norm_num [TangleB.endLines])
    (fun _ => by
      rw [kinkCurve_of_ge κ (Or.inr (by norm_num))]
      norm_num [TangleB.endLines])

variable {κ : Icc (0 : ℝ) 2}

theorem kinkTangle_arc (i : Fin 1) : (kinkTangle κ).arc i = kinkCurve κ := rfl

theorem mem_carrier_kinkTangle {p : ℝ × ℝ × ℝ} :
    p ∈ (kinkTangle κ).carrier ↔ ∃ u ∈ Icc (0 : ℝ) 1, kinkCurve κ u = p := by
  constructor
  · rintro (hp | hp)
    · obtain ⟨i, u, hu, rfl⟩ := mem_iUnion.1 hp
      exact ⟨u, hu, rfl⟩
    · obtain ⟨j, -⟩ := mem_iUnion.1 hp
      exact j.elim0
  · rintro ⟨u, hu, rfl⟩
    exact Or.inl (mem_iUnion.2 ⟨0, u, hu, rfl⟩)

theorem hasStraightEnds_kinkTangle : HasStraightEnds (kinkTangle κ) := by
  refine ⟨1 / 4, by norm_num, fun i u => ⟨fun hu => ?_, fun hu => ?_⟩⟩
  · rw [kinkTangle_arc, kinkCurve_of_ge _ (Or.inl hu.le), kinkCurve_of_ge _ (Or.inl (by norm_num))]
    simp [inward]
  · rw [kinkTangle_arc, kinkCurve_of_ge _ (Or.inr (by linarith)),
      kinkCurve_of_ge _ (Or.inr (by norm_num))]
    norm_num [inward]

/-- Two different points of the strand with the same projection. -/
theorem eq_one_sub_of_proj {u v : ℝ}
    (h : TangleB.proj (kinkCurve κ u) = TangleB.proj (kinkCurve κ v)) (hne : u ≠ v) :
    v = 1 - u ∧ κ * kinkBump (4 * u - 2) = 1 :=
  eq_one_sub_of_proj_eq (Prod.ext_iff.1 h).1 (Prod.ext_iff.1 h).2 hne

/-- The strand is in general position except for `κ = 1`. -/
theorem hasGenericProjection_kinkTangle : (kinkTangle κ).HasGenericProjection ↔ (κ : ℝ) ≠ 1 := by
  constructor
  · rintro ⟨h, -⟩ hκ
    refine h (kinkCurve κ (1 / 2), deriv (kinkCurve κ) (1 / 2))
      (Or.inl ⟨0, 1 / 2, by norm_num, rfl⟩) ?_
    rw [(hasDerivAt_kinkCurve κ (1 / 2)).deriv]
    norm_num [TangleB.proj, kinkBump_zero, deriv_kinkBump_zero, hκ]
  · intro hκ
    have hj : ∀ j ∈ (kinkTangle κ).jets, ∃ u, j = (kinkCurve κ u, deriv (kinkCurve κ) u) := by
      rintro j (⟨i, u, -, rfl⟩ | ⟨i, -⟩)
      · exact ⟨u, rfl⟩
      · exact i.elim0
    refine ⟨fun j hj' => ?_, fun j hj₁ j' hj₂ hne hp => ?_, fun p hp q hq r hr h1 h2 => ?_⟩
    · obtain ⟨u, rfl⟩ := hj j hj'
      intro h0
      rcases deriv_kinkCurve_ne_zero hκ u with h | h
      · exact h (congrArg Prod.fst h0)
      · exact h (congrArg Prod.snd h0)
    · obtain ⟨u, rfl⟩ := hj j hj₁
      obtain ⟨v, rfl⟩ := hj j' hj₂
      have huv : u ≠ v := fun h => hne (by rw [h])
      obtain ⟨rfl, h1⟩ := eq_one_sub_of_proj hp huv
      rw [(hasDerivAt_kinkCurve κ u).deriv, (hasDerivAt_kinkCurve κ (1 - u)).deriv]
      have hs : 4 * (1 - u) - 2 = -(4 * u - 2) := by ring
      rw [hs, kinkBump_neg, deriv_kinkBump_neg]
      have h2 : kinkBump (4 * u - 2) ≠ 0 := fun h => by
        rw [h] at h1
        norm_num at h1
      have h3 : 4 * u - 2 ≠ 0 := fun h => huv (by linarith)
      have h4 := deriv_kinkBump_ne_zero h3 h2
      have h5 : (κ : ℝ) ≠ 0 := fun h => by
        rw [h] at h1
        norm_num at h1
      have h6 : -(2 * κ * (4 * u - 2) * deriv kinkBump (4 * u - 2) ^ 2) ≠ 0 :=
        neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero h5) h3)
          (pow_ne_zero 2 h4))
      refine fun h => h6 (Eq.trans ?_ h)
      show _ = deriv kinkBump (4 * u - 2) * (1 - κ * (kinkBump (4 * u - 2) +
        -(4 * u - 2) * -deriv kinkBump (4 * u - 2))) - (1 - κ * (kinkBump (4 * u - 2) +
          (4 * u - 2) * deriv kinkBump (4 * u - 2))) * -deriv kinkBump (4 * u - 2)
      linear_combination 2 * deriv kinkBump (4 * u - 2) * h1
    · obtain ⟨u, -, rfl⟩ := mem_carrier_kinkTangle.1 hp
      obtain ⟨v, -, rfl⟩ := mem_carrier_kinkTangle.1 hq
      obtain ⟨w, -, rfl⟩ := mem_carrier_kinkTangle.1 hr
      by_cases huv : u = v
      · exact Or.inl (by rw [huv])
      by_cases hvw : v = w
      · exact Or.inr (Or.inl (by rw [hvw]))
      have h3 := (eq_one_sub_of_proj h1 huv).1
      have h4 := (eq_one_sub_of_proj h2 hvw).1
      exact Or.inr (Or.inr (by rw [h4, h3]; congr 1; ring))

/-- The points of the strand over the crossings of its diagram. -/
theorem proj_mem_crossings_iff {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    TangleB.proj (kinkCurve κ u) ∈ (kinkTangle κ).crossings ↔
      κ * kinkBump (4 * u - 2) = 1 ∧ u ≠ 1 / 2 := by
  constructor
  · rintro ⟨p, hp, q, hq, hne, h1, h2⟩
    obtain ⟨v, -, rfl⟩ := mem_carrier_kinkTangle.1 hp
    obtain ⟨w, -, rfl⟩ := mem_carrier_kinkTangle.1 hq
    have hvw : v ≠ w := fun h => hne (by rw [h])
    obtain ⟨rfl, h3⟩ := eq_one_sub_of_proj (h1.trans h2.symm) hvw
    by_cases huv : u = v
    · subst huv
      exact ⟨h3, fun h => hvw (by linarith)⟩
    · obtain ⟨h4, h5⟩ := eq_one_sub_of_proj h1.symm huv
      exact ⟨h5, fun h => huv (by linarith)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨_, mem_carrier_kinkTangle.2 ⟨u, hu, rfl⟩, _, mem_carrier_kinkTangle.2 ⟨1 - u,
      ⟨by linarith [hu.2], by linarith [hu.1]⟩, rfl⟩, fun h => h2 ?_, rfl, ?_⟩
    · have := kinkCurve_injective κ h
      linarith
    · have hs : 4 * (1 - u) - 2 = -(4 * u - 2) := by ring
      refine Prod.ext ?_ ?_
      · show 1 + kinkBump (4 * (1 - u) - 2) / 4 = 1 + kinkBump (4 * u - 2) / 4
        rw [hs, kinkBump_neg]
      · show 1 / 2 + (4 * (1 - u) - 2) * (1 - κ * kinkBump (4 * (1 - u) - 2)) / 4 =
          1 / 2 + (4 * u - 2) * (1 - κ * kinkBump (4 * u - 2)) / 4
        rw [hs, kinkBump_neg, h1]
        ring

/-- Before the kink appears the strand has no crossings. -/
theorem crossings_kinkTangle_of_le (h : (κ : ℝ) ≤ 1) : (kinkTangle κ).crossings = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun c hc => ?_
  obtain ⟨p, hp, -, -, -, rfl, -⟩ := id hc
  obtain ⟨u, hu, rfl⟩ := mem_carrier_kinkTangle.1 hp
  obtain ⟨h1, h2⟩ := (proj_mem_crossings_iff hu).1 hc
  have h3 := kinkBump_lt_one (s := 4 * u - 2) fun h => h2 (by linarith)
  have h4 := kinkBump_nonneg (4 * u - 2)
  nlinarith

end FurtherTheorems.TangleMovie
