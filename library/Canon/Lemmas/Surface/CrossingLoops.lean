/-
Loops that cross one segment and otherwise stay in a simply connected set.
-/
import Canon.Lemmas.Surface.NormalCurveCores
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Analysis.Convex.Segment

/-!
# Loops crossing a segment once

Let a map of the plane send the points of a convex set off the horizontal axis into a simply
connected set `D`. Two loops that each follow a path of the convex set from below the axis to above
it and then stay in `D` are freely homotopic.

## Main results

* `Surface.exists_square_of_isSimplyConnected`: four sides in `D` are filled in `D`.
* `Surface.loopHomotopic_of_crossing`: the free homotopy.
-/

open Set Function
open scoped unitInterval

noncomputable section

namespace Surface

variable {X : Type*} [TopologicalSpace X] {D : Set X}

/-- In a simply connected set two paths `p₀`, `p₁` are homotopic through paths whose ends first
rest and then run along given paths `q₀`, `q₁` between the ends. -/
theorem exists_square_of_isSimplyConnected (hD : IsSimplyConnected D) {p₀ p₁ q₀ q₁ : ℝ → X}
    (hp₀ : Continuous p₀) (hp₁ : Continuous p₁) (hq₀ : Continuous q₀) (hq₁ : Continuous q₁)
    (hp₀D : MapsTo p₀ I D) (hp₁D : MapsTo p₁ I D) (hq₀D : MapsTo q₀ I D) (hq₁D : MapsTo q₁ I D)
    (h00 : p₀ 0 = q₀ 0) (h01 : p₀ 1 = q₁ 0) (h10 : p₁ 0 = q₀ 1) (h11 : p₁ 1 = q₁ 1) :
    ∃ M : ℝ × ℝ → X, Continuous M ∧ (∀ r ∈ I, M (0, r) = p₀ r) ∧ (∀ r ∈ I, M (1, r) = p₁ r) ∧
      (∀ s, M (s, 0) = q₀ (projIcc (0 : ℝ) 1 zero_le_one (2 * s - 1))) ∧
      ∀ s, M (s, 1) = q₁ (projIcc (0 : ℝ) 1 zero_le_one (2 * s - 1)) := by
  have := hD.simplyConnectedSpace
  -- from the broken path to `p₁`
  let a : I → ℝ := fun u => (1 - (u : ℝ)) / 3
  let H : I × ℝ → X := fun z =>
    if z.2 ≤ a z.1 then q₀ (z.1 + 3 * z.2)
    else if z.2 ≤ 1 - a z.1 then p₁ ((z.2 - a z.1) / (1 - 2 * a z.1))
    else q₁ (z.1 + 3 * (1 - z.2))
  have ha : Continuous a := by fun_prop
  have hne : ∀ z : I × ℝ, 1 - 2 * a z.1 ≠ 0 := fun z => by
    simp only [a]; linarith [z.1.2.1, z.1.2.2]
  have hH : Continuous H := by
    refine Continuous.if_le (by fun_prop) (Continuous.if_le ?_ (by fun_prop) continuous_snd
      (by fun_prop) fun z hz => ?_) continuous_snd (by fun_prop) fun z hz => ?_
    · exact hp₁.comp ((continuous_snd.sub (ha.comp continuous_fst)).div
        (by fun_prop) hne)
    · rw [hz, show 1 - a z.1 - a z.1 = 1 - 2 * a z.1 by ring, div_self (hne z), h11]
      congr 1
      simp only [a]; ring
    · rw [if_pos (by rw [hz]; simp only [a]; linarith [z.1.2.1]), hz, sub_self, zero_div, h10]
      congr 1
      simp only [a]; ring
  have hHD : ∀ u : I, ∀ r ∈ I, H (u, r) ∈ D := fun u r hr => by
    have h3 : 0 ≤ (u : ℝ) ∧ (u : ℝ) ≤ 1 := u.2
    simp only [H, a]
    split_ifs with h h'
    · exact hq₀D ⟨by linarith [hr.1], by linarith⟩
    · refine hp₁D ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 ?_⟩
      linarith
    · exact hq₁D ⟨by linarith [hr.2], by linarith⟩
  have hH0 : H (0, 0) = q₀ 0 ∧ H (0, 1) = q₁ 0 := by constructor <;> norm_num [H, a]
  -- a homotopy in `D` from `p₀` to the broken path
  let P : Path (⟨q₀ 0, hq₀D ⟨le_rfl, zero_le_one⟩⟩ : D) ⟨q₁ 0, hq₁D ⟨le_rfl, zero_le_one⟩⟩ :=
    { toFun := fun r => ⟨p₀ r, hp₀D r.2⟩
      continuous_toFun := (hp₀.comp continuous_subtype_val).subtype_mk _
      source' := Subtype.ext h00
      target' := Subtype.ext h01 }
  let Q : Path (⟨q₀ 0, hq₀D ⟨le_rfl, zero_le_one⟩⟩ : D) ⟨q₁ 0, hq₁D ⟨le_rfl, zero_le_one⟩⟩ :=
    { toFun := fun r => ⟨H (0, r), hHD 0 r r.2⟩
      continuous_toFun := (hH.comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _
      source' := Subtype.ext hH0.1
      target' := Subtype.ext hH0.2 }
  obtain ⟨G⟩ := SimplyConnectedSpace.paths_homotopic P Q
  let π : ℝ → I := projIcc 0 1 zero_le_one
  have hπ : Continuous π := continuous_projIcc
  refine ⟨fun z => if z.1 ≤ 1 / 2 then ((G (π (2 * z.1), π z.2) : D) : X)
      else H (π (2 * z.1 - 1), (π z.2 : ℝ)), ?_, fun r hr => ?_, fun r hr => ?_, fun s => ?_,
    fun s => ?_⟩
  · refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_fst continuous_const
      fun z hz => ?_
    simp only [hz]
    rw [show π (2 * (1 / 2 : ℝ)) = 1 from projIcc_of_right_le _ (by norm_num),
      show π (2 * (1 / 2 : ℝ) - 1) = 0 from projIcc_of_le_left _ (by norm_num), G.apply_one]
    rfl
  · simp only [mul_zero, show π 0 = 0 from projIcc_left _, G.apply_zero,
      show π r = ⟨r, hr⟩ from projIcc_of_mem _ hr, if_pos (show (0 : ℝ) ≤ 1 / 2 by norm_num)]
    rfl
  · dsimp only
    rw [if_neg (by norm_num : ¬ (1 : ℝ) ≤ 1 / 2), show π r = ⟨r, hr⟩ from projIcc_of_mem _ hr,
      show π (2 * 1 - 1) = 1 from projIcc_of_right_le _ (by norm_num)]
    simp only [H, a, Icc.coe_one, sub_self, zero_div]
    split_ifs with h h'
    · obtain rfl : r = 0 := le_antisymm h hr.1
      simp [h10]
    · simp
    · exact absurd hr.2 (by linarith [not_le.1 h'])
  · simp only [show π 0 = 0 from projIcc_left _]
    split_ifs with h
    · rw [show projIcc (0 : ℝ) 1 zero_le_one (2 * s - 1) = 0 from
        projIcc_of_le_left _ (by linarith)]
      simp
    · simp only [H, Icc.coe_zero]
      rw [if_pos (show (0 : ℝ) ≤ a _ by simp only [a]; linarith [(π (2 * s - 1)).2.2]),
        mul_zero, add_zero]
  · simp only [show π 1 = 1 from projIcc_right _]
    split_ifs with h
    · rw [show projIcc (0 : ℝ) 1 zero_le_one (2 * s - 1) = 0 from
        projIcc_of_le_left _ (by linarith)]
      simp
    · simp only [H, Icc.coe_one]
      have h3 : 0 ≤ (π (2 * s - 1) : ℝ) ∧ (π (2 * s - 1) : ℝ) ≤ 1 := (π (2 * s - 1)).2
      rw [if_neg (by simp only [a]; linarith)]
      split_ifs with h'
      · have : (π (2 * s - 1) : ℝ) = 1 := by simp only [a] at h'; linarith
        simp [a, π, this, h11]
      · simp [π]

/-- **Loops crossing once.** Let `E` send the points of the convex set `K` off the axis into the
simply connected set `D`. Two loops which near `0` run in `K` from below the axis to above it and
stay in `D` for the rest of a period are freely homotopic. -/
theorem loopHomotopic_of_crossing (hD : IsSimplyConnected D) {E : ℝ × ℝ → X} (hE : Continuous E)
    {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) (hKD : ∀ q ∈ K, q.2 ≠ 0 → E q ∈ D) {β β' : ℝ → X}
    (hβ : Continuous β) (hβp : Periodic β 1) (hβ' : Continuous β') (hβ'p : Periodic β' 1)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : 2 * δ < 1) {L L' : ℝ → ℝ × ℝ}
    (hL : ContinuousOn L (Icc (-δ) δ)) (hL' : ContinuousOn L' (Icc (-δ) δ))
    (hLK : MapsTo L (Icc (-δ) δ) K) (hL'K : MapsTo L' (Icc (-δ) δ) K)
    (hLE : EqOn (E ∘ L) β (Icc (-δ) δ)) (hL'E : EqOn (E ∘ L') β' (Icc (-δ) δ))
    (hLpos : 0 < (L δ).2 ∧ (L (-δ)).2 < 0) (hL'pos : 0 < (L' δ).2 ∧ (L' (-δ)).2 < 0)
    (hrest : MapsTo β (Icc δ (1 - δ)) D) (hrest' : MapsTo β' (Icc δ (1 - δ)) D) :
    LoopHomotopic β β' := by
  let q : ℝ → ℝ → X := fun x u => E ((1 - u) • L x + u • L' x)
  have hqD : ∀ x ∈ Icc (-δ) δ, ∀ u ∈ I, (1 - u) * (L x).2 + u * (L' x).2 ≠ 0 → q x u ∈ D :=
    fun x hx u hu h => hKD _ (hK (hLK hx) (hL'K hx) (by linarith [hu.2]) hu.1 (by ring))
      (by simpa using h)
  have hr : ∀ r ∈ I, δ + (1 - 2 * δ) * r ∈ Icc δ (1 - δ) := fun r hr =>
    ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩
  have hpow : δ ∈ Icc (-δ) δ ∧ -δ ∈ Icc (-δ) δ := ⟨⟨by linarith, le_rfl⟩, ⟨le_rfl, by linarith⟩⟩
  have hper : ∀ {γ : ℝ → X}, Periodic γ 1 → γ (δ + (1 - 2 * δ) * 1) = γ (-δ) := fun hγ => by
    rw [show δ + (1 - 2 * δ) * 1 = -δ + 1 by ring, hγ]
  have hE0 : ∀ {x}, x ∈ Icc (-δ) δ → q x 0 = β x ∧ q x 1 = β' x := fun hx => by
    simp only [q, sub_zero, one_smul, zero_smul, add_zero, sub_self, zero_add]
    exact ⟨hLE hx, hL'E hx⟩
  obtain ⟨M, hM, hM0, hM1, hMl, hMr⟩ := exists_square_of_isSimplyConnected hD
    (p₀ := fun r => β (δ + (1 - 2 * δ) * r)) (p₁ := fun r => β' (δ + (1 - 2 * δ) * r))
    (q₀ := q δ) (q₁ := q (-δ)) (by fun_prop) (by fun_prop) (by simp only [q]; fun_prop)
    (by simp only [q]; fun_prop) (fun r h => hrest (hr r h)) (fun r h => hrest' (hr r h))
    (fun u hu => hqD δ hpow.1 u hu (ne_of_gt (by
      rcases hu.1.eq_or_lt with rfl | h
      · simpa using hLpos.1
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [hu.2]) hLpos.1.le)
          (mul_pos h hL'pos.1))))
    (fun u hu => hqD (-δ) hpow.2 u hu (ne_of_lt (by
      rcases hu.1.eq_or_lt with rfl | h
      · simpa using hLpos.2
      · exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos (by linarith [hu.2])
          hLpos.2.le) (mul_neg_of_pos_of_neg h hL'pos.2))))
    (by simpa using (hE0 hpow.1).1.symm) (by rw [hper hβp, (hE0 hpow.2).1])
    (by simpa using (hE0 hpow.1).2.symm) (by rw [hper hβ'p, (hE0 hpow.2).2])
  let G : ℝ × ℝ → ℝ → X := fun z τ =>
    if τ ≤ 2 * δ then q (τ - δ) (projIcc (0 : ℝ) 1 zero_le_one (2 * z.1 - 1))
    else M (z.1, (τ - 2 * δ) / (1 - 2 * δ))
  have hG : ContinuousOn (uncurry G) (univ ×ˢ Icc (0 : ℝ) 1) := by
    refine ContinuousOn.if (fun w hw => ?_) ?_ (by fun_prop)
    · have hw2 : w.2 = 2 * δ := frontier_le_subset_eq continuous_snd continuous_const hw.2
      rw [hw2, show 2 * δ - δ = δ by ring, sub_self, zero_div, hMl]
    · have hm : MapsTo (fun w : (ℝ × ℝ) × ℝ => w.2 - δ)
          ((univ ×ˢ Icc (0 : ℝ) 1) ∩ closure {w | w.2 ≤ 2 * δ}) (Icc (-δ) δ) := fun w hw => by
        have h2 : w.2 ≤ 2 * δ :=
          closure_minimal subset_rfl (isClosed_le continuous_snd continuous_const) hw.2
        exact ⟨by linarith [hw.1.2.1], by linarith⟩
      have hp : Continuous fun w : (ℝ × ℝ) × ℝ =>
          (projIcc (0 : ℝ) 1 zero_le_one (2 * w.1.1 - 1) : ℝ) :=
        continuous_subtype_val.comp (continuous_projIcc.comp (by fun_prop))
      exact hE.comp_continuousOn ((ContinuousOn.smul (continuous_const.sub hp).continuousOn
        (hL.comp (by fun_prop) hm)).add (ContinuousOn.smul hp.continuousOn
        (hL'.comp (by fun_prop) hm)))
  have hG01 : ∀ z, G z 0 = G z 1 := fun z => by
    simp only [G]
    rw [if_pos (by linarith), if_neg (by linarith), zero_sub,
      div_self (by linarith : 1 - 2 * δ ≠ 0), hMr]
  have hcont : Continuous fun z : ℝ × ℝ => G z (Int.fract (z.2 + δ)) :=
    hG.comp_fract (by fun_prop) hG01
  have hval : ∀ (γ : ℝ → X), Periodic γ 1 → ∀ s, (∀ x ∈ Icc (-δ) δ,
      q x (projIcc (0 : ℝ) 1 zero_le_one (2 * s - 1)) = γ x) →
      (∀ r ∈ I, M (s, r) = γ (δ + (1 - 2 * δ) * r)) →
      ∀ t, G (s, t) (Int.fract (t + δ)) = γ t := fun γ hγ s h1 h2 t => by
    have ht : γ (Int.fract (t + δ) - δ) = γ t := by
      rw [show Int.fract (t + δ) - δ = t - (⌊t + δ⌋ : ℝ) * 1 by
        rw [← Int.self_sub_floor]; ring]
      exact hγ.sub_int_mul_eq _
    simp only [G]
    split_ifs with h
    · rw [h1 _ ⟨by linarith [Int.fract_nonneg (t + δ)], by linarith⟩, ht]
    · rw [h2 _ ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2
        (by linarith [Int.fract_lt_one (t + δ)])⟩, ← ht]
      congr 1
      rw [mul_div_cancel₀ _ (by linarith : (1 - 2 * δ) ≠ 0)]
      ring
  refine ⟨fun z => G z (Int.fract (z.2 + δ)), hcont, fun t => ?_, fun t => ?_, fun w t => ?_⟩
  · exact hval β hβp 0 (fun x hx => by
      rw [projIcc_of_le_left _ (by norm_num)]; exact (hE0 hx).1) hM0 t
  · exact hval β' hβ'p 1 (fun x hx => by
      rw [projIcc_of_right_le _ (by norm_num)]; exact (hE0 hx).2) hM1 t
  · simp only [G, add_right_comm t 1 δ, Int.fract_add_one]

end Surface
