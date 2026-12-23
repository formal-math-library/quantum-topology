/-
The cell of a point off disjoint chords reaches the rim.
-/
import Canon.Lemmas.SkeinStructure.Guts.ChordCells

/-!
# The cells of chords at the rim

Disjoint chords with their ends on the rim leave no cell inside the disc: beside a chord that
bounds the cell of a point, the rim next to an end of the chord has the same sides.

## Main results

* `SkeinStructure.Guts.exists_norm_eq_one_sameSide`: a point of the rim on the same sides of all
  chords as a given point.
-/

open Set Metric Topology Filter

noncomputable section

namespace SkeinStructure.Guts

variable {ι : Type*} [Finite ι] {p q : ι → ℂ} {x : ℂ}

/-- **Every point off disjoint chords has a point of the rim on the same sides.** -/
theorem exists_norm_eq_one_sameSide (hp : ∀ j, ‖p j‖ = 1 ∧ ‖q j‖ = 1 ∧ p j ≠ q j)
    (hd : Pairwise fun i j => Disjoint (segment ℝ (p i) (q i)) (segment ℝ (p j) (q j)))
    (hx : ‖x‖ ≤ 1) (hx0 : ∀ j, chordMap (p j) (q j) x ≠ 0) :
    ∃ z, ‖z‖ = 1 ∧ ∀ j, 0 < chordMap (p j) (q j) x * chordMap (p j) (q j) z := by
  classical
  have := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, ∃ z, ‖z‖ = 1 ∧
      ∀ j ∈ s, 0 < chordMap (p j) (q j) x * chordMap (p j) (q j) z by
    obtain ⟨z, hz, h⟩ := this Finset.univ
    exact ⟨z, hz, fun j => h j (Finset.mem_univ j)⟩
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨1, norm_one, by simp⟩
  | @insert k s hk ih =>
    obtain ⟨z, hz, hzs⟩ := ih
    set f : ι → ℂ → ℝ := fun j w => chordMap (p j) (q j) x * chordMap (p j) (q j) w with hf
    have hfc : ∀ j, Continuous (f j) := fun j =>
      continuous_const.mul (continuous_chordMap _ _)
    rcases lt_or_ge 0 (f k z) with h | h
    · exact ⟨z, hz, fun j hj => (Finset.mem_insert.1 hj).elim (fun e => e.symm ▸ h) (hzs j)⟩
    -- the chord is crossed on the way to `z`
    obtain ⟨t, ⟨ht0, ht1⟩, htk⟩ : ∃ t ∈ Icc (0 : ℝ) 1, f k (AffineMap.lineMap x z t) = 0 :=
      intermediate_value_Icc' zero_le_one ((hfc k).comp AffineMap.lineMap_continuous).continuousOn
        ⟨by simpa using h, by simpa [hf] using mul_self_nonneg _⟩
    set w := AffineMap.lineMap x z t
    have hw : w ∈ segment ℝ (p k) (q k) :=
      (setOf_chordMap_eq_zero (hp k).1 (hp k).2.1 (hp k).2.2).subset
        ⟨(convex_closedBall 0 1).lineMap_mem (mem_closedBall_zero_iff.2 hx)
          (mem_closedBall_zero_iff.2 hz.le) ⟨ht0, ht1⟩,
          (mul_eq_zero.1 htk).resolve_left (hx0 k)⟩
    -- so the ends of the chord are on the same sides of the other chords
    have hend : ∀ j ∈ s, 0 < f j (p k) := fun j hj => by
      have hjw : 0 < f j w := by
        simp only [hf, w, chordMap_lineMap]
        rcases ht1.eq_or_lt with rfl | ht
        · simpa using hzs j hj
        · nlinarith [mul_pos (sub_pos.2 ht) (mul_self_pos.2 (hx0 j)),
            mul_nonneg ht0 (hzs j hj).le]
      by_contra! hjp
      obtain ⟨v, hv, hv0⟩ := (convex_segment (p k) (q k)).isPreconnected.intermediate_value₂
        (left_mem_segment ℝ _ _) hw (hfc j).continuousOn continuousOn_const hjp hjw.le
      have hvj : v ∈ segment ℝ (p j) (q j) :=
        (setOf_chordMap_eq_zero (hp j).1 (hp j).2.1 (hp j).2.2).subset
          ⟨(convex_closedBall 0 1).segment_subset (mem_closedBall_zero_iff.2 (hp k).1.le)
            (mem_closedBall_zero_iff.2 (hp k).2.1.le) hv,
            (mul_eq_zero.1 hv0).resolve_left (hx0 j)⟩
      exact disjoint_left.1 (hd fun e : j = k => hk (e ▸ hj)) hvj hv
    obtain ⟨a, ha⟩ := Circle.exp_surjective
      ⟨p k, by simpa [Submonoid.unitSphere] using (hp k).1⟩
    obtain ⟨b, hb⟩ := Circle.exp_surjective
      ⟨q k, by simpa [Submonoid.unitSphere] using (hp k).2.1⟩
    have ha' : (Circle.exp a : ℂ) = p k := congrArg Subtype.val ha
    have hb' : (Circle.exp b : ℂ) = q k := congrArg Subtype.val hb
    set S : ℝ → ℝ := fun ε => Real.sin ((b - a) / 2) * Real.sin ((a + ε - b) / 2) with hS
    have hS0 : S 0 < 0 := by
      have hne : Real.sin ((b - a) / 2) ≠ 0 := fun h0 => (hp k).2.2 <| by
        obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 h0
        rw [← ha', ← hb', Circle.exp_eq_exp.2 ⟨-n, ?_⟩]
        push_cast
        linarith
      simp only [hS, add_zero, show (a - b) / 2 = -((b - a) / 2) by ring, Real.sin_neg]
      nlinarith [mul_self_pos.2 hne]
    have hcS : Continuous S := by fun_prop
    have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), S ε < 0 ∧ ∀ j ∈ s, 0 < f j (Circle.exp (a + ε)) :=
      (hcS.continuousAt.eventually_lt continuousAt_const hS0).and <|
        (Finset.eventually_all s).2 fun j hj =>
          continuousAt_const.eventually_lt
            ((hfc j).comp (by fun_prop : Continuous fun ε : ℝ =>
              (Circle.exp (a + ε) : ℂ))).continuousAt
            (by simpa [ha'] using hend j hj)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
    set e := min (δ / 2) 1 with he
    have he0 : 0 < e := lt_min (by linarith) one_pos
    have hsin : 0 < Real.sin (e / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith)
      (by linarith [Real.pi_gt_three, min_le_right (δ / 2) 1])
    obtain ⟨ε, hεe, hεk⟩ : ∃ ε, |ε| = e ∧
        chordMap (p k) (q k) x * Real.sin (ε / 2) < 0 := by
      rcases (hx0 k).lt_or_gt with hneg | hpos
      · exact ⟨e, abs_of_pos he0, mul_neg_of_neg_of_pos hneg hsin⟩
      · exact ⟨-e, by rw [abs_neg, abs_of_pos he0],
          by rw [neg_div, Real.sin_neg]; exact mul_neg_of_pos_of_neg hpos (neg_lt_zero.2 hsin)⟩
    obtain ⟨hSε, hjε⟩ := hball (y := ε) (by
      rw [Real.dist_eq, sub_zero, hεe]; linarith [min_le_left (δ / 2) 1])
    refine ⟨Circle.exp (a + ε), Circle.norm_coe _, fun j hj => ?_⟩
    rcases Finset.mem_insert.1 hj with rfl | hj
    · nth_rw 2 [← ha', ← hb']
      rw [chordMap_exp, add_sub_cancel_left]
      simp only [hS] at hSε
      nlinarith [mul_pos_of_neg_of_neg hεk hSε]
    · exact hjε j hj

end SkeinStructure.Guts

end
