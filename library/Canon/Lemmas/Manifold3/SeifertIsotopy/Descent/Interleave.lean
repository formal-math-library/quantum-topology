/-
Two disjoint connected sets of a strip do not separate each other's points on the sides.
-/
import Canon.Lemmas.Jordan.StripCrossing
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Convex.Segment

/-!
# Interleaved points on the sides of a strip

In the strip `0 ≤ re ≤ 1` let a path connected compact set and a preconnected one be disjoint,
the first with the higher of two points on the left side. Then the first has no point on a side
below the second set's points there: with the points prolonged outside the strip, they would
cross.

## Main results

* `Manifold3.SeifertIsotopy.not_interleaved`
-/

open Set Function Complex

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- A horizontal segment followed by a vertical one. -/
private def elbow (x y x' y' : ℝ) : Set ℂ :=
  segment ℝ (⟨x, y⟩ : ℂ) ⟨x', y⟩ ∪ segment ℝ (⟨x', y⟩ : ℂ) ⟨x', y'⟩

private theorem mem_elbow {x y x' y' : ℝ} {z : ℂ} (h : z ∈ elbow x y x' y') :
    (z.re ∈ uIcc x x' ∧ z.im = y) ∨ (z.re = x' ∧ z.im ∈ uIcc y y') := by
  rcases h with ⟨u, v, hu, hv, huv, rfl⟩ | ⟨u, v, hu, hv, huv, rfl⟩
  · refine Or.inl ⟨?_, ?_⟩
    · rw [← segment_eq_uIcc]
      exact ⟨u, v, hu, hv, huv, by simp⟩
    · simp [← add_mul, huv]
  · refine Or.inr ⟨?_, ?_⟩
    · simp [← add_mul, huv]
    · rw [← segment_eq_uIcc]
      exact ⟨u, v, hu, hv, huv, by simp⟩

private theorem elbow_spec (x y x' y' : ℝ) : IsCompact (elbow x y x' y') ∧
    IsPathConnected (elbow x y x' y') ∧ (⟨x, y⟩ : ℂ) ∈ elbow x y x' y' ∧
    (⟨x', y'⟩ : ℂ) ∈ elbow x y x' y' := by
  have hseg : ∀ a b : ℂ, IsCompact (segment ℝ a b) ∧ IsPathConnected (segment ℝ a b) := fun a b =>
    ⟨by rw [segment_eq_image_lineMap]; exact isCompact_Icc.image AffineMap.lineMap_continuous,
      (convex_segment a b).isPathConnected ⟨a, left_mem_segment ℝ a b⟩⟩
  exact ⟨(hseg _ _).1.union (hseg _ _).1,
    (hseg _ _).2.union (hseg _ _).2 ⟨_, right_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩,
    Or.inl (left_mem_segment ℝ _ _), Or.inr (right_mem_segment ℝ _ _)⟩

/-- **Disjoint sets of a strip do not interleave on its sides.** -/
theorem not_interleaved {A B : Set ℂ} (hA : IsPathConnected A) (hAc : IsCompact A)
    (hB : IsPreconnected B) (hBc : IsCompact B) (hAs : ∀ z ∈ A, z.re ∈ Icc (0 : ℝ) 1)
    (hBs : ∀ z ∈ B, z.re ∈ Icc (0 : ℝ) 1) (hd : Disjoint A B) {p p' q q' : ℂ}
    (hp : p ∈ A) (hp' : p' ∈ A) (hq : q ∈ B) (hq' : q' ∈ B) (hp0 : p.re = 0) (hq0 : q.re = 0)
    (hqp : q.im < p.im) (hps : p'.re = 0 ∨ p'.re = 1) (hqs : q'.re = 0 ∨ q'.re = 1)
    (h0 : p'.re = 0 → p'.im < q.im) (h0' : q'.re = 0 → p.im < q'.im)
    (h1 : p'.re = 1 → q'.re = 1 → p'.im < q'.im) : False := by
  obtain ⟨N, hN1, hN⟩ : ∃ N : ℝ, 1 ≤ N ∧ ∀ z ∈ A ∪ B, |z.im| + 2 ≤ N := by
    obtain ⟨C, hC⟩ := (hAc.union hBc).exists_bound_of_continuousOn continuous_im.continuousOn
    refine ⟨max C 0 + 2, by linarith [le_max_right C 0], fun z hz => ?_⟩
    have := hC z hz
    rw [Real.norm_eq_abs] at this
    linarith [le_max_left C 0]
  have bp := hN p (Or.inl hp)
  have bp' := hN p' (Or.inl hp')
  have bq := hN q (Or.inr hq)
  have bq' := hN q' (Or.inr hq')
  rw [← le_sub_iff_add_le, abs_le] at bp bp' bq bq'
  -- the exits
  obtain ⟨xa, hxa⟩ : ∃ x : ℝ, x = if p'.re = 0 then -1 / 2 else 5 / 2 := ⟨_, rfl⟩
  obtain ⟨xb, hxb⟩ : ∃ x : ℝ, x = if q'.re = 0 then -2 else 2 := ⟨_, rfl⟩
  set T₁ := elbow p.re p.im (-3) p.im
  set T₂ := elbow p'.re p'.im xa (-N + 1)
  set T₃ := elbow xa (-N + 1) 3 (-N + 1)
  set U₁ := elbow q.re q.im (-1) (-N)
  set U₂ := elbow q'.re q'.im xb N
  obtain ⟨c1, k1, a1, b1⟩ := elbow_spec p.re p.im (-3) p.im
  obtain ⟨c2, k2, a2, b2⟩ := elbow_spec p'.re p'.im xa (-N + 1)
  obtain ⟨c3, k3, a3, b3⟩ := elbow_spec xa (-N + 1) 3 (-N + 1)
  obtain ⟨d1, l1, e1, f1⟩ := elbow_spec q.re q.im (-1) (-N)
  obtain ⟨d2, l2, e2, f2⟩ := elbow_spec q'.re q'.im xb N
  have eta : ∀ z : ℂ, (⟨z.re, z.im⟩ : ℂ) = z := fun z => rfl
  rw [eta] at a1 a2 e1 e2
  set P := A ∪ T₁ ∪ T₂ ∪ T₃
  set K := B ∪ U₁ ∪ U₂
  have hP : IsPathConnected P := ((hA.union k1 ⟨p, hp, a1⟩).union k2 ⟨p', Or.inl hp', a2⟩).union k3
    ⟨_, Or.inr b2, a3⟩
  have hK : IsCompact K := (hBc.union d1).union d2
  have hKc : IsPreconnected K :=
    (hB.union q hq e1 l1.isConnected.isPreconnected).union q' (Or.inl hq') e2
      l2.isConnected.isPreconnected
  obtain ⟨π, hπ⟩ := hP.joinedIn ⟨-3, p.im⟩ (Or.inl (Or.inl (Or.inr b1))) ⟨3, -N + 1⟩ (Or.inr b3)
  have hxa' : xa = -1 / 2 ∧ p'.re = 0 ∨ xa = 5 / 2 ∧ p'.re = 1 := by
    rcases hps with h | h <;> simp [hxa, h]
  have hxb' : xb = -2 ∧ q'.re = 0 ∨ xb = 2 ∧ q'.re = 1 := by
    rcases hqs with h | h <;> simp [hxb, h]
  -- where the prolongations are
  have hT₁ : ∀ z ∈ T₁, z.re ∈ Icc (-3 : ℝ) 0 ∧ z.im = p.im := fun z hz => by
    rcases mem_elbow hz with ⟨h, h'⟩ | ⟨h, h'⟩
    · rw [hp0, uIcc_of_ge (by norm_num)] at h
      exact ⟨h, h'⟩
    · rw [uIcc_self, mem_singleton_iff] at h'
      exact ⟨by rw [h]; constructor <;> norm_num, h'⟩
  have hT₃ : ∀ z ∈ T₃, z.re ∈ Icc (-1 / 2 : ℝ) 3 ∧ z.im = -N + 1 := fun z hz => by
    have hxI : xa ∈ Icc (-1 / 2 : ℝ) 3 := by
      rcases hxa' with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> constructor <;> norm_num
    rcases mem_elbow hz with ⟨h, h'⟩ | ⟨h, h'⟩
    · exact ⟨uIcc_subset_Icc hxI ⟨by norm_num, le_rfl⟩ h, h'⟩
    · rw [uIcc_self, mem_singleton_iff] at h'
      exact ⟨by rw [h]; constructor <;> norm_num, h'⟩
  have hT₂ : ∀ z ∈ T₂, z.im ∈ Icc (-N + 1) p'.im ∧
      (p'.re = 0 ∧ (z.re ∈ Icc (-1 / 2 : ℝ) 0 ∧ z.im = p'.im ∨ z.re = -1 / 2) ∨
        p'.re = 1 ∧ (z.re ∈ Icc (1 : ℝ) (5 / 2) ∧ z.im = p'.im ∨ z.re = 5 / 2)) := fun z hz => by
    rcases mem_elbow hz with ⟨h, h'⟩ | ⟨h, h'⟩
    · refine ⟨⟨by linarith [bp'.1], h'.le⟩, ?_⟩
      rcases hxa' with ⟨e, e'⟩ | ⟨e, e'⟩
      · rw [e, e', uIcc_of_ge (by norm_num)] at h
        exact Or.inl ⟨e', Or.inl ⟨h, h'⟩⟩
      · rw [e, e', uIcc_of_le (by norm_num)] at h
        exact Or.inr ⟨e', Or.inl ⟨h, h'⟩⟩
    · rw [uIcc_of_ge (by linarith [bp'.1])] at h'
      exact ⟨h', hxa'.imp (fun e => ⟨e.2, Or.inr (h.trans e.1)⟩) fun e => ⟨e.2, Or.inr (h.trans e.1)⟩⟩
  have hU₁ : ∀ z ∈ U₁, z.re ∈ Icc (-1 : ℝ) 0 ∧ z.im ∈ Icc (-N) q.im ∧
      (z.im = q.im ∨ z.re = -1) := fun z hz => by
    rcases mem_elbow hz with ⟨h, h'⟩ | ⟨h, h'⟩
    · rw [hq0, uIcc_of_ge (by norm_num)] at h
      exact ⟨h, ⟨by linarith [bq.1], h'.le⟩, Or.inl h'⟩
    · rw [uIcc_of_ge (by linarith [bq.1])] at h'
      exact ⟨by rw [h]; constructor <;> norm_num, h', Or.inr h⟩
  have hU₂ : ∀ z ∈ U₂, z.im ∈ Icc q'.im N ∧
      (q'.re = 0 ∧ (z.re ∈ Icc (-2 : ℝ) 0 ∧ z.im = q'.im ∨ z.re = -2) ∨
        q'.re = 1 ∧ (z.re ∈ Icc (1 : ℝ) 2 ∧ z.im = q'.im ∨ z.re = 2)) := fun z hz => by
    rcases mem_elbow hz with ⟨h, h'⟩ | ⟨h, h'⟩
    · refine ⟨⟨h'.ge, by linarith [bq'.2]⟩, ?_⟩
      rcases hxb' with ⟨e, e'⟩ | ⟨e, e'⟩
      · rw [e, e', uIcc_of_ge (by norm_num)] at h
        exact Or.inl ⟨e', Or.inl ⟨h, h'⟩⟩
      · rw [e, e', uIcc_of_le (by norm_num)] at h
        exact Or.inr ⟨e', Or.inl ⟨h, h'⟩⟩
    · rw [uIcc_of_le (by linarith [bq'.2])] at h'
      exact ⟨h', hxb'.imp (fun e => ⟨e.2, Or.inr (h.trans e.1)⟩) fun e => ⟨e.2, Or.inr (h.trans e.1)⟩⟩
  have hKb : ∀ z ∈ K, z.re ∈ Icc (-2 : ℝ) 2 := by
    rintro z ((hz | hz) | hz)
    · exact ⟨by linarith [(hBs z hz).1], by linarith [(hBs z hz).2]⟩
    · exact ⟨by linarith [(hU₁ z hz).1.1], by linarith [(hU₁ z hz).1.2]⟩
    · rcases (hU₂ z hz).2 with ⟨-, ⟨h, -⟩ | h⟩ | ⟨-, ⟨h, -⟩ | h⟩
      all_goals first
        | (rw [h]; constructor <;> norm_num)
        | exact ⟨by linarith [h.1], by linarith [h.2]⟩
  obtain ⟨z, ⟨s, hs, hsz⟩, hzK⟩ := Jordan.inter_nonempty_of_crossing hK hKc
    π.continuous_extend.continuousOn (b := -N) (t := N) (Or.inl (Or.inr f1)) rfl (Or.inr f2) rfl
    (fun s hs => by
      have h := hπ ⟨s, hs⟩
      rw [← π.extend_apply hs] at h
      rcases h with ((h | h) | h) | h
      · have := abs_le.1 (le_sub_iff_add_le.2 (hN _ (Or.inl h)))
        exact ⟨by linarith, by linarith⟩
      · rw [(hT₁ _ h).2]; exact ⟨by linarith [bp.1], by linarith [bp.2]⟩
      · exact ⟨by linarith [(hT₂ _ h).1.1], by linarith [(hT₂ _ h).1.2, bp'.2]⟩
      · rw [(hT₃ _ h).2]; exact ⟨by linarith, by linarith⟩)
    (fun z hz => by rw [π.extend_zero]; linarith [(hKb z hz).1])
    fun z hz => by rw [π.extend_one]; linarith [(hKb z hz).2]
  have hzP : z ∈ P := by
    rw [← hsz, π.extend_apply hs]
    exact hπ _
  -- no two prolonged pieces meet
  rcases hzP with ((hz | hz) | hz) | hz <;> rcases hzK with (hk | hk) | hk
  · exact disjoint_left.1 hd hz hk
  · obtain ⟨h, -, h'⟩ := hU₁ z hk
    rcases h' with h' | h'
    · obtain rfl : z = q := Complex.ext (by linarith [(hAs z hz).1, h.2]) h'
      exact disjoint_left.1 hd hz hq
    · linarith [(hAs z hz).1]
  · rcases (hU₂ z hk).2 with ⟨e, ⟨h, h'⟩ | h⟩ | ⟨e, ⟨h, h'⟩ | h⟩
    · obtain rfl : z = q' := Complex.ext (by linarith [(hAs z hz).1, h.2]) h'
      exact disjoint_left.1 hd hz hq'
    · linarith [(hAs z hz).1]
    · obtain rfl : z = q' := Complex.ext (by linarith [(hAs z hz).2, h.1]) h'
      exact disjoint_left.1 hd hz hq'
    · linarith [(hAs z hz).2]
  · obtain ⟨h, h'⟩ := hT₁ z hz
    obtain rfl : z = p := Complex.ext (by linarith [(hBs z hk).1, h.2]) h'
    exact disjoint_left.1 hd hp hk
  · linarith [(hT₁ z hz).2, (hU₁ z hk).2.1.2]
  · obtain ⟨h, h'⟩ := hT₁ z hz
    rcases (hU₂ z hk).2 with ⟨e, -⟩ | ⟨e, ⟨g, -⟩ | g⟩
    · linarith [(hU₂ z hk).1.1, h0' e]
    · linarith [h.2, g.1]
    · linarith [h.2]
  · rcases (hT₂ z hz).2 with ⟨e, ⟨h, h'⟩ | h⟩ | ⟨e, ⟨h, h'⟩ | h⟩
    · obtain rfl : z = p' := Complex.ext (by linarith [(hBs z hk).1, h.2]) h'
      exact disjoint_left.1 hd hp' hk
    · linarith [(hBs z hk).1]
    · obtain rfl : z = p' := Complex.ext (by linarith [(hBs z hk).2, h.1]) h'
      exact disjoint_left.1 hd hp' hk
    · linarith [(hBs z hk).2]
  · obtain ⟨g, -, g'⟩ := hU₁ z hk
    rcases (hT₂ z hz).2 with ⟨e, he⟩ | ⟨e, ⟨h, -⟩ | h⟩
    · rcases g' with g' | g'
      · linarith [(hT₂ z hz).1.2, h0 e]
      · rcases he with ⟨h, -⟩ | h <;> first | linarith [h.1] | linarith
    · linarith [g.2, h.1]
    · linarith [g.2]
  · rcases (hT₂ z hz).2 with ⟨e, he⟩ | ⟨e, he⟩ <;> rcases (hU₂ z hk).2 with ⟨e', he'⟩ | ⟨e', he'⟩
    · linarith [(hT₂ z hz).1.2, (hU₂ z hk).1.1, h0 e, h0' e']
    · rcases he with ⟨h, -⟩ | h <;> rcases he' with ⟨g, -⟩ | g <;>
        first | linarith [h.2, g.1] | linarith [h.2] | linarith [g.1] | linarith
    · rcases he with ⟨h, -⟩ | h <;> rcases he' with ⟨g, -⟩ | g <;>
        first | linarith [h.1, g.2] | linarith [h.1] | linarith [g.2] | linarith
    · linarith [(hT₂ z hz).1.2, (hU₂ z hk).1.1, h1 e e']
  · have := abs_le.1 (le_sub_iff_add_le.2 (hN z (Or.inr hk)))
    linarith [(hT₃ z hz).2]
  · obtain ⟨g, -, g'⟩ := hU₁ z hk
    rcases g' with g' | g'
    · linarith [(hT₃ z hz).2, bq.1]
    · linarith [(hT₃ z hz).1.1]
  · linarith [(hT₃ z hz).2, (hU₂ z hk).1.1, bq'.1]

end Manifold3.SeifertIsotopy

end
