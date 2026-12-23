/-
Closed curves which agree outside an arc.
-/
import Canon.Lemmas.Links5.Proofs.Cerf.ArcInterval

/-!
# Closed curves which agree outside an arc

A closed curve `ν` runs over all of the closed curve `κ` but an arc.  The times at which `ν` is on
the rest of `κ` form an interval.

## Main definitions

* `Links5.Cerf.IsOuterArc`.

## Main results

* `Links5.Cerf.exists_isOuterArc`.
-/

open Set Function Filter Topology
open scoped Real

noncomputable section

namespace Links5.Cerf

variable {X : Type*} {κ ν σ : ℝ → X} {K : Set X} {r : ℝ} {a b : ℝ → ℝ}

/-- The closed curve `ν` of period `2π` enters the arc `σ` of the closed curve `K` at the times `a
z` and leaves it at the times `b z`, where `z` is the distance from the part `[0, 1]` of the arc.
Outside it stays on `K`. -/
structure IsOuterArc (ν σ : ℝ → X) (K : Set X) (r : ℝ) (a b : ℝ → ℝ) : Prop where
  /-- The times at which the curve enters the arc depend continuously on the distance. -/
  continuousOn_left : ContinuousOn a (Icc 0 r)
  /-- The times at which it leaves the arc do so as well. -/
  continuousOn_right : ContinuousOn b (Icc 0 r)
  /-- It comes closer. -/
  strictAntiOn : StrictAntiOn a (Icc 0 r)
  /-- It goes away. -/
  strictMonoOn : StrictMonoOn b (Icc 0 r)
  /-- The part `[0, 1]` takes some time. -/
  lt : a 0 < b 0
  /-- The way back takes some time. -/
  lt_add : b r < a r + 2 * π
  /-- The position at the first times. -/
  apply_left : ∀ z ∈ Icc 0 r, ν (a z) = σ (-z)
  /-- The position at the second times. -/
  apply_right : ∀ z ∈ Icc 0 r, ν (b z) = σ (1 + z)
  /-- On the way back the curve is on `K` and not on the arc. -/
  outside : ∀ z ∈ Icc 0 r, ∀ t ∈ Icc (b z) (a z + 2 * π),
    ν t ∈ K ∧ ∀ u ∈ Ioo (-z) (1 + z), ν t ≠ σ u
  /-- Between the two times it is on `K` at most where it is on the arc. -/
  inside : ∀ z ∈ Icc 0 r, ∀ t ∈ Ioo (a z) (b z), ν t ∈ K → ∃ u ∈ Ioo (-z) (1 + z), ν t = σ u

/-- Before it enters the inner part of the arc the curve is on the outer part. -/
theorem IsOuterArc.exists_left (h : IsOuterArc ν σ K r a b) {z z' t : ℝ} (hz : 0 ≤ z)
    (hzz' : z ≤ z') (hz' : z' ≤ r) (ht : t ∈ Icc (a z') (a z)) : ∃ y ∈ Icc z z', ν t = σ (-y) := by
  obtain ⟨y, hy, rfl⟩ := intermediate_value_Icc' hzz'
    (h.continuousOn_left.mono (Icc_subset_Icc hz hz')) ht
  exact ⟨y, hy, h.apply_left y ⟨hz.trans hy.1, hy.2.trans hz'⟩⟩

/-- After it has left the inner part of the arc the curve is on the outer part. -/
theorem IsOuterArc.exists_right (h : IsOuterArc ν σ K r a b) {z z' t : ℝ} (hz : 0 ≤ z)
    (hzz' : z ≤ z') (hz' : z' ≤ r) (ht : t ∈ Icc (b z) (b z')) :
    ∃ y ∈ Icc z z', ν t = σ (1 + y) := by
  obtain ⟨y, hy, rfl⟩ := intermediate_value_Icc hzz'
    (h.continuousOn_right.mono (Icc_subset_Icc hz hz')) ht
  exact ⟨y, hy, h.apply_right y ⟨hz.trans hy.1, hy.2.trans hz'⟩⟩

/-- No multiple of the period lies strictly between zero and the period. -/
theorem eq_zero_of_mem_Ioo {x : ℝ} {k : ℤ} (h : x = k * (2 * π)) (h' : x ∈ Ioo (-(2 * π)) (2 * π)) :
    x = 0 := by
  have hπ := Real.two_pi_pos
  rw [h] at h' ⊢
  have : |(k : ℝ)| < 1 := by
    rw [abs_lt]
    constructor <;> nlinarith [h'.1, h'.2]
  have h0 : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast this)
  simp [h0]

theorem isOuterArc_of_monotone (hκp : ∀ t, κ (t + 2 * π) = κ t)
    (hκi : ∀ s t, κ s = κ t → ∃ k : ℤ, s - t = k * (2 * π)) (hνp : ∀ t, ν (t + 2 * π) = ν t)
    (hνi : ∀ s t, ν s = ν t → ∃ k : ℤ, s - t = k * (2 * π)) (hr : 0 < r) {F G : ℝ → ℝ}
    (hF : Continuous F) (hFm : StrictMonoOn F (Icc (-r) (1 + r))) (hF2 : F (1 + r) < F (-r) + 2 * π)
    (hFσ : ∀ u ∈ Icc (-r) (1 + r), κ (F u) = σ u) (hG : Continuous G)
    (hGm : StrictMonoOn G (Icc (F 1) (F 0 + 2 * π))) (hG2 : G (F 0 + 2 * π) < G (F 1) + 2 * π)
    (hGν : ∀ s ∈ Icc (F 1) (F 0 + 2 * π), ν (G s) = κ s) :
    IsOuterArc ν σ (range κ) r (fun z => G (F (-z) + 2 * π) - 2 * π) fun z => G (F (1 + z)) := by
  have hπ := Real.two_pi_pos
  have hl : ∀ z ∈ Icc 0 r, -z ∈ Icc (-r) (1 + r) := fun z hz =>
    ⟨by linarith [hz.2], by linarith [hz.1]⟩
  have hr' : ∀ z ∈ Icc 0 r, 1 + z ∈ Icc (-r) (1 + r) := fun z hz =>
    ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have h0 : (0 : ℝ) ∈ Icc 0 r := ⟨le_rfl, hr.le⟩
  have hFl : ∀ z ∈ Icc 0 r, F (-z) + 2 * π ∈ Icc (F 1) (F 0 + 2 * π) := fun z hz => by
    have h1 := hFm.monotoneOn (hl z hz) (hl 0 h0) (by linarith [hz.1])
    have h2 := hFm.monotoneOn (hl r ⟨hr.le, le_rfl⟩) (hl z hz) (by linarith [hz.2])
    have h3 := hFm.monotoneOn (hr' 0 h0) (hr' r ⟨hr.le, le_rfl⟩) (by linarith)
    rw [neg_zero] at h1
    rw [add_zero] at h3
    exact ⟨by linarith, by linarith⟩
  have hFr : ∀ z ∈ Icc 0 r, F (1 + z) ∈ Icc (F 1) (F 0 + 2 * π) := fun z hz => by
    have h1 := hFm.monotoneOn (hr' 0 h0) (hr' z hz) (by linarith [hz.1])
    have h2 := hFm.monotoneOn (hr' z hz) (hr' r ⟨hr.le, le_rfl⟩) (by linarith [hz.2])
    have h3 := hFm.monotoneOn (hl r ⟨hr.le, le_rfl⟩) (hl 0 h0) (by linarith)
    rw [neg_zero] at h3
    rw [add_zero] at h1
    exact ⟨by linarith, by linarith⟩
  have hlt : ∀ z ∈ Icc 0 r, F (1 + z) < F (-z) + 2 * π := fun z hz => by
    have h1 := hFm.monotoneOn (hl r ⟨hr.le, le_rfl⟩) (hl z hz) (by linarith [hz.2])
    have h2 := hFm.monotoneOn (hr' z hz) (hr' r ⟨hr.le, le_rfl⟩) (by linarith [hz.2])
    linarith
  have hout : ∀ z ∈ Icc 0 r, ∀ s ∈ Icc (F (1 + z)) (F (-z) + 2 * π), ∀ u ∈ Ioo (-z) (1 + z),
      κ s ≠ σ u := fun z hz s hs u hu e => by
    have hu' : u ∈ Icc (-r) (1 + r) := ⟨by linarith [hz.2, hu.1], by linarith [hz.2, hu.2]⟩
    rw [← hFσ u hu'] at e
    obtain ⟨k, hk⟩ := hκi _ _ e
    have h1 := hFm (hl z hz) hu' hu.1
    have h2 := hFm hu' (hr' z hz) hu.2
    have := eq_zero_of_mem_Ioo hk ⟨by linarith [hs.1], by linarith [hs.2]⟩
    linarith [hs.1]
  refine ⟨?_, ?_, fun z hz w hw hzw => ?_, fun z hz w hw hzw => ?_, ?_, ?_, fun z hz => ?_,
    fun z hz => ?_, fun z hz t ht => ?_, fun z hz t ht => ?_⟩
  · exact (by fun_prop : Continuous fun z => G (F (-z) + 2 * π) - 2 * π).continuousOn
  · exact (by fun_prop : Continuous fun z => G (F (1 + z))).continuousOn
  · have := hGm (hFl w hw) (hFl z hz) (by linarith [hFm (hl w hw) (hl z hz) (by linarith)])
    simpa using this
  · exact hGm (hFr z hz) (hFr w hw) (hFm (hr' z hz) (hr' w hw) (by linarith))
  · simp only [neg_zero, add_zero]
    linarith
  · simp only [sub_add_cancel]
    exact hGm (hFr r ⟨hr.le, le_rfl⟩) (hFl r ⟨hr.le, le_rfl⟩) (hlt r ⟨hr.le, le_rfl⟩)
  · have h := hνp (G (F (-z) + 2 * π) - 2 * π)
    rw [sub_add_cancel] at h
    rw [← h, hGν _ (hFl z hz), hκp, hFσ _ (hl z hz)]
  · rw [hGν _ (hFr z hz), hFσ _ (hr' z hz)]
  · simp only [sub_add_cancel] at ht
    obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc (hlt z hz).le hG.continuousOn ht
    have hs' : s ∈ Icc (F 1) (F 0 + 2 * π) := ⟨(hFr z hz).1.trans hs.1, hs.2.trans (hFl z hz).2⟩
    rw [hGν s hs']
    exact ⟨mem_range_self s, hout z hz s hs⟩
  · rintro ⟨s₀, e⟩
    -- the time on the second curve in the period which begins at the end of the arc
    obtain ⟨s, ⟨hs, hs'⟩, e'⟩ : ∃ s ∈ Ico (F (1 + z)) (F (1 + z) + 2 * π), κ s = κ s₀ := by
      have hper : Periodic κ (2 * π) := hκp
      obtain ⟨s, hs, e⟩ := hper.exists_mem_Ico hπ s₀ (F (1 + z))
      exact ⟨s, hs, e.symm⟩
    rw [e] at e'
    rcases le_or_gt s (F (-z) + 2 * π) with h | h
    · have hs2 : s ∈ Icc (F 1) (F 0 + 2 * π) := ⟨(hFr z hz).1.trans hs, h.trans (hFl z hz).2⟩
      rw [← hGν s hs2] at e'
      obtain ⟨k, hk⟩ := hνi _ _ e'
      have h1 := hGm.monotoneOn (hFr z hz) hs2 hs
      have h2 := hGm.monotoneOn hs2 (hFl z hz) h
      have := eq_zero_of_mem_Ioo hk ⟨by linarith [ht.2], by linarith [ht.1]⟩
      linarith [ht.2]
    · obtain ⟨u, hu, hu'⟩ := intermediate_value_Icc (by linarith [hz.1] : -z ≤ 1 + z)
        hF.continuousOn (show s - 2 * π ∈ Icc (F (-z)) (F (1 + z)) from ⟨by linarith, by linarith⟩)
      have hu1 : -z ≠ u := by
        rintro rfl
        linarith
      have hu2 : u ≠ 1 + z := by
        rintro rfl
        linarith
      refine ⟨u, ⟨lt_of_le_of_ne hu.1 hu1, lt_of_le_of_ne hu.2 hu2⟩, ?_⟩
      rw [← hFσ u ⟨by linarith [hz.2, hu.1], by linarith [hz.2, hu.2]⟩, hu', ← e']
      have := hκp (s - 2 * π)
      rwa [sub_add_cancel] at this

variable [TopologicalSpace X] [T2Space X]

theorem exists_isOuterArc_of_monotone (hκ : Continuous κ) (hκp : ∀ t, κ (t + 2 * π) = κ t)
    (hκi : ∀ s t, κ s = κ t → ∃ k : ℤ, s - t = k * (2 * π)) (hν : Continuous ν)
    (hνp : ∀ t, ν (t + 2 * π) = ν t) (hνi : ∀ s t, ν s = ν t → ∃ k : ℤ, s - t = k * (2 * π))
    (hr : 0 < r) {F : ℝ → ℝ} (hF : Continuous F) (hFm : StrictMonoOn F (Icc (-r) (1 + r)))
    (hF2 : F (1 + r) < F (-r) + 2 * π) (hFσ : ∀ u ∈ Icc (-r) (1 + r), κ (F u) = σ u)
    (hout : ∀ s, κ s ∈ range ν ∨ ∃ u ∈ Ioo (0 : ℝ) 1, κ s = σ u) :
    (∃ a b, IsOuterArc ν σ (range κ) r a b) ∨
      ∃ a b, IsOuterArc ν (fun u => σ (1 - u)) (range κ) r a b := by
  have h0 : (0 : ℝ) ∈ Icc (-r) (1 + r) := ⟨by linarith, by linarith⟩
  have h1 : (1 : ℝ) ∈ Icc (-r) (1 + r) := ⟨by linarith, by linarith⟩
  have hl := hFm.monotoneOn ⟨le_rfl, by linarith⟩ h0 (by linarith)
  have hr' := hFm.monotoneOn h1 ⟨by linarith, le_rfl⟩ (by linarith)
  have hinj : InjOn κ (Icc (F 1) (F 0 + 2 * π)) := fun s hs t ht e => by
    obtain ⟨k, hk⟩ := hκi _ _ e
    have := eq_zero_of_mem_Ioo hk ⟨by linarith [hs.1, ht.2, hFm h0 h1 one_pos],
      by linarith [hs.2, ht.1, hFm h0 h1 one_pos]⟩
    linarith
  have hmem : ∀ s ∈ Icc (F 1) (F 0 + 2 * π), κ s ∈ range ν := fun s hs => by
    refine (hout s).resolve_right ?_
    rintro ⟨u, hu, e⟩
    have hu' : u ∈ Icc (-r) (1 + r) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    rw [← hFσ u hu'] at e
    obtain ⟨k, hk⟩ := hκi _ _ e
    have h2 := hFm h0 hu' hu.1
    have h3 := hFm hu' h1 hu.2
    have := eq_zero_of_mem_Ioo hk ⟨by linarith [hs.1, Real.pi_pos], by linarith [hs.2]⟩
    linarith [hs.1]
  obtain ⟨G, hG, hGν, hGm, hG2⟩ := exists_arc_parameter hν hνp hνi
    (show F 1 < F 0 + 2 * π by linarith) hκ.continuousOn hinj hmem
  rw [abs_lt] at hG2
  rcases hGm with hGm | hGm
  · exact .inl ⟨_, _, isOuterArc_of_monotone hκp hκi hνp hνi hr hF hFm hF2 hFσ hG hGm
      (by linarith [hG2.2]) hGν⟩
  · have hm : ∀ {u}, u ∈ Icc (-r) (1 + r) → 1 - u ∈ Icc (-r) (1 + r) := fun h =>
      ⟨by linarith [h.2], by linarith [h.1]⟩
    have hp : ∀ s, κ (2 * π - s) = κ (-s) := fun s => by
      rw [← hκp (-s)]
      congr 1
      ring
    have key := isOuterArc_of_monotone (κ := fun s => κ (-s)) (ν := ν) (σ := fun u => σ (1 - u))
      (r := r) (F := fun u => -F (1 - u)) (G := fun s => G (2 * π - s)) (fun t => by
        rw [← hκp (-(t + 2 * π))]
        congr 1
        ring) (fun s t e => by
        obtain ⟨k, hk⟩ := hκi _ _ e
        exact ⟨-k, by push_cast; linarith⟩) hνp hνi hr (by fun_prop)
      (fun u hu v hv huv => neg_lt_neg (hFm (hm hv) (hm hu) (by linarith))) (by
        simp only [sub_add_cancel_left, sub_neg_eq_add]
        linarith) (fun u hu => by
        simp only [neg_neg]
        exact hFσ _ (hm hu)) (by fun_prop) (fun s hs t ht hst => ?_) ?_ fun s hs => ?_
    · have e : range (fun s => κ (-s)) = range κ := (Equiv.neg ℝ).surjective.range_comp κ
      exact .inr ⟨_, _, e ▸ key⟩
    · simp only [sub_self, sub_zero] at hs ht
      exact hGm ⟨by linarith [ht.2], by linarith [ht.1]⟩ ⟨by linarith [hs.2], by linarith [hs.1]⟩
        (by linarith)
    · simp only [sub_self, sub_zero, sub_neg_eq_add]
      rw [show 2 * π - (-F 1 + 2 * π) = F 1 by ring, add_comm (2 * π)]
      linarith [hG2.1]
    · simp only [sub_self, sub_zero] at hs
      rw [hGν _ ⟨by linarith [hs.2], by linarith [hs.1]⟩, hp]

/-- **Two closed curves which agree outside an arc.**  The second curve enters the arc and leaves
it, in one of the two directions of the arc. -/
theorem exists_isOuterArc (hκ : Continuous κ) (hκp : ∀ t, κ (t + 2 * π) = κ t)
    (hκi : ∀ s t, κ s = κ t → ∃ k : ℤ, s - t = k * (2 * π)) (hν : Continuous ν)
    (hνp : ∀ t, ν (t + 2 * π) = ν t) (hνi : ∀ s t, ν s = ν t → ∃ k : ℤ, s - t = k * (2 * π))
    (hr : 0 < r) (hσ : ContinuousOn σ (Icc (-r) (1 + r))) (hσi : InjOn σ (Icc (-r) (1 + r)))
    (hm : ∀ u ∈ Icc (-r) (1 + r), σ u ∈ range κ)
    (hout : ∀ s, κ s ∈ range ν ∨ ∃ u ∈ Ioo (0 : ℝ) 1, κ s = σ u) :
    (∃ a b, IsOuterArc ν σ (range κ) r a b) ∨
      ∃ a b, IsOuterArc ν (fun u => σ (1 - u)) (range κ) r a b := by
  obtain ⟨F, hF, hFσ, hFm, hF2⟩ := exists_arc_parameter hκ hκp hκi (by linarith) hσ hσi hm
  rw [abs_lt] at hF2
  rcases hFm with hFm | hFm
  · exact exists_isOuterArc_of_monotone hκ hκp hκi hν hνp hνi hr hF hFm (by linarith [hF2.2]) hFσ
      hout
  · rw [show range κ = range fun s => κ (-s) from ((Equiv.neg ℝ).surjective.range_comp κ).symm]
    refine exists_isOuterArc_of_monotone (κ := fun s => κ (-s)) (by fun_prop) (fun t => ?_)
      (fun s t e => ?_) hν hνp hνi hr hF.neg hFm.neg (by simp only [Pi.neg_apply]; linarith [hF2.1])
      (fun u hu => ?_) fun s => hout (-s)
    · rw [← hκp (-(t + 2 * π))]
      congr 1
      ring
    · obtain ⟨k, hk⟩ := hκi _ _ e
      exact ⟨-k, by push_cast; linarith⟩
    · rw [Pi.neg_apply, neg_neg, hFσ u hu]

end Links5.Cerf
