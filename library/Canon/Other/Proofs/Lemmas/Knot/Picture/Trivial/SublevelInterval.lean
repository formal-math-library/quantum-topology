import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Persistence of a sublevel interval

A function of a real variable that falls to the left of zero and rises to the right has a closed
interval as sublevel set; so, with transversal ends, does every nearby member of a family.
For the squared distance of a strand from the centre of a disc this says that nearby strands meet
the disc in one arc, crossing the rim transversally.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace Canon

variable {X : Type*} [TopologicalSpace X] {t : X} {η c : ℝ} {g dg : X → ℝ → ℝ}

/-- Near a member that falls to a value below `c` and then rises, both strictly and above `c` at
the two ends, every member is at most `c` exactly on a closed interval, with transversal ends. -/
theorem eventually_sublevel_eq_Icc
    (hg : ∀ s ∈ Icc (-η) η, ContinuousAt (fun p : X × ℝ => g p.1 p.2) (t, s))
    (hdg : ∀ s ∈ Icc (-η) η, ContinuousAt (fun p : X × ℝ => dg p.1 p.2) (t, s))
    (hd : ∀ᶠ τ in 𝓝 t, ∀ s ∈ Icc (-η) η, HasDerivAt (g τ) (dg τ s) s)
    (hη : 0 < η) (hsign : ∀ s ∈ Icc (-η) η, s ≠ 0 → 0 < s * dg t s) (h0 : g t 0 < c)
    (hl : c < g t (-η)) (hr : c < g t η) :
    ∀ᶠ τ in 𝓝 t, ∃ S₁ S₂, -η < S₁ ∧ S₁ < S₂ ∧ S₂ < η ∧ g τ S₁ = c ∧ g τ S₂ = c ∧
      dg τ S₁ < 0 ∧ 0 < dg τ S₂ ∧ {s ∈ Icc (-η) η | g τ s ≤ c} = Icc S₁ S₂ ∧
      ∀ s ∈ Ioo S₁ S₂, g τ s < c := by
  have hdt := hd.self_of_nhds
  have hc : ∀ τ, (∀ s ∈ Icc (-η) η, HasDerivAt (g τ) (dg τ s) s) →
      ∀ {u v : ℝ}, -η ≤ u → v ≤ η → ContinuousOn (g τ) (Icc u v) := fun τ h u v hu hv s hs =>
    (h s ⟨hu.trans hs.1, hs.2.trans hv⟩).continuousAt.continuousWithinAt
  have hsub : ∀ {u v s : ℝ}, -η ≤ u → v ≤ η → s ∈ interior (Icc u v) → s ∈ Icc (-η) η :=
    fun hu hv hs => ⟨hu.trans (interior_subset hs).1, (interior_subset hs).2.trans hv⟩
  have hanti : StrictAntiOn (g t) (Icc (-η) 0) := strictAntiOn_of_hasDerivWithinAt_neg
    (convex_Icc _ _) (hc t hdt le_rfl hη.le)
    (fun s hs => (hdt s (hsub le_rfl hη.le hs)).hasDerivWithinAt) fun s hs => by
      rw [interior_Icc] at hs
      exact (pos_and_pos_or_neg_and_neg_of_mul_pos
        (hsign s ⟨hs.1.le, by linarith [hs.2]⟩ hs.2.ne)).resolve_left (fun h => by
           linarith [hs.2, h.1])
        |>.2
  have hmono : StrictMonoOn (g t) (Icc 0 η) := strictMonoOn_of_hasDerivWithinAt_pos
    (convex_Icc _ _) (hc t hdt (by linarith) le_rfl)
    (fun s hs => (hdt s (hsub (by linarith) le_rfl hs)).hasDerivWithinAt) fun s hs => by
      rw [interior_Icc] at hs
      exact (pos_and_pos_or_neg_and_neg_of_mul_pos
        (hsign s ⟨by linarith [hs.1], hs.2.le⟩ hs.1.ne')).resolve_right (fun h => by
           linarith [hs.1, h.1])
        |>.2
  obtain ⟨r₁, hr₁, e₁⟩ := intermediate_value_Ioo' (by linarith : -η ≤ (0 : ℝ))
    (hc t hdt le_rfl hη.le) (show c ∈ Ioo (g t 0) (g t (-η)) from ⟨h0, hl⟩)
  obtain ⟨r₂, hr₂, e₂⟩ := intermediate_value_Ioo hη.le (hc t hdt (by linarith) le_rfl)
    (show c ∈ Ioo (g t 0) (g t η) from ⟨h0, hr⟩)
  obtain ⟨d, hdpos, hd₁, hd₂, hd₃, hd₄⟩ : ∃ d > 0, -η < r₁ - d ∧ r₁ + d < 0 ∧ 0 < r₂ - d ∧
      r₂ + d < η := by
    have h₁ := hr₁.1; have h₂ := hr₁.2; have h₃ := hr₂.1; have h₄ := hr₂.2
    set e := min (min (r₁ + η) (-r₁)) (min r₂ (η - r₂))
    have he : 0 < e := lt_min (lt_min (by linarith) (by linarith)) (lt_min h₃ (by linarith))
    have hle : e ≤ e := le_rfl
    rw [le_min_iff, le_min_iff, le_min_iff] at hle
    exact ⟨e / 2, by linarith, by linarith [hle.1.1], by linarith [hle.1.2],
      by linarith [hle.2.1], by linarith [hle.2.2]⟩
  have key : ∀ {u v : ℝ}, -η ≤ u → v ≤ η → ∀ {f : X → ℝ → ℝ},
      (∀ s ∈ Icc (-η) η, ContinuousAt (fun p : X × ℝ => f p.1 p.2) (t, s)) →
      (∀ s ∈ Icc u v, 0 < f t s) → ∀ᶠ τ in 𝓝 t, ∀ s ∈ Icc u v, 0 < f τ s :=
    fun hu hv f hf hpos => isCompact_Icc.eventually_forall_of_forall_eventually fun s hs =>
      (hf s ⟨hu.trans hs.1, hs.2.trans hv⟩).eventually (lt_mem_nhds (hpos s hs))
  have k₁ := key (u := r₁ - d) (v := r₁ + d) (by linarith) (by linarith) (f := fun τ s => -dg τ s)
    (fun s hs => (hdg s hs).neg)
    fun s hs => by
      have hs0 : s < 0 := by linarith [hs.2]
      have := hsign s ⟨by linarith [hs.1], by linarith⟩ hs0.ne
      exact neg_pos.2 (neg_of_mul_pos_right this hs0.le)
  have k₂ := key (u := r₂ - d) (v := r₂ + d) (by linarith) (by linarith) (f := dg) hdg
    fun s hs => by
    have hs0 : 0 < s := by linarith [hs.1]
    exact pos_of_mul_pos_right (hsign s ⟨by linarith, by linarith [hs.2]⟩ hs0.ne') hs0.le
  have k₃ := key (u := r₁ + d) (v := r₂ - d) (by linarith) (by linarith) (f := fun τ s => c - g τ s)
    (fun s hs => continuousAt_const.sub (hg s hs)) fun s hs => by
      rcases le_total s 0 with h | h
      · have := hanti ⟨hr₁.1.le, hr₁.2.le⟩ ⟨by linarith [hs.1, hr₁.1], h⟩
          (show r₁ < s by linarith [hs.1])
        linarith
      · have := hmono ⟨h, by linarith [hs.2, hr₂.2]⟩ ⟨hr₂.1.le, hr₂.2.le⟩
          (show s < r₂ by linarith [hs.2])
        linarith
  have k₄ := key (u := -η) (v := r₁ - d) (by linarith) (by linarith) (f := fun τ s => g τ s - c)
    (fun s hs => (hg s hs).sub continuousAt_const) fun s hs => by
      have := hanti ⟨hs.1, by linarith [hs.2, hr₁.2]⟩ ⟨hr₁.1.le, hr₁.2.le⟩
        (show s < r₁ by linarith [hs.2])
      linarith
  have k₅ := key (u := r₂ + d) (v := η) (by linarith) (by linarith) (f := fun τ s => g τ s - c)
    (fun s hs => (hg s hs).sub continuousAt_const) fun s hs => by
      have := hmono ⟨hr₂.1.le, hr₂.2.le⟩ ⟨by linarith [hs.1, hr₂.1], hs.2⟩
        (show r₂ < s by linarith [hs.1])
      linarith
  filter_upwards [k₁, k₂, k₃, k₄, k₅, hd] with τ h₁ h₂ h₃ h₄ h₅ hdτ
  have ha : StrictAntiOn (g τ) (Icc (r₁ - d) (r₁ + d)) := strictAntiOn_of_hasDerivWithinAt_neg
    (convex_Icc _ _) (hc τ hdτ (by linarith) (by linarith))
    (fun s hs => (hdτ s (hsub (by linarith) (by linarith) hs)).hasDerivWithinAt)
    fun s hs => neg_pos.1 (h₁ s (interior_subset hs))
  have hm : StrictMonoOn (g τ) (Icc (r₂ - d) (r₂ + d)) := strictMonoOn_of_hasDerivWithinAt_pos
    (convex_Icc _ _) (hc τ hdτ (by linarith) (by linarith))
    (fun s hs => (hdτ s (hsub (by linarith) (by linarith) hs)).hasDerivWithinAt)
    fun s hs => h₂ s (interior_subset hs)
  obtain ⟨S₁, hS₁, f₁⟩ := intermediate_value_Ioo' (by linarith : r₁ - d ≤ r₁ + d)
    (hc τ hdτ (by linarith) (by linarith)) (show c ∈ Ioo (g τ (r₁ + d)) (g τ (r₁ - d)) from
      ⟨by linarith [h₃ (r₁ + d) ⟨le_rfl, by linarith⟩],
        by linarith [h₄ (r₁ - d) ⟨by linarith, le_rfl⟩]⟩)
  obtain ⟨S₂, hS₂, f₂⟩ := intermediate_value_Ioo (by linarith : r₂ - d ≤ r₂ + d)
    (hc τ hdτ (by linarith) (by linarith)) (show c ∈ Ioo (g τ (r₂ - d)) (g τ (r₂ + d)) from
      ⟨by linarith [h₃ (r₂ - d) ⟨by linarith, le_rfl⟩],
        by linarith [h₅ (r₂ + d) ⟨le_rfl, by linarith⟩]⟩)
  have hlow : ∀ s ∈ Ioo S₁ S₂, g τ s < c := fun s hs => by
    rcases le_total s (r₁ + d) with h | h
    · exact f₁ ▸ ha ⟨hS₁.1.le, hS₁.2.le⟩ ⟨by linarith [hs.1, hS₁.1], h⟩ hs.1
    · rcases le_total (r₂ - d) s with h' | h'
      · exact f₂ ▸ hm ⟨h', by linarith [hs.2, hS₂.2]⟩ ⟨hS₂.1.le, hS₂.2.le⟩ hs.2
      · linarith [h₃ s ⟨h, h'⟩]
  refine ⟨S₁, S₂, by linarith [hS₁.1], by linarith [hS₁.2, hS₂.1], by linarith [hS₂.2], f₁, f₂,
    neg_pos.1 (h₁ _ ⟨hS₁.1.le, hS₁.2.le⟩), h₂ _ ⟨hS₂.1.le, hS₂.2.le⟩, Set.ext fun s => ⟨?_, ?_⟩,
    hlow⟩
  · rintro ⟨hs, hsc⟩
    refine ⟨le_of_not_gt fun h => ?_, le_of_not_gt fun h => ?_⟩
    · rcases le_total s (r₁ - d) with h' | h'
      · linarith [h₄ s ⟨hs.1, h'⟩]
      · exact hsc.not_gt (f₁ ▸ ha ⟨h', by linarith [hS₁.2]⟩ ⟨hS₁.1.le, hS₁.2.le⟩ h)
    · rcases le_total (r₂ + d) s with h' | h'
      · linarith [h₅ s ⟨h', hs.2⟩]
      · exact hsc.not_gt (f₂ ▸ hm ⟨hS₂.1.le, hS₂.2.le⟩ ⟨by linarith [hS₂.1], h'⟩ h)
  · intro hs
    refine ⟨⟨by linarith [hs.1, hS₁.1], by linarith [hs.2, hS₂.2]⟩, ?_⟩
    rcases hs.1.eq_or_lt with rfl | h
    · exact f₁.le
    · rcases hs.2.eq_or_lt with rfl | h'
      · exact f₂.le
      · exact (hlow s ⟨h, h'⟩).le

end Canon
