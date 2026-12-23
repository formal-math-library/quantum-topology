/-
Strips about the arcs of a basis of an abstract open book and their pushes.
-/
import Canon.Lemmas.StatementNotions.ContactElement.StripSquare
import Canon.StatementNotions.ContactElement.AbstractBook

/-!
# Strips about the arcs of a basis

An arc of a basis and its push lie in a strip of the page of which they are the middle line and the
diagonal.  The strip can be taken as near as we like to the thin region between the arcs.

## Main results

* `StatementNotions.AbstractOpenBook.exists_page_strip`: the strip.
-/

open Set Function Topology
open scoped Manifold unitInterval

noncomputable section

namespace StatementNotions.AbstractOpenBook

/-- **The strip about an arc and its push.**  In an embedded square the middle line and a graph that
crosses it once are the middle line and the diagonal of a strip that avoids a given point off the
region between them. -/
theorem exists_page_strip {S : Type*} [TopologicalSpace S] {N : I × I → S} (hN : Continuous N)
    (hNi : Injective N) {f : ℝ → ℝ} (hf : Differentiable ℝ f) (hf1 : MapsTo f (Icc 0 1) (Ioo 0 1))
    {c : ℝ} (h0 : f 0 < 1 / 2) (h1 : 1 / 2 < f 1) (hc : 0 < deriv f c)
    (hfc : ∀ t ∈ Icc (0 : ℝ) 1, f t = 1 / 2 ↔ t = c) (hc' : c ∈ Icc (0 : ℝ) 1) {z : S}
    (hz : z ∉ N '' {p | (p.2 : ℝ) ∈ uIcc (1 / 2) (f p.1)}) :
    ∃ G : ℝ × ℝ → S, ContinuousOn G (Icc 0 1 ×ˢ Icc (-1) 1) ∧ InjOn G (Icc 0 1 ×ˢ Icc (-1) 1) ∧
      (∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, ∃ y : I × I, y.1 ≠ 0 ∧ y.1 ≠ 1 ∧ G p = N y) ∧
      (∀ s : I, s = 0 ∨ s = 1 → ∃ g : ℝ → I, StrictMonoOn g (Icc (-1) 1) ∧
        ∀ u ∈ Icc (-1 : ℝ) 1, G (s, u) = N (s, g u)) ∧
      (fun s => G (s, 0)) '' Icc 0 1 = N '' {p | (p.2 : ℝ) = 1 / 2} ∧
      (fun s => G (s, 2 * s - 1)) '' Icc 0 1 = N '' {p | (p.2 : ℝ) = f p.1} ∧
      N '' {p | (p.2 : ℝ) = 1 / 2} ∩ N '' {p | (p.2 : ℝ) = f p.1} = {G (1 / 2, 0)} ∧
      z ∉ G '' (Icc 0 1 ×ˢ Icc (-1) 1) := by
  -- the coordinates of the point
  obtain ⟨p, hp, hpz⟩ : ∃ p : ℝ × ℝ, p.2 ∉ uIcc (1 / 2) (f p.1) ∧
      ∀ y : I × I, N y = z → ((y.1 : ℝ), (y.2 : ℝ)) = p := by
    by_cases h : ∃ y, N y = z
    · obtain ⟨y, rfl⟩ := h
      exact ⟨(y.1, y.2), fun hy => hz ⟨y, hy, rfl⟩, fun y' h => by rw [hNi h]⟩
    · refine ⟨(0, 2), fun h2 => ?_, fun y hy => absurd ⟨y, hy⟩ h⟩
      have h3 := (hf1 (left_mem_Icc.2 zero_le_one)).2
      have h4 := h2.2
      rw [le_sup_iff] at h4
      rcases h4 with h4 | h4 <;> linarith
  obtain ⟨τ, m, hτ, hτm, hτ0, hτ1, hτc, hm, hmI, hms⟩ :=
    exists_square_strip hf hf1 h0 h1 hc hfc hc' hp
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hτI : MapsTo τ (Icc 0 1) (Icc 0 1) := fun s hs =>
    ⟨hτ0 ▸ hτm.monotoneOn h01.1 hs hs.1, hτ1 ▸ hτm.monotoneOn hs h01.2 hs.2⟩
  have hτs : Icc (0 : ℝ) 1 ⊆ τ '' Icc 0 1 := by
    simpa only [hτ0, hτ1] using intermediate_value_Icc zero_le_one hτ
  -- the coordinates of the strip
  let P : ℝ → I := projIcc 0 1 zero_le_one
  have hP : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → (P t : ℝ) = t := fun h => by
    simp only [P, projIcc_of_mem _ h]
  have hPτ : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → (P (τ s) : ℝ) = τ s := fun h => hP (hτI h)
  have hPm : ∀ {q : ℝ × ℝ}, q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 → (P (m q) : ℝ) = m q := fun h =>
    hP (Ioo_subset_Icc_self (hmI h))
  let G : ℝ × ℝ → S := fun q => N (P (τ q.1), P (m q))
  have hline : ∀ g : ℝ → ℝ, (∀ s ∈ Icc (0 : ℝ) 1, g s ∈ Icc (-1 : ℝ) 1) → ∀ k : ℝ → ℝ,
      (∀ s ∈ Icc (0 : ℝ) 1, m (s, g s) = k (τ s)) →
      (fun s => G (s, g s)) '' Icc 0 1 = N '' {p | (p.2 : ℝ) = k p.1} := fun g hg k hk => by
    apply Subset.antisymm
    · rintro _ ⟨s, hs, rfl⟩
      refine ⟨_, ?_, rfl⟩
      show (P (m (s, g s)) : ℝ) = k (P (τ s))
      rw [hPτ hs, hPm ⟨hs, hg s hs⟩, hk s hs]
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨s, hs, hsy⟩ := hτs y.1.2
      refine ⟨s, hs, congrArg N (Prod.ext (Subtype.ext ((hPτ hs).trans hsy)) (Subtype.ext ?_))⟩
      rw [hPm ⟨hs, hg s hs⟩, hk s hs, hsy]
      exact hy.symm
  refine ⟨G, ?_, fun q hq q' hq' h => ?_, fun q hq =>
    ⟨_, fun h : P (τ q.1) = 0 => ?_, fun h : P (τ q.1) = 1 => ?_, rfl⟩,
    fun s hs => ⟨fun u => P (m (s, u)), fun u hu v hv h => ?_, fun u hu => ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact hN.comp_continuousOn ((continuous_projIcc.comp_continuousOn
      (hτ.comp continuousOn_fst fun q hq => hq.1)).prodMk (continuous_projIcc.comp_continuousOn hm))
  · have h2 : P (τ q.1) = P (τ q'.1) := congrArg Prod.fst (hNi h)
    have h3 : P (m q) = P (m q') := congrArg Prod.snd (hNi h)
    have h4 : q.1 = q'.1 := hτm.injOn hq.1 hq'.1 (by rw [← hPτ hq.1, ← hPτ hq'.1, h2])
    refine Prod.ext h4 ((hms q.1 hq.1).1.injective ?_)
    show m (q.1, q.2) = m (q.1, q'.2)
    rw [← hPm hq, h3, hPm hq', h4]
  · have h2 : τ q.1 = τ 0 := by rw [← hPτ (Ioo_subset_Icc_self hq.1), h, hτ0]; rfl
    exact hq.1.1.ne' (hτm.injOn (Ioo_subset_Icc_self hq.1) h01.1 h2)
  · have h2 : τ q.1 = τ 1 := by rw [← hPτ (Ioo_subset_Icc_self hq.1), h, hτ1]; rfl
    exact hq.1.2.ne (hτm.injOn (Ioo_subset_Icc_self hq.1) h01.2 h2)
  · rw [← Subtype.coe_lt_coe, hPm ⟨s.2, hu⟩, hPm ⟨s.2, hv⟩]
    exact (hms s s.2).1 h
  · refine congrArg N (Prod.ext (Subtype.ext ?_) rfl)
    rw [hPτ s.2]
    rcases hs with rfl | rfl
    · exact hτ0
    · exact hτ1
  · exact hline (fun _ => 0) (by simp) (fun _ => 1 / 2) fun s hs => (hms s hs).2.1
  · exact hline (fun s => 2 * s - 1) (fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩) f
      fun s hs => (hms s hs).2.2.1
  · have h12 : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
    have h2 : G (1 / 2, 0) = N (P c, P (1 / 2)) := by
      simp only [G, hτc, (hms _ h12).2.1]
    rw [h2, ← image_inter hNi]
    refine (congrArg _ (Subset.antisymm (fun y hy => ?_) ?_)).trans (image_singleton)
    · have h3 : (y.1 : ℝ) = c := (hfc _ y.1.2).1 (hy.2.symm.trans hy.1)
      exact Prod.ext (Subtype.ext (h3.trans (hP hc').symm)) (Subtype.ext (hy.1.trans (hP h12).symm))
    · rintro _ rfl
      exact ⟨hP h12, (hP h12).trans (((hfc c hc').2 rfl).symm.trans (by rw [hP hc']))⟩
  · rintro ⟨q, hq, h⟩
    refine (hms q.1 hq.1).2.2.2 q.2 hq.2 ?_
    rw [← hpz _ h, hPτ hq.1, hPm hq]

end StatementNotions.AbstractOpenBook
