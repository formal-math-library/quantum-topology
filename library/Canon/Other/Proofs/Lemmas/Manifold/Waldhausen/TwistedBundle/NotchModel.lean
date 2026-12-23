import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.TwistedBundle.BandBend
import Canon.Other.Proofs.Lemmas.Topology.HomogeneousPress
import Mathlib.Topology.Order.Lattice

/-!
# The notch as a piece attached to its lower face

The interval times the notch is the set of points below the graph of a height over its lower face
that is positive inside the face, carried by pressing along the rays from the middle of the face.

## Main results

* `Canon.BandBend.exists_notchFill`
-/

noncomputable section

open Set Function Filter Topology

namespace Canon.BandBend

/-- The three coordinates. -/
private abbrev R3 := ℝ × ℝ × ℝ

/-- The norm of the cap over the lower face. -/
private def capNorm (p : R3) : ℝ := max |p.1| |p.2.1| + |p.2.2|

/-- The norm of the notch about the middle of the lower face. -/
private def notchNorm (p : R3) : ℝ := max |p.1| (max (|p.2.1| + |p.2.2| / 6) (|p.2.2| / 3))

/-- Pressing the cap onto the notch along the rays. -/
private def press : R3 → R3 := rayPress capNorm notchNorm

/-- The coordinates about the middle of the lower face. -/
private def place (q : R3) : R3 := ((q.1 + 1) / 2, (2 * q.2.1, q.2.2 - 1))

private theorem capNorm_smul {c : ℝ} (hc : 0 ≤ c) (p : R3) : capNorm (c • p) = c * capNorm p := by
  simp only [capNorm, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_mul, abs_of_nonneg hc]
  rw [← mul_max_of_nonneg _ _ hc, mul_add]

private theorem notchNorm_smul {c : ℝ} (hc : 0 ≤ c) (p : R3) :
    notchNorm (c • p) = c * notchNorm p := by
  simp only [notchNorm, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_mul, abs_of_nonneg hc]
  rw [mul_max_of_nonneg _ _ hc, mul_max_of_nonneg _ _ hc]
  congr 2 <;> ring

private theorem norms_pos {p : R3} (hp : p ≠ 0) : 0 < capNorm p ∧ 0 < notchNorm p := by
  obtain ⟨a, b, z⟩ := p
  simp only [capNorm, notchNorm, lt_max_iff]
  by_cases hz : z = 0
  · subst hz
    by_cases ha : a = 0
    · subst ha
      have hb : b ≠ 0 := fun h => hp (by simp [h])
      simp [hb]
    · exact ⟨by simp [ha], .inl (abs_pos.2 ha)⟩
  · exact ⟨add_pos_of_nonneg_of_pos (le_max_of_le_left (abs_nonneg _)) (abs_pos.2 hz),
      .inr (.inr (by positivity))⟩

private theorem capNorm_zero : capNorm 0 = 0 := by simp [capNorm]

private theorem notchNorm_zero : notchNorm 0 = 0 := by simp [notchNorm]

private theorem notchNorm_press (p : R3) : notchNorm (press p) = capNorm p :=
  apply_rayPress capNorm_zero notchNorm_zero (fun _ h => (norms_pos h).1)
    (fun _ h => (norms_pos h).2) (fun _ hc q => notchNorm_smul hc q) p

private theorem injective_press : Injective press :=
  LeftInverse.injective fun p => rayPress_rayPress capNorm_zero notchNorm_zero
    (fun _ h => (norms_pos h).1) (fun _ h => (norms_pos h).2)
    (fun _ hc q => capNorm_smul hc q) (fun _ hc q => notchNorm_smul hc q) p

private theorem surjective_press (q : R3) :
    ∃ p, press p = q ∧ (0 ≤ q.2.2 → 0 ≤ p.2.2) := by
  refine ⟨rayPress notchNorm capNorm q, rayPress_rayPress notchNorm_zero capNorm_zero
    (fun _ h => (norms_pos h).2) (fun _ h => (norms_pos h).1)
    (fun _ hc q => notchNorm_smul hc q) (fun _ hc q => capNorm_smul hc q) q, fun h => ?_⟩
  refine mul_nonneg (div_nonneg ?_ ?_) h
  · exact le_max_of_le_left (abs_nonneg _)
  · exact add_nonneg (le_max_of_le_left (abs_nonneg _)) (abs_nonneg _)

private theorem continuous_press : Continuous press := by
  refine continuous_rayPress (C := 6) (by unfold capNorm; fun_prop) (by unfold notchNorm; fun_prop)
    (fun _ h => (norms_pos h).1) (fun _ h => (norms_pos h).2) fun p => ?_
  simp only [capNorm, notchNorm]
  have h1 := le_max_left |p.1| (max (|p.2.1| + |p.2.2| / 6) (|p.2.2| / 3))
  have h2 := (le_max_left (|p.2.1| + |p.2.2| / 6) (|p.2.2| / 3)).trans
    (le_max_right |p.1| (max (|p.2.1| + |p.2.2| / 6) (|p.2.2| / 3)))
  have h3 := (le_max_right (|p.2.1| + |p.2.2| / 6) (|p.2.2| / 3)).trans
    (le_max_right |p.1| (max (|p.2.1| + |p.2.2| / 6) (|p.2.2| / 3)))
  rcases max_choice |p.1| |p.2.1| with h | h <;> rw [h] <;>
    linarith [abs_nonneg p.2.2, abs_nonneg p.1]

private theorem place_mem_iff (q : R3) :
    place q ∈ Icc (0 : ℝ) 1 ×ˢ notch ↔ notchNorm q ≤ 1 ∧ 0 ≤ q.2.2 := by
  obtain ⟨a, b, z⟩ := q
  simp only [place, notch, notchNorm, mem_prod, mem_Icc, mem_ofPred_eq, max_le_iff,
    abs_mul, abs_two]
  rw [abs_le (a := a)]
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ z)]
    exact ⟨⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, by linarith⟩
  · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, hz⟩
    rw [abs_of_nonneg hz] at h3 h4
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith⟩

private theorem place_top_iff {q : R3} (hq : place q ∈ Icc (0 : ℝ) 1 ×ˢ notch) :
    notchNorm q = 1 ↔ (place q).1 = 0 ∨ (place q).1 = 1 ∨ (place q).2.2 = 2 ∨
      |(place q).2.1| = 2 - ((place q).2.2 + 1) / 3 := by
  obtain ⟨hle, hz⟩ := (place_mem_iff q).1 hq
  obtain ⟨a, b, z⟩ := q
  simp only [notchNorm, max_le_iff, abs_of_nonneg hz] at hle
  simp only [place, notchNorm, abs_of_nonneg hz, abs_mul, abs_two]
  constructor
  · intro h
    rcases max_choice |a| (max (|b| + z / 6) (z / 3)) with h' | h' <;> rw [h'] at h
    · rcases (abs_eq zero_le_one).1 h with h | h
      · exact .inr (.inl (by rw [h]; norm_num))
      · exact .inl (by rw [h]; norm_num)
    · rcases max_choice (|b| + z / 6) (z / 3) with h' | h' <;> rw [h'] at h
      · exact .inr (.inr (.inr (by linarith)))
      · exact .inr (.inr (.inl (by linarith)))
  · intro h
    refine le_antisymm (max_le hle.1 (max_le hle.2.1 hle.2.2)) ?_
    rcases h with h | h | h | h
    · exact le_max_of_le_left (by rw [show a = -1 by linarith]; norm_num)
    · exact le_max_of_le_left (by rw [show a = 1 by linarith]; norm_num)
    · exact le_max_of_le_right (le_max_of_le_right (by linarith))
    · exact le_max_of_le_right (le_max_of_le_left (by linarith))

/-- The interval times the notch is carried onto by the points below a height over its lower
face, the graph going onto what is left of its surface. -/
theorem exists_notchFill :
    ∃ μ : (ℝ × ℝ) × ℝ → ℝ × ℝ × ℝ, Continuous μ ∧ Injective μ ∧
      (∀ r : ℝ × ℝ, μ (r, 0) = ((r.1 + 1) / 2, (2 * r.2, -1))) ∧
      μ '' {p | p.2 ∈ Icc 0 (1 - max |p.1.1| |p.1.2|)} = Icc (0 : ℝ) 1 ×ˢ notch ∧
      μ '' {p | 0 ≤ p.2 ∧ p.2 = 1 - max |p.1.1| |p.1.2|} =
        {q ∈ Icc (0 : ℝ) 1 ×ˢ notch | q.1 = 0 ∨ q.1 = 1 ∨ q.2.2 = 2 ∨
          |q.2.1| = 2 - (q.2.2 + 1) / 3} := by
  set μ : (ℝ × ℝ) × ℝ → R3 := fun p => place (press (p.1.1, p.1.2, p.2)) with hμ
  have hz : ∀ {p : R3}, 0 ≤ p.2.2 → 0 ≤ (press p).2.2 := fun {p} h => by
    refine mul_nonneg (div_nonneg ?_ ?_) h
    · exact add_nonneg (le_max_of_le_left (abs_nonneg _)) (abs_nonneg _)
    · exact le_max_of_le_left (abs_nonneg _)
  have hcap : ∀ {p : (ℝ × ℝ) × ℝ}, 0 ≤ p.2 →
      capNorm (p.1.1, p.1.2, p.2) = max |p.1.1| |p.1.2| + p.2 := fun {p} h => by
    simp [capNorm, abs_of_nonneg h]
  refine ⟨μ, ?_, ?_, fun r => ?_, ?_, ?_⟩
  · refine Continuous.comp (g := place) ?_ (continuous_press.comp (by fun_prop))
    unfold place
    fun_prop
  · intro p q h
    have h' : press (p.1.1, p.1.2, p.2) = press (q.1.1, q.1.2, q.2) := by
      simp only [hμ, place, Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3⟩ := h
      exact Prod.ext (by linarith) (Prod.ext (by linarith) (by linarith))
    have := injective_press h'
    simp only [Prod.mk.injEq] at this
    exact Prod.ext (Prod.ext this.1 this.2.1) this.2.2
  · have : press ((r.1, r.2, 0) : R3) = (r.1, r.2, 0) := by
      by_cases h : ((r.1, r.2, 0) : R3) = 0
      · rw [h]
        exact smul_zero _
      · exact rayPress_eq_self (fun _ => (norms_pos h).2) (by simp [capNorm, notchNorm])
    simp [hμ, place, this]
  · ext x
    constructor
    · rintro ⟨p, ⟨h0, h1⟩, rfl⟩
      exact (place_mem_iff _).2 ⟨by rw [notchNorm_press, hcap h0]; linarith, hz h0⟩
    · intro hx
      set q : R3 := (2 * x.1 - 1, x.2.1 / 2, x.2.2 + 1)
      have hxq : place q = x := by simp [place, q, mul_div_cancel₀]
      obtain ⟨hle, hq⟩ := (place_mem_iff q).1 (hxq ▸ hx)
      obtain ⟨p, hp, hp0⟩ := surjective_press q
      refine ⟨((p.1, p.2.1), p.2.2), ⟨hp0 hq, ?_⟩, by simp [hμ, hp, hxq]⟩
      rw [← hp, notchNorm_press] at hle
      have h1 := hcap (p := ((p.1, p.2.1), p.2.2)) (hp0 hq)
      simp only at h1 ⊢
      linarith
  · ext x
    constructor
    · rintro ⟨p, ⟨h0, h1⟩, rfl⟩
      have hm := (place_mem_iff (press (p.1.1, p.1.2, p.2))).2
        ⟨by rw [notchNorm_press, hcap h0]; linarith, hz h0⟩
      exact ⟨hm, (place_top_iff hm).1 (by rw [notchNorm_press, hcap h0]; linarith)⟩
    · rintro ⟨hx, htop⟩
      set q : R3 := (2 * x.1 - 1, x.2.1 / 2, x.2.2 + 1)
      have hxq : place q = x := by simp [place, q, mul_div_cancel₀]
      obtain ⟨-, hq⟩ := (place_mem_iff q).1 (hxq ▸ hx)
      have h1 := (place_top_iff (hxq ▸ hx)).2 (hxq.symm ▸ htop)
      obtain ⟨p, hp, hp0⟩ := surjective_press q
      refine ⟨((p.1, p.2.1), p.2.2), ⟨hp0 hq, ?_⟩, by simp [hμ, hp, hxq]⟩
      rw [← hp, notchNorm_press] at h1
      have h2 := hcap (p := ((p.1, p.2.1), p.2.2)) (hp0 hq)
      simp only at h2 ⊢
      linarith

end Canon.BandBend

end
