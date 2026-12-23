/-
A closed curve through a prescribed arc, with its class.
-/
import Canon.Lemmas.Skein.Homotopy.TraceTrack

/-!
# A closed curve through a prescribed arc

Let `α : ℝ → X` be a curve and `ζ` a path from `α ρ` back to `α (-ρ)`, where `0 < ρ < 1/2`.
Running along `α` from `-ρ` to `ρ` and then back along `ζ` gives a closed curve, which this file
writes as a curve `k` of period one with `k = α` on `[-ρ, ρ]`, together with the map `d` of the
circle it defines (`Skein.Homotopy.exists_loop_through_arc`).  One period of `k` from the
parameter `0` has the class of the track of `α` from `0` to `ρ`, then `ζ`, then the track of `α`
from `-ρ` to `0`.

This is how a closed curve in a given class of the fundamental group is made to run through a
prescribed arc, such as a strand of the standard crossing.
-/

open Set unitInterval

noncomputable section

namespace Skein.Homotopy

open Path.Homotopic.Quotient

/-- **A closed curve through a prescribed arc.**  Let `α` be a curve in `X`, let `0 < ρ < 1/2`
and let `ζ` be a path from `α ρ` to `α (-ρ)`.  There are a closed curve `d` and a curve `k` of
period one that traces it, such that `k` agrees with `α` on `[-ρ, ρ]`, runs along `ζ` on
`[ρ, 1 - ρ]`, and one period of `k` from `0` has the class of the track of `α` from `0` to `ρ`,
followed by `ζ`, followed by the track of `α` from `-ρ` to `0`. -/
theorem exists_loop_through_arc {X : Type*} [TopologicalSpace X] (α : C(ℝ, X)) {ρ : ℝ}
    (hρ : 0 < ρ) (hρ' : ρ < 1 / 2) (ζ : Path (α ρ) (α (-ρ))) :
    ∃ (d : C(Circle, X)) (k : C(ℝ, X)) (h0 : k 0 = α 0) (h1 : k 1 = α 0),
      (∀ s, d (Circle.exp (2 * Real.pi * s)) = k s) ∧ (∀ s ∈ Icc (-ρ) ρ, k s = α s) ∧
      (∀ s ∈ Icc ρ (1 - ρ), k s ∈ range ζ) ∧
      track k 0 1 h0 h1 = (track α 0 ρ rfl rfl).trans
        ((Path.Homotopic.Quotient.mk ζ).trans (track α (-ρ) 0 rfl rfl)) := by
  have hρ2 : 0 < 1 - 2 * ρ := by linarith
  -- the curve on one period
  let K : ℝ → X := fun s =>
    if s ≤ ρ then α s else if s ≤ 1 - ρ then ζ.extend ((s - ρ) / (1 - 2 * ρ)) else α (s - 1)
  have hK : Continuous K := by
    refine Continuous.if_le (map_continuous α) ?_ continuous_id continuous_const ?_
    · refine Continuous.if_le (ζ.continuous_extend.comp (by fun_prop))
        ((map_continuous α).comp (by fun_prop)) continuous_id continuous_const ?_
      intro s hs
      have hs' : s = 1 - ρ := hs
      rw [hs', show (1 - ρ - ρ) / (1 - 2 * ρ) = 1 by rw [div_eq_one_iff_eq hρ2.ne']; ring,
        Path.extend_one, show 1 - ρ - 1 = -ρ by ring]
    · intro s hs
      have hs' : s = ρ := hs
      rw [hs', if_pos (by linarith), sub_self, zero_div, Path.extend_zero]
  have hK1 : ∀ s, s ≤ ρ → K s = α s := fun s hs => if_pos hs
  have hK2 : ∀ s, ρ ≤ s → s ≤ 1 - ρ → K s = ζ.extend ((s - ρ) / (1 - 2 * ρ)) := by
    intro s hs hs'
    rcases hs.eq_or_lt with rfl | hlt
    · rw [hK1 _ le_rfl, sub_self, zero_div, Path.extend_zero]
    · show (if s ≤ ρ then _ else _) = _
      rw [if_neg (not_le.2 hlt), if_pos hs']
  have hK3 : ∀ s, 1 - ρ ≤ s → K s = α (s - 1) := by
    intro s hs
    rcases hs.eq_or_lt with rfl | hlt
    · rw [hK2 _ (by linarith) le_rfl,
        show (1 - ρ - ρ) / (1 - 2 * ρ) = 1 by rw [div_eq_one_iff_eq hρ2.ne']; ring,
        Path.extend_one, show 1 - ρ - 1 = -ρ by ring]
    · show (if s ≤ ρ then _ else _) = _
      rw [if_neg (by linarith), if_neg (not_le.2 hlt)]
  let P : Path (α 0) (α 0) :=
    { toFun := fun t => K t
      continuous_toFun := hK.comp continuous_subtype_val
      source' := hK1 0 hρ.le
      target' := by
        show K 1 = α 0
        rw [hK3 1 (by linarith), sub_self] }
  obtain ⟨d, hd⟩ := FundamentalGroup.exists_circleMap P
  let k : C(ℝ, X) := ⟨fun s => d (Circle.exp (2 * Real.pi * s)), by fun_prop⟩
  have hk : ∀ s ∈ Icc (0 : ℝ) 1, k s = K s := fun s hs => hd ⟨s, hs⟩
  have hper : ∀ s, k (s + 1) = k s := fun s => by
    show d (Circle.exp (2 * Real.pi * (s + 1))) = d (Circle.exp (2 * Real.pi * s))
    rw [mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one]
  have hkα : ∀ s ∈ Icc (-ρ) ρ, k s = α s := by
    intro s hs
    rcases le_total 0 s with h | h
    · rw [hk s ⟨h, by linarith [hs.2]⟩, hK1 s hs.2]
    · rw [← hper s, hk (s + 1) ⟨by linarith [hs.1], by linarith⟩,
        hK3 (s + 1) (by linarith [hs.1]), add_sub_cancel_right]
  have hkζ : ∀ s ∈ Icc ρ (1 - ρ), k s = ζ.extend ((s - ρ) / (1 - 2 * ρ)) := fun s hs => by
    rw [hk s ⟨by linarith [hs.1], by linarith [hs.2]⟩, hK2 s hs.1 hs.2]
  have h0 : k 0 = α 0 := hkα 0 ⟨by linarith, hρ.le⟩
  have h1 : k 1 = α 0 := by
    rw [← zero_add (1 : ℝ), hper, h0]
  have hkρ : k ρ = α ρ := hkα ρ ⟨by linarith, le_rfl⟩
  have hkρ' : k (1 - ρ) = α (-ρ) := by
    rw [show (1 : ℝ) - ρ = -ρ + 1 by ring, hper, hkα (-ρ) ⟨le_rfl, by linarith⟩]
  refine ⟨d, k, h0, h1, fun s => rfl, hkα, fun s hs => ?_, ?_⟩
  · rw [hkζ s hs, ← ζ.extend_range]
    exact mem_range_self _
  · -- the three pieces of one period
    have hseg : ∀ {a b lo hi : ℝ}, a ∈ Icc lo hi → b ∈ Icc lo hi → ∀ t : I,
        Path.segment a b t ∈ Icc lo hi := fun ha hb t =>
      (convex_Icc _ _).segment_subset ha hb (by rw [← Path.range_segment]; exact mem_range_self t)
    have e1 : track k 0 ρ h0 hkρ = track α 0 ρ rfl rfl :=
      track_eq_track k α h0 hkρ rfl rfl (Path.segment 0 ρ) (Path.segment 0 ρ) fun t =>
        hkα _ (hseg ⟨by linarith, hρ.le⟩ ⟨by linarith, le_rfl⟩ t)
    have e2 : track k ρ (1 - ρ) hkρ hkρ' = Path.Homotopic.Quotient.mk ζ :=
      track_eq_mk k hkρ hkρ' (Path.segment ρ (1 - ρ)) ζ fun t => by
        rw [hkζ _ (hseg ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ t), Path.segment_apply,
          AffineMap.lineMap_apply_ring',
          show (t : ℝ) * (1 - ρ - ρ) + ρ - ρ = t * (1 - 2 * ρ) by ring, mul_div_assoc,
          div_self hρ2.ne', mul_one, Path.extend_apply]
    have e3 : track k (1 - ρ) 1 hkρ' h1 = track α (-ρ) 0 rfl rfl :=
      track_eq_track k α hkρ' h1 rfl rfl (Path.segment (1 - ρ) 1) (Path.segment (-ρ) 0)
        fun t => by
          have e : Path.segment (1 - ρ) 1 t = Path.segment (-ρ) 0 t + 1 := by
            rw [Path.segment_apply, Path.segment_apply, AffineMap.lineMap_apply_ring',
              AffineMap.lineMap_apply_ring']
            ring
          rw [e, hper, hkα _ (hseg ⟨le_rfl, by linarith⟩ ⟨by linarith, hρ.le⟩ t)]
    rw [← e1, ← e2, ← e3, track_trans, track_trans]

end Skein.Homotopy
