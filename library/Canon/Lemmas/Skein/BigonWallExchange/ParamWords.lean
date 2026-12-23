/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonWallExchange.Words
import Canon.Lemmas.Skein.BigonWallExchange.ParamSign
import Canon.Lemmas.Skein.BigonWallArc.NormalForm

/-!
# The words and the points of the ends of an exchange of states

In an exchange of states at a wall of the strip, let `(c₁, a₁)` be a parametrisation of the
first tangle with standard strands and `(c₃, a₃)` a parametrisation of the third whose ends are
the ends of `(c₁, a₁)` other than the two ends of the strands.  The words of the states on the
wall of the picture are `p ++ ν :: μ :: q`, `p ++ μ :: ν :: q` and `p ++ q`
(`Skein.Bigon.exists_words_exchange`).  If the ends of `a₃` on this wall are in order, each of
them below and before the two ends of the picture or above and after them, then the points of
the wall of these ends, listed upwards, split into a list `E₀` of the length of `p` and a list
`E₁` of the length of `q`, and with the points of the two ends of the picture between them the
list is in order: at the right wall as it stands, at the left wall, where the two ends of the
picture stand in the other order along the wall, after the exchange of their second
coordinates.

## Main statement

* `Skein.Bigon.exists_words_of_addEnds`: the words and the ordered list of the points.
-/

open scoped Manifold ContDiff
open Set Skein Skein.KRel

noncomputable section

namespace Skein.Bigon

variable {n₁ m₁ n₃ m₃ : ℕ} {ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ} {f : ℝ → ℝ}
  {c₁ : Fin n₁ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {a₁ : Fin m₁ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {c₃ : Fin n₃ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {a₃ : Fin m₃ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {ju jl : Fin m₁} {eu el : Bool}
  {μu μl : ℝ}

/-- **A list of ends in order with two more points.**  Let `l` be a list of ends of the arcs
`a` on the wall `x = e`, with increasing heights, the ends on this wall being in order.  If the
first `k` ends are below and before the point `e₀` and the other ones above and after the point
`e₁`, which is above and after `e₀`, then the points of the wall of the ends of `l`, with `e₀`,
`e₁` after the first `k` of them, are in order. -/
theorem isOrdered_take_insert_drop {m : ℕ} {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    {e : ℝ} (hord : IsWallOrdered a e) {l : List (Fin m × Bool)}
    (hl : ∀ x ∈ l, ((a x.1 (endParam x.2, 0)).1.1 : ℝ) = e)
    (hp : l.Pairwise fun x y => endHeight a x < endHeight a y) (k : ℕ) {e₀ e₁ : ℝ × ℝ}
    (h₀ : ∀ x ∈ l.take k, (endPt a x).1 < e₀.1 ∧ (endPt a x).2 < e₀.2)
    (h01 : e₀.1 < e₁.1 ∧ e₀.2 < e₁.2)
    (h₁ : ∀ x ∈ l.drop k, e₁.1 < (endPt a x).1 ∧ e₁.2 < (endPt a x).2) :
    IsOrdered ((l.take k).map (endPt a) ++ e₀ :: e₁ :: (l.drop k).map (endPt a)) := by
  refine isOrdered_insert ?_ (fun x hx => ?_) h01 fun x hx => ?_
  · rw [← List.map_append, List.take_append_drop]
    exact List.pairwise_map.2 (hp.imp_of_mem fun {x y} hx hy hxy =>
      ⟨hord x.1 y.1 x.2 y.2 (hl x hx) (hl y hy) hxy, hxy⟩)
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact h₀ y hy
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact h₁ y hy

/-- **The words and the points of the ends of an exchange of states.**  In the situation of
`Skein.Bigon.exists_words_exchange`, let the ends of `a₃` on the wall of the picture be in
order, each of them below and before the two ends of the picture or above and after them.
Then the points of the wall of the ends of `a₃` on this wall, upwards, are `E₀ ++ E₁` with the
lengths of `p`, `q`, and with the points of the two ends of the picture between them they are
in order (at the left wall after the exchange of their second coordinates, which are in the
other order there). -/
theorem exists_words_of_addEnds {r : Bool}
    (hs : IsStrandParam orientation ψ f c₁ a₁ ju jl eu el μu μl)
    (hp₃ : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c₃ a₃)
    (he₃ : ∀ (j : Fin m₃) (b : Bool), ∃ (j' : Fin m₁) (b' : Bool),
      a₃ j (endParam b, 0) = a₁ j' (endParam b', 0))
    (he₁ : ∀ (j' : Fin m₁) (b' : Bool), (j', b') ≠ (ju, eu) → (j', b') ≠ (jl, el) →
      ∃ (j : Fin m₃) (b : Bool), a₃ j (endParam b, 0) = a₁ j' (endParam b', 0))
    {σ₁ σ₂ : Fin m₁ → Bool → ℤˣ} {σ₃ : Fin m₃ → Bool → ℤˣ} {μ ν : ℤˣ}
    (hσ₁ : bandEnds a₁ σ₁ = addEnds (bandEnds a₃ σ₃) (Prod.map ψ f '' upperEnd)
      (Prod.map ψ f '' lowerEnd) μ ν)
    (hσ₂ : bandEnds a₁ σ₂ = addEnds (bandEnds a₃ σ₃) (Prod.map ψ f '' upperEnd)
      (Prod.map ψ f '' lowerEnd) ν μ)
    (hr : ((ψ 0).1 : ℝ) = wallX r) (hord : IsWallOrdered a₃ (wallX r))
    (hgap : ∀ (j : Fin m₃) (b : Bool), ((a₃ j (endParam b, 0)).1.1 : ℝ) = wallX r →
      ((a₃ j (endParam b, 0)).2 < f 0 ∧ (a₃ j (endParam b, 0)).1.2 <
          min (ψ (halfPlanePt 0 1)).2 (ψ (halfPlanePt 0 (-1))).2) ∨
        (f 1 < (a₃ j (endParam b, 0)).2 ∧
          max (ψ (halfPlanePt 0 1)).2 (ψ (halfPlanePt 0 (-1))).2 <
            (a₃ j (endParam b, 0)).1.2)) :
    ∃ (u p q : List ℤˣ) (E₀ E₁ : List (ℝ × ℝ)), E₀.length = p.length ∧ E₁.length = q.length ∧
      cond r
        (leftWord a₁ σ₁ = u ∧ leftWord a₁ σ₂ = u ∧ leftWord a₃ σ₃ = u ∧
          rightWord a₁ σ₁ = p ++ ν :: μ :: q ∧ rightWord a₁ σ₂ = p ++ μ :: ν :: q ∧
          rightWord a₃ σ₃ = p ++ q ∧ (rightEnds a₃).map (endPt a₃) = E₀ ++ E₁ ∧
          IsOrdered (E₀ ++ ((ψ (halfPlanePt 0 1)).2, f 0) ::
            ((ψ (halfPlanePt 0 (-1))).2, f 1) :: E₁))
        (rightWord a₁ σ₁ = u ∧ rightWord a₁ σ₂ = u ∧ rightWord a₃ σ₃ = u ∧
          leftWord a₁ σ₁ = p ++ ν :: μ :: q ∧ leftWord a₁ σ₂ = p ++ μ :: ν :: q ∧
          leftWord a₃ σ₃ = p ++ q ∧ (leftEnds a₃).map (endPt a₃) = E₀ ++ E₁ ∧
          IsOrdered (E₀ ++ ((ψ (halfPlanePt 0 (-1))).2, f 0) ::
            ((ψ (halfPlanePt 0 1)).2, f 1) :: E₁) ∧
          (ψ (halfPlanePt 0 (-1))).2 < (ψ (halfPlanePt 0 1)).2) := by
  have hf01 : f 0 < f 1 := strictMono_of_deriv_pos hs.height.2 zero_lt_one
  have hsign := snd_halfPlanePt_lt hs.chart hr (b := -1) (b' := 1) (by norm_num)
  obtain ⟨p, q, u, hw⟩ := exists_words_exchange hs hp₃ he₃ he₁ (h₀ := f 0) (h₁ := f 1) le_rfl
    le_rfl (fun j b hb => (hgap j b (hb.trans hr)).imp And.left And.left) hσ₁ hσ₂ hr
  -- an end of `a₃` on the wall below the picture is before it, one above it is after it
  have hbelow : ∀ x : Fin m₃ × Bool, ((a₃ x.1 (endParam x.2, 0)).1.1 : ℝ) = wallX r →
      (endPt a₃ x).2 < f 0 →
      (endPt a₃ x).1 < min (ψ (halfPlanePt 0 1)).2 (ψ (halfPlanePt 0 (-1))).2 := by
    intro x hx hlt
    rcases hgap x.1 x.2 hx with h | h
    · exact h.2
    · exact absurd (hf01.trans h.1) (not_lt.2 hlt.le)
  have habove : ∀ x : Fin m₃ × Bool, ((a₃ x.1 (endParam x.2, 0)).1.1 : ℝ) = wallX r →
      f 1 < (endPt a₃ x).2 →
      max (ψ (halfPlanePt 0 1)).2 (ψ (halfPlanePt 0 (-1))).2 < (endPt a₃ x).1 := by
    intro x hx hlt
    rcases hgap x.1 x.2 hx with h | h
    · exact absurd (h.1.trans hf01) (not_lt.2 hlt.le)
    · exact h.2
  cases r
  · -- the left wall
    obtain ⟨hu₁, hu₂, hu₃, hw₁, hw₂, hw₃, -, hb, ha⟩ := hw
    have hlen : (leftEnds a₃).length = p.length + q.length := by
      rw [← List.length_append, ← hw₃, leftWord, List.length_map]
    have hwall : ∀ x ∈ leftEnds a₃, ((a₃ x.1 (endParam x.2, 0)).1.1 : ℝ) = wallX false :=
      fun x hx => mem_leftEnds.1 hx
    refine ⟨u, p, q, ((leftEnds a₃).take p.length).map (endPt a₃),
      ((leftEnds a₃).drop p.length).map (endPt a₃), ?_, ?_, hu₁, hu₂, hu₃, hw₁, hw₂, hw₃, ?_, ?_,
      hsign⟩
    · rw [List.length_map, List.length_take, hlen]
      exact min_eq_left (Nat.le_add_right _ _)
    · rw [List.length_map, List.length_drop, hlen]
      exact Nat.add_sub_cancel_left _ _
    · rw [← List.map_append, List.take_append_drop]
    · refine isOrdered_take_insert_drop hord hwall (pairwise_leftEnds hp₃) p.length
        (fun x hx => ?_) ⟨hsign, hf01⟩ fun x hx => ?_
      · exact ⟨(hbelow x (hwall x (List.mem_of_mem_take hx)) (hb x hx)).trans_le
          (min_le_right _ _), hb x hx⟩
      · exact ⟨(le_max_left _ _).trans_lt
          (habove x (hwall x (List.mem_of_mem_drop hx)) (ha x hx)), ha x hx⟩
  · -- the right wall
    obtain ⟨hu₁, hu₂, hu₃, hw₁, hw₂, hw₃, -, hb, ha⟩ := hw
    have hlen : (rightEnds a₃).length = p.length + q.length := by
      rw [← List.length_append, ← hw₃, rightWord, List.length_map]
    have hwall : ∀ x ∈ rightEnds a₃, ((a₃ x.1 (endParam x.2, 0)).1.1 : ℝ) = wallX true :=
      fun x hx => mem_rightEnds.1 hx
    refine ⟨u, p, q, ((rightEnds a₃).take p.length).map (endPt a₃),
      ((rightEnds a₃).drop p.length).map (endPt a₃), ?_, ?_, hu₁, hu₂, hu₃, hw₁, hw₂, hw₃, ?_,
      ?_⟩
    · rw [List.length_map, List.length_take, hlen]
      exact min_eq_left (Nat.le_add_right _ _)
    · rw [List.length_map, List.length_drop, hlen]
      exact Nat.add_sub_cancel_left _ _
    · rw [← List.map_append, List.take_append_drop]
    · refine isOrdered_take_insert_drop hord hwall (pairwise_rightEnds hp₃) p.length
        (fun x hx => ?_) ⟨hsign, hf01⟩ fun x hx => ?_
      · exact ⟨(hbelow x (hwall x (List.mem_of_mem_take hx)) (hb x hx)).trans_le
          (min_le_left _ _), hb x hx⟩
      · exact ⟨(le_max_right _ _).trans_lt
          (habove x (hwall x (List.mem_of_mem_drop hx)) (ha x hx)), ha x hx⟩

end Skein.Bigon
