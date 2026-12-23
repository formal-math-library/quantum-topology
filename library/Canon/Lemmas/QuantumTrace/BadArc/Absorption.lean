/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.ArcTangle
import Canon.Lemmas.Skein.Closure.SideExchange
import Canon.Lemmas.Skein.EndStateCount
import Canon.Lemmas.Skein.StatedAlgebra
import Canon.Lemmas.Skein.TangleUnstack
import Canon.Skein.ReducedStated

/-!
# A plus arc below a sorted tangle absorbs a state `-`

Let `e` be a boundary edge of a smooth triangulated surface, the side `k` of the face `f`.  Let
`U` be a stated tangle with one arc, whose first end lies on that side, at the parameter `t`,
and whose second end lies on another edge or else is lower than the first end; let the same arc
with the states `-` on its first end and `+` on its second end have its class in the ideal of
the bad arcs.  Let `Y` be a stated tangle whose states are sorted on `e` (the ends with the
state `+` are higher than those with the state `-`), with an end with the state `-` on `e`, all
of whose ends on the side lie at parameters larger than `t`.

Stack `U`, with the states `+`, below `Y`.  On `e` the first end of `U` and the lowest end of
`Y`, which has the state `-`, are neighbours in height, and their heights increase with the
parameter of the side.  The state exchange relation for them writes the class of the stack as a
multiple of the stack of a tangle on the bad arc, and a multiple of the class of a tangle with
one arc less and the same state sums.  So the product `[Y] [U]` is, modulo the bad arcs, a
multiple of the class of a tangle with as many ends as `Y` and the sum of the states of `Y` plus
`2`: an end with the state `-` has gone.

## Main statements

* `Skein.StatedSkein.exists_mk_mul_mk_arcTangle_sub_mem_badArcIdeal`: the absorption.
-/

open scoped Manifold ContDiff
open Set Function Surface

noncomputable section

namespace Skein

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} {o : Manifold.Orientation (𝓡∂ 2) S}
  {lam : Surface.IdealTriangulation S F E}

/-- **A plus arc below a sorted tangle absorbs a state `-`.**  Let the side `k` of the face `f`
of a smooth ideal triangulation lie on a boundary edge `e`.  Let `aU` parametrise a tangle with
one arc whose end `0` lies on that side at the parameter `t`, whose end `1` does not lie on `e`
or else is lower than the end `0`, and such that the class of the arc with the states `-` on the
end `0` and `+` on the end `1` lies in the ideal of the bad arcs.  Let `Y` be a stated tangle
whose states are sorted on `e`, with an end with the state `-` on `e`, all of whose ends on the
side lie at parameters larger than `t`.  Then there is a stated tangle `J` with as many ends as
`Y` and the sum of the states of `Y` plus `2` such that the product of the class of `Y` and the
class of the arc with the states `+`, minus `r⁻¹` times the class of `J`, lies in the ideal of
the bad arcs. -/
theorem StatedSkein.exists_mk_mul_mk_arcTangle_sub_mem_badArcIdeal [T2Space S] (R : Type*)
    [CommRing R] (r : Rˣ) (hlam : lam.IsSmooth (𝓡∂ 2) o) {f : F} {k : Fin 3}
    (hb : lam.IsBoundaryEdge (lam.side f k)) {aU : ℝ × ℝ → S × ℝ}
    (hU : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => aU))
    {t : ℝ} (hU0 : lam.IsSidePoint f k t (aU (0, 0)).1)
    (hU1 : (aU (1, 0)).1 ∈ lam.edgeSet (lam.side f k) → (aU (1, 0)).2 < (aU (0, 0)).2)
    (hbad : StatedSkein.mk o R r (arcTangle hU (-1) 1) ∈ StatedSkein.badArcIdeal o R r)
    (Y : StatedSurfaceTangle (𝓡∂ 2) S)
    (hsorted : ∀ p ∈ Y.1.2 1, ∀ q ∈ Y.1.2 (-1), p.1 ∈ lam.edgeSet (lam.side f k) →
      q.1 ∈ lam.edgeSet (lam.side f k) → q.2 < p.2)
    (hminus : ∃ q ∈ Y.1.2 (-1), q.1 ∈ lam.edgeSet (lam.side f k))
    (hdeep : ∀ l, ∀ p ∈ Y.1.2 l, ∀ s, lam.IsSidePoint f k s p.1 → t < s) :
    ∃ J : StatedSurfaceTangle (𝓡∂ 2) S, J.endCount univ = Y.endCount univ ∧
      J.stateSum univ = Y.stateSum univ + 2 ∧
      StatedSkein.mk o R r Y * StatedSkein.mk o R r (arcTangle hU 1 1) -
        ((r⁻¹ : Rˣ) : R) • StatedSkein.mk o R r J ∈ StatedSkein.badArcIdeal o R r := by
  classical
  obtain ⟨n, m, c, a, σ, hp, hB, he⟩ := Y.2
  obtain rfl : Y = StatedTangle.ofParam hp σ := Subtype.ext (Prod.ext hB he)
  clear hB he
  have hmid : ∀ q : Fin m × Bool,
      a q.1 (endParam q.2, 0) ∈ (StatedTangle.ofParam hp σ).1.2 (σ q.1 q.2) := fun q =>
    mem_bandEnds_iff.2 ⟨q, rfl, 0, ⟨by norm_num, by norm_num⟩, rfl⟩
  -- an end with the state `-` on the edge
  obtain ⟨q₁, hq₁σ, hq₁e⟩ : ∃ q₁ : Fin m × Bool, σ q₁.1 q₁.2 = -1 ∧
      (a q₁.1 (endParam q₁.2, 0)).1 ∈ lam.edgeSet (lam.side f k) := by
    obtain ⟨q, hq, hqe⟩ := hminus
    obtain ⟨e', hl, s, hs, rfl⟩ := mem_bandEnds_iff.1 hq
    exact ⟨e', hl, by rwa [← hp.fst_eq_of_mem_endSegment ⟨s, hs, rfl⟩]⟩
  -- the lowest end of `Y` on the edge
  obtain ⟨q₀, hq₀e, hq₀min⟩ : ∃ q₀ : Fin m × Bool,
      (a q₀.1 (endParam q₀.2, 0)).1 ∈ lam.edgeSet (lam.side f k) ∧
      ∀ q : Fin m × Bool, (a q.1 (endParam q.2, 0)).1 ∈ lam.edgeSet (lam.side f k) →
        (a q₀.1 (endParam q₀.2, 0)).2 ≤ (a q.1 (endParam q.2, 0)).2 := by
    obtain ⟨q₀, hq₀, hmin⟩ := Finset.exists_min_image
      (Finset.univ.filter fun q : Fin m × Bool =>
        (a q.1 (endParam q.2, 0)).1 ∈ lam.edgeSet (lam.side f k))
      (fun q : Fin m × Bool => (a q.1 (endParam q.2, 0)).2)
      ⟨q₁, Finset.mem_filter.2 ⟨Finset.mem_univ _, hq₁e⟩⟩
    exact ⟨q₀, (Finset.mem_filter.1 hq₀).2, fun q hq =>
      hmin q (Finset.mem_filter.2 ⟨Finset.mem_univ _, hq⟩)⟩
  -- it has the state `-`, as the states are sorted
  have hσ₀ : σ q₀.1 q₀.2 = -1 := by
    rcases Int.units_eq_one_or (σ q₀.1 q₀.2) with h1 | h1
    · have h2 := hsorted _ (h1 ▸ hmid q₀) _ (hq₁σ ▸ hmid q₁) hq₀e hq₁e
      exact absurd (hq₀min q₁ hq₁e) (not_le.2 h2)
    · exact h1
  -- it lies on the side, at a parameter larger than `t`
  obtain ⟨ta, hta⟩ : ∃ ta, lam.IsSidePoint f k ta (a q₀.1 (endParam q₀.2, 0)).1 := by
    obtain ⟨f', k', t', hside, hpt⟩ := IdealTriangulation.mem_edgeSet_iff_isSidePoint.1 hq₀e
    obtain ⟨rfl, rfl⟩ : f' = f ∧ k' = k := by
      have := hb.unique (y₁ := (f', k')) (y₂ := (f, k)) hside rfl
      exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
    exact ⟨t', hpt⟩
  have htlt : t < ta := hdeep _ _ (hmid q₀) ta hta
  -- the stack as a parametrised tangle
  have hpar := TangleStack.isTangleParam_layers hp hU Height.contDiff_up Height.deriv_up_pos
    Height.contDiff_down Height.deriv_down_pos fun p _ q _ => Height.up_ne_down p.2 q.2
  have hstack : ∀ (σ' : Fin m → Bool → ℤˣ) (μ ν : ℤˣ),
      (StatedTangle.ofParam hp σ').stack (arcTangle hU μ ν) =
        StatedTangle.ofParam hpar (Fin.append σ' fun _ b => bif b then ν else μ) := by
    intro σ' μ ν
    refine Subtype.ext (Prod.ext ?_ (funext fun l => ?_))
    · show ((StatedTangle.ofParam hp σ').stack (arcTangle hU μ ν)).1.1 =
        bandSystemSet (Fin.append _ _) (Fin.append _ _)
      rw [StatedTangle.stack_fst, TangleStack.bandSystemSet_append,
        TangleStack.bandSystemSet_comp, TangleStack.bandSystemSet_comp]
      rfl
    · show ((StatedTangle.ofParam hp σ').stack (arcTangle hU μ ν)).1.2 l =
        bandEnds (Fin.append _ _) (Fin.append σ' _) l
      rw [StatedTangle.stack_snd, TangleStack.bandEnds_append, TangleStack.bandEnds_comp,
        TangleStack.bandEnds_comp]
      rfl
  set A : Fin (m + 1) → ℝ × ℝ → S × ℝ :=
    Fin.append (fun j => Prod.map (id : S → S) Height.up ∘ a j)
      (fun _ : Fin 1 => Prod.map (id : S → S) Height.down ∘ aU) with hA
  have hAl : ∀ (j : Fin m) (x : ℝ × ℝ),
      A (Fin.castAdd 1 j) x = ((a j x).1, Height.up (a j x).2) := fun j x => by
    rw [hA, Fin.append_left]
    rfl
  have hAr : ∀ (j : Fin 1) (x : ℝ × ℝ),
      A (Fin.natAdd m j) x = ((aU x).1, Height.down (aU x).2) := fun j x => by
    rw [hA, Fin.append_right]
    rfl
  -- the state exchange of the lowest end of `Y` on the edge and the first end of the arc
  obtain ⟨n₃, m₃, c₃, a₃, h₃, σ₃, hm₃, hsum₃, hrel⟩ :=
    StatedSkein.exists_mk_ofParam_stateExchange_of_isSidePoint R r hlam hpar
      (Fin.append σ fun _ b => bif b then (1 : ℤˣ) else 1) hb
      (qa := (Fin.castAdd 1 q₀.1, q₀.2)) (qb := (Fin.natAdd m 0, false)) (ta := ta) (tb := t)
      (by rw [hAl]; exact hta) (by rw [hAr]; exact hU0) htlt
      (by
        rw [hAl, hAr]
        exact (Height.down_neg _).trans (Height.up_pos _))
      (by
        rintro ⟨j, b⟩ hq
        induction j using Fin.addCases with
        | left j =>
          rw [hAl] at hq
          rw [hAl, hAl]
          exact fun h => absurd (Height.strictMono_up.lt_iff_lt.1 h.2)
            (not_lt.2 (hq₀min (j, b) hq))
        | right j =>
          rw [hAr] at hq
          rw [hAr, hAr]
          cases b
          · exact fun h => lt_irrefl _ h.1
          · exact fun h => absurd (Height.strictMono_down.lt_iff_lt.1 h.1)
              (not_lt.2 (hU1 hq).le))
      (by rw [Fin.append_left]; exact hσ₀) (by rw [Fin.append_right]; rfl)
  -- the tangle with the two states exchanged is a stack on the arc with the states `-`, `+`
  have hswap : (fun (j : Fin (m + 1)) (e : Bool) =>
      (Fin.append σ fun _ b => bif b then (1 : ℤˣ) else 1)
        (Equiv.swap ((Fin.castAdd 1 q₀.1, q₀.2) : Fin (m + 1) × Bool) (Fin.natAdd m 0, false)
          (j, e)).1
        (Equiv.swap ((Fin.castAdd 1 q₀.1, q₀.2) : Fin (m + 1) × Bool) (Fin.natAdd m 0, false)
          (j, e)).2) =
      Fin.append (fun j e => if (j, e) = q₀ then 1 else σ j e)
        fun _ b => bif b then (1 : ℤˣ) else -1 := by
    have hne : ∀ (j : Fin m) (i : Fin 1), Fin.castAdd 1 j ≠ Fin.natAdd m i := fun j i h => by
      have := congrArg Fin.val h
      rw [Fin.val_castAdd, Fin.val_natAdd] at this
      omega
    funext j e
    induction j using Fin.addCases with
    | left j =>
      rw [Fin.append_left]
      by_cases hq : (j, e) = q₀
      · rw [if_pos hq]
        obtain rfl : q₀ = (j, e) := hq.symm
        rw [Equiv.swap_apply_left, Fin.append_right]
        rfl
      · rw [if_neg hq, Equiv.swap_apply_of_ne_of_ne, Fin.append_left]
        · intro h
          have h1 : Fin.castAdd 1 j = Fin.castAdd 1 q₀.1 := congrArg Prod.fst h
          have h2 : e = q₀.2 := congrArg Prod.snd h
          exact hq (Prod.ext (Fin.castAdd_injective m 1 h1) h2)
        · intro h
          exact hne j 0 (congrArg Prod.fst h)
    | right j =>
      rw [Fin.append_right]
      obtain rfl : j = 0 := Subsingleton.elim _ _
      cases e
      · rw [Equiv.swap_apply_right, Fin.append_left]
        exact hσ₀
      · rw [Equiv.swap_apply_of_ne_of_ne, Fin.append_right]
        · rfl
        · intro h
          exact hne q₀.1 0 (congrArg Prod.fst h).symm
        · intro h
          have h2 : true = false := congrArg Prod.snd h
          exact absurd h2 (by decide)
  rw [hswap, ← hstack, ← hstack, ← StatedSkein.mk_mul_mk, ← StatedSkein.mk_mul_mk] at hrel
  refine ⟨StatedTangle.ofParam h₃ σ₃, ?_, ?_, ?_⟩
  · rw [StatedTangle.endCount_ofParam_univ, StatedTangle.endCount_ofParam_univ]
    omega
  · rw [hsum₃ univ fun _ _ _ => subset_univ _, ← hstack, StatedTangle.stateSum_stack,
      StatedTangle.stateSum_eq_endCount (arcTangle hU 1 1), StatedTangle.endCount_eq _ hU rfl,
      paramEndCount_univ]
    · norm_num
    · ext p
      simp only [mem_arcTangle_ends, mem_empty_iff_false, iff_false, not_exists, not_and]
      intro s _ h
      rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> exact absurd h (by decide)
  · rw [hrel, add_sub_cancel_right, Algebra.smul_def]
    exact (StatedSkein.badArcIdeal o R r).mul_mem_left _ _
      ((StatedSkein.badArcIdeal o R r).mul_mem_left _ _ hbad)

end Skein
