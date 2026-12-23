/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Closure.EndNumbering
import Canon.Lemmas.Skein.Closure.SideOrder
import Canon.Lemmas.Skein.Closure.SortInduction
import Canon.Lemmas.Skein.Wall.EndOrder

/-!
# Sorting the states of the part in a surface of a tangle of its closure

Let `P` be a closure pattern of a labelling `side₀` of the sides of finitely many ideal
triangles, with glued space `S`, and let a boundary tangle of `S` have the bands of a tangle of
the closure whose heights increase along the edges.  The classes of this tangle with all
choices of states lie in a submodule of the stated skein module as soon as the submodule
contains the classes with sorted states, in which on every boundary side the ends with the
state `+` are higher than the ends with the state `-`, and the classes of the stated tangles
with one arc less: two ends which are neighbours in height on a boundary side and carry the
states `-` above `+` are exchanged by the state exchange relation, up to a tangle with one arc
less, and finitely many such exchanges sort the states.

## Main statements

* `Surface.ClosurePattern.mk_ofParam_mem_of_sorted`: the sorting induction.
-/

universe u t

open scoped Manifold ContDiff
open Set Function Skein

noncomputable section

namespace Surface

namespace ClosurePattern

open IdealRealization

variable {F : Type u} {E : Type t} {side₀ : F → Fin 3 → E} (P : ClosurePattern side₀)
  [Finite F] [hs₀ : Fact (SideLeTwo side₀)]

/-- **Sorting the states of the ends on the boundary sides.**  Let `C` be a set of points of the
closure and `g` a function whose values on the points of `C` on the edge of every boundary side
increase by more than `2` from a point to the next one in the order of the coordinate of the
closure, and let a boundary tangle of the surface with `m` arcs have the bands over `C` at the
heights within `1` of `g`.  If a submodule of the stated skein module contains the classes of
all stated tangles with `m - 1` arcs, and the classes of the tangle with the states `σ` for all
sorted `σ`, for which on every boundary side every end with the state `+` is higher than every
end with the state `-`, then it contains the classes of the tangle with all states. -/
theorem mk_ofParam_mem_of_sorted (hsurj : ∀ e, ∃ f k, side₀ f k = e) {R : Type*} [CommRing R]
    (r : Rˣ) (V : Submodule R (StatedSkein (orientation (side := side₀)) R r))
    {C : Set (IdealRealization P.side)} {g : IdealRealization P.side → ℝ}
    (hg : ∀ b : BoundarySide side₀,
      ∀ p ∈ C ∩ (P.triangulation hsurj).edgeSet (Label.old (side₀ b.1.1 b.1.2)),
      ∀ q ∈ C ∩ (P.triangulation hsurj).edgeSet (Label.old (side₀ b.1.1 b.1.2)),
        P.sidePos hsurj (Label.old (side₀ b.1.1 b.1.2)) p <
          P.sidePos hsurj (Label.old (side₀ b.1.1 b.1.2)) q → g p + 2 < g q)
    {n m : ℕ} {c : Fin n → ℝ × ℝ → IdealRealization side₀ × ℝ}
    {a : Fin m → ℝ × ℝ → IdealRealization side₀ × ℝ}
    (hp : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (IdealRealization side₀)) c a)
    (hB : bandSystemSet c a =
      Prod.map P.incl (id : ℝ → ℝ) ⁻¹' {p | p.1 ∈ C ∧ |p.2 - g p.1| ≤ 1})
    (hless : ∀ {n₃ m₃ : ℕ} {c₃ : Fin n₃ → ℝ × ℝ → IdealRealization side₀ × ℝ}
      {a₃ : Fin m₃ → ℝ × ℝ → IdealRealization side₀ × ℝ}
      (h₃ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (IdealRealization side₀)) c₃ a₃)
      (σ₃ : Fin m₃ → Bool → ℤˣ), m₃ + 1 = m →
      StatedSkein.mk orientation R r (StatedTangle.ofParam h₃ σ₃) ∈ V)
    (hsorted : ∀ σ : Fin m → Bool → ℤˣ,
      (∀ b : BoundarySide side₀, ∀ p ∈ (StatedTangle.ofParam hp σ).1.2 1,
        ∀ q ∈ (StatedTangle.ofParam hp σ).1.2 (-1),
          p.1 ∈ sideSet b → q.1 ∈ sideSet b → q.2 < p.2) →
      StatedSkein.mk orientation R r (StatedTangle.ofParam hp σ) ∈ V)
    (σ : Fin m → Bool → ℤˣ) :
    StatedSkein.mk orientation R r (StatedTangle.ofParam hp σ) ∈ V := by
  classical
  -- the boundary side of every end
  have hside : ∀ q : Fin m × Bool, ∃ b : BoundarySide side₀,
      (a q.1 (endParam q.2, 0)).1 ∈ sideSet b := by
    intro q
    have h1 := hp.end_mem q
    rw [boundary_eq_iUnion_sideSet] at h1
    exact mem_iUnion.1 h1
  choose s hs using hside
  have hinj : ∀ q q', s q = s q' →
      (a q.1 (endParam q.2, 0)).2 = (a q'.1 (endParam q'.2, 0)).2 → q = q' := by
    intro q q' hss hht
    by_contra hne
    exact snd_ne_snd_of_mem_sideSet hp hne (hs q) (by rw [hss]; exact hs q') hht
  refine SignSort.induction s (fun q => (a q.1 (endParam q.2, 0)).2) hinj
    (fun τ : Fin m × Bool → ℤˣ => StatedSkein.mk orientation R r
      (StatedTangle.ofParam hp fun j ε => τ (j, ε)) ∈ V) ?_ ?_ fun q => σ q.1 q.2
  · -- the sorted states
    intro τ hτ
    refine hsorted _ fun b p hp1 q hq1 hpb hqb => ?_
    have hp2 : p ∈ bandEnds a (fun j ε => τ (j, ε)) 1 := hp1
    have hq2 : q ∈ bandEnds a (fun j ε => τ (j, ε)) (-1) := hq1
    obtain ⟨ep, hep, sp, hsp, rfl⟩ := mem_bandEnds_iff.1 hp2
    obtain ⟨eq, heq, sq, hsq, rfl⟩ := mem_bandEnds_iff.1 hq2
    have hbp : (a ep.1 (endParam ep.2, 0)).1 ∈ sideSet b := by
      rw [← hp.fst_eq_of_mem_endSegment ⟨sp, hsp, rfl⟩]
      exact hpb
    have hbq : (a eq.1 (endParam eq.2, 0)).1 ∈ sideSet b := by
      rw [← hp.fst_eq_of_mem_endSegment ⟨sq, hsq, rfl⟩]
      exact hqb
    have hsp' : s ep = b := eq_of_mem_sideSet (hs ep) hbp
    have hsq' : s eq = b := eq_of_mem_sideSet (hs eq) hbq
    have hlt := hτ ep eq (hsp'.trans hsq'.symm) hep heq
    have hne : eq ≠ ep := fun h => by
      rw [h] at hlt
      exact lt_irrefl _ hlt
    have hcomp : connectedComponentIn ((𝓡∂ 2).boundary (IdealRealization side₀))
          (a eq.1 (endParam eq.2, 0)).1 =
        connectedComponentIn ((𝓡∂ 2).boundary (IdealRealization side₀))
          (a ep.1 (endParam ep.2, 0)).1 :=
      connectedComponentIn_eq ((isPreconnected_sideSet b).subset_connectedComponentIn hbq
        (sideSet_subset_boundary b) hbp)
    exact hp.snd_lt_snd_of_mem_endSegment hne (endMid_mem a eq) ⟨sq, hsq, rfl⟩
      (endMid_mem a ep) ⟨sp, hsp, rfl⟩ hcomp hlt
  · -- the exchange of two neighbours
    intro τ qa qb hss hlt hbetween hτa hτb hPr
    obtain ⟨n₃, m₃, c₃, a₃, h₃, σ₃, hm, -, heq⟩ :=
      P.exists_mk_ofParam_stateExchange_of_mem_sideSet hsurj R r (s qa) (hg (s qa)) hp hB
        (fun j ε => τ (j, ε)) (hs qa) (by rw [hss]; exact hs qb) hlt
        (fun q hq => hbetween q (eq_of_mem_sideSet (hs q) hq)) hτa hτb
    rw [heq]
    exact V.add_mem (V.smul_mem _ hPr) (V.smul_mem _ (hless h₃ σ₃ hm))

end ClosurePattern

end Surface
