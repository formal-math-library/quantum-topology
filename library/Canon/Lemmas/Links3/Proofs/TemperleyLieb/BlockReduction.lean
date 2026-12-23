import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.ProbeMatrixReduction
import Canon.Skein.TemperleyLieb.Diagram
import Mathlib.Data.Finset.Sort

/-!
# Reductions of a row of strands are half diagrams

`Canon.PlanarMatching.BlockReduction a k` pairs off all but `k` of `a` strands without crossings and
lists the strands kept, and `TemperleyLieb.HalfDiagram a` is a crossingless pairing of some of `a`
points that leaves its other points, the defects, exposed.  A reduction is a half diagram with `k`
defects, the strands kept being the defects in their order.

## Main definitions

* `BlockReduction.toHalfDiagram`: the half diagram of a reduction.
* `BlockReduction.equivHalfDiagram`: reductions to `k` strands are half diagrams with `k` defects.

## Main results

* `BlockReduction.range_kept`: the strands kept are the defects.
-/

open Finset TemperleyLieb

namespace Published3.Links.BlockReduction

variable {a k : ℕ}

/-- The half diagram with the same arcs as a reduction. -/
def toHalfDiagram (R : Canon.PlanarMatching.BlockReduction a k) : HalfDiagram a where
  pair := R.pair
  pair_pair := R.pair_involutive
  noncrossing i j hij hj := by
    have hinj := R.pair_involutive.injective
    have h₁ := R.not_interleaved i j
    have h₂ := R.not_interleaved (R.pair j) i
    have h₃ : R.pair j ≠ R.pair i := fun h => hij.ne' (hinj h)
    have h₄ : R.pair j ≠ i := fun h => hj.ne (by rw [← h, R.pair_involutive j])
    rw [R.pair_involutive j] at h₂
    omega
  defect_exposed i j hij hj h := by
    obtain ⟨l, rfl⟩ := (R.pair_eq_self_iff j).1 h
    exact R.not_covered i l ⟨hij, hj⟩

/-- The strands that a reduction keeps are the defects of its half diagram. -/
theorem range_kept (R : Canon.PlanarMatching.BlockReduction a k) :
    Set.range R.kept = (toHalfDiagram R).defects := by
  ext i
  simp [HalfDiagram.defects, toHalfDiagram, R.pair_eq_self_iff]

/-- A reduction to `k` strands has `k` defects. -/
theorem card_defects (R : Canon.PlanarMatching.BlockReduction a k) :
    (toHalfDiagram R).defects.card = k := by
  rw [← Set.ncard_coe_finset, ← range_kept,
    Set.ncard_range_of_injective R.kept_strictMono.injective, Nat.card_fin]

/-- The reduction with the arcs of a half diagram, which keeps the defects in their order. -/
def ofHalfDiagram (h : HalfDiagram a) (hk : h.defects.card = k) :
    Canon.PlanarMatching.BlockReduction a k where
  pair := h.pair
  kept := h.defects.orderEmbOfFin hk
  pair_involutive := h.pair_pair
  kept_strictMono := (h.defects.orderEmbOfFin hk).strictMono
  pair_eq_self_iff i := by
    rw [← Set.mem_range, range_orderEmbOfFin]
    simp [HalfDiagram.defects]
  not_interleaved i j hij := (h.noncrossing i j hij.1 hij.2.1).2.not_gt hij.2.2
  not_covered i j hij :=
    h.defect_exposed i _ hij.1 hij.2 (mem_filter.1 (orderEmbOfFin_mem h.defects hk j)).2

/-- The reductions of `a` strands to `k` strands are the half diagrams on `a` points with `k`
defects. -/
def equivHalfDiagram (a k : ℕ) :
    Canon.PlanarMatching.BlockReduction a k ≃ {h : HalfDiagram a // h.defects.card = k} where
  toFun R := ⟨toHalfDiagram R, card_defects R⟩
  invFun h := ofHalfDiagram h.1 h.2
  left_inv R := by
    refine Canon.PlanarMatching.BlockReduction.ext rfl ?_
    refine (orderEmbOfFin_unique (card_defects R) (fun i => ?_) R.kept_strictMono).symm
    rw [← mem_coe, ← range_kept]
    exact ⟨i, rfl⟩
  right_inv _ := rfl

end Published3.Links.BlockReduction
