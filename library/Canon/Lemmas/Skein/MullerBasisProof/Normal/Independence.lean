/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.BadArc.Flat
import Canon.Lemmas.QuantumTrace.Boundary.PlusTrace
import Canon.Lemmas.QuantumTrace.StatedTraceExists
import Canon.Lemmas.Skein.MullerBasisProof.Reduction.Transfer

/-!
# The plus normal tangles with the states `+` in the reduced stated skein algebra

The quantum trace kills the bad arcs and has pairwise different leading monomials on plus normal
tangles of different types with the states `+`, so their classes are linearly independent in the
reduced stated skein algebra of a glued space of ideal triangles.

## Main statements

* `Skein.linearIndependent_ofStatedSkein_mk_of_isPlusNormal`: the independence.
-/

universe u t

open scoped Manifold ContDiff
open Set Surface MulOpposite

noncomputable section

namespace Skein

/-- **Independence of the plus normal tangles.**  Plus normal tangles with no state `-`, of
pairwise different types, have linearly independent classes in the reduced stated skein algebra
of the glued space of the labelling `side`. -/
theorem linearIndependent_ofStatedSkein_mk_of_isPlusNormal {F : Type u} [Finite F] {E : Type t}
    {side : F → Fin 3 → E} [hs : Fact (SideLeTwo side)] (hsurj : ∀ e, ∃ f k, side f k = e)
    {R : Type*} [CommRing R] (r : Rˣ)
    {χ : F → ModelTriangle.{u} → IdealRealization side}
    (hχ : (IdealTriangulation.ofSide side hsurj hs.out).IsFaceMapFamily
      ModelTriangle.triangulation.{u} χ)
    {ι : Type*} (x : ι → StatedSurfaceTangle (𝓡∂ 2) (IdealRealization side))
    (ν : ι → E → ℕ × ℕ) (hν : Function.Injective ν)
    (hx : ∀ i, IsPlusNormal (IdealTriangulation.ofSide side hsurj hs.out) χ (x i) (ν i))
    (hplus : ∀ i e, (ν i e).2 = 0) :
    LinearIndependent R fun i =>
      ReducedStatedSkein.ofStatedSkein (IdealRealization.orientation (side := side)) R r
        (StatedSkein.mk IdealRealization.orientation R r (x i)) := by
  obtain ⟨w, rfl⟩ : ∃ w : Rˣ, r = w⁻¹ := ⟨r⁻¹, (inv_inv r).symm⟩
  have := Fintype.ofFinite F
  have := (IdealTriangulation.ofSide side hsurj hs.out).t2Space
  have hsm := IdealTriangulation.isSmooth_ofSide (side := side) hsurj
  obtain ⟨TrS, hTr⟩ := (existsUnique_isStatedQuantumTrace (R := R) w
    ModelTriangle.isSmooth_triangulation.{u} hsm).exists
  rw [linearIndependent_iff]
  intro l hl
  refine hTr.eq_zero_of_apply_sum_isPlusNormal_eq_zero hχ x ν hν hx hplus l
    (hTr.apply_op_eq_zero_of_mem_badArcIdeal_ofSide ?_)
  rw [← ReducedStatedSkein.ofStatedSkein_eq_zero_iff, map_finsuppSum]
  simpa only [map_smul, Finsupp.linearCombination_apply] using hl

end Skein
