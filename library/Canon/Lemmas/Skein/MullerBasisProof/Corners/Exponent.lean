/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.MullerBasisProof.Corners.LeadingExponent
import Canon.Lemmas.Skein.MullerBasisProof.Normal.Independence
import Canon.Lemmas.Skein.MullerBasisProof.Reduction.Transfer

/-!
# The totals of a product

The quantum trace of a plus normal tangle without the state `-` has its totals as top exponent
and vanishes on the bad arcs.  So when a product of two such tangles is, up to a unit, such a
tangle in the reduced stated skein algebra, the totals add up.

## Main statements

* `Skein.total_eq_add_of_mul_mem_orbit`: the totals add up.
-/

universe u t

open scoped Manifold ContDiff
open Set Surface MulOpposite MulAction

noncomputable section

namespace Skein

variable {F : Type u} [Finite F] {E : Type t} {side : F → Fin 3 → E}
  [hs : Fact (SideLeTwo side)]

/-- **The totals of a product add up.** -/
theorem total_eq_add_of_mul_mem_orbit (hsurj : ∀ e, ∃ f k, side f k = e)
    {R : Type*} [CommRing R] [Nontrivial R] (r : Rˣ)
    {χ : F → ModelTriangle.{u} → IdealRealization side}
    (hχ : (IdealTriangulation.ofSide side hsurj hs.out).IsFaceMapFamily
      ModelTriangle.triangulation.{u} χ)
    {X Y Z : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization side)} {a b c : E → ℕ}
    (hX : IsPlusNormal (IdealTriangulation.ofSide side hsurj hs.out) χ X fun e => (a e, 0))
    (hY : IsPlusNormal (IdealTriangulation.ofSide side hsurj hs.out) χ Y fun e => (b e, 0))
    (hZ : IsPlusNormal (IdealTriangulation.ofSide side hsurj hs.out) χ Z fun e => (c e, 0))
    (h : ReducedStatedSkein.ofStatedSkein (IdealRealization.orientation (side := side)) R r
          (StatedSkein.mk IdealRealization.orientation R r X) *
        ReducedStatedSkein.ofStatedSkein (IdealRealization.orientation (side := side)) R r
          (StatedSkein.mk IdealRealization.orientation R r Y) ∈
      orbit Rˣ (ReducedStatedSkein.ofStatedSkein (IdealRealization.orientation (side := side)) R r
          (StatedSkein.mk IdealRealization.orientation R r Z))) :
    ∀ e, c e = a e + b e := by
  obtain ⟨w, rfl⟩ : ∃ w : Rˣ, r = w⁻¹ := ⟨r⁻¹, (inv_inv r).symm⟩
  have := Fintype.ofFinite F
  have : Finite E := Finite.of_surjective (fun p : F × Fin 3 => side p.1 p.2) fun e => by
    obtain ⟨f, k, hfk⟩ := hsurj e
    exact ⟨(f, k), hfk⟩
  have := Fintype.ofFinite E
  have := (IdealTriangulation.ofSide side hsurj hs.out).t2Space
  have hsm := IdealTriangulation.isSmooth_ofSide (side := side) hsurj
  obtain ⟨TrS, hTr⟩ := (existsUnique_isStatedQuantumTrace (R := R) w
    ModelTriangle.isSmooth_triangulation.{u} hsm).exists
  obtain ⟨u, hu⟩ := h
  -- the trace of the product
  have hmem : StatedSkein.mk IdealRealization.orientation R w⁻¹ X *
      StatedSkein.mk IdealRealization.orientation R w⁻¹ Y -
        (u : R) • StatedSkein.mk IdealRealization.orientation R w⁻¹ Z ∈
      StatedSkein.badArcIdeal (IdealRealization.orientation (side := side)) R w⁻¹ := by
    rw [← ReducedStatedSkein.ofStatedSkein_eq_zero_iff, map_sub, map_mul, map_smul, ← hu]
    exact sub_eq_zero.2 (Units.smul_def u _)
  have h0 := hTr.apply_op_eq_zero_of_mem_badArcIdeal_ofSide hmem
  rw [op_sub, op_mul, op_smul, map_sub, map_mul, map_smul, sub_eq_zero] at h0
  have h1 := congrArg Subtype.val h0
  simp only [MulMemClass.coe_mul, SetLike.val_smul] at h1
  obtain ⟨hX1, hX2⟩ := hTr.isUnit_repr_and_le_of_isPlusNormal hχ hX fun _ => rfl
  obtain ⟨hY1, hY2⟩ := hTr.isUnit_repr_and_le_of_isPlusNormal hχ hY fun _ => rfl
  obtain ⟨hZ1, hZ2⟩ := hTr.isUnit_repr_and_le_of_isPlusNormal hχ hZ fun _ => rfl
  have key := QuantumTorus.eq_add_of_mul_eq_smul hY1 hY2 hX1 hX2 hZ1 hZ2
    (u := u) (h1.trans (Units.smul_def u _).symm)
  intro e
  have := congrFun key e
  simp only [Pi.add_apply] at this
  omega

end Skein
