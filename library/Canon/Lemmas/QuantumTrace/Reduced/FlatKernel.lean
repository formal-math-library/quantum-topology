/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Boundary.PlusTrace
import Canon.Lemmas.QuantumTrace.Reduced.Absorb
import Canon.Lemmas.Skein.Closure.Span
import Canon.Lemmas.Skein.EndStateCount
import Canon.Skein.ReducedStated

/-!
# The kernel of the quantum trace of a glued space of triangles, by absorption

Let `S` be the glued space of a labelling of the sides of finitely many ideal triangles, with its
triangulation by the triangles, and let `Tr₀` be the quantum trace of its stated skein algebra.
The abstract absorption argument (`TwoSidedIdeal.mem_of_apply_op_eq_zero_of_absorb`) is run here
for the ideal of the bad arcs:

* the *profile* of a stated tangle gives, for every boundary side, the end count minus the state
  sum over the side, twice the number of its ends with the state `-` there;
* the normal objects are the members of the family of plus normal tangles which comes from the
  closures (`Surface.ClosurePattern.IsMember`): on every boundary side their states are sorted,
  and the quantum trace is injective on the span of the members without a state `-`
  (`Skein.IsStatedQuantumTrace.eq_zero_of_mem_span_isPlusNormal`);
* an absorber is the class of a tangle all of whose states are `+`, invertible on the right
  modulo the bad arcs: multiplying by it keeps the profiles.

What the argument needs from the geometry is stated as three hypotheses: the quantum trace kills
the bad arcs; every class is a combination of classes of members with, on every boundary side,
at most as many ends and the same state sum; and for every boundary side and every finite family
of stated tangles there is an absorber which turns every tangle of the family that is sorted on
the side and has an end with the state `-` there into a multiple of a tangle with as many ends
and a larger state sum, modulo the bad arcs.

## Main statements

* `Skein.StatedTangle.sum_toNat_endCount_sub_stateSum_sideSet`: the total of a profile.
* `Skein.IsStatedQuantumTrace.mem_badArcIdeal_of_forall_absorb`: the kernel of the quantum trace
  lies in the ideal of the bad arcs.
-/

universe u t

open scoped Manifold ContDiff
open Set MulOpposite Surface Surface.IdealRealization Surface.ClosurePattern

noncomputable section

namespace Skein

variable {ι : Type u} [Fintype ι] {E : Type t} {side : ι → Fin 3 → E}
  [hs : Fact (SideLeTwo side)]

/-- The ends with the state `-` of a stated tangle of a glued space of triangles, counted twice,
over all the boundary sides: the sum over the boundary sides of the differences of the end
counts and the state sums is the difference of the number of all ends and the sum of all
states. -/
theorem StatedTangle.sum_toNat_endCount_sub_stateSum_sideSet [Fintype (BoundarySide side)]
    (T : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization side)) :
    ∑ b : BoundarySide side, ((T.endCount (sideSet b) : ℤ) - T.stateSum (sideSet b)).toNat =
      ((T.endCount univ : ℤ) - T.stateSum univ).toNat := by
  have := IdealRealization.t2Space hs.out
  have h1 : ∀ b : BoundarySide side,
      (((T.endCount (sideSet b) : ℤ) - T.stateSum (sideSet b)).toNat : ℤ) =
        (T.endCount (sideSet b) : ℤ) - T.stateSum (sideSet b) := fun b =>
    Int.toNat_of_nonneg (sub_nonneg.2 (T.stateSum_le_endCount _))
  have h2 : ((T.endCount univ : ℤ) - T.stateSum univ) =
      ∑ b : BoundarySide side, ((T.endCount (sideSet b) : ℤ) - T.stateSum (sideSet b)) := by
    rw [Finset.sum_sub_distrib, ← Nat.cast_sum, sum_endCount_sideSet,
      T.stateSum_univ_eq_sum pairwise_disjoint_sideSet boundary_eq_iUnion_sideSet.subset]
  apply Nat.cast_injective (R := ℤ)
  rw [Nat.cast_sum, Finset.sum_congr rfl fun b _ => h1 b, ← h2,
    Int.toNat_of_nonneg (sub_nonneg.2 (T.stateSum_le_endCount _))]

variable {hsurj : ∀ e, ∃ i k, side i k = e} {R : Type*} [CommRing R] {w : Rˣ}
  {Tr₀ : (StatedSkein (IdealRealization.orientation (side := side)) R w⁻¹)ᵐᵒᵖ →ₐ[R]
    ↥(ChekhovFock.balanced w (IdealTriangulation.ofSide side hsurj hs.out).side)}

/-- **The kernel of the quantum trace of a glued space of triangles lies in the ideal of the bad
arcs, by absorption.**  Let `Tr₀` be the quantum trace of the glued space of a labelling of the
sides of finitely many ideal triangles.  Suppose that `Tr₀` vanishes on the ideal of the bad arcs
(`hbad`); that the class of every stated tangle `T` is a combination of classes of members of
the family of the closures with, on every boundary side, at most as many ends as `T` and the
state sum of `T` (`hspan`); and that every boundary side `b` and every finite family of stated
tangles have an absorber `U` (`habs`): a stated tangle with all states `+` whose class is
invertible on the right modulo the bad arcs, such that for every tangle `Y` of the family whose
states are sorted on `b`, with an end with the state `-` on `b`, the product `[Y] [U]` is, modulo
the bad arcs, a multiple of the class of a tangle with as many ends as `Y` and the sum of states
of `Y` plus `2`.  Then every element of the kernel of `Tr₀` lies in the ideal of the bad arcs. -/
theorem IsStatedQuantumTrace.mem_badArcIdeal_of_forall_absorb
    (hTr : IsStatedQuantumTrace w ModelTriangle.orientation.{u}
      (IdealTriangulation.ofSide side hsurj hs.out) ModelTriangle.triangulation.{u} Tr₀)
    (hbad : ∀ x ∈ StatedSkein.badArcIdeal (IdealRealization.orientation (side := side)) R w⁻¹,
      Tr₀ (op x) = 0)
    (hspan : ∀ {χ : ι → ModelTriangle.{u} → IdealRealization side},
      (IdealTriangulation.ofSide side hsurj hs.out).IsFaceMapFamily
        ModelTriangle.triangulation.{u} χ →
      ∃ (ι' : ClosurePattern side → Type u)
        (x : ∀ P : ClosurePattern side, ι' P →
          StatedSurfaceTangle (𝓡∂ 2) (IdealRealization P.side))
        (k : ∀ P : ClosurePattern side, ι' P → P.Label → ℕ),
        (∀ P, Function.Injective (k P)) ∧
        ∀ T : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization side),
          StatedSkein.mk orientation R w⁻¹ T ∈ Submodule.span R
            {z | ∃ (X : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization side)) (ν : E → ℕ × ℕ),
              IsMember hsurj χ x k X ν ∧
                (∀ b : BoundarySide side, X.endCount (sideSet b) ≤ T.endCount (sideSet b) ∧
                  X.stateSum (sideSet b) = T.stateSum (sideSet b)) ∧
                  StatedSkein.mk orientation R w⁻¹ X = z})
    (habs : ∀ (b : BoundarySide side)
      (Ys : Finset (StatedSurfaceTangle (𝓡∂ 2) (IdealRealization side))),
      ∃ U : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization side), U.1.2 (-1) = ∅ ∧
        (∃ N, StatedSkein.mk orientation R w⁻¹ U * N - 1 ∈
          StatedSkein.badArcIdeal orientation R w⁻¹) ∧
        ∀ Y ∈ Ys, (∀ p ∈ Y.1.2 1, ∀ q ∈ Y.1.2 (-1), p.1 ∈ sideSet b → q.1 ∈ sideSet b →
            q.2 < p.2) → (∃ q ∈ Y.1.2 (-1), q.1 ∈ sideSet b) →
          ∃ (c : R) (J : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization side)),
            J.endCount univ = Y.endCount univ ∧ J.stateSum univ = Y.stateSum univ + 2 ∧
              StatedSkein.mk orientation R w⁻¹ Y * StatedSkein.mk orientation R w⁻¹ U -
                c • StatedSkein.mk orientation R w⁻¹ J ∈
                  StatedSkein.badArcIdeal orientation R w⁻¹)
    {x : StatedSkein (IdealRealization.orientation (side := side)) R w⁻¹}
    (hx : Tr₀ (op x) = 0) : x ∈ StatedSkein.badArcIdeal orientation R w⁻¹ := by
  classical
  have := IdealRealization.t2Space hs.out
  have := Fintype.ofFinite (BoundarySide side)
  have hχ := IdealTriangulation.isFaceMapFamily_ofSide.{u} hsurj hs.out
  obtain ⟨ι', xx, k, hk, hmem⟩ := hspan hχ
  -- the profile of a stated tangle: twice its numbers of ends with the state `-` on the sides
  set m : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization side) → BoundarySide side → ℕ :=
    fun T b => ((T.endCount (sideSet b) : ℤ) - T.stateSum (sideSet b)).toNat with hm
  have hm0 : ∀ T b, m T b = 0 → T.endCount (sideSet b) ≤ T.stateSum (sideSet b) := by
    intro T b h
    have : (T.endCount (sideSet b) : ℤ) - T.stateSum (sideSet b) ≤ 0 := Int.toNat_eq_zero.1 h
    linarith
  have hmle : ∀ T X : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization side),
      (∀ b : BoundarySide side, X.endCount (sideSet b) ≤ T.endCount (sideSet b) ∧
        X.stateSum (sideSet b) = T.stateSum (sideSet b)) → ∀ b, m X b ≤ m T b := by
    intro T X h b
    refine Int.toNat_le_toNat ?_
    have h1 : (X.endCount (sideSet b) : ℤ) ≤ T.endCount (sideSet b) := by exact_mod_cast (h b).1
    rw [(h b).2]
    linarith
  -- the members of the family, and those without an end with the state `-`
  set N : Set (StatedSurfaceTangle (𝓡∂ 2) (IdealRealization side)) :=
    {Y | ∃ ν, IsMember hsurj _ xx k Y ν} with hN
  set P : Submodule R (StatedSkein (IdealRealization.orientation (side := side)) R w⁻¹) :=
    Submodule.span R (StatedSkein.mk orientation R w⁻¹ '' {Y | Y ∈ N ∧ ∀ b, m Y b = 0}) with hP
  -- the absorbers
  set U : Set (StatedSkein (IdealRealization.orientation (side := side)) R w⁻¹) :=
    {u | (∃ v, u * v - 1 ∈ StatedSkein.badArcIdeal orientation R w⁻¹) ∧
      ∃ Uₜ : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization side), Uₜ.1.2 (-1) = ∅ ∧
        StatedSkein.mk orientation R w⁻¹ Uₜ = u} with hU
  refine TwoSidedIdeal.mem_of_apply_op_eq_zero_of_absorb
    (StatedSkein.badArcIdeal orientation R w⁻¹) P (StatedSkein.mk orientation R w⁻¹) m N U Tr₀
    (fun T hT => ?_) (fun T => ?_) (fun b Ys => ?_) (fun u hu => hu.1)
    (StatedSkein.span_range_mk orientation R w⁻¹) hbad (fun p hp h0 => ?_) hx
  · -- a tangle without an end with the state `-` is a combination of such members
    refine Submodule.span_mono ?_ (hmem T)
    rintro _ ⟨X, ν, hX, hle, rfl⟩
    exact ⟨X, ⟨⟨ν, hX⟩, fun b => Nat.le_zero.1 ((hmle T X hle b).trans (hT b).le)⟩, rfl⟩
  · -- every tangle is a combination of members with at most its profile
    refine Submodule.span_mono ?_ (hmem T)
    rintro _ ⟨X, ν, hX, hle, rfl⟩
    exact ⟨X, ⟨⟨ν, hX⟩, hmle T X hle⟩, rfl⟩
  · -- the absorber of a boundary side
    obtain ⟨Uₜ, hplus, hinv, hdrop⟩ := habs b Ys
    refine ⟨StatedSkein.mk orientation R w⁻¹ Uₜ, ⟨hinv, Uₜ, hplus, rfl⟩, fun Y _ => ?_,
      fun Y hY hYN hpos => ?_⟩
    · refine ⟨Y.stack Uₜ, StatedSkein.mk_mul_mk _ _ _ _ _, fun b' => ?_⟩
      simp only [hm]
      rw [StatedTangle.endCount_stack, StatedTangle.stateSum_stack,
        StatedTangle.stateSum_eq_endCount Uₜ hplus]
      congr 1
      push_cast
      ring
    · obtain ⟨ν, num, hev, c, -, -, hsorted, -, -⟩ := hYN
      have hlt : Y.stateSum (sideSet b) < Y.endCount (sideSet b) := by
        have : 0 < (Y.endCount (sideSet b) : ℤ) - Y.stateSum (sideSet b) :=
          Int.lt_toNat.1 hpos
        linarith
      obtain ⟨c', J, hJe, hJs, hJ⟩ := hdrop Y hY (hsorted b)
        (Y.exists_mem_neg_of_stateSum_lt_endCount hlt)
      refine ⟨c', J, ?_, hJ⟩
      have h1 := StatedTangle.sum_toNat_endCount_sub_stateSum_sideSet J
      have h2 := StatedTangle.sum_toNat_endCount_sub_stateSum_sideSet Y
      have h3 : m Y b ≤ ∑ b', m Y b' :=
        Finset.single_le_sum (f := fun b' => m Y b') (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ b)
      simp only [hm] at h3 hpos ⊢
      rw [h1, h2, hJe, hJs]
      rw [h2] at h3
      omega
  · -- the trace is injective on the combinations of members without an end with the state `-`
    refine hTr.eq_zero_of_mem_span_isPlusNormal hχ
      (ι := {p : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization side) × (E → ℕ × ℕ) //
        IsMember hsurj _ xx k p.1 p.2 ∧ ∀ e, (p.2 e).2 = 0})
      (fun p => p.1.1) (fun p => p.1.2)
      (fun p p' h => by
        have h' : p.1.2 = p'.1.2 := h
        exact Subtype.ext (Prod.ext (IsMember.eq hχ hk p.2.1 (h'.symm ▸ p'.2.1)) h'))
      (fun p => by
        obtain ⟨num, hev, c, -, -, -, hpn, -⟩ := p.2.1
        exact hpn)
      (fun p e => p.2.2 e) (Submodule.span_le.2 ?_ hp) h0
    rintro _ ⟨Y, ⟨⟨ν, hY⟩, hY0⟩, rfl⟩
    refine Submodule.subset_span ⟨⟨(Y, ν), hY, fun e => ?_⟩, rfl⟩
    obtain ⟨num, hev, c, -, -, -, hpn, -⟩ := hY
    by_cases he : (IdealTriangulation.ofSide side hsurj hs.out).IsBoundaryEdge e
    · obtain ⟨p, hp, hp'⟩ := he
      obtain rfl : side p.1 p.2 = e := hp
      have hb : IsBoundarySide side p.1 p.2 := fun p' hp'' => hp' p' hp''
      have h1 : Y.stateSum (sideSet ⟨p, hb⟩) =
          ((ν (side p.1 p.2)).1 : ℤ) - (ν (side p.1 p.2)).2 := by
        rw [← edgeSet_ofSide_side hsurj ⟨p, hb⟩]
        exact hpn.stateSum_edgeSet hχ (isBoundaryEdge_ofSide_side hsurj ⟨p, hb⟩)
      have h2 : Y.endCount (sideSet ⟨p, hb⟩) =
          (ν (side p.1 p.2)).1 + (ν (side p.1 p.2)).2 := by
        rw [← edgeSet_ofSide_side hsurj ⟨p, hb⟩]
        exact hpn.endCount_edgeSet hχ (X := Y) rfl (isBoundaryEdge_ofSide_side hsurj ⟨p, hb⟩)
      have h3 := hm0 Y ⟨p, hb⟩ (hY0 ⟨p, hb⟩)
      rw [h1, h2] at h3
      push_cast at h3
      change (ν (side p.1 p.2)).2 = 0
      omega
    · obtain ⟨-, K₀, P', m', α, η, -, -, -, -, -, -, hinner⟩ := hpn
      exact hinner e he

end Skein
