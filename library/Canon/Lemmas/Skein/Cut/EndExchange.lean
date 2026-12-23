/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Cut.EndExchangeReduce
import Canon.Lemmas.Skein.Cut.HeightExchange

/-!
# The height exchange in normal form and the state sum of a cut

Let `j` cut the oriented surface `S` along the wall `W`.  The two members of a height exchange
in normal form (`Skein.StatedTangle.IsWallEndExchange`) are two straight strands through the
wall which differ by the heights on the wall only.  Their lifts to the cut surface are, on one
side of the wall, two strands ending on the boundary with their ends in negative order, and on
the other side two standard strands; the side is not the same for the two members
(`Skein.IsEndExchangeLift`).  The height exchange of two consecutive ends at the boundary
writes every lift through the stated tangles which are the standard strands on both sides, and
its matrix in the states of the two ends is symmetric: so the sums of the lifts of the two
members are equal.

## Main statements

* `Skein.IsEndExchangeLift.sum_mk_eq`: the sums of the four lifts of the two members, in the
  stated skein module.
* `Skein.IsWallCut.finsum_lifts_eq_of_isWallEndExchange`: the state sum of a cut does not change
  under a height exchange in normal form.
-/

open scoped Manifold ContDiff Topology
open Set

universe u

namespace Skein

/-! ### The state sum of the lifts -/

/-- Two sets which coincide outside two disjoint boxes, recombined. -/
private theorem diff_union_inter_eq {α : Type*} {X Y Bp Bm : Set α} (hd : Disjoint Bp Bm)
    (h : X \ (Bp ∪ Bm) = Y \ (Bp ∪ Bm)) : X \ Bp ∪ Y ∩ Bp = Y \ Bm ∪ X ∩ Bm := by
  ext q
  have hq : q ∉ Bp → q ∉ Bm → (q ∈ X ↔ q ∈ Y) := fun h1 h2 => by
    have hiff : q ∈ X \ (Bp ∪ Bm) ↔ q ∈ Y \ (Bp ∪ Bm) := by rw [h]
    exact ⟨fun hx => (hiff.1 ⟨hx, fun hc => hc.elim h1 h2⟩).1,
      fun hy => (hiff.2 ⟨hy, fun hc => hc.elim h1 h2⟩).1⟩
  have hd' : q ∈ Bp → q ∉ Bm := fun h1 h2 => Set.disjoint_left.1 hd h1 h2
  simp only [mem_union, mem_sdiff, mem_inter_iff]
  tauto

/-- Two pairs of ends may be added to a state in either order. -/
private theorem addEnds_addEnds_comm {M L : Type*} (e : L → Set M) (A B A' B' : Set M)
    (μ ν μ' ν' : L) :
    addEnds (addEnds e A B μ ν) A' B' μ' ν' = addEnds (addEnds e A' B' μ' ν') A B μ ν := by
  funext l
  ext q
  simp only [addEnds, mem_union, mem_ofPred_eq]
  tauto

section Lifts

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S}
  {ψp ψm : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ} {E : ℤˣ → Set (S × ℝ)}
  {X Y : ℤˣ → ℤˣ → StatedSurfaceTangle (𝓡∂ 2) S} {R : Type*} [CommRing R] {r : Rˣ}

/-- The two half-boxes of the charts are disjoint. -/
theorem IsEndExchangeLift.disjoint_halfBalls (h : IsEndExchangeLift o ψp ψm f E X Y) :
    Disjoint (Prod.map ψp f '' standardHalfBall) (Prod.map ψm f '' standardHalfBall) := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, he⟩
  exact h.ne p.1 hp.1 q.1 hq.1 (congrArg Prod.fst he).symm

/-- **The state sums of the lifts of a height exchange in normal form.**  In the stated skein
module, the sum of the four lifts of the first tangle, over the states of its two wall ends,
equals the sum of the four lifts of the second tangle.  Each lift is, on one side of the wall,
two strands whose ends are in negative order; the height exchange of two consecutive ends
(`Skein.StatedSkein.exists_endStrands_of_endStrandsNeg`) writes it through the tangles which are
the standard strands on both sides, and the matrix of the height exchange is symmetric. -/
theorem IsEndExchangeLift.sum_mk_eq [T2Space S] (h : IsEndExchangeLift o ψp ψm f E X Y) :
    ∑ μ, ∑ ν, StatedSkein.mk o R r (X μ ν) = ∑ μ, ∑ ν, StatedSkein.mk o R r (Y μ ν) := by
  have hd := h.disjoint_halfBalls
  have hUp : Prod.map ψp f '' upperEnd ⊆ Prod.map ψp f '' standardHalfBall :=
    image_mono upperEnd_subset_standardHalfBall
  have hLp : Prod.map ψp f '' lowerEnd ⊆ Prod.map ψp f '' standardHalfBall :=
    image_mono lowerEnd_subset_standardHalfBall
  have hUm : Prod.map ψm f '' upperEnd ⊆ Prod.map ψm f '' standardHalfBall :=
    image_mono upperEnd_subset_standardHalfBall
  have hLm : Prod.map ψm f '' lowerEnd ⊆ Prod.map ψm f '' standardHalfBall :=
    image_mono lowerEnd_subset_standardHalfBall
  -- the height exchange on the side of the first chart, for the lifts of the first tangle
  have hX := fun μ ν => StatedSkein.exists_endStrands_of_endStrandsNeg o R r
    h.isOrientedHalfDisc_pos h.isHeightChange (h.inter_pos μ ν) (h.noEndBetween_pos μ ν)
    ⟨μ, ν, h.snd_eq μ ν⟩ fun l => by
      rw [Set.disjoint_left]
      rintro q ((hq | hq) | hq) hqB
      · exact Set.disjoint_left.1 (h.disjoint l) hq (Or.inl hqB)
      · exact Set.disjoint_left.1 hd hqB (hUm hq.1)
      · exact Set.disjoint_left.1 hd hqB (hLm hq.1)
  -- the height exchange on the side of the second chart, for the lifts of the second tangle
  have hY := fun μ ν => StatedSkein.exists_endStrands_of_endStrandsNeg o R r
    h.isOrientedHalfDisc_neg h.isHeightChange (h.inter_neg' μ ν) (h.noEndBetween_neg μ ν)
    ⟨μ, ν, h.snd_eq' μ ν⟩ fun l => by
      rw [Set.disjoint_left]
      rintro q ((hq | hq) | hq) hqB
      · exact Set.disjoint_left.1 (h.disjoint l) hq (Or.inr hqB)
      · exact Set.disjoint_left.1 hd (hUp hq.1) hqB
      · exact Set.disjoint_left.1 hd (hLp hq.1) hqB
  choose P hPb hPs hPr using hX
  choose Q hQb hQs hQr using hY
  -- both families are the tangles with the standard strands on both sides
  have hPQ : ∀ μ ν α β, P μ ν α β = Q α β μ ν := by
    intro μ ν α β
    refine Subtype.ext (Prod.ext ?_ ?_)
    · rw [hPb, hQb, ← h.inter_pos' α β, ← h.inter_neg μ ν]
      exact diff_union_inter_eq hd (h.diff_eq μ ν α β)
    · rw [hPs, hQs]
      exact addEnds_addEnds_comm _ _ _ _ _ _ _ _ _
  have e1 := (hPr 1 1 (X 1 1) rfl).1 (h.snd_eq 1 1)
  have e2 := (hPr (-1) (-1) (X (-1) (-1)) rfl).2.1 (h.snd_eq (-1) (-1))
  have e3 := (hPr (-1) 1 (X (-1) 1) rfl).2.2.1 (h.snd_eq (-1) 1)
  have e4 := (hPr 1 (-1) (X 1 (-1)) rfl).2.2.2 (h.snd_eq 1 (-1))
  have e1' := (hQr 1 1 (Y 1 1) rfl).1 (h.snd_eq' 1 1)
  have e2' := (hQr (-1) (-1) (Y (-1) (-1)) rfl).2.1 (h.snd_eq' (-1) (-1))
  have e3' := (hQr (-1) 1 (Y (-1) 1) rfl).2.2.1 (h.snd_eq' (-1) 1)
  have e4' := (hQr 1 (-1) (Y 1 (-1)) rfl).2.2.2 (h.snd_eq' 1 (-1))
  rw [hPQ] at e1 e2 e3 e4
  simp only [UnitsInt.univ, Finset.sum_pair (show (1 : ℤˣ) ≠ -1 by decide)]
  rw [e1, e2, e3, e4, e1', e2', e3', e4', hPQ]
  abel


end Lifts

/-! ### The cut -/

variable {S₁ S : Type u} [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
  [IsManifold (𝓡∂ 2) ∞ S₁] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o₁ : Manifold.Orientation (𝓡∂ 2) S₁}
  {o : Manifold.Orientation (𝓡∂ 2) S} {j : S₁ → S} {W : Set S}
  {R : Type*} [CommRing R] {r : Rˣ}

/-- **The state sum of a cut does not change under a height exchange in normal form.**  Let `j`
cut the oriented surface `S` along the wall `W`, and let the stated tangles `T` and `T'`,
transverse to the wall, be the two members of a height exchange in normal form.  Then the sums
of the lifts of `T` and of the lifts of `T'`, in the stated skein module of the cut surface, are
equal. -/
theorem IsWallCut.finsum_lifts_eq_of_isWallEndExchange [T2Space S₁] (h : IsWallCut o₁ o j W)
    {T T' : StatedSurfaceTangle (𝓡∂ 2) S} (hT : T.IsWallTransverse W)
    (hT' : T'.IsWallTransverse W) (hm : StatedTangle.IsWallEndExchange o W T T') :
    ∑ᶠ T₁ ∈ IsSplittingHom.lifts j T, StatedSkein.mk o₁ R r T₁ =
      ∑ᶠ T₁ ∈ IsSplittingHom.lifts j T', StatedSkein.mk o₁ R r T₁ :=
  h.finsum_lifts_eq_of_isWallEndExchange_of_forall hT hT' hm _
    fun _ _ _ _ _ _ hl => hl.sum_mk_eq

end Skein
