/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Cut.FamilySum
import Canon.Lemmas.Skein.Cut.SeamCrossings
import Canon.Lemmas.Skein.Cut.Tangent

/-!
# The cut map on a given tangle whose crossings are known

Let `j : S₀ → S` cut the surface `S`, which has no boundary, along a wall curve, let `U` be a
stated tangle of `S`, and let a parametrised tangle of `S₀` sweep out the preimage of `U`.  Let
the ends of this tangle be sorted by crossings, two ends to each, lying over the same point of
`S` at a height read off a function of that point.  Then the lifts of `U` are this tangle with
the state `κ x` at the two ends of every crossing `x`, one for every choice of `κ`, so a cut map
sends the class of `U` to the sum of their classes.

Unlike `Skein.IsWallCut.exists_apply_mk_eq_finsum_crossings`, which glues a tangle `U` from the
tangle of the cut surface, the tangle `U` is given here.

## Main statement

* `Skein.IsWallCut.apply_mk_eq_finsum_crossings`: the value of a cut map on a given tangle.
-/

open scoped Manifold ContDiff
open Set Function

universe u v

namespace Skein

variable {S₀ S : Type u} [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
  [IsManifold (𝓡∂ 2) ∞ S₀] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o₀ : Manifold.Orientation (𝓡∂ 2) S₀}
  {o : Manifold.Orientation (𝓡∂ 2) S} {j : S₀ → S} {W : Set S} {n m : ℕ}
  {c₀ : Fin n → ℝ × ℝ → S₀ × ℝ} {a₀ : Fin m → ℝ × ℝ → S₀ × ℝ}

/-- **The value of a cut map on a given tangle.**  Let `U` be a stated tangle of a surface `S`
without boundary and `(c₀, a₀)` a tangle of the cut surface with the preimage of the bands of
`U`.  Let `cr` send the ends of this tangle to crossings, every crossing being the value at
exactly two ends, let two ends with one crossing lie over the same point of `S`, and let the
height of the middle of every end be `g` of its point of `S`.  Then every linear map which sends
the class of each stated tangle transverse to the wall to the sum of the classes of its lifts
sends the class of `U` to the sum, over all states `κ` of the crossings, of the classes of
`(c₀, a₀)` with the state `κ (cr q)` at every end `q`. -/
theorem IsWallCut.apply_mk_eq_finsum_crossings [T2Space S₀] (h : IsWallCut o₀ o j W)
    (hS : (𝓡∂ 2).boundary S = ∅)
    (h₀ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S₀) c₀ a₀) (U : StatedSurfaceTangle (𝓡∂ 2) S)
    (hU : bandSystemSet c₀ a₀ = Prod.map j id ⁻¹' U.1.1) {C : Type*} [Finite C]
    (cr : Fin m × Bool → C)
    (hpair : ∀ x : C, ∃ q q', q ≠ q' ∧ cr q = x ∧ cr q' = x ∧
      ∀ q'', cr q'' = x → q'' = q ∨ q'' = q')
    (hmatch : ∀ q q', cr q = cr q' →
      j (a₀ q.1 (endParam q.2, 0)).1 = j (a₀ q'.1 (endParam q'.2, 0)).1)
    {g : S → ℝ}
    (hg : ∀ q : Fin m × Bool,
      (a₀ q.1 (endParam q.2, 0)).2 = g (j (a₀ q.1 (endParam q.2, 0)).1))
    {R : Type v} [CommRing R] {r : Rˣ} (θ : StatedSkein o R r →ₗ[R] StatedSkein o₀ R r)
    (hθ : ∀ T : StatedSurfaceTangle (𝓡∂ 2) S, T.IsWallTransverse W →
      θ (StatedSkein.mk o R r T) =
        ∑ᶠ T₁ ∈ IsSplittingHom.lifts j T, StatedSkein.mk o₀ R r T₁) :
    θ (StatedSkein.mk o R r U) =
      ∑ᶠ κ : C → ℤˣ,
        StatedSkein.mk o₀ R r (StatedTangle.ofParam h₀ fun k e => κ (cr (k, e))) := by
  classical
  -- an end is determined by its base point
  have hbase : ∀ q q' : Fin m × Bool,
      (a₀ q.1 (endParam q.2, 0)).1 = (a₀ q'.1 (endParam q'.2, 0)).1 → q = q' := fun q q' hqq =>
    h₀.end_eq_of_middle_eq (Prod.ext hqq (by rw [hg q, hg q', hqq]))
  -- every end has a partner, and the two are the only points over their image
  have hfibre : ∀ (q : Fin m × Bool) (z : S₀), j z = j (a₀ q.1 (endParam q.2, 0)).1 →
      ∃ q', cr q' = cr q ∧ z = (a₀ q'.1 (endParam q'.2, 0)).1 := by
    intro q z hz
    obtain ⟨qA, qB, hne, hA, hB, hu⟩ := hpair (cr q)
    obtain ⟨q₁, hq₁, hne₁⟩ : ∃ q₁, cr q₁ = cr q ∧ q₁ ≠ q := by
      rcases hu q rfl with e | e
      · exact ⟨qB, hB, e ▸ hne.symm⟩
      · exact ⟨qA, hA, e ▸ hne⟩
    rcases h.isCutMap.fibre_le_two z _ _ hz (hmatch q₁ q hq₁).symm with h1 | h1 | h1
    · exact ⟨q, rfl, h1⟩
    · exact absurd (hbase q q₁ h1).symm hne₁
    · exact ⟨q₁, hq₁, h1⟩
  -- two ends over one point of `S` have one crossing
  have hcr : ∀ q q' : Fin m × Bool,
      j (a₀ q.1 (endParam q.2, 0)).1 = j (a₀ q'.1 (endParam q'.2, 0)).1 → cr q = cr q' := by
    intro q q' hqq
    obtain ⟨q'', hq'', he⟩ := hfibre q' _ hqq
    rw [hbase q q'' he, hq'']
  have hUends : ∀ l, U.1.2 l = ∅ := fun l =>
    U.ends_eq_empty_of_isInteriorPoint (fun p _ => isInteriorPoint_prod_real_iff.2 (by
      rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
      exact fun hp => (hS ▸ hp : p.1 ∈ (∅ : Set S)))) l
  -- the tangle with states constant on the crossings is a lift
  have hlift : ∀ κ : C → ℤˣ,
      StatedTangle.ofParam h₀ (fun k e => κ (cr (k, e))) ∈ IsSplittingHom.lifts j U := by
    intro κ
    have key : ∀ (l : ℤˣ) (p q : S₀ × ℝ), j p.1 = j q.1 → p.2 = q.2 →
        p ∈ bandEnds a₀ (fun k e => κ (cr (k, e))) l →
        q ∈ bandEnds a₀ (fun k e => κ (cr (k, e))) l := by
      intro l p q hpq hh hp
      obtain ⟨e, hl, s, hs, hp'⟩ := mem_bandEnds_iff.1 hp
      have hp1 : p.1 = (a₀ e.1 (endParam e.2, 0)).1 :=
        h₀.fst_eq_of_mem_endSegment ⟨s, hs, hp'⟩
      obtain ⟨e', he', hq1⟩ := hfibre e q.1 (by rw [← hp1]; exact hpq.symm)
      have hpU : Prod.map j id p ∈ U.1.1 := by
        have h1 : p ∈ bandSystemSet c₀ a₀ :=
          Or.inr (mem_iUnion.2 ⟨e.1, _, endParam_mem_bandRect e.2 hs, hp'⟩)
        rwa [hU] at h1
      have hqB : q ∈ bandSystemSet c₀ a₀ := by
        rw [hU]
        change (j q.1, q.2) ∈ U.1.1
        rw [← hpq, ← hh]
        exact hpU
      have hqb : q ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S₀ × ℝ) :=
        TangleStack.mem_boundary_prod_real_iff.2 (hq1 ▸ h₀.end_mem e')
      obtain ⟨i, t, ht, s', hs', hq'⟩ := h₀.exists_end_of_mem_boundary hqB hqb
      obtain ⟨b, rfl⟩ : ∃ b : Bool, endParam b = t := by
        rcases ht with rfl | rfl
        · exact ⟨false, rfl⟩
        · exact ⟨true, rfl⟩
      have hseg : q ∈ endSegment a₀ (i, b) := ⟨s', hs', hq'⟩
      have hie : (i, b) = e' :=
        hbase _ _ ((h₀.fst_eq_of_mem_endSegment hseg).symm.trans hq1)
      refine mem_bandEnds_iff.2 ⟨(i, b), ?_, s', hs', hq'⟩
      change κ (cr (i, b)) = l
      rw [hie, he']
      exact hl
    refine ⟨fun _ => hU, fun _ l p hp => absurd hp ?_, fun _ _ l p q hpq hh =>
      ⟨key l p q hpq hh, key l q p hpq.symm hh.symm⟩⟩
    rw [hS]
    exact notMem_empty _
  -- every lift is one of them
  have hrange : IsSplittingHom.lifts j U =
      range fun κ : C → ℤˣ => StatedTangle.ofParam h₀ fun k e => κ (cr (k, e)) := by
    ext L
    constructor
    · intro hL
      have hLset : L.1.1 = bandSystemSet c₀ a₀ := (hL.1 ()).trans hU.symm
      obtain ⟨σ, hσ⟩ := L.exists_labels_of_bandSystemSet_eq h₀ hLset
      choose qx hqx using fun x => (hpair x).imp fun q hq => hq.choose_spec.2.1
      refine ⟨fun x => σ (qx x).1 (qx x).2, Subtype.ext (Prod.ext hLset.symm ?_)⟩
      rw [StatedTangle.ofParam_val, hσ]
      dsimp only
      congr 1
      funext k e
      set q' := qx (cr (k, e)) with hq'
      have hj : j (a₀ q'.1 (endParam q'.2, 0)).1 = j (a₀ k (endParam e, 0)).1 :=
        hmatch q' (k, e) (hqx _)
      have hh : (a₀ q'.1 (endParam q'.2, 0)).2 = (a₀ k (endParam e, 0)).2 := by
        have h1 := hg q'
        have h2 := hg (k, e)
        simp only at h1 h2
        rw [h1, h2, hj]
      have hmem : a₀ q'.1 (endParam q'.2, 0) ∈ L.1.2 (σ q'.1 q'.2) := by
        rw [hσ]
        exact mem_bandEnds_of_mem_endSegment σ ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩
      have hmem' := (hL.2.2 () () (σ q'.1 q'.2) _ _ hj hh).1 hmem
      rw [hσ] at hmem'
      exact (h₀.label_eq_of_mem_bandEnds (e := (k, e)) ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩
        hmem').symm
    · rintro ⟨κ, rfl⟩
      exact hlift κ
  have hinj : Injective fun κ : C → ℤˣ =>
      StatedTangle.ofParam h₀ fun k e => κ (cr (k, e)) := by
    intro κ κ' hκ
    have hκ' : bandEnds a₀ (fun k e => κ (cr (k, e))) = bandEnds a₀ fun k e => κ' (cr (k, e)) :=
      congrArg (fun T : StatedSurfaceTangle (𝓡∂ 2) S₀ => T.1.2) hκ
    have h1 := h₀.bandEnds_injective hκ'
    funext x
    obtain ⟨q, -, -, hq, -⟩ := hpair x
    have h2 := congrFun (congrFun h1 q.1) q.2
    rwa [Prod.mk.eta, hq] at h2
  rw [h.apply_mk_eq_finsum_lifts_of_nonempty θ hθ U ⟨_, hlift fun _ => 1⟩, hrange,
    finsum_mem_range hinj]

end Skein
