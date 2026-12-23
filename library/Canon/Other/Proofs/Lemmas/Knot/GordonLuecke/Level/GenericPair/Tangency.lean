import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Level.GenericPair.Basic
import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Level.GenericPair.CriticalValues
import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Level.LevelTime
import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Pair.Symm
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Position.Basic

/-!
# The pairs of heights near a tangency

Near a tangency whose image is not a pole the second height moves with the first along the
tangencies. At a nondegenerate one the pairs of the tangencies nearby lie on a strictly monotone
graph, at a birth in one quadrant about the pair of the point.

## Main results

* `Canon.GordonLuecke.SurgeryPair.exists_graph_of_nondegenerate`
* `Canon.GordonLuecke.SurgeryPair.exists_quadrant_of_isBirthJet`
-/

noncomputable section

open Set Function Filter Metric
open scoped Manifold ContDiff Topology

attribute [local instance] finrank_real_complex_fact'

namespace Canon.GordonLuecke.SurgeryPair

open ThinPosition BirthJet

variable {S : SurgeryPair} {b : Bool} {q : ℝ × ℂ}

/-- At a tangency whose image is not a pole the second height moves in time. -/
theorem timeD_levelFamily_ne_zero (hq : levelPoint b q ∉ coreCircle S.tube)
    (hd : (S.map (levelPoint b q)).1 3 ^ 2 ≠ 1) (h0 : spaceD (S.levelFamily b) q = 0) :
    timeD (S.levelFamily b) q ≠ 0 := fun ht => by
  have hzero : fderiv ℝ (S.levelFamily b) q = 0 := ContinuousLinearMap.ext fun v => by
    rw [BirthJet.fderiv_apply_eq, ht, h0]
    simp
  refine PropertyR.SurgerySphere.mfderiv_sphereHeight_ne_zero hd ?_
  have hmap := S.isReciprocalGluing.isLocalDiffeomorphAt hq
  have hlp := (contMDiff_levelPoint b).mdifferentiableAt (x := q) (by simp)
  have hsurj : Surjective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (S.map ∘ levelPoint b) q) := by
    rw [mfderiv_comp q (hmap.mdifferentiableAt (by simp)) hlp]
    exact (hmap.mfderivToContinuousLinearEquiv (by simp)).surjective.comp
      (bijective_mfderiv_levelPoint b q).2
  refine ContinuousLinearMap.ext fun z => ?_
  obtain ⟨v, rfl⟩ := hsurj z
  have hcomp := mfderiv_comp q (g := fun y : SphereThree => y.1 3) (f := S.map ∘ levelPoint b)
    (PropertyR.SurgerySphere.contMDiff_sphereHeight.mdifferentiableAt (by simp))
    ((hmap.mdifferentiableAt (by simp)).comp q hlp)
  refine (DFunLike.congr_fun hcomp v).symm.trans ?_
  change mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ) (S.levelFamily b) q v = 0
  rw [mfderiv_eq_fderiv, hzero]
  rfl

/-- Near a point of a level chart off the core the tangencies are the critical points in space. -/
theorem eventually_spaceD_eq_zero (hq : levelPoint b q ∉ coreCircle S.tube) :
    ∀ᶠ w in 𝓝 q, levelPoint b w ∈ S.tangencies → spaceD (S.levelFamily b) w = 0 := by
  filter_upwards [(S.isOpen_levelPoint_offCore b).eventually_mem hq] with w hw
  exact (levelPoint_mem_tangencies_iff hw).1

/-- Near a nondegenerate tangency whose image is not a pole the pairs of the tangencies lie on a
strictly monotone graph. -/
theorem exists_graph_of_nondegenerate (hq : levelPoint b q ∉ coreCircle S.tube)
    (hd : (S.map (levelPoint b q)).1 3 ^ 2 ≠ 1) (h0 : spaceD (S.levelFamily b) q = 0)
    (hnd : ∀ v, ¬IsDegenerateJet (S.levelFamily b) q v) :
    ∃ s : Bool, ∃ ψ : ℝ → ℝ, ∃ δ > 0,
      ψ (S.heights (levelPoint b q)).1 = (S.heights (levelPoint b q)).2 ∧
      ContinuousOn ψ (closedBall (S.heights (levelPoint b q)).1 δ) ∧
      (bif s then StrictMonoOn ψ (closedBall (S.heights (levelPoint b q)).1 δ)
        else StrictAntiOn ψ (closedBall (S.heights (levelPoint b q)).1 δ)) ∧
      ∀ᶠ x in 𝓝 (levelPoint b q), x ∈ S.tangencies →
        (S.heights x).2 = ψ (S.heights x).1 := by
  have ht := timeD_levelFamily_ne_zero hq hd h0
  obtain ⟨ψ, δ, hδ, hψ0, hc, hmono, hanti, hgraph⟩ := BirthJet.exists_graph_of_nondegenerate
    (S.isOpen_levelPoint_offCore b) (S.contDiffOn_levelFamily b) hq h0 hnd ht
  simp only [heights_levelPoint]
  -- the time as a function of the height
  set τ : ℝ → ℝ := ⇑levelHeightHomeomorph.symm
  have hτ : ∀ y, τ (levelHeight y) = y := fun y => levelHeightHomeomorph.left_inv (mem_univ y)
  have hIoo : ∀ y, levelHeight y ∈ Ioo (-1 : ℝ) 1 := fun y =>
    levelHeightHomeomorph.map_source (mem_univ y)
  have hinv : ∀ a ∈ Ioo (-1 : ℝ) 1, levelHeight (τ a) = a := fun a ha =>
    levelHeightHomeomorph.right_inv ha
  have hτc : ContinuousOn τ (Ioo (-1 : ℝ) 1) := levelHeightHomeomorph.continuousOn_symm
  have hτm : StrictMonoOn τ (Ioo (-1 : ℝ) 1) := fun a ha a' ha' h =>
    strictMono_levelHeight.lt_iff_lt.1 (by rwa [hinv a ha, hinv a' ha'])
  obtain ⟨η, hη, hηsub⟩ := nhds_basis_closedBall.mem_iff.1
    (inter_mem (isOpen_Ioo.mem_nhds (hIoo q.1))
      ((hτc.continuousAt (isOpen_Ioo.mem_nhds (hIoo q.1))).preimage_mem_nhds
        (by rw [hτ]; exact closedBall_mem_nhds q.1 hδ)))
  have hmaps : MapsTo τ (closedBall (levelHeight q.1) η) (closedBall q.1 δ) := fun a ha =>
    (hηsub ha).2
  have hsub : closedBall (levelHeight q.1) η ⊆ Ioo (-1 : ℝ) 1 := fun a ha => (hηsub ha).1
  refine ⟨decide (0 < timeD (S.levelFamily b) q), ψ ∘ τ, η, hη,
    by simp only [comp_apply, hτ, hψ0], hc.comp (hτc.mono hsub) hmaps, ?_, ?_⟩
  · rcases lt_or_gt_of_ne ht with hneg | hpos
    · simpa [not_lt.2 hneg.le] using
        (hanti hneg).comp_strictMonoOn (hτm.mono hsub) hmaps
    · simpa [hpos] using (hmono hpos).comp (hτm.mono hsub) hmaps
  · rw [← (isOpenEmbedding_levelPoint b).map_nhds_eq q, eventually_map]
    filter_upwards [hgraph, eventually_spaceD_eq_zero hq] with w hw hwt hwm
    simp [heights_levelPoint, hτ, hw (hwt hwm)]

/-- Near a birth whose image is not a pole the pairs of the tangencies lie in one quadrant about
the pair of the point. -/
theorem exists_quadrant_of_isBirthJet (hq : levelPoint b q ∉ coreCircle S.tube)
    (hd : (S.map (levelPoint b q)).1 3 ^ 2 ≠ 1) (hb : IsBirthJet (S.levelFamily b) q) :
    ∃ s : Bool, ∃ k ∈ slopeQuadrants s, ∀ᶠ x in 𝓝 (levelPoint b q), x ∈ S.tangencies →
      S.heights x = S.heights (levelPoint b q) ∨
        S.heights x ∈ openQuadrantAt (S.heights (levelPoint b q)) k := by
  obtain ⟨v, hv⟩ := hb.1
  obtain ⟨k, hk, hev⟩ := BirthJet.IsBirthJet.exists_quadrant (S.isOpen_levelPoint_offCore b)
    (S.contDiffOn_levelFamily b) hq hb (timeD_levelFamily_ne_zero hq hd hv.2.1)
  refine ⟨_, k, hk, ?_⟩
  rw [← (isOpenEmbedding_levelPoint b).map_nhds_eq q, eventually_map]
  filter_upwards [hev, eventually_spaceD_eq_zero hq] with w hw hwt hwm
  simp only [heights_levelPoint]
  rcases hw (hwt hwm) with e | e
  · rw [Prod.mk.injEq] at e
    exact .inl (by rw [e.1, e.2])
  · refine .inr ?_
    obtain ⟨s, t⟩ := k
    cases s <;> cases t <;>
      simpa [openQuadrantAt, strictMono_levelHeight.lt_iff_lt] using e

end Canon.GordonLuecke.SurgeryPair

end
