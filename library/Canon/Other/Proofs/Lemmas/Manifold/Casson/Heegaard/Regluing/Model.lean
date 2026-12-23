import Canon.Other.Proofs.Lemmas.Manifold.Casson.CoreSurgery
import Mathlib.Topology.Maps.Basic

/-!
# A side of a tube under surgery

In a surgery with coefficient `1 / n` a closed set that meets the tube in a product of the circle
with a set `H` of the disc coordinate goes over to the result: in the tube the twist of the gluing
is replaced by one with an angle that is continuous on all of `H` and is the argument outside the
unit disc. The image is what the gluing makes of the set off the knot, and the new core.

## Main results

* `Canon.IsReciprocalGluing.exists_sideHomeomorph`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon

universe u

variable {M N : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : ManifoldOrientation (𝓡 3) M} {o' : ManifoldOrientation (𝓡 3) N}
  {K : Set M} {n : ℤ} {τ : Circle × ℂ → M} {σ : Circle × ℂ → N} {ψ : M → N}

namespace IsReciprocalGluing

/-- A point off the tube is off the knot, and the gluing map takes it off the new tube. -/
theorem notMem_of_notMem_range (h : IsReciprocalGluing o o' K n τ σ ψ) {p : M}
    (hp : p ∉ range τ) : p ∉ K ∧ ψ p ∉ range σ := by
  obtain ⟨hτ, -⟩ := id h.tube
  have hpK : p ∉ K := fun hK => hp (by
    obtain ⟨z, rfl⟩ := hτ.range_core.symm ▸ hK
    exact mem_range_self _)
  refine ⟨hpK, ?_⟩
  rintro ⟨q, hq⟩
  by_cases hq0 : q.2 = 0
  · refine h.image_compl.subset (mem_image_of_mem ψ hpK) ⟨q.1, ?_⟩
    rw [← hq]
    exact congrArg σ (Prod.ext rfl hq0.symm)
  · rw [h.newTube_eq hq0] at hq
    exact hp ⟨_, h.injOn (hτ.notMem (p := reciprocalTwist (-n) q) hq0) hpK hq⟩

/-- A set that is a product in the tube is carried homeomorphically to its image off the knot
together with the new core, by the twist through the angle `θ` in the tube and by the gluing map
off the tube of radius one. -/
theorem exists_sideHomeomorph [T2Space M] [CompactSpace M] [T2Space N]
    (h : IsReciprocalGluing o o' K n τ σ ψ) {U : Set M} (hU : IsClosed U) {H : Set ℂ}
    (hH : ∀ q, τ q ∈ U ↔ q.2 ∈ H) (h0 : (0 : ℂ) ∈ H) {θ : ℂ → ℝ} (hθ : ContinuousOn θ H)
    (hθ' : ∀ w ∈ H, 1 ≤ ‖w‖ → Circle.exp (θ w) = Circle.exp w.arg) :
    ∃ j : ↥U ≃ₜ ↥(ψ '' (U \ K) ∪ coreCircle σ),
      (∀ (x : ↥U) (q : Circle × ℂ), (x : M) = τ q →
        (j x : N) = σ (q.1 * Circle.exp (θ q.2) ^ (-n), q.2)) ∧
      ∀ x : ↥U, (x : M) ∉ τ '' (univ ×ˢ Metric.closedBall 0 1) → (j x : N) = ψ x := by
  classical
  obtain ⟨hτ, -⟩ := id h.tube
  have hTi : Injective τ := hτ.isOpenEmbedding.injective
  set P : Circle × ℂ → Circle × ℂ := fun q => (q.1 * Circle.exp (θ q.2) ^ (-n), q.2)
  have hP : Injective P := fun q q' e => by
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    simp only [P] at e1 e2
    rw [e2] at e1
    exact Prod.ext (mul_right_cancel e1) e2
  have : Nonempty (Circle × ℂ) := ⟨(1, 0)⟩
  set F : M → N := fun x => if x ∈ range τ then σ (P (invFun τ x)) else ψ x
  have hFt : ∀ q, F (τ q) = σ (P q) := fun q => by
    simp only [F, if_pos (mem_range_self q), leftInverse_invFun hTi q]
  have hFo : ∀ x, x ∉ range τ → F x = ψ x := fun x hx => if_neg hx
  set B : Set M := τ '' (univ ×ˢ Metric.closedBall 0 1)
  have hBc : IsClosed B :=
    ((isCompact_univ.prod (isCompact_closedBall _ _)).image hτ.isOpenEmbedding.continuous).isClosed
  have hKB : K ⊆ B := by
    rw [← hτ.range_core]
    rintro _ ⟨z, rfl⟩
    exact ⟨(z, 0), ⟨mem_univ _, Metric.mem_closedBall_self zero_le_one⟩, rfl⟩
  have hFψ : ∀ x ∈ U, x ∉ B → F x = ψ x := fun x hx hxB => by
    by_cases hxT : x ∈ range τ
    · obtain ⟨⟨z, w⟩, rfl⟩ := hxT
      have hw : 1 < ‖w‖ := lt_of_not_ge fun hw =>
        hxB ⟨(z, w), ⟨mem_univ _, mem_closedBall_zero_iff.2 hw⟩, rfl⟩
      rw [hFt, h.gluing z w (by rintro rfl; simp at hw; linarith)]
      simp [P, reciprocalTwist, hθ' w ((hH _).1 hx) hw.le]
    · exact hFo x hxT
  have hPc : ContinuousOn P (univ ×ˢ H) :=
    (continuousOn_fst.mul (((continuous_zpow (-n)).comp Circle.exp.continuous).comp_continuousOn
      (hθ.comp continuousOn_snd fun _ hp => hp.2))).prodMk continuousOn_snd
  have hFc : ContinuousOn F U := by
    intro x hx
    by_cases hxB : x ∈ B
    · obtain ⟨q, -, rfl⟩ := hxB
      have hn : range τ ∈ 𝓝 (τ q) :=
        hτ.isOpenEmbedding.isOpen_range.mem_nhds (mem_range_self q)
      refine (continuousWithinAt_inter hn).1 ?_
      have hinv : ContinuousAt (invFun τ) (τ q) :=
        hτ.isOpenEmbedding.continuousAt_iff.1
          ((leftInverse_invFun hTi).comp_eq_id.symm ▸ continuousAt_id)
      have hG : ContinuousWithinAt (σ ∘ P) (univ ×ˢ H) q :=
        h.newTube_isOpenEmbedding.continuous.continuousAt.comp_continuousWithinAt
          (hPc q ⟨mem_univ _, (hH q).1 hx⟩)
      rw [← leftInverse_invFun hTi q] at hG
      exact (hG.comp hinv.continuousWithinAt (by
        rintro _ ⟨hy, p, rfl⟩
        rw [leftInverse_invFun hTi p]
        exact ⟨mem_univ _, (hH p).1 hy⟩)).congr (fun y hy => if_pos hy.2)
          (if_pos (mem_range_self q))
    · refine (((h.contMDiffOn.contMDiffAt (h.isOpen_compl.mem_nhds fun hK => hxB (hKB hK))
        ).continuousAt).continuousWithinAt).congr_of_eventuallyEq ?_ (hFψ x hx hxB)
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (hBc.isOpen_compl.mem_nhds hxB)] with y hy hyB
      exact hFψ y hy hyB
  have hFi : InjOn F U := by
    intro x hx y hy e
    by_cases hxT : x ∈ range τ <;> by_cases hyT : y ∈ range τ
    · obtain ⟨q, rfl⟩ := hxT
      obtain ⟨q', rfl⟩ := hyT
      rw [hFt, hFt] at e
      rw [hP (h.newTube_isOpenEmbedding.injective e)]
    · obtain ⟨q, rfl⟩ := hxT
      rw [hFt, hFo y hyT] at e
      exact absurd ⟨_, e⟩ (h.notMem_of_notMem_range hyT).2
    · obtain ⟨q, rfl⟩ := hyT
      rw [hFt, hFo x hxT] at e
      exact absurd ⟨_, e.symm⟩ (h.notMem_of_notMem_range hxT).2
    · rw [hFo x hxT, hFo y hyT] at e
      exact h.injOn (h.notMem_of_notMem_range hxT).1 (h.notMem_of_notMem_range hyT).1 e
  have him : F '' U = ψ '' (U \ K) ∪ coreCircle σ := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      by_cases hxT : x ∈ range τ
      · obtain ⟨⟨z, w⟩, rfl⟩ := hxT
        rw [hFt]
        rcases eq_or_ne w 0 with rfl | hw
        · exact .inr ⟨_, rfl⟩
        · refine .inl ⟨τ (reciprocalTwist (-n) (P (z, w))), ⟨(hH _).2 ?_, ?_⟩,
            (h.newTube_eq hw).symm⟩
          · exact (hH (z, w)).1 hx
          · exact hτ.notMem (p := reciprocalTwist (-n) (P (z, w))) hw
      · exact .inl ⟨x, ⟨hx, (h.notMem_of_notMem_range hxT).1⟩, (hFo x hxT).symm⟩
    · rintro y (⟨x, ⟨hx, hxK⟩, rfl⟩ | ⟨z, rfl⟩)
      · by_cases hxT : x ∈ range τ
        · obtain ⟨⟨z, w⟩, rfl⟩ := hxT
          have hw : w ≠ 0 := by
            rintro rfl
            exact hxK (hτ.range_core.subset ⟨z, rfl⟩)
          refine ⟨τ (z * Circle.exp w.arg ^ (-n) * Circle.exp (θ w) ^ n, w),
            (hH _).2 ((hH (z, w)).1 hx), ?_⟩
          rw [hFt, h.gluing z w hw]
          simp [P, reciprocalTwist, mul_assoc]
        · exact ⟨x, hx, hFo x hxT⟩
      · refine ⟨τ (z * Circle.exp (θ 0) ^ n, 0), (hH _).2 h0, ?_⟩
        rw [hFt]
        simp [P, mul_assoc]
  have : CompactSpace ↥U := isCompact_iff_compactSpace.1 hU.isCompact
  let E : ↥U ≃ ↥(ψ '' (U \ K) ∪ coreCircle σ) :=
    (Equiv.Set.imageOfInjOn F U hFi).trans (Equiv.setCongr him)
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := E) (hFc.domRestrict.subtype_mk _),
    fun x q hq => ?_, fun x hx => hFψ x x.2 hx⟩
  show F x = _
  rw [hq, hFt]

end IsReciprocalGluing

end Canon

end
