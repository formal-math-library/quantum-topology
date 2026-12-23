/-
Lemmas only: no positive disc leaves the least generator of a frame with an angle.
-/
import Canon.Lemmas.FloerAnalysis.SURG.WindingIdentity
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.FrameAngle

/-!
# Discs from the least generator

The least generator of the cores of a frame with an angle has the largest number of points in the
lower half of the circle.  A disc that leaves it and misses the basepoint above the meridian covers
the one below it minus the difference of these numbers times.  So a disc with a positive domain
comes back to the least generator.

## Main results

* `RefinedNotions.OpenBookClass.eq_mk_of_forall_mem_points`: a generator with all points of another.
* `RefinedNotions.OpenBookClass.eq_of_core_disc`: discs from the least generator.
-/

open Set HeegaardFloer FloerAnalysis FurtherProofs.ContactClass
open FloerAnalysis.Surgery FloerAnalysis.Surgery.WindingFrame

noncomputable section

namespace RefinedNotions.OpenBookClass

variable {S : Type*} [TopologicalSpace S]

/-- A point of the torus of disjoint circles that contains one point on each of them consists of
these points. -/
theorem eq_mk_of_forall_mem_points {d : ℕ} {γ : Fin d → Circle → S}
    (hγ : Pairwise fun i j => Disjoint (range (γ i)) (range (γ j))) {x : SymmetricProductSpace S d}
    (hx : x ∈ torus (range ∘ γ)) {c : Fin d → Circle}
    (h : ∀ j, γ j (c j) ∈ SymmetricProductSpace.points x) :
    x = SymmetricProductSpace.mk fun j => γ j (c j) := by
  obtain ⟨q, hq, rfl⟩ := hx
  refine congrArg _ (funext fun j => ?_)
  obtain ⟨k, hk⟩ := SymmetricProductSpace.mem_points_mk.1 (h j)
  rcases eq_or_ne k j with rfl | hkj
  · exact hk
  · exact (disjoint_left.1 (hγ hkj) (hk ▸ hq k) (mem_range_self _)).elim

variable [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ} {F : WindingFrame S d} {i₀ : Fin d}
  {A : C(S, Circle)} {c : Fin d → Circle}

/-- **A positive disc from the least generator** that misses a point above the meridian ends where
it began. -/
theorem eq_of_core_disc (hA : IsFrameAngle F i₀ A) (hc : IsLeastTuple F A c)
    {y : SymmetricProductSpace S d} (hy : y ∈ torus (range ∘ F.lower) ∩ torus (range ∘ F.core))
    {ψ : WhitneyClass (torus (range ∘ F.lower)) (torus (range ∘ F.core))
      (SymmetricProductSpace.mk fun j => F.core j (c j)) y} {g : S → ℤ}
    (hg : IsDomain (range ∘ F.lower) (range ∘ F.core) ψ g)
    (hpos : ∀ p ∈ offCurves (range ∘ F.lower) (range ∘ F.core), 0 ≤ g p) {t : ℝ}
    (ht : t ∈ Ioo 0 1) (hz : g (F.band F.μ (F.s₀, t)) = 0) :
    y = SymmetricProductSpace.mk fun j => F.core j (c j) := by
  have : Nonempty S := ⟨F.wPoint⟩
  -- the values at the basepoints of the frame
  have hoff : ∀ s : ℝ, |s| < 1 → s ≠ 0 →
      F.band F.μ (F.s₀, s) ∈ offCurves (range ∘ F.lower) (range ∘ F.core) := fun s hs h0 h =>
    h.elim (F.notMem_lower hs) (F.notMem_core hs h0)
  have hseg : (fun s : ℝ => F.band F.μ (F.s₀, s)) '' Ioo 0 1 ⊆
      connectedComponentIn (offCurves (range ∘ F.lower) (range ∘ F.core))
        (F.band F.μ (F.s₀, t)) :=
    (isPreconnected_Ioo.image _ ((F.isBand F.μ).contMDiff.continuous.comp
      (Continuous.prodMk_right F.s₀)).continuousOn).subset_connectedComponentIn ⟨t, ht, rfl⟩
      (image_subset_iff.2 fun s hs => hoff s (abs_lt.2 ⟨by linarith [hs.1], hs.2⟩) hs.1.ne')
  have hgz : g F.zPoint = 0 := (hg.eq_of_mem_connectedComponentIn
    F.isCurveFamily_lower.isClosed_range F.isCurveFamily_core.isClosed_range
    (hoff t (abs_lt.2 ⟨by linarith [ht.1], ht.2⟩) ht.1.ne')
    (hseg ⟨1 / 4, by norm_num, rfl⟩)).trans hz
  have hgw : 0 ≤ g F.wPoint := hpos _ (hoff _ (by norm_num [abs_of_pos]) (by norm_num))
  -- the turns of the generators
  obtain ⟨Hb, H, hW⟩ := F.isWindingData
  obtain ⟨M, hM⟩ := exists_bandLifts hW
  obtain ⟨Hw, hHw⟩ := exists_woundLifts hM 1
  have h := sub_eq_of_core_disc hW
    ⟨mk_mem_torus_iff.2 hc.isCrossingTuple, mk_mem_torus F.core c⟩ hy hg
  rw [coreGrading, coreGrading, torusParam_mk F.isCurveFamily_core, hgz] at h
  have hσ : IsCrossingTuple (range ∘ F.lower) F.core (torusParam F.core y) :=
    mk_mem_torus_iff.1 (by rw [mk_torusParam hy.2]; exact hy.1)
  obtain ⟨m, hm, -⟩ := hA.exists_forall_label_eq hM hHw
  have h1 : baseTurns F.s₀ F.μ Hb c ≤ baseTurns F.s₀ F.μ Hb (torusParam F.core y) := by
    rw [hm _ hσ, hm _ hc.isCrossingTuple]
    have := Finset.card_le_card (s := Finset.univ.filter fun j =>
      j ≠ F.μ ∧ (A (F.core j (torusParam F.core y j)) : ℂ).im < 0) (t := Finset.univ.filter fun j =>
      j ≠ F.μ ∧ (A (F.core j (c j)) : ℂ).im < 0) fun j hj => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact ⟨hj.1, hc.im_neg j hj.1⟩
    omega
  conv_lhs => rw [← mk_torusParam hy.2, (hA.eq_of_label_eq hM hHw hc).1 _ hσ (by omega)]

end RefinedNotions.OpenBookClass

end
