/-
The sides below the tube of a knot, in the surgered manifold.
-/
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.TubeFunction
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.SurgeredSteps
import Canon.Lemmas.FurtherProofs.Refutations.OpenBook.Proofs.SideTransport

/-!
# Sides in the surgered manifold

A side of a based three-manifold which leaves the closed tube of a knot above it is a side of the
manifold after surgery on the knot: the new solid torus, like the old one, is filled by the negative
of a function with low critical points, which at the edge of the tube is the level function.

## Main results

* `RefinedNotions.DualTube.exists_side_isBelow`: the sides, and what lies above them.
-/

noncomputable section

open Set Filter Function FloerAnalysis FurtherTheory.FloerNaturality HandleCalculus Canon
open GaugeAnalysis.KnotExterior FurtherProofs.FloerNaturality FurtherProofs.ContactClass
open FurtherProofs.OpenBook (levelFn_eq_of_norm_eq isCriticalPoint_of_eventuallyEq)
open scoped Manifold ContDiff Topology

namespace RefinedNotions.DualTube

variable {X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {T : Knot.Tube K}
  (E : DualTube X X₀ T)

/-- **Sides of the surgered manifold.** If the closed tube lies above a side, for a Morse function
which falls from the edge of the tube as the level function rises, the side is one of the surgered
manifold.  What else lies above it does so there. -/
theorem exists_side_isBelow {f : X.carrier → ℝ}
    (hf : ∀ x, levelFn T x = 0 → f =ᶠ[𝓝 x] fun y => 1 - levelFn T y)
    (hw : X.basepoint ∉ T.closedTube) {U : BasedSide X} {B : Set X.carrier}
    (hB : Disjoint T.closedTube B) (hU : U.IsBelow f (T.closedTube ∪ B)) :
    ∃ U₀ : BasedSide X₀, U₀.carrier = E.toBase ⁻¹' U.carrier ∧
      U₀.IsBelow (f ∘ E.toBase) (E.toBase ⁻¹' B) := by
  classical
  obtain ⟨g, hg, hgf, ⟨Z, k, hs, hkU⟩, hdis⟩ := hU
  have hlev : ∀ y, levelFn T (E.toBase y) = levelFn E.tube y := fun y =>
    levelFn_eq_of_norm_eq fun r => E.exists_norm_eq_iff y r
  have hl := (contMDiff_levelFn E.tube).continuous
  have hcore : ∀ y, 0 ≤ levelFn E.tube y → y ∉ range (E.knot 0) := by
    rintro _ h ⟨t, rfl⟩
    rw [← E.tube.core 0 t, levelFn_apply, profile_of_le (by simp)] at h
    norm_num at h
  have hdiff := fun y (hy : 0 ≤ levelFn E.tube y) => E.isLocalDiffeomorphAt_toBase (hcore y hy)
  -- a cut which is one near the closed tube
  have hkT : ∀ x ∈ T.closedTube, 0 < k x := fun x hx => by
    have h1 := hdis x (.inl hx) fun h => hw (h ▸ hx)
    rw [← hkU, ← mem_compl_iff, compl_closure_of_isSplitting hs] at h1
    exact neg_lt_zero.1 h1
  obtain ⟨χ, hχ0, hχ1, hχI⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 3) (n := ⊤)
    (isClosed_le hs.cut.contMDiff.continuous continuous_const) T.isCompact_closedTube.isClosed
    (disjoint_left.2 fun x (hx : k x ≤ 0) hxT => (hkT x hxT).not_ge hx)
  let k₁ : X.carrier → ℝ := fun x => χ x + (1 - χ x) * k x
  have hk₁ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k₁ :=
    χ.contMDiff.add ((contMDiff_const.sub χ.contMDiff).mul hs.cut.contMDiff)
  have hnear : ∀ x, k x ≤ 0 → k₁ =ᶠ[𝓝 x] k := fun x hx => by
    filter_upwards [eventually_nhdsSet_iff_forall.1 hχ0 x hx] with z hz
    simp [k₁, hz]
  have hpos : ∀ x, 0 < k x → 0 < k₁ x := fun x hx => by
    rcases (hχI x).2.lt_or_eq with h | h
    · exact add_pos_of_nonneg_of_pos (hχI x).1 (mul_pos (sub_pos.2 h) hx)
    · simp [k₁, h]
  have hk₁T : ∀ x ∈ T.closedTube, k₁ x = 1 := fun x hx => by
    simp [k₁, (eventually_nhdsSet_iff_forall.1 hχ1 x hx).self_of_nhds]
  have hneg : ∀ x, k₁ x < 0 ↔ k x < 0 := fun x => by
    rcases lt_or_ge 0 (k x) with h | h
    · exact iff_of_false (hpos x h).not_gt h.not_gt
    · rw [(hnear x h).self_of_nhds]
  have hk₀ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => k₁ (E.toBase y) := fun y => by
    rcases lt_or_ge (levelFn E.tube y) 0 with h | h
    · refine contMDiffAt_const.congr_of_eventuallyEq (f := fun _ => (1 : ℝ)) ?_
      filter_upwards [hl.continuousAt.eventually (gt_mem_nhds h)] with z hz
      exact hk₁T _ ((mem_closedTube_iff_levelFn _).2 ((hlev z).trans_le hz.le))
    · exact (hk₁ _).comp y (hdiff y h).contMDiffAt
  -- the negative of the Morse function, filled in by the function of the new tube
  obtain ⟨q, hq, hq0, hqT⟩ := exists_tubeFunction E.tube
  let G : X₀.carrier → ℝ := fun y => if levelFn E.tube y ≤ 0 then q y else -g (E.toBase y)
  have hin : ∀ y, levelFn E.tube y ≤ 0 → G =ᶠ[𝓝 y] q := fun y hy => by
    rcases hy.lt_or_eq with hy | hy
    · filter_upwards [hl.continuousAt.eventually (gt_mem_nhds hy)] with z hz using if_pos hz.le
    · have h1 : levelFn T (E.toBase y) = 0 := (hlev y).trans hy
      have h2 := (hgf _ (.inl ((mem_closedTube_iff_levelFn _).2 h1.le))).trans (hf _ h1)
      filter_upwards [hq0 y hy, (hdiff y hy.ge).contMDiffAt.continuousAt.eventually h2] with z h3 h4
      simp only [G]
      split_ifs
      · rfl
      · rw [h3, h4, hlev]
        ring
  have hout : ∀ y, 0 < levelFn E.tube y → (fun x => -g x) ∘ E.toBase =ᶠ[𝓝 y] G := fun y hy => by
    filter_upwards [hl.continuousAt.eventually (lt_mem_nhds hy)] with z hz
    exact (if_neg hz.not_ge).symm
  have hGs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G := fun y => by
    rcases le_or_gt (levelFn E.tube y) 0 with hy | hy
    · exact (hq y).congr_of_eventuallyEq (hin y hy)
    · exact ((hg.neg.1 _).comp y (hdiff y hy.le).contMDiffAt).congr_of_eventuallyEq (hout y hy).symm
  have hG : IsMorseFunction (𝓡 3) G := ⟨hGs, fun y hy => by
    rcases le_or_gt (levelFn E.tube y) 0 with h | h
    · exact ((hqT y h).2 ((isCriticalPoint_iff_of_eventuallyEq (hin y h)).1
        hy)).1.congr_of_eventuallyEq (hin y h)
    · exact ((hg.neg.2 _ ((isCriticalPoint_of_eventuallyEq (hdiff y h.le) hGs (hout y h)).1.2
        hy)).comp_isLocalDiffeomorphAt (hdiff y h.le)).congr_of_eventuallyEq (hout y h).symm⟩
  have hzero : ∀ y, k₁ (E.toBase y) ≤ 0 → k (E.toBase y) ≤ 0 ∧ 0 < levelFn E.tube y := fun y hy =>
    ⟨not_lt.1 fun h => (hpos _ h).not_ge hy, not_le.1 fun h => by
      rw [hk₁T _ ((mem_closedTube_iff_levelFn _).2 ((hlev y).trans_le h))] at hy
      norm_num at hy⟩
  have hset : {y | k₁ (E.toBase y) < 0} = E.toBase ⁻¹' U.carrier := by
    rw [← hkU]
    exact Set.ext fun y => hneg _
  have hsplit : IsSplittingSet (fun y => -G y) (E.toBase ⁻¹' U.carrier) := by
    refine hset ▸ isSplittingSet_of_forall hG.neg hk₀ (fun y hy => ?_) fun p hp => ?_
    · obtain ⟨h1, h2⟩ := hzero y hy.le
      obtain ⟨w, hwg, hwk⟩ := HandleCalculus.IsSplitting.exists_rise hs
        ((hnear _ h1).self_of_nhds.symm.trans hy)
      have hd := hdiff y h2.le
      let e := hd.mfderivToContinuousLinearEquiv (by simp)
      have he : mfderiv (𝓡 3) (𝓡 3) E.toBase y (e.symm w) = w :=
        (DFunLike.congr_fun (IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe hd (by simp))
          (e.symm w)).symm.trans (e.apply_symm_apply w)
      have key : ∀ {u : X.carrier → ℝ} {v : X₀.carrier → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u →
          v =ᶠ[𝓝 y] u ∘ E.toBase → differential (𝓡 3) 𝓘(ℝ, ℝ) v y (e.symm w) =
            differential (𝓡 3) 𝓘(ℝ, ℝ) u (E.toBase y) w := fun {u v} hu hv => by
        rw [show differential (𝓡 3) 𝓘(ℝ, ℝ) v y = differential (𝓡 3) 𝓘(ℝ, ℝ) (u ∘ E.toBase) y from
          hv.mfderiv_eq]
        show mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (u ∘ E.toBase) y _ = _
        rw [mfderiv_comp y (hu.mdifferentiableAt (by simp)) (hd.mdifferentiableAt (by simp))]
        exact congrArg _ he
      refine ⟨e.symm w, hwg.trans_eq (key hg.1 ?_).symm,
        hwk.trans_eq (key hs.cut.contMDiff ?_).symm⟩
      · filter_upwards [hout y h2] with z hz
        rw [← hz]
        exact neg_neg _
      · exact hd.contMDiffAt.continuousAt.eventually (hnear _ h1)
    · have hp' := isCriticalPoint_neg_iff.1 hp
      rw [isLowCritical_neg_iff hG hp']
      rcases le_or_gt (levelFn E.tube p) 0 with h | h
      · refine iff_of_false (fun hlt => (hzero p hlt.le).2.not_ge h) (not_not.2 ?_)
        exact (isLowCritical_iff_of_eventuallyEq (hin p h)).2
          ((hqT p h).2 ((isCriticalPoint_iff_of_eventuallyEq (hin p h)).1 hp')).2
      · obtain ⟨h1, -, h3⟩ := isCriticalPoint_of_eventuallyEq (hdiff p h.le) hGs (hout p h)
        have h4 := isCriticalPoint_neg_iff.1 (h1.2 hp')
        rw [← h3, isLowCritical_neg_iff hg h4, not_not]
        exact (hneg _).trans (hs.neg_iff _ h4)
  -- near its points off the tube the set is that of the old manifold
  have hmap : ∀ y, 0 < levelFn E.tube y → map E.toBase (𝓝 y) = 𝓝 (E.toBase y) := fun y hy => by
    obtain ⟨Φ, hΦ, he⟩ := hdiff y hy.le
    rw [map_congr (he.eventuallyEq_of_mem (Φ.open_source.mem_nhds hΦ)), he hΦ]
    exact Φ.toOpenPartialHomeomorph.map_nhds_eq hΦ
  have hcl : ∀ y, 0 < levelFn E.tube y → ∀ s : Set X.carrier,
      y ∈ closure (E.toBase ⁻¹' s) ↔ E.toBase y ∈ closure s := fun y hy s => by
    rw [mem_closure_iff_frequently, mem_closure_iff_frequently, ← hmap y hy, frequently_map]
    rfl
  have hoff : ∀ y, E.toBase y ∉ T.closedTube → 0 < levelFn E.tube y := fun y hy => by
    rwa [mem_closedTube_iff_levelFn, not_le, hlev] at hy
  have hw₀ := hoff X₀.basepoint (E.toBase_basepoint.symm ▸ hw)
  refine ⟨⟨E.toBase ⁻¹' U.carrier, ⟨_, hG.neg, hsplit⟩, ?_⟩, rfl, _, hG.neg, fun y hy => ?_, hsplit,
    fun y hy hyw => ?_⟩
  · rw [frontier_eq_closure_inter_closure, ← preimage_compl]
    have h := U.mem_frontier
    rw [frontier_eq_closure_inter_closure, ← E.toBase_basepoint] at h
    exact ⟨(hcl _ hw₀ _).2 h.1, (hcl _ hw₀ _).2 h.2⟩
  · have h := hoff y fun h => disjoint_left.1 hB h hy
    filter_upwards [hout y h, (hdiff y h.le).contMDiffAt.continuousAt.eventually
      (hgf _ (.inr hy))] with z hz hz'
    rw [← hz]
    exact (neg_neg _).trans hz'
  · rw [hcl y (hoff y fun h => disjoint_left.1 hB h hy)]
    exact hdis _ (.inr hy) fun h => hyw (E.toBase.injective (h.trans E.toBase_basepoint.symm))

/-- **Sides of the surgered manifold**: the case of the tube alone. -/
theorem exists_side {f : X.carrier → ℝ}
    (hf : ∀ x, levelFn T x = 0 → f =ᶠ[𝓝 x] fun y => 1 - levelFn T y)
    (hw : X.basepoint ∉ T.closedTube) {U : BasedSide X} (hU : U.IsBelow f T.closedTube) :
    ∃ U₀ : BasedSide X₀, U₀.carrier = E.toBase ⁻¹' U.carrier := by
  obtain ⟨U₀, h, -⟩ := exists_side_isBelow E hf hw (disjoint_empty _)
    ((union_empty T.closedTube).symm ▸ hU)
  exact ⟨U₀, h⟩

end RefinedNotions.DualTube

end
