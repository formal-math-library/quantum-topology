/-
The holomorphic discs with the domain of a lens.
-/
import Canon.Lemmas.FloerAnalysis.HS.PairData
import Canon.Lemmas.FloerAnalysis.HS.TriangleProduct
import Canon.Lemmas.FloerAnalysis.SURG.DiagTriangle
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.ConfinedBands
import Canon.Lemmas.RefinedNotions.OpenBookClass.LensDisc
import Canon.Lemmas.RefinedNotions.OpenBookClass.LiftWinding

/-!
# The discs of a lens

A holomorphic disc between the tori of the lower circles and of the wound family that misses what
the lens of a radius misses keeps all its points but one at rest.  The other one moves in the band
of the meridian, with the right half of the boundary on a radius and the left one on the wound
longitude, so along a lens disc.

## Main result

* `RefinedNotions.OpenBookClass.exists_isLensDisc`: every disc of the lens is a lens disc.
-/

open Set Metric Function Filter
open FloerAnalysis FloerAnalysis.Isotopy FloerAnalysis.Surgery HeegaardFloer Manifold3
open SymmetricProductSpace
open scoped Manifold Topology ContDiff Real

noncomputable section

namespace RefinedNotions.OpenBookClass

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {d : ℕ} (F : WindingFrame S d) {n : ℕ} {v : ℝ}

omit [RiemannSurface S] in
/-- The part of a band between two heights is compact. -/
theorem isCompact_band (j : Fin d) (f r : ℝ) :
    IsCompact (F.band j '' {p | p.2 ∈ Icc f r}) := by
  have e : F.band j '' {p | p.2 ∈ Icc f r} = F.band j '' (Icc 0 (2 * π) ×ˢ Icc f r) := by
    refine Subset.antisymm ?_ (image_mono fun p hp => hp.2)
    rintro _ ⟨⟨s, t⟩, ht, rfl⟩
    refine ⟨(toIcoMod Real.two_pi_pos 0 s, t), ⟨?_, ht⟩, ?_⟩
    · have := toIcoMod_mem_Ico Real.two_pi_pos 0 s
      rw [zero_add] at this
      exact Ico_subset_Icc_self this
    · rw [← (F.isBand j).periodic_int (toIcoDiv Real.two_pi_pos 0 s), ← zsmul_eq_mul,
        toIcoMod_add_toIcoDiv_zsmul]
  rw [e]
  exact (isCompact_Icc.prod isCompact_Icc).image (F.isBand j).contMDiff.continuous

/-- **Every disc of the lens is a lens disc.**  A holomorphic disc between the tori of the lower
circles and of the wound family that is not constant and misses what the lens misses moves one
point along a lens disc. -/
theorem exists_isLensDisc [Nonempty S] (hv : v ∈ Ioo (0 : ℝ) n) {x y : SymmetricProductSpace S d}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hW : IsWhitneyDisk (torus (range ∘ F.lower)) (torus (range ∘ F.wound (bumpShift n))) x y u)
    (hu : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) StandardDisk.smulI u) (hne : ∃ z z', u z ≠ u z')
    (havoid : ∀ p ∉ circleSet F.lower ∪ circleSet (F.wound (bumpShift n)),
      lensMultiplicity F n (F.s₀ - 2 * π * v) p = 0 → ∀ z, p ∉ points (u z)) :
    ∃ (σ : Fin d → Circle) (k : ℕ) (w : ℂ → ℝ × ℝ),
      IsCrossingTuple (range ∘ F.lower) F.core σ ∧ k < n ∧
      IsLensDisc F n (F.turnsAt (σ F.μ) k) w ∧ ∀ z, u z = SymmetricProductSpace.mk
        (update (fun j => F.wound (bumpShift n) j (σ j)) F.μ (F.band F.μ (w z))) := by
  classical
  set c := F.wound (bumpShift n) with hc
  have hcI : (-Complex.I) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 (by simp)
  -- the first generator
  obtain ⟨p₀, hp₀, hx⟩ := hW.2.2.2 ⟨-Complex.I, hcI⟩ (by simp) (by simp)
  choose τ hτ using hp₀
  obtain rfl : (fun j => c j (τ j)) = p₀ := funext hτ
  have hτl : IsCrossingTuple (range ∘ F.lower) c τ :=
    mk_mem_torus_iff.1 (hx ▸ hW.2.2.1 ⟨-Complex.I, hcI⟩ (by simp) (by simp))
  -- the disc is in the annulus of the lens but for points that rest
  set f := fallHeight n v
  set r := returnHeight n v
  have hf := (fallHeight_spec hv).1
  have hr := (returnHeight_spec hv).1
  set A : Set S := F.band F.μ '' {p | p.2 ∈ Icc f r}
  have hA1 : ∀ p : ℝ × ℝ, p.2 ∈ Icc f r → |p.2| < 1 := fun p hp =>
    abs_lt.2 ⟨by linarith [hp.1, hf.1], by linarith [hp.2, hr.2]⟩
  set K : Fin d → Set S := fun j => insert (c j (τ j)) (if j = F.μ then A else ∅)
  have hKc : ∀ j, IsCompact (K j) := fun j => by
    refine IsCompact.insert ?_ _
    split_ifs
    exacts [isCompact_band F F.μ f r, isCompact_empty]
  have hKne : ∀ j, j ≠ F.μ → K j = {c j (τ j)} := fun j hj => by simp [K, hj]
  have hKμ : K F.μ = insert (c F.μ (τ F.μ)) A := by simp [K]
  have hcA : ∀ j, j ≠ F.μ → ∀ t, c j t ∉ A := by
    rintro j hj t ⟨q, hq, h⟩
    obtain ⟨s, rfl⟩ := Circle.exp_surjective t
    rw [hc, F.wound_exp _ hj] at h
    exact hj (F.band_disjoint F.μ j _ _ (hA1 q hq)
      ((translateHeight_spec.2.2 s).trans_lt (by norm_num)) h).symm
  have hcf := F.isCurveFamily_wound (isShift_bumpShift n)
  have hdisj : Pairwise (Disjoint on K) := by
    have hK : ∀ j, ∀ p ∈ K j, p = c j (τ j) ∨ j = F.μ ∧ p ∈ A := fun j p hp => by
      refine hp.imp_right fun h => ?_
      split_ifs at h with hj
      exacts [⟨hj, h⟩, h.elim]
    intro i j hij
    refine disjoint_left.2 fun p hi hj => ?_
    rcases hK i p hi with rfl | ⟨rfl, hiA⟩ <;> rcases hK j _ hj with h | ⟨rfl, hjA⟩
    · exact disjoint_left.1 (hcf.disjoint hij) ⟨τ i, rfl⟩ ⟨τ j, h.symm⟩
    · exact hcA i hij _ hjA
    · exact hcA j hij.symm _ (h ▸ hiA)
    · exact hij rfl
  have hD : (⋃ j, K j)ᶜ ⊆ closure {p | p ∉ circleSet F.lower ∪ circleSet c ∧
      lensMultiplicity F n (F.s₀ - 2 * π * v) p = 0} := by
    have hdense : Dense (circleSet F.lower ∪ circleSet c)ᶜ := by
      rw [compl_union]
      exact (dense_compl_iUnion_range F.isCurveFamily_lower).inter_of_isOpen_left
        (dense_compl_iUnion_range hcf) (isClosed_iUnion_of_finite fun a =>
          (isCompact_range (F.isCurveFamily_lower.continuous a)).isClosed).isOpen_compl
    refine (hdense.open_subset_closure_inter (isClosed_iUnion_of_finite fun j =>
      (hKc j).isClosed).isOpen_compl).trans (closure_mono fun p hp => ⟨hp.2, ?_⟩)
    rw [lensMultiplicity, Nat.cast_eq_zero]
    convert ncard_empty (ℝ × ℝ)
    refine eq_empty_of_forall_notMem fun q hq => hp.1 (mem_iUnion.2 ⟨F.μ, ?_⟩)
    rw [hKμ, ← hq.2]
    exact Or.inr ⟨q, Ioo_subset_Icc_self ((mem_lensRegion_iff hv).1 hq.1).1, rfl⟩
  obtain ⟨g, hgc, hgK, hgd, hgu, hgp⟩ := exists_components_of_avoids hKc hdisj hu
    (fun j => mem_insert _ _) hcI (fun z hz => by
      rw [hx]
      exact congrArg u (Subtype.ext hz)) hD fun z _ p hp => havoid p hp.1 hp.2 z
  have hrest : ∀ j, j ≠ F.μ → ∀ z ∈ closedBall (0 : ℂ) 1, g j z = c j (τ j) := fun j hj z hz => by
    have := hgK j hz
    rwa [hKne j hj] at this
  have hstart : g F.μ (-Complex.I) = c F.μ (τ F.μ) :=
    hgp ⟨_, hcI⟩ _ (fun j => mem_insert _ _) hx.symm F.μ
  obtain ⟨z₁, z₂, hne'⟩ : ∃ z z' : closedBall (0 : ℂ) 1, g F.μ z ≠ g F.μ z' := by
    obtain ⟨z, z', h⟩ := hne
    refine ⟨z, z', fun he => h ?_⟩
    rw [hgu, hgu]
    refine congrArg _ (funext fun j => ?_)
    rcases eq_or_ne j F.μ with rfl | hj
    exacts [he, (hrest j hj z z.2).trans (hrest j hj z' z'.2).symm]
  -- the moving point is in the annulus
  have hpA : c F.μ (τ F.μ) ∈ A := by
    by_contra hpA
    rcases isPreconnected_iff_subset_of_disjoint_closed.1
      ((convex_closedBall (0 : ℂ) 1).isPreconnected.image _ (hgc F.μ)) {c F.μ (τ F.μ)} A
      isClosed_singleton (isCompact_band F F.μ f r).isClosed
      (image_subset_iff.2 fun z hz => hKμ.subset (hgK F.μ hz))
      (by rw [singleton_inter_eq_empty.2 hpA, inter_empty]) with h | h
    · exact hne' ((h (mem_image_of_mem _ z₁.2)).trans (h (mem_image_of_mem _ z₂.2)).symm)
    · exact hpA (hstart ▸ h (mem_image_of_mem _ hcI))
  have hmem : MapsTo (g F.μ) (closedBall 0 1) A := fun z hz => by
    have := hgK F.μ hz
    rwa [hKμ, insert_eq_of_mem hpA] at this
  -- the crossing is on the wound part of the longitude
  obtain ⟨σ, k, ⟨e, he⟩, hk, hτσ⟩ : ∃ σ k, IsCrossingTuple (range ∘ F.lower) F.core σ ∧ k < n ∧
      (τ = F.fallTuple n σ k ∨ τ = F.returnTuple n σ k) := by
    refine (F.isCrossingTuple_wound_iff.1 hτl).resolve_right fun ⟨p, hp⟩ => ?_
    have h1 := hp F.μ
    rw [WindingFrame.longFamily, update_self] at h1
    obtain ⟨q, hq, hqc⟩ := hpA
    rcases F.wound_cases (isShift_bumpShift n) F.μ (τ F.μ) with
      ⟨h, -⟩ | ⟨-, t, ht, hτ, -⟩ | ⟨-, hne, hw⟩
    · exact h rfl
    · rw [hτ, F.isRadius.apply_exp t ht] at h1
      exact F.level_ne _ (((F.isRadial F.μ).mem_iff _ _ ht).1 h1) 0 (by simp)
    · exact hne q.2 (hA1 q hq) (F.eq_of_long_eq (hA1 q hq) (hw.symm.trans hqc.symm)).1
  set v' := F.turnsAt (σ F.μ) k with hv'def
  have hv' : v' ∈ Ioo (0 : ℝ) n := F.turnsAt_mem_Ioo (he F.μ) hk
  obtain ⟨hf1, hf2⟩ := fallHeight_spec hv'
  obtain ⟨hr1, hr2⟩ := returnHeight_spec hv'
  obtain ⟨t, ht, htv, hτt⟩ : ∃ t : ℝ, |t| < 1 ∧ bumpTurns n t = v' ∧
      τ = update σ F.μ (Circle.exp t) := by
    rcases hτσ with h | h
    · exact ⟨_, abs_lt.2 ⟨by linarith [hf1.1], by linarith [hf1.2]⟩, hf2, h⟩
    · exact ⟨_, abs_lt.2 ⟨by linarith [hr1.1], by linarith [hr1.2]⟩, hr2, h⟩
  set L := F.s₀ - 2 * π * v'
  have hL : ∀ s, F.s₀ + bumpShift n s = L ↔ bumpTurns n s = v' := fun s => by
    rw [bumpShift, ← sub_eq_add_neg, sub_right_inj, mul_right_inj' Real.two_pi_pos.ne']
  have hL' : ∀ s, F.s₀ + bumpShift n s < L ↔ v' < bumpTurns n s := fun s => by
    rw [bumpShift, ← sub_eq_add_neg, sub_lt_sub_iff_left, mul_lt_mul_iff_right₀ Real.two_pi_pos]
  -- the lift of the moving point
  obtain ⟨w, hwc, hws, hwg, hw0⟩ := (F.isBand F.μ).exists_discLift (hgc F.μ)
    (hmem.mono_right (image_mono fun p hp => mem_bandStrip.2 (hA1 p hp))) hcI (p₀ := (L, t))
    (mem_bandStrip.2 ht) (by
      rw [hstart, hτt, update_self, hc, F.wound_self_exp _ ht, (hL t).2 htv])
  have hpt : ∀ z (hz : z ∈ closedBall (0 : ℂ) 1), F.band F.μ (w z) ∈ points (u ⟨z, hz⟩) :=
    fun z hz => by
      rw [hgu, hwg z hz]
      exact mem_points_mk.2 ⟨F.μ, rfl⟩
  have hsr : {z : ℂ | ‖z‖ = 1 ∧ 0 ≤ z.re} ⊆ closedBall (0 : ℂ) 1 := fun z h =>
    mem_closedBall_zero_iff.2 h.1.le
  have hsl : {z : ℂ | ‖z‖ = 1 ∧ z.re ≤ 0} ⊆ closedBall (0 : ℂ) 1 := fun z h =>
    mem_closedBall_zero_iff.2 h.1.le
  have hbc := (isShift_bumpShift n).contDiff.continuous.const_add F.s₀
  have hwr : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → (w z).1 = L := fun z hz hre => by
    rw [F.fst_eq_of_lower F.μ isPreconnected_rightArc (hwc.mono hsr) (hws.mono_left hsr)
      (fun z h => mem_circleSet_of_mem_torus (hW.2.2.1 ⟨z, hsr h⟩ h.1 h.2) (hpt z (hsr h)))
      (x := z) (y := -Complex.I) ⟨hz, hre⟩ ⟨by simp, by simp⟩, hw0]
  have hwl : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → (w z).1 = F.s₀ + bumpShift n (w z).2 :=
    fun z hz hre => by
      have h := eq_of_mem_countable isPreconnected_leftArc
        (f := fun z => (w z).1 - (F.s₀ + bumpShift n (w z).2))
        (C := range fun k : ℤ => (k : ℝ) * (2 * π)) ?_ (countable_range _) (fun z h => ?_)
        (x := z) (y := -Complex.I) ⟨hz, hre⟩ ⟨by simp, by simp⟩
      · simpa [hw0, (hL t).2 htv, sub_eq_zero] using h
      · exact (continuous_fst.comp_continuousOn (hwc.mono hsl)).sub
          (hbc.comp_continuousOn (continuous_snd.comp_continuousOn (hwc.mono hsl)))
      · obtain ⟨m, hm⟩ := (F.band_mem_wound_iff (isShift_bumpShift n)
          (mem_bandStrip.1 (hws (hsl h)))).1 (mem_circleSet_of_mem_torus
            (hW.2.2.2 ⟨z, hsl h⟩ h.1 h.2) (hpt z (hsl h)))
        exact ⟨m, by simp [hm]⟩
  have hwd : ∀ z ∈ ball (0 : ℂ) 1, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (F.band F.μ ∘ w) z :=
    fun z hz => (hgd F.μ z hz).congr_of_eventuallyEq
      (mem_of_superset (closedBall_mem_nhds_of_mem hz) hwg)
  obtain ⟨h1, h2, h3⟩ := mapsTo_lens (F.isBand F.μ) (F.band_pos F.μ)
    hbc (hf1.2.trans hr1.1)
    (fun s => (hL' s).trans (lt_bumpTurns_iff hv')) (fun s => (hL s).trans (bumpTurns_eq_iff hv'))
    hwc hws hwd hwr hwl ((F.isBand F.μ).isOpen_image_lift hwc hws hwd z₁.2 z₂.2
      (by rwa [hwg z₁ z₁.2, hwg z₂ z₂.2]))
  refine ⟨σ, k, w, ⟨e, he⟩, hk, ⟨hwc, hwd, fun z hz => ⟨mem_bandStrip.1
    (hws (ball_subset_closedBall hz)), h1 hz⟩, fun z hz => hwr z (mem_sphere_zero_iff_norm.1 hz),
    fun z hz => hwl z (mem_sphere_zero_iff_norm.1 hz), h2, h3⟩, fun z => ?_⟩
  rw [hgu]
  refine congrArg _ (funext fun j => ?_)
  rcases eq_or_ne j F.μ with rfl | hj
  · rw [update_self, hwg z z.2]
  · rw [update_of_ne hj, hrest j hj z z.2, hτt, update_of_ne hj]

end RefinedNotions.OpenBookClass

end
