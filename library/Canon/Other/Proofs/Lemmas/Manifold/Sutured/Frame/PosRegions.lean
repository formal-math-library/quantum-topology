import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.NullOffBands
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.FreeDisc

/-!
# Regions beside positive discs

A region that comes near one point of a disc comes near all of it, and at each point two sides
meet the disc, so the regions beside positive discs are at most twice as many as these discs. When
the positive discs of a second frame are parts of those, one at least of each, and its regions are
parts of the regions, as for a child, then each region beside a positive disc has such a part. If
there are no more parts, the parts serve as main parts, so the class dies off the discs of index
zero.

## Main results

* `Canon.Sutured.Frame.ncard_posRegions_le`
* `Canon.Sutured.Frame.ncard_posRegions_le_of_parts`
* `Canon.Sutured.Frame.isNullOffBands_of_parts`
-/

noncomputable section

open Set Metric Filter Topology Function
open scoped Manifold ContDiff

namespace Canon.Sutured.Frame

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {O : Set N} {P P' : Piece N} (F : Frame O P) {φ : N → ℂ}

variable [IsManifold (𝓡 3) ∞ N]

/-- Near a point of a disc the regions are two preconnected sides that come near each point of the
disc there. -/
private theorem exists_sides {z : N} (hz : z ∈ discSet P F.core F.disc) {U : Set N}
    (hU : U ∈ 𝓝 z) :
    ∃ W A B : Set N, IsOpen W ∧ z ∈ W ∧ W ⊆ U ∧ IsPreconnected A ∧ IsPreconnected B ∧
      A ⊆ F.regionSet ∧ B ⊆ F.regionSet ∧ W ∩ F.regionSet ⊆ A ∪ B ∧
      ∀ z' ∈ W ∩ discSet P F.core F.disc, z' ∈ closure A ∧ z' ∈ closure B := by
  have hre : {y | 0 < (F.disc y).re} ∈ 𝓝 z :=
    (isOpen_lt continuous_const (Complex.continuous_re.comp F.contMDiff.continuous)).mem_nhds
      (by simp [show F.disc z = 1 from hz.2])
  obtain ⟨W, hW, hzW, hWU, -, hside⟩ := F.exists_disc_box hz (inter_mem hU hre)
  obtain ⟨-, A, -, hA, hAe, -, -, -, hAcl⟩ := hside 1 one_ne_zero
  obtain ⟨-, B, -, hB, hBe, -, -, -, hBcl⟩ := hside (-1) (by norm_num)
  refine ⟨W, A, B, hW, hzW, fun y hy => (hWU hy).1, hA, hB, ?_, ?_, ?_,
    fun z' hz' => ⟨hAcl z' hz', hBcl z' hz'⟩⟩
  · rw [hAe]
    rintro y ⟨-, h0, hk, ht⟩
    exact ⟨h0, hk, fun h => by simp [h] at ht⟩
  · rw [hBe]
    rintro y ⟨-, h0, hk, ht⟩
    exact ⟨h0, hk, fun h => by simp [h] at ht⟩
  · rintro y ⟨hyW, hy⟩
    rcases lt_trichotomy 0 (F.disc y).im with h | h | h
    · exact .inl (hAe ▸ ⟨hyW, hy.1, hy.2.1, by linarith⟩)
    · refine absurd ?_ hy.2.2
      have hre' : 0 < (F.disc y).re := (hWU hyW).2
      have h1 : (F.disc y).re * (F.disc y).re + (F.disc y).im * (F.disc y).im = 1 := by
        rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq,
          F.norm_eq_one y (F.regionSet_subset hy).1, one_pow]
      refine Complex.ext ?_ (by simpa using h.symm)
      rw [← h] at h1
      rw [Complex.one_re]
      nlinarith
    · exact .inr (hBe ▸ ⟨hyW, hy.1, hy.2.1, by linarith⟩)

omit [IsManifold (𝓡 3) ∞ N] in
/-- A preconnected part of the region set lies in the region of each of its points. -/
private theorem subset_region {A : Set N} (hA : IsPreconnected A) (hAs : A ⊆ F.regionSet) {y : N}
    (hy : y ∈ A) : A ⊆ connectedComponentIn F.regionSet y :=
  hA.subset_connectedComponentIn hy hAs

/-- A region that comes near a point of a disc comes near all of the disc. -/
theorem subset_closure_region {R D : Set N} (hR : R ∈ F.regions) (hD : D ∈ F.discs)
    (hne : (closure R ∩ D).Nonempty) : D ⊆ closure R := by
  obtain ⟨x, -, rfl⟩ := F.regions_eq ▸ hR
  intro y hy
  by_contra hyR
  choose! W A B hW hzW _ hA hB hAs hBs hcov hcl using fun z (hz : z ∈ discSet P F.core F.disc) =>
    F.exists_sides hz (U := univ) univ_mem
  -- near a point of the disc in the closure the whole disc is in the closure
  have hnear : ∀ z ∈ D ∩ closure (connectedComponentIn F.regionSet x), ∀ z' ∈ W z ∩ D,
      z' ∈ closure (connectedComponentIn F.regionSet x) := by
    rintro z ⟨hzD, hzR⟩ z' ⟨hz'W, hz'D⟩
    have hz := F.subset_discSet hD hzD
    obtain ⟨w, hwW, hw⟩ := mem_closure_iff.1 hzR (W z) (hW z hz) (hzW z hz)
    rw [connectedComponentIn_eq hw]
    obtain ⟨h1, h2⟩ := hcl z hz z' ⟨hz'W, F.subset_discSet hD hz'D⟩
    rcases hcov z hz ⟨hwW, connectedComponentIn_subset _ _ hw⟩ with h | h
    exacts [closure_mono (F.subset_region (hA z hz) (hAs z hz) h) h1,
      closure_mono (F.subset_region (hB z hz) (hBs z hz) h) h2]
  obtain ⟨z₀, hz₀R, hz₀D⟩ := hne
  obtain ⟨w, hwD, hwU, hwC⟩ := F.isPreconnected_of_mem_discs hD
    (⋃ z ∈ D ∩ closure (connectedComponentIn F.regionSet x), W z)
    (closure (connectedComponentIn F.regionSet x))ᶜ
    (isOpen_biUnion fun z hz => hW z (F.subset_discSet hD hz.1)) isClosed_closure.isOpen_compl
    (fun w hw => by
      by_cases h : w ∈ closure (connectedComponentIn F.regionSet x)
      · exact .inl (mem_biUnion ⟨hw, h⟩ (hzW w (F.subset_discSet hD hw)))
      · exact .inr h)
    ⟨z₀, hz₀D, mem_biUnion ⟨hz₀D, hz₀R⟩ (hzW z₀ (F.subset_discSet hD hz₀D))⟩ ⟨y, hy, hyR⟩
  obtain ⟨z, hz, hwz⟩ := mem_iUnion₂.1 hwU
  exact hwC (hnear z hz w ⟨hwz, hwD⟩)

/-- At most two regions are beside a disc. -/
private theorem ncard_beside_le_two {D : Set N} (hD : D ∈ F.discs) :
    {R ∈ F.regions | (closure R ∩ D).Nonempty}.ncard ≤ 2 := by
  obtain ⟨z, hz⟩ : D.Nonempty := by
    obtain ⟨y, hy, rfl⟩ := hD
    exact ⟨y, mem_connectedComponentIn hy⟩
  obtain ⟨W, A, B, hW, hzW, -, hA, hB, hAs, hBs, hcov, -⟩ :=
    F.exists_sides (F.subset_discSet hD hz) (U := univ) univ_mem
  have hone : ∀ {S : Set N}, IsPreconnected S → S ⊆ F.regionSet →
      (connectedComponentIn F.regionSet '' S).Subsingleton := by
    rintro S hS hSR _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact connectedComponentIn_eq (F.subset_region hS hSR ha hb)
  have hle : ∀ {S : Set N}, IsPreconnected S → S ⊆ F.regionSet →
      (connectedComponentIn F.regionSet '' S).ncard ≤ 1 := fun hS hSR =>
    (ncard_le_one (hone hS hSR).finite).2 (hone hS hSR)
  refine (ncard_le_ncard ?_ ((hone hA hAs).finite.union (hone hB hBs).finite)).trans
    ((ncard_union_le _ _).trans (Nat.add_le_add (hle hA hAs) (hle hB hBs)))
  rintro R ⟨hR, hne⟩
  have hzR := F.subset_closure_region hR hD hne hz
  obtain ⟨x, -, rfl⟩ := F.regions_eq ▸ hR
  obtain ⟨w, hwW, hw⟩ := mem_closure_iff.1 hzR W hW hzW
  exact (hcov ⟨hwW, connectedComponentIn_subset _ _ hw⟩).imp
    (fun h => ⟨w, h, (connectedComponentIn_eq hw).symm⟩)
    fun h => ⟨w, h, (connectedComponentIn_eq hw).symm⟩

/-- The regions beside positive discs are at most twice as many as the positive discs. -/
theorem ncard_posRegions_le : F.posRegions.ncard ≤ 2 * F.posDiscs.ncard := by
  have hfin : F.posDiscs.Finite :=
    F.finite_discs.subset fun D hD => hD.1.1
  calc F.posRegions.ncard
      ≤ (⋃ D ∈ hfin.toFinset, {R ∈ F.regions | (closure R ∩ D).Nonempty}).ncard := by
        refine ncard_le_ncard (fun R ⟨hR, D, hD, hne⟩ =>
          mem_biUnion (x := D) (by simpa using hD) ⟨hR, hne⟩) ?_
        exact (Finset.finite_toSet _).biUnion fun D _ => F.finite_regions.subset (sep_subset _ _)
    _ ≤ ∑ D ∈ hfin.toFinset, {R ∈ F.regions | (closure R ∩ D).Nonempty}.ncard :=
        Finset.set_ncard_biUnion_le _ _
    _ ≤ ∑ _D ∈ hfin.toFinset, 2 :=
        Finset.sum_le_sum fun D hD => F.ncard_beside_le_two (hfin.mem_toFinset.1 hD).1.1
    _ = 2 * F.posDiscs.ncard := by
        rw [Finset.sum_const, smul_eq_mul, ← ncard_eq_toFinset_card _ hfin, mul_comm]

variable {F} {F' : Frame O P'}

/-- A positive disc has a point inside the piece. -/
private theorem exists_height_pos {D : Set N} (hD : D ∈ F.posDiscs) :
    ∃ z ∈ D, 0 < P.height z := by
  obtain ⟨f, -, hfi, hfD, hedge⟩ := F.exists_param_freeDisc hD.1
  have hmem : f 0 ∈ D := hfD.le (mem_image_of_mem f (mem_closedBall_self zero_le_one))
  refine ⟨f 0, hmem, (F.subset_discSet hD.1.1 hmem).1.1.lt_of_ne fun h => ?_⟩
  obtain ⟨w, hw, hwe⟩ := hedge.le ⟨hmem, h.symm⟩
  obtain rfl := hfi (sphere_subset_closedBall hw) (mem_closedBall_self zero_le_one) hwe
  simp at hw

variable (hR' : F'.regionSet ⊆ F.regionSet)
  (hopen : ∀ y ∈ F.regionSet, 0 < P'.height y → y ∈ F'.regionSet)
  (hpart : ∀ D ∈ F.posDiscs, ∃ E ∈ F'.posDiscs, E ⊆ D)

include hopen in
/-- Above the edge near a positive part the regions are parts beside it. -/
private theorem exists_nhds_mem_posRegion {E : Set N} (hE : E ∈ F'.posDiscs) {z : N} (hzE : z ∈ E)
    (hz : 0 < P'.height z) :
    ∀ᶠ y in 𝓝 z, y ∈ F.regionSet →
      y ∈ F'.regionSet ∧ connectedComponentIn F'.regionSet y ∈ F'.posRegions := by
  obtain ⟨W, A, B, hW, hzW, hWU, hA, hB, hAs, hBs, hcov, hcl⟩ :=
    F'.exists_sides (F'.subset_discSet hE.1.1 hzE)
      ((isOpen_lt continuous_const P'.continuous_height).mem_nhds hz)
  filter_upwards [hW.mem_nhds hzW] with y hy hyR
  have hy' := hopen y hyR (hWU hy)
  obtain ⟨h1, h2⟩ := hcl z ⟨hzW, F'.subset_discSet hE.1.1 hzE⟩
  refine ⟨hy', ⟨y, hy', rfl⟩, E, hE, z, ?_, hzE⟩
  rcases hcov ⟨hy, hy'⟩ with h | h
  exacts [closure_mono (F'.subset_region hA hAs h) h1, closure_mono (F'.subset_region hB hBs h) h2]

include hopen hpart in
/-- Each region beside a positive disc has a part beside a positive part. -/
private theorem exists_posRegion_part {R : Set N} (hR : R ∈ F.posRegions) :
    ∃ y ∈ F'.regionSet, connectedComponentIn F'.regionSet y ∈ F'.posRegions ∧
      connectedComponentIn F.regionSet y = R := by
  obtain ⟨hR, D, hD, hne⟩ := hR
  obtain ⟨E, hE, hED⟩ := hpart D hD
  obtain ⟨z, hzE, hz⟩ := exists_height_pos hE
  have hzR := F.subset_closure_region hR hD.1.1 hne (hED hzE)
  obtain ⟨x, -, rfl⟩ := F.regions_eq ▸ hR
  obtain ⟨U, hU, hUo, hzU⟩ := eventually_nhds_iff.1 (exists_nhds_mem_posRegion hopen hE hzE hz)
  obtain ⟨y, hyU, hy⟩ := mem_closure_iff.1 hzR U hUo hzU
  obtain ⟨hy', hyp⟩ := hU y hyU (connectedComponentIn_subset _ _ hy)
  exact ⟨y, hy', hyp, (connectedComponentIn_eq hy).symm⟩

include hR' hopen hpart in
/-- Taking a part to the region round it reaches all regions beside positive discs. -/
private theorem exists_up : ∃ up : Set N → Set N,
    (∀ y ∈ F'.regionSet,
      up (connectedComponentIn F'.regionSet y) = connectedComponentIn F.regionSet y) ∧
    F.posRegions ⊆ up '' F'.posRegions := by
  classical
  let up : Set N → Set N := fun R =>
    if h : R.Nonempty then connectedComponentIn F.regionSet h.some else ∅
  have hup : ∀ y ∈ F'.regionSet,
      up (connectedComponentIn F'.regionSet y) = connectedComponentIn F.regionSet y :=
    fun y hy => by
    have h : (connectedComponentIn F'.regionSet y).Nonempty := ⟨y, mem_connectedComponentIn hy⟩
    simp only [up, dif_pos h]
    exact (connectedComponentIn_eq (connectedComponentIn_mono y hR' h.some_mem)).symm
  refine ⟨up, hup, fun R hR => ?_⟩
  obtain ⟨y, hy, hyp, rfl⟩ := exists_posRegion_part hopen hpart hR
  exact ⟨_, hyp, hup y hy⟩

include hR' hopen hpart in
/-- The parts beside positive parts are at least as many as the regions beside positive discs. -/
theorem ncard_posRegions_le_of_parts : F.posRegions.ncard ≤ F'.posRegions.ncard := by
  obtain ⟨up, -, hsurj⟩ := exists_up hR' hopen hpart
  have hfin : F'.posRegions.Finite := F'.finite_regions.subset (sep_subset _ _)
  exact (ncard_le_ncard hsurj (hfin.image up)).trans (ncard_image_le hfin)

variable [T2Space N]

include hR' hopen hpart in
/-- If the parts beside positive parts are as many as the regions beside positive discs and lie off
the sheet, the class dies off the discs of index zero. -/
theorem isNullOffBands_of_parts (heq : F.posRegions.ncard = F'.posRegions.ncard)
    (hφ : P.IsSheet φ) (hoff : ∀ i x, 0 ≤ P.height x → 0 ≤ F.core i x → φ x ≠ 1)
    (hφ' : ∀ y, 0 < P'.height y → φ y ≠ 1) : F.IsNullOffBands φ := by
  set M := {y ∈ F'.regionSet | connectedComponentIn F'.regionSet y ∈ F'.posRegions}
  obtain ⟨up, hup, hsurj⟩ := exists_up hR' hopen hpart
  -- the parts map onto the regions, so one to one
  have hfin : F'.posRegions.Finite := F'.finite_regions.subset (sep_subset _ _)
  have hinj : InjOn up F'.posRegions := Set.injOn_of_ncard_image_eq
    (le_antisymm (ncard_image_le hfin) (heq.ge.trans (ncard_le_ncard hsurj (hfin.image up)))) hfin
  refine F.isNullOffBands_of_main hφ hoff (M := M) (fun y hy => hR' hy.1)
    (fun y hy => hφ' y hy.1.1) (fun x => ?_) fun D hD => ?_
  · rcases (M ∩ connectedComponentIn F.regionSet x).eq_empty_or_nonempty with h | ⟨y, hyM, hyx⟩
    · exact h ▸ isPreconnected_empty
    convert isPreconnected_connectedComponentIn (F := F'.regionSet) (x := y) using 1
    refine Subset.antisymm (fun w ⟨hwM, hwx⟩ => ?_) fun w hw => ?_
    · rw [hinj hyM.2 hwM.2 (by
        rw [hup y hyM.1, hup w hwM.1, ← connectedComponentIn_eq hyx,
          ← connectedComponentIn_eq hwx])]
      exact mem_connectedComponentIn hwM.1
    · refine ⟨⟨connectedComponentIn_subset _ _ hw, ?_⟩, ?_⟩
      · rw [← connectedComponentIn_eq hw]
        exact hyM.2
      · rw [connectedComponentIn_eq hyx]
        exact connectedComponentIn_mono y hR' hw
  · obtain ⟨E, hE, hED⟩ := hpart D hD
    obtain ⟨z, hzE, hz⟩ := exists_height_pos hE
    exact ⟨z, hED hzE, hφ' z hz, exists_nhds_mem_posRegion hopen hE hzE hz⟩

end Canon.Sutured.Frame

end
