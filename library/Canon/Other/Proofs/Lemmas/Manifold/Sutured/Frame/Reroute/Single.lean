import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.PosRegions
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Reroute.Counts

/-!
# A rerouting with a single component

If what stays and the patches are one component, this component counts as the disc did, so there
are as many positive discs and discs of index zero as before. A region beside a positive disc comes
near a crossing of it, where nothing is swept and nothing moves, and gives a new region there. No
two give the same, so the regions beside positive discs do not become fewer.

## Main results

* `Canon.Sutured.Frame.Smoothed.ncard_discs_of_single`
* `Canon.Sutured.Frame.Smoothed.ncard_posRegions_le_of_single`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon.Sutured.Frame

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {O : Set N} {P : Piece N}

/-- The free discs are the discs that reach no core. -/
theorem freeDiscs_eq (F : Frame O P) :
    F.freeDiscs = {E ∈ F.discs | ¬ ∃ i, (E ∩ {y | F.core i y = 0}).Nonempty} :=
  Set.ext fun _ => ⟨fun he => ⟨he.1, fun hm => he.2 ⟨he.1, hm⟩⟩,
    fun he => ⟨he.1, fun hq => he.2 hq.2⟩⟩

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]
  {F : Frame O P} {b : N → ℝ} {s : ℝ} {D B G X : Set N}

namespace Smoothed

variable (σ : F.Smoothed b s D B G X) (h : F.IsReroute b s D B G X)
  (h1 : connectedComponentIn (B ∪ G) '' (B ∪ G) = {B ∪ G})

include h h1 in
/-- The one component has the crossings of the disc and reaches a core where the disc does. -/
theorem _root_.Canon.Sutured.Frame.IsReroute.counts_of_single :
    ((B ∪ G) ∩ P.sutures).ncard = (D ∩ P.sutures).ncard ∧
      ((∃ i, ((B ∪ G) ∩ {y | F.core i y = 0}).Nonempty) ↔
        ∃ i, (D ∩ {y | F.core i y = 0}).Nonempty) := by
  refine ⟨?_, ?_⟩
  · rw [h.ncard_crossings, h1, finsum_mem_singleton]
  · rw [← h.bottom_unique.1, h1]
    exact ⟨fun hm => ⟨_, rfl, hm⟩, fun ⟨_, hC, hm⟩ => (mem_singleton_iff.1 hC) ▸ hm⟩

include h h1 in
/-- With a single component there are as many new discs with a property as old. -/
theorem ncard_discs_of_single (p : Set N → Prop) (hp : ∀ E, p (σ.shift '' E) ↔ p E)
    (hpD : p (B ∪ G) ↔ p D) :
    {E ∈ (σ.frame h).discs | p E}.ncard = {E ∈ F.discs | p E}.ncard := by
  classical
  have hone : ∀ {S : Set (Set N)}, S.Finite → ∑ᶠ _E ∈ S, 1 = S.ncard := fun hS => by
    rw [finsum_mem_eq_finite_toFinset_sum _ hS, Finset.sum_const, smul_eq_mul, mul_one,
      ← ncard_eq_toFinset_card _ hS]
  rw [← hone ((σ.frame h).finite_discs.subset (sep_subset _ _)),
    ← hone (F.finite_discs.subset (sep_subset _ _))]
  exact σ.finsum_eq_of_single h h1 p hp _ (fun _ => rfl) hpD rfl

include h h1 in
/-- With a single component the crossings of the squares, the total index and the numbers of
positive discs and of discs of index zero are as before. -/
theorem counts_eq_of_single : (σ.frame h).collarIndex = F.collarIndex ∧
    (σ.frame h).total = F.total ∧ (σ.frame h).posDiscs.ncard = F.posDiscs.ncard ∧
      ((σ.frame h).freeDiscs \ (σ.frame h).posDiscs).ncard =
        (F.freeDiscs \ F.posDiscs).ncard := by
  obtain ⟨hc, hm⟩ := h.counts_of_single h1
  have hcs : ∀ E, (σ.shift '' E ∩ P.sutures).ncard = (E ∩ P.sutures).ncard := fun E => by
    rw [← σ.inter_sutures]
  have hpos : ∀ F₁ : Frame O P, F₁.posDiscs = {E ∈ F₁.discs |
      (¬ ∃ i, (E ∩ {y | F₁.core i y = 0}).Nonempty) ∧ 2 < (E ∩ P.sutures).ncard} := fun F₁ => by
    rw [posDiscs, freeDiscs_eq]
    exact Set.ext fun E => and_assoc
  have hzero : ∀ F₁ : Frame O P, F₁.freeDiscs \ F₁.posDiscs = {E ∈ F₁.discs |
      (¬ ∃ i, (E ∩ {y | F₁.core i y = 0}).Nonempty) ∧ ¬ 2 < (E ∩ P.sutures).ncard} := fun F₁ => by
    rw [posDiscs, freeDiscs_eq]
    exact Set.ext fun E =>
      ⟨fun he => ⟨he.1.1, he.1.2, fun h2 => he.2 ⟨he.1, h2⟩⟩,
        fun he => ⟨⟨he.1, he.2.1⟩, fun h2 => he.2.2 h2.2⟩⟩
  refine ⟨σ.finsum_eq_of_single h h1 (fun E => ∃ i, (E ∩ {y | F.core i y = 0}).Nonempty)
    σ.meets_iff _ hcs hm hc, ?_, ?_, ?_⟩
  · rw [total, total, freeDiscs_eq, freeDiscs_eq]
    exact σ.finsum_eq_of_single h h1 (fun E => ¬ ∃ i, (E ∩ {y | F.core i y = 0}).Nonempty)
      (fun E => not_congr (σ.meets_iff E)) _ (fun E => by rw [hcs]) (not_congr hm) (by rw [hc])
  · rw [hpos, hpos]
    exact σ.ncard_discs_of_single h h1
      (fun E => (¬ ∃ i, (E ∩ {y | F.core i y = 0}).Nonempty) ∧ 2 < (E ∩ P.sutures).ncard)
      (fun E => and_congr (not_congr (σ.meets_iff E)) (by rw [hcs]))
      (and_congr (not_congr hm) (by rw [hc]))
  · rw [hzero, hzero]
    exact σ.ncard_discs_of_single h h1
      (fun E => (¬ ∃ i, (E ∩ {y | F.core i y = 0}).Nonempty) ∧ ¬ 2 < (E ∩ P.sutures).ncard)
      (fun E => and_congr (not_congr (σ.meets_iff E)) (by rw [hcs]))
      (and_congr (not_congr hm) (by rw [hc]))

include h h1 in
/-- The disc at a crossing of a positive disc is positive. -/
private theorem mem_posDiscs_of_single {E : Set N} (hE : E ∈ F.posDiscs) {z : N} (hzE : z ∈ E)
    (hz : z ∈ P.sutures) :
    z ∈ discSet P F.core σ.disc ∧
      connectedComponentIn (discSet P F.core σ.disc) z ∈ (σ.frame h).posDiscs := by
  obtain ⟨hc, hm⟩ := h.counts_of_single h1
  have hT : σ.shift z = z := (σ.shift_eq (.inr hz)).1
  have hzd := F.subset_discSet hE.1.1 hzE
  have hzX : z ∉ X := fun hX => disjoint_left.1 h.swept_off_sutures hX hz
  have hzB : z ∈ D → z ∈ B := fun hD =>
    by_contra fun hn => hzX (h.subset_swept (.inl ⟨hD, hn⟩))
  have hmem : z ∈ discSet P F.core σ.disc := σ.mem_iff.2 (by
    rw [hT]
    exact (em (z ∈ D)).elim (fun hD => .inl (.inr (hzB hD))) fun hD => .inl (.inl ⟨hzd, hD⟩))
  set E' := connectedComponentIn (discSet P F.core σ.disc) z
  suffices hk : ((∃ i, (E' ∩ {y | F.core i y = 0}).Nonempty) ↔
      ∃ i, (E ∩ {y | F.core i y = 0}).Nonempty) ∧
        (E' ∩ P.sutures).ncard = (E ∩ P.sutures).ncard by
    exact ⟨hmem, ⟨mem_image_of_mem _ hmem, fun hq => hE.1.2 ⟨hE.1.1, hk.1.1 hq.2⟩⟩,
      hk.2.symm ▸ hE.2⟩
  rw [← σ.meets_iff, σ.inter_sutures]
  by_cases hD : z ∈ D
  · have hED : E = D :=
      (F.eq_of_mem_discs hE.1.1 hzE).symm.trans (F.eq_of_mem_discs h.mem_discs hD)
    rw [σ.image_component_of_moved h hmem (by rw [hT]; exact .inl (hzB hD)), hT, hED,
      mem_singleton_iff.1 (h1.subset (mem_image_of_mem (connectedComponentIn (B ∪ G))
        (Or.inl (hzB hD) : z ∈ B ∪ G)))]
    exact ⟨hm, hc⟩
  · rw [σ.image_component_of_other h hmem (by rw [hT]; exact ⟨hzd, hD⟩), hT,
      F.eq_of_mem_discs hE.1.1 hzE]
    exact ⟨Iff.rfl, rfl⟩

include h h1 in
/-- A region beside a positive disc has a point off what is swept whose new region is beside a
positive disc. -/
private theorem exists_posRegion_point {R : Set N} (hR : R ∈ F.posRegions) :
    ∃ a ∈ F.regionSet \ G, a ∉ X ∧ connectedComponentIn F.regionSet a = R ∧
      σ.shift.symm a ∈ (σ.frame h).regionSet ∧
      connectedComponentIn (σ.frame h).regionSet (σ.shift.symm a) ∈ (σ.frame h).posRegions := by
  obtain ⟨hR, E, hE, hne⟩ := hR
  obtain ⟨z, hzE, hzs⟩ : (E ∩ P.sutures).Nonempty :=
    nonempty_of_ncard_ne_zero (by have := hE.2; omega)
  have hzd := F.subset_discSet hE.1.1 hzE
  have hT : σ.shift z = z := (σ.shift_eq (.inr hzs)).1
  have hcl := F.subset_closure_region hR hE.1.1 hne hzE
  have hre : {y | 0 < (F.disc y).re} ∈ 𝓝 z :=
    (isOpen_lt continuous_const (Complex.continuous_re.comp F.contMDiff.continuous)).mem_nhds
      (by simp [show F.disc z = 1 from hzd.2])
  obtain ⟨W, hW, hzW, hWU, -, hside⟩ := F.exists_disc_box hzd (inter_mem
    (h.isClosed_swept.isOpen_compl.mem_nhds fun hX => disjoint_left.1 h.swept_off_sutures hX hzs)
    hre)
  obtain ⟨x, -, rfl⟩ := F.regions_eq ▸ hR
  obtain ⟨a, haW, ha⟩ := mem_closure_iff.1 hcl W hW hzW
  have haR := connectedComponentIn_subset _ _ ha
  have haX : a ∉ X := (hWU haW).1
  have hGX : G ⊆ X := fun y hy => h.subset_swept (.inr hy)
  -- the side of the disc on which the point lies
  obtain ⟨t, ht, hat⟩ : ∃ t : ℝ, t ≠ 0 ∧ 0 < t * (F.disc a).im := by
    refine ⟨(F.disc a).im, fun h0 => haR.2.2 (Complex.ext ?_ (by simpa using h0)),
      mul_self_pos.2 fun h0 => haR.2.2 (Complex.ext ?_ (by simpa using h0))⟩ <;>
    · have h1' : (F.disc a).re * (F.disc a).re + (F.disc a).im * (F.disc a).im = 1 := by
        rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq,
          F.norm_eq_one a (F.regionSet_subset haR).1, one_pow]
      have hre' : 0 < (F.disc a).re := (hWU haW).2
      rw [h0] at h1'
      rw [Complex.one_re]
      nlinarith
  obtain ⟨-, S, -, hS, hSe, -, -, -, hScl⟩ := hside t ht
  have hSO : S ⊆ F.openedSet D B G := fun y hy => by
    obtain ⟨hyW, h0, hk, hty⟩ := hSe.subset hy
    exact .inl ⟨⟨h0, hk, fun h' => by simp [h'] at hty⟩, fun hG => (hWU hyW).1 (hGX hG)⟩
  have haS : a ∈ S := hSe.superset ⟨haW, haR.1, haR.2.1, hat⟩
  obtain ⟨hmem, hpos⟩ := σ.mem_posDiscs_of_single h h1 hE hzE hzs
  have ha' : σ.shift.symm a ∈ (σ.frame h).regionSet :=
    (σ.mem_regionSet_iff h).2 (by rw [σ.shift.apply_symm_apply]; exact hSO haS)
  refine ⟨a, ⟨haR, fun hG => haX (hGX hG)⟩, haX, (connectedComponentIn_eq ha).symm, ha',
    ⟨⟨_, ha', rfl⟩, _, hpos, z, ?_, mem_connectedComponentIn hmem⟩⟩
  refine closure_mono ((hS.image σ.shift.symm σ.shift.symm.continuous.continuousOn
    ).subset_connectedComponentIn (mem_image_of_mem _ haS) ?_) ?_
  · rintro _ ⟨y, hy, rfl⟩
    exact (σ.mem_regionSet_iff h).2 (by rw [σ.shift.apply_symm_apply]; exact hSO hy)
  · rw [← σ.shift.symm.image_closure]
    exact ⟨z, hScl z ⟨hzW, hzd⟩, (σ.shift_eq (.inr hzs)).2⟩

include h h1 in
/-- With a single component the regions beside positive discs do not become fewer. -/
theorem ncard_posRegions_le_of_single : F.posRegions.ncard ≤ (σ.frame h).posRegions.ncard := by
  choose a ha haX hcomp ha' hpos using fun R : F.posRegions => σ.exists_posRegion_point h h1 R.2
  classical
  have := (σ.frame h).finite_regions.subset
    (sep_subset _ _ : (σ.frame h).posRegions ⊆ (σ.frame h).regions)
  refine ncard_le_ncard_of_injOn
    (fun R => if hR : R ∈ F.posRegions then
      connectedComponentIn (σ.frame h).regionSet (σ.shift.symm (a ⟨R, hR⟩)) else ∅)
    (fun R hR => by rw [dif_pos hR]; exact hpos ⟨R, hR⟩) (fun R hR R' hR' he => ?_) this
  simp only [dif_pos hR, dif_pos hR'] at he
  have hmem : σ.shift.symm (a ⟨R', hR'⟩) ∈
      connectedComponentIn (σ.frame h).regionSet (σ.shift.symm (a ⟨R, hR⟩)) :=
    he ▸ mem_connectedComponentIn (ha' ⟨R', hR'⟩)
  have himg := mem_image_of_mem σ.shift hmem
  rw [σ.shift.image_connectedComponentIn (ha' ⟨R, hR⟩), σ.shift.apply_symm_apply,
    σ.shift.apply_symm_apply, show σ.shift '' (σ.frame h).regionSet = F.openedSet D B G from by
      rw [σ.shift.image_eq_preimage_symm]; ext y
      rw [mem_preimage, σ.mem_regionSet_iff h, σ.shift.apply_symm_apply]] at himg
  have := h.component_eq_of_notMem (ha ⟨R, hR⟩) (ha ⟨R', hR'⟩) (haX ⟨R, hR⟩) (haX ⟨R', hR'⟩) himg
  rw [hcomp, hcomp] at this
  exact this

end Smoothed

end Canon.Sutured.Frame

end
