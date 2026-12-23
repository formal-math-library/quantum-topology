/-
The manifold cut along the bands after a step, seen before the widening.
-/
import Canon.Manifold3.TorusDecomposition.Proofs.Existence.Step

/-!
# The cut manifold after a step

A step widens the old bands slightly and adds a band away from them.  A change of height in the
old bands, the identity near the new one, carries what the old family and the new band leave onto
what the new family leaves.

## Main results

* `NormalSurfaces.TorusUniqueness.BandFamily.Step.nonempty_homeomorph_cut_next`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace NormalSurfaces.TorusUniqueness.BandFamily

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  {S : BandFamily M}

/-- **The cut manifold after a step** is homeomorphic to what the family and the new band leave. -/
theorem Step.nonempty_homeomorph_cut_next (s : S.Step) :
    Nonempty (↥(S.cut \ s.e '' {p | p.2 ∈ Ioo (-1 : ℝ) 1}) ≃ₜ ↥s.next.cut) := by
  obtain ⟨c, hc, -, -, hcut, -, himg⟩ := S.exists_collar
  have : CompactSpace ↥(⋃₀ S.tori) := isCompact_iff_compactSpace.1 S.isCompact_union
  set b := s.h.toFun 1 with hb
  set A := s.h.toFun 2 with hA
  have hb1 : 1 < b := s.h.one_lt
  have hbA : b < A := s.h.strictMono one_lt_two
  have hslope : 0 < (A - b) / (A - 1) := div_pos (by linarith) (by linarith)
  let μ : ℝ → ℝ := fun r => max r (b + (r - 1) * ((A - b) / (A - 1)))
  have hμm : StrictMono μ := fun r r' hrr => max_lt_max hrr (by nlinarith)
  have hμA : μ A = A := by
    have hA1 : (A - 1) ≠ 0 := by linarith
    simp [μ, mul_div_cancel₀ _ hA1]
  have hμb : ∀ r, 1 ≤ r → b ≤ μ r := fun r hr =>
    le_trans (le_add_of_nonneg_right (by nlinarith)) (le_max_right _ _)
  have hμfix : ∀ r, A ≤ r → μ r = r := fun r hr => max_eq_left <| by
    have : (A - b) / (A - 1) * (A - 1) = A - b := div_mul_cancel₀ _ (by linarith)
    have : (A - b) / (A - 1) < 1 := (div_lt_one (by linarith)).2 (by linarith)
    nlinarith
  have hμc : Continuous μ := by fun_prop
  let out : ℝ → ℝ := fun t => t * (μ |t| / |t|)
  have habs : ∀ t, 1 ≤ |t| → |out t| = μ |t| := fun t ht => by
    have h0 : (0 : ℝ) < μ |t| := by linarith [hμb _ ht]
    rw [abs_mul, abs_of_pos (div_pos h0 (by linarith)), mul_div_cancel₀ _ (by linarith)]
  have houtfix : ∀ t, A ≤ |t| → out t = t := fun t ht => by
    simp only [out]
    rw [hμfix _ ht, div_self (by linarith), mul_one]
  have houtinj : ∀ t t', 1 ≤ |t| → 1 ≤ |t'| → out t = out t' → t = t' := fun t t' ht ht' h => by
    have heq : |t| = |t'| := hμm.injective (by rw [← habs t ht, ← habs t' ht', h])
    have hpos : 0 < μ |t| / |t| := div_pos (by linarith [hμb _ ht]) (by linarith)
    simp only [out, ← heq] at h
    exact mul_right_cancel₀ hpos.ne' h
  let R : M → M := Function.extend c (fun p => c (p.1, out p.2)) id
  have hron : ∀ p, R (c p) = c (p.1, out p.2) := fun p => hc.injective.extend_apply _ _ p
  have hroff : ∀ y, y ∉ range c → R y = y := fun y hy => Function.extend_apply' _ _ y hy
  have hone : ∀ p, c p ∈ S.cut → 1 ≤ |p.2| := fun p hp =>
    not_lt.1 fun hlt => (hcut.symm ▸ hp :) ⟨p, abs_lt.1 hlt, rfl⟩
  -- the widened cut manifold
  have hW : ∀ y, y ∈ (S.widen s.h).cut ↔ ∀ p, c p = y → b ≤ |p.2| := fun y => by
    rw [S.mem_cut_widen_iff]
    refine ⟨fun h p hp => not_lt.1 fun hlt => ?_, fun h i p hp => not_lt.1 fun hlt => ?_⟩
    · obtain ⟨i, q, hq, hqy⟩ := mem_iUnion.1 <|
        (himg (Ioo (-b) b)).subset ⟨p, abs_lt.1 hlt, hp⟩
      exact (h i q hqy).not_gt (abs_lt.2 hq)
    · obtain ⟨q, hq, hqy⟩ := (himg (Ioo (-b) b)).superset
        (mem_iUnion.2 ⟨i, p, abs_lt.1 hlt, hp⟩)
      exact (h q hqy).not_gt (abs_lt.2 hq)
  have hWsub : (S.widen s.h).cut ⊆ S.cut := fun y hy => (S.cut_widen_subset s.h hy).1
  have hRW : ∀ y ∈ S.cut, R y ∈ (S.widen s.h).cut := fun y hy => by
    rw [hW]
    intro p hp
    by_cases hyc : y ∈ range c
    · obtain ⟨q, rfl⟩ := hyc
      rw [hron] at hp
      rw [hc.injective hp, habs _ (hone q hy)]
      exact hμb _ (hone q hy)
    · exact absurd ⟨p, hp.trans (hroff y hyc)⟩ hyc
  have hRinj : InjOn R S.cut := fun y hy y' hy' h => by
    by_cases hyc : y ∈ range c <;> by_cases hyc' : y' ∈ range c
    · obtain ⟨p, rfl⟩ := hyc
      obtain ⟨q, rfl⟩ := hyc'
      rw [hron, hron] at h
      obtain ⟨h1, h2⟩ := Prod.mk.inj (hc.injective h)
      exact congrArg c (Prod.ext h1 (houtinj _ _ (hone p hy) (hone q hy') h2))
    · obtain ⟨p, rfl⟩ := hyc
      rw [hron, hroff y' hyc'] at h
      exact absurd ⟨_, h⟩ hyc'
    · obtain ⟨q, rfl⟩ := hyc'
      rw [hroff y hyc, hron] at h
      exact absurd ⟨_, h.symm⟩ hyc
    · rwa [hroff y hyc, hroff y' hyc'] at h
  have hclosed : IsClosed (c '' {p | p.2 ∈ Icc (-A) A}) := by
    rw [show {p : ↥(⋃₀ S.tori) × ℝ | p.2 ∈ Icc (-A) A} = univ ×ˢ Icc (-A) A by ext p; simp]
    exact ((isCompact_univ.prod isCompact_Icc).image hc.continuous).isClosed
  have hcont : ContinuousOn R S.cut := fun y hy => by
    by_cases hyc : y ∈ range c
    · obtain ⟨p, rfl⟩ := hyc
      refine (hc.continuousAt_iff.1 ?_).continuousWithinAt
      rw [show R ∘ c = fun p => c (p.1, out p.2) from funext hron]
      refine hc.continuous.continuousAt.comp (continuousAt_fst.prodMk ?_)
      exact continuousAt_snd.mul ((hμc.continuousAt.comp continuousAt_snd.abs).div
        continuousAt_snd.abs (zero_lt_one.trans_le (hone p hy)).ne')
    · refine (continuousAt_id.congr (Filter.eventually_of_mem
        (hclosed.isOpen_compl.mem_nhds fun hy' => hyc (image_subset_range _ _ hy'))
        fun z hz => ?_)).continuousWithinAt
      by_cases hzc : z ∈ range c
      · obtain ⟨p, rfl⟩ := hzc
        rw [hron, houtfix p.2 (le_of_lt (not_le.1 fun hle => hz ⟨p, abs_le.1 hle, rfl⟩))]
        rfl
      · exact (hroff z hzc).symm
  -- the new band is not moved
  have hRe : ∀ p, R (s.e p) = s.e p := fun p => by
    by_cases hpc : s.e p ∈ range c
    · obtain ⟨q, hq⟩ := hpc
      rw [← hq, hron, houtfix q.2 (not_lt.1 fun hlt => ?_)]
      obtain ⟨i, r, hr, hre⟩ := mem_iUnion.1 <|
        (himg (Ioo (-A) A)).subset ⟨q, abs_lt.1 hlt, hq⟩
      obtain ⟨t, -, ht⟩ := intermediate_value_Icc (by norm_num : (-2 : ℝ) ≤ 2)
        s.h.contDiff.continuous.continuousOn
        (show r.2 ∈ Icc (s.h.toFun (-2)) (s.h.toFun 2) from
          ⟨by rw [s.h.map_neg]; exact hr.1.le, hr.2.le⟩)
      refine disjoint_left.1 (s.disjoint i) ⟨(r.1, t), ?_⟩ (mem_range_self p)
      show S.band i (r.1, s.h.toFun t) = s.e p
      rw [ht, Prod.mk.eta, hre]
    · exact hroff _ hpc
  set B := s.e '' {p | p.2 ∈ Ioo (-1 : ℝ) 1}
  have hnext : s.next.cut = (S.widen s.h).cut \ B := (S.widen s.h).cut_snoc
  have hmaps : MapsTo R (S.cut \ B) s.next.cut := fun y hy => by
    rw [hnext]
    refine ⟨hRW y hy.1, fun hB => hy.2 ?_⟩
    obtain ⟨p, hp, hpy⟩ := id hB
    have hfix : R (R y) = R y := by rw [← hpy]; exact hRe p
    rwa [hRinj (hWsub (hRW y hy.1)) hy.1 hfix] at hB
  have hsurj : SurjOn R (S.cut \ B) s.next.cut := fun z hz => by
    rw [hnext] at hz
    obtain ⟨y, hy, hyz⟩ : ∃ y ∈ S.cut, R y = z := by
      by_cases hzc : z ∈ range c
      · obtain ⟨p, rfl⟩ := hzc
        have hbp : b ≤ |p.2| := (hW _).1 hz.1 p rfl
        obtain ⟨r, hr, hrμ⟩ : ∃ r, 1 ≤ r ∧ μ r = |p.2| := by
          rcases le_total |p.2| A with h | h
          · obtain ⟨r, hr, hrμ⟩ := intermediate_value_Icc (le_of_lt (hb1.trans hbA))
              hμc.continuousOn (show |p.2| ∈ Icc (μ 1) (μ A) from
                ⟨by simpa [μ, hb1.le] using hbp, by rwa [hμA]⟩)
            exact ⟨r, hr.1, hrμ⟩
          · exact ⟨|p.2|, by linarith, hμfix _ h⟩
        have hp0 : (0 : ℝ) < |p.2| := by linarith
        have habs' : |p.2 * (r / |p.2|)| = r := by
          rw [abs_mul, abs_of_pos (div_pos (by linarith) hp0), mul_div_cancel₀ _ hp0.ne']
        refine ⟨c (p.1, p.2 * (r / |p.2|)), ?_, ?_⟩
        · rw [← hcut]
          rintro ⟨q, hq, hqe⟩
          rw [hc.injective hqe] at hq
          exact (abs_lt.2 hq).not_ge (le_of_le_of_eq hr habs'.symm)
        · rw [hron]
          simp only [out, habs', hrμ]
          congr 2
          field_simp
      · exact ⟨z, hWsub hz.1, hroff z hzc⟩
    refine ⟨y, ⟨hy, fun hB => hz.2 ?_⟩, hyz⟩
    obtain ⟨p, hp, rfl⟩ := id hB
    exact hyz ▸ (hRe p).symm ▸ hB
  have : CompactSpace ↥(S.cut \ B) := isCompact_iff_compactSpace.1 <|
    (S.isClosed_cut.sdiff (s.isOpenEmbedding.isOpenMap _
      (isOpen_Ioo.preimage continuous_snd))).isCompact
  exact ⟨Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (hmaps.restrict R _ _)
      ⟨hmaps.restrict_inj.2 (hRinj.mono sdiff_subset), hmaps.restrict_surjective_iff.2 hsurj⟩)
    ((hcont.mono sdiff_subset).mapsToRestrict hmaps)⟩

end NormalSurfaces.TorusUniqueness.BandFamily

end
