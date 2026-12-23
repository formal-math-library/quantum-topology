import Canon.Other.Proofs.Lemmas.Analysis.SectionProfile
import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeMotion
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Smooth shifts of the cores of solid tori

Radial profiles of small sections move the cores of disjoint periodic tubes onto the graphs of
the sections by a homeomorphism homotopic to the identity. It is a local diffeomorphism off the
cores, and outside every neighbourhood of the cores it is a diffeomorphism isotopic to the
identity.

## Main definitions

* `Canon.profileShift`

## Main results

* `Canon.exists_smoothShift`
-/

noncomputable section

open Set Function Filter Metric Topology
open scoped Manifold ContDiff NNReal

namespace Canon

/-- The displacement of the fibres by a profile at the radius of the point. -/
def profileShift (c : ℝ × ℝ → ℂ) (q : ℝ × ℂ) : ℂ := c (‖q.2‖, q.1)

theorem lipschitzWith_profileShift {c : ℝ × ℝ → ℂ}
    (hc : ∀ t, LipschitzWith (3 / 4) fun ρ => c (ρ, t)) (t : ℝ) :
    LipschitzWith (3 / 4) fun z => profileShift c (t, z) := by
  simpa [comp_def, profileShift] using (hc t).comp lipschitzWith_one_norm

/-- A smooth profile which is constant in the radius near zero gives a smooth displacement. -/
theorem contDiff_profileShift {c : ℝ × ℝ → ℂ} (hc : ContDiff ℝ ∞ c) {a : ℝ} (ha : 0 < a)
    (hca : ∀ ρ t, ρ ≤ a → c (ρ, t) = c (0, t)) : ContDiff ℝ ∞ (profileShift c) := by
  refine contDiff_iff_contDiffAt.2 fun q => ?_
  by_cases hq : q.2 = 0
  · refine ((hc.comp (contDiff_const.prodMk contDiff_fst)).contDiffAt
      (x := q)).congr_of_eventuallyEq (f := fun p : ℝ × ℂ => c (0, p.1)) ?_
    filter_upwards [(continuous_snd.norm.tendsto' q 0 (by simp [hq])).eventually
      (Iio_mem_nhds ha)] with p hp
    exact hca _ _ (le_of_lt hp)
  · exact hc.contDiffAt.comp q (((contDiffAt_norm ℝ hq).comp q contDiffAt_snd).prodMk
      contDiffAt_fst)

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {ι : Type*} [Fintype ι] {σ : ι → ℝ × ℂ → M}
  {f : ι → ℝ → ℂ} {c : ι → ℝ × ℝ → ℂ}

/-- Profiles of sections of disjoint periodic tubes give a homeomorphism homotopic to the
identity, fixed off the open tubes, with the given reading in the tubes. It is a local
diffeomorphism off the cores, and for every open neighbourhood of the cores there is a map
isotopic to the identity inside the tubes which agrees with it outside and has the same image of
the neighbourhood. -/
theorem exists_smoothShift (hσd : ∀ i p, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (σ i) p)
    (hσp : ∀ i t z, σ i (t + 1, z) = σ i (t, z))
    (hσ : ∀ i j p q, σ i p = σ j q → i = j ∧ q.2 = p.2 ∧ ∃ k : ℤ, q.1 = p.1 + k)
    (hc : ∀ i, IsSectionProfile (f i) (c i)) :
    ∃ h : M ≃ₜ M, (h : C(M, M)).Homotopic (ContinuousMap.id M) ∧
      (∀ i t z, h (σ i (t, z)) = σ i (t, z + c i (‖z‖, t))) ∧
      (∀ i t, h (σ i (t, 0)) = σ i (t, f i t)) ∧
      (∀ x, (∀ i q, ‖q.2‖ < 1 → σ i q ≠ x) → h x = x) ∧
      (∀ x, (∀ i t, σ i (t, 0) ≠ x) → IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ h x) ∧
      ∀ N : Set M, IsOpen N → (∀ i t, σ i (t, 0) ∈ N) →
        ∃ H : M → M, IsIsotopicToIdIn (𝓡 3) (⋃ i, σ i '' {q | ‖q.2‖ ≤ 1}) H ∧
          EqOn H h Nᶜ ∧ H '' N = h '' N ∧ (∀ i q, ∃ z, H (σ i q) = σ i (q.1, z)) ∧
          ∀ x, (∀ i q, ‖q.2‖ < 1 → σ i q ≠ x) → H x = x := by
  have hσc : ∀ i, Continuous (σ i) := fun i =>
    continuous_iff_continuousAt.2 fun q => (hσd i q).contMDiffAt.continuousAt
  obtain ⟨h, hhom, hform, hfix⟩ := exists_homeomorph_fibreShift hσd hσp hσ
    (d := fun i => profileShift (c i))
    (fun i => (hc i).continuous.comp (continuous_snd.norm.prodMk continuous_fst))
    (fun i t z => (hc i).periodic _ _) (fun i q hq => (hc i).eq_zero _ _ (by linarith))
    fun i => lipschitzWith_profileShift (hc i).lipschitz
  have hnear : ∀ N : Set M, IsOpen N → (∀ i t, σ i (t, 0) ∈ N) →
      ∃ H : M → M, IsIsotopicToIdIn (𝓡 3) (⋃ i, σ i '' {q | ‖q.2‖ ≤ 1}) H ∧
        EqOn H h Nᶜ ∧ H '' N = h '' N ∧ (∀ i q, ∃ z, H (σ i q) = σ i (q.1, z)) ∧
        ∀ x, (∀ i q, ‖q.2‖ < 1 → σ i q ≠ x) → H x = x := by
    intro N hN hmem
    choose r hr hrN using fun i => exists_radius_notMem (hσc i) (hσp i) hN.isClosed_compl
      fun t => not_not.2 (hmem i t)
    choose c' a ha hcs hcp hc0 hcL hca hceq using fun i => (hc i).exists_stage (r i) (hr i)
    obtain ⟨H, hH, hHf, hHx⟩ := exists_isIsotopicToIdIn_fibreShift hσd hσp hσ
      (d := fun i => profileShift (c' i))
      (fun i => contDiff_profileShift (hcs i) (ha i) (hca i))
      (fun i t z => hcp i _ _) (fun i q hq => hc0 i _ _ (by linarith))
      fun i => lipschitzWith_profileShift (hcL i)
    have he : EqOn H h Nᶜ := fun x hx => by
      by_cases hr' : ∃ i q, σ i q = x
      · obtain ⟨i, q, rfl⟩ := hr'
        have hq : r i ≤ ‖q.2‖ := le_of_not_gt fun h' => hrN i q.1 q.2 h' hx
        simp only [hHf, hform, fibreShift, profileShift, hceq i _ _ hq]
      · rw [hHx x fun i q _ e => hr' ⟨i, q, e⟩, hfix x fun i q _ e => hr' ⟨i, q, e⟩]
    refine ⟨H, hH, he, ?_, fun i q => ⟨_, hHf i q⟩, hHx⟩
    apply compl_injective
    rw [← image_compl_eq hH.bijective, ← image_compl_eq h.bijective, he.image_eq]
  have hformula : ∀ i t z, h (σ i (t, z)) = σ i (t, z + c i (‖z‖, t)) := fun i t z =>
    hform i (t, z)
  refine ⟨h, hhom, hformula, fun i t => ?_, hfix, fun x hx => ?_, hnear⟩
  · rw [hformula, norm_zero, (hc i).apply_zero, zero_add]
  -- near a point off the cores the map is one of the diffeomorphisms
  have hcores : IsClosed (⋃ i, σ i '' (Icc (0 : ℝ) 1 ×ˢ {(0 : ℂ)})) :=
    isClosed_iUnion_of_finite fun i =>
      ((isCompact_Icc.prod isCompact_singleton).image (hσc i)).isClosed
  have hsub : ∀ i t, σ i (t, 0) ∈ ⋃ i, σ i '' (Icc (0 : ℝ) 1 ×ˢ {(0 : ℂ)}) := fun i t => by
    refine mem_iUnion.2 ⟨i, (Int.fract t, 0), ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
      rfl⟩, ?_⟩
    have hper : Periodic (fun t => σ i (t, (0 : ℂ))) 1 := fun t => hσp i t 0
    simpa [Int.self_sub_floor] using hper.sub_int_mul_eq ⌊t⌋ (x := t)
  have hx' : x ∉ ⋃ i, σ i '' (Icc (0 : ℝ) 1 ×ˢ {(0 : ℂ)}) := fun hm => by
    obtain ⟨i, ⟨t, z⟩, ⟨-, hz⟩, e⟩ := mem_iUnion.1 hm
    obtain rfl : z = 0 := hz
    exact hx i t e
  obtain ⟨N, V, hN, hV, hsubN, hsubV, hNV⟩ := normal_separation hcores
    isClosed_singleton (disjoint_singleton_right.2 hx')
  obtain ⟨H, hH, he, -, -, -⟩ := hnear N hN fun i t => hsubN (hsub i t)
  obtain ⟨Hd, rfl⟩ := hH.exists_diffeomorph
  refine IsLocalDiffeomorphAt.congr_of_eventuallyEq (Hd.isLocalDiffeomorph x) ?_
  filter_upwards [hV.mem_nhds (hsubV rfl)] with y hy
  exact (he fun hyN => disjoint_left.1 hNV hyN hy).symm

end Canon

end
