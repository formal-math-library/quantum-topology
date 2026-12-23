/-
Bands on a surface are neighbourhoods of their centre lines.
-/
import Canon.Lemmas.Manifold.BoundaryInverse
import Canon.Lemmas.Manifold.BoundaryLine
import Canon.Lemmas.Manifold.SurjectiveMFDerivOpen
import Canon.Skein.BoundaryTangle
import Canon.Skein.Relative

/-!
# Bands on a surface

Disjoint embedded bands on a surface, annuli in its interior and rectangles which meet its
boundary in their ends, are a neighbourhood of their centre lines, also at the ends on the
boundary.  So thin bands about the same centre lines lie inside them.

## Main results

* `MixedLemmas.Skein.bandSystemSet_mem_nhds`: bands are neighbourhoods of their centre lines.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function _root_.Skein

noncomputable section

namespace MixedLemmas.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]

/-- An injective linear map between planes is surjective. -/
theorem surjective_of_injective {L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)} (h : Injective L) :
    Surjective L :=
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (L : ℝ × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))) (by simp [Module.finrank_prod])).1 h

/-- An immersed plane in a surface covers a neighbourhood of each of its points. -/
theorem image_mem_nhds_of_injective {g : ℝ × ℝ → F} {p : ℝ × ℝ}
    (hg : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ g p)
    (hd : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) g p)) {s : Set (ℝ × ℝ)} (hs : s ∈ 𝓝 p) :
    g '' s ∈ 𝓝 (g p) := by
  rw [← Manifold.map_nhds_eq_of_surjective_mfderiv (hg.of_le (by simp))
    (surjective_of_injective hd) BoundarylessManifold.isInteriorPoint]
  exact image_mem_map hs

/-- An immersed rectangle in a surface whose side `t = 0` runs in the boundary covers a
neighbourhood of each inner point of this side. -/
theorem image_mem_nhds_of_boundary [IsManifold (𝓡∂ 2) ∞ F] {g : ℝ × ℝ → F} {s : Set (ℝ × ℝ)}
    (hg : ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ g s (0, 0))
    (hs : ∀ᶠ p in 𝓝 ((0 : ℝ), (0 : ℝ)), 0 ≤ p.1 → p ∈ s)
    (hd : Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) g s (0, 0)))
    (hb : ∀ᶠ t in 𝓝 (0 : ℝ), g (0, t) ∈ (𝓡∂ 2).boundary F) : g '' s ∈ 𝓝 (g (0, 0)) := by
  let K : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ :=
    (EuclideanSpace.proj (0 : Fin 2)).prod (EuclideanSpace.proj (1 : Fin 2))
  let k : EuclideanHalfSpace 2 → ℝ × ℝ := fun y => K y.1
  have hk : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) k 0 K :=
    K.hasFDerivAt.hasMFDerivAt.comp 0 (𝓡∂ 2).hasMFDerivAt
  have hkc : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) ∞ k := K.contDiff.contMDiff.comp (𝓡∂ 2).contMDiff
  have hk0 : k 0 = (0, 0) := rfl
  have hmem : k ⁻¹' s ∈ 𝓝 (0 : EuclideanHalfSpace 2) := by
    filter_upwards [hkc.continuous.continuousAt.eventually hs] with y hy
    exact hy y.2
  have hgk : ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ (g ∘ k) 0 :=
    (ContMDiffWithinAt.comp (t := s) 0 (hk0 ▸ hg) hkc.contMDiffAt.contMDiffWithinAt
      fun _ hy => hy).contMDiffAt hmem
  have hD : HasMFDerivAt (𝓡∂ 2) (𝓡∂ 2) (g ∘ k) 0
      ((mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) g s (0, 0)).comp K) :=
    (HasMFDerivWithinAt.comp (0 : EuclideanHalfSpace 2)
      (hg.mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
      hk.hasMFDerivWithinAt fun _ hy => hy).hasMFDerivAt hmem
  have hK : Injective K := fun v w hvw => by
    obtain ⟨h0, h1⟩ := Prod.ext_iff.1 hvw
    ext i
    fin_cases i
    exacts [h0, h1]
  have h1 := Manifold.HalfSpace.nhds_le_map_of_isBoundaryPoint (hgk.of_le (by simp)) ?_ ?_ ?_
  · refine mem_of_superset (h1 (image_mem_map hmem)) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact mem_image_of_mem g hy
  · rw [hD.mfderiv]
    have h2 : Injective ((mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) g s (0, 0)).comp K) := hd.comp hK
    exact ⟨h2, (surjective_of_injective hd).comp
      ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := (K : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ × ℝ)) (by simp [Module.finrank_prod])).1 hK)⟩
  · exact Manifold.isBoundaryPoint_halfSpace_self_iff.2 rfl
  · have h2 : Continuous fun y : EuclideanHalfSpace 2 => y.1 1 := by fun_prop
    filter_upwards [(h2.tendsto' 0 0 rfl).eventually hb] with y hy hyb
    have h3 : k y = (0, y.1 1) := Prod.ext (Manifold.isBoundaryPoint_halfSpace_self_iff.1 hyb) rfl
    rw [comp_apply, h3]
    exact hy

variable [IsManifold (𝓡∂ 2) ∞ F] {n m : ℕ} {c : Fin n → ℝ × ℝ → F} {a : Fin m → ℝ × ℝ → F}

/-- **Bands on a surface are neighbourhoods of their centre lines.** -/
theorem bandSystemSet_mem_nhds (h : IsBandSystem (𝓡∂ 2) c a) {x : F} (hx : x ∈ relCoreSet c a) :
    bandSystemSet c a ∈ 𝓝 x := by
  have hI : Icc (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
  rcases hx with ⟨i, s, rfl⟩ | ⟨j, t, h0, h1, rfl⟩
  · refine mem_of_superset (image_mem_nhds_of_injective (h.1.1 i (s, 0)) (h.1.2.2.1 i s 0 (by simp))
      (prod_mem_nhds univ_mem hI)) ?_
    rintro _ ⟨p, hp, rfl⟩
    exact Or.inl ⟨i, p.1, p.2, abs_le.2 hp.2, rfl⟩
  · refine mem_of_superset (?_ : a j '' bandRect ∈ 𝓝 (a j (t, 0)))
      ((subset_iUnion (fun j => a j '' bandRect) j).trans subset_union_right)
    have hz : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := mem_of_mem_nhds hI
    have hend : ∀ {t : ℝ}, t = 0 ∨ t = 1 → ∀ᶠ s in 𝓝 (0 : ℝ), a j (t, s) ∈ (𝓡∂ 2).boundary F :=
      fun ht => by
        filter_upwards [hI] with s hs
        refine (h.2.2.2.2.1 j _ ⟨?_, hs⟩).2 ht
        rcases ht with rfl | rfl <;> simp
    have hnear : ∀ᶠ p in 𝓝 ((0 : ℝ), (0 : ℝ)), 0 ≤ p.1 → p ∈ bandRect := by
      filter_upwards [prod_mem_nhds (Iio_mem_nhds one_pos) hI] with p hp h0
      exact ⟨⟨h0, le_of_lt hp.1⟩, hp.2⟩
    rcases h0.eq_or_lt with rfl | h0
    · exact image_mem_nhds_of_boundary (h.2.1 j _ ⟨⟨le_rfl, h1⟩, hz⟩) hnear
        (h.2.2.1 j _ ⟨⟨le_rfl, h1⟩, hz⟩) (hend (.inl rfl))
    rcases h1.eq_or_lt with rfl | h1
    · -- the rectangle run through backwards
      let ρ : ℝ × ℝ → ℝ × ℝ := fun p => (1 - p.1, p.2)
      have hρ : HasFDerivAt ρ ((-ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          (ContinuousLinearMap.snd ℝ ℝ ℝ)) (0, 0) :=
        (hasFDerivAt_fst.const_sub 1).prodMk hasFDerivAt_snd
      have hm : MapsTo ρ bandRect bandRect := fun p hp =>
        ⟨⟨sub_nonneg.2 hp.1.2, sub_le_self _ hp.1.1⟩, hp.2⟩
      have hρ0 : ρ (0, 0) = (1, 0) := Prod.ext (sub_zero _) rfl
      have h0R : ((0 : ℝ), (0 : ℝ)) ∈ bandRect := ⟨⟨le_rfl, zero_le_one⟩, hz⟩
      have h2 := image_mem_nhds_of_boundary (g := a j ∘ ρ) (s := bandRect)
        (((h.2.1 j).comp (f := ρ) ((contDiff_const.sub contDiff_fst).prodMk
          contDiff_snd).contMDiff.contMDiffOn hm) _ h0R) hnear ?_ ?_
      · rw [comp_apply, hρ0, image_comp] at h2
        exact mem_of_superset h2 (image_mono hm.image_subset)
      · have h3 := ((h.2.1 j _ (hm h0R)).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt.comp
          (0, 0) hρ.hasFDerivWithinAt.hasMFDerivWithinAt hm
        rw [h3.mfderivWithin (((uniqueDiffOn_Icc one_pos).prod (uniqueDiffOn_Icc (by norm_num))) _
          h0R).uniqueMDiffWithinAt]
        exact (h.2.2.1 j _ (hm h0R)).comp fun v w hvw => by
          obtain ⟨h4, h5⟩ := Prod.ext_iff.1 hvw
          exact Prod.ext (neg_injective h4) h5
      · simpa [ρ] using hend (.inr rfl)
    · have hR : bandRect ∈ 𝓝 (t, (0 : ℝ)) := prod_mem_nhds (Icc_mem_nhds h0 h1) hI
      have hp := mem_of_mem_nhds hR
      have hd := h.2.2.1 j _ hp
      rw [mfderivWithin_of_mem_nhds hR] at hd
      exact image_mem_nhds_of_injective ((h.2.1 j _ hp).contMDiffAt hR) hd hR

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- **Thin bands lie near their centre lines**: the levels near the middle of a system of bands lie
in every set which is a neighbourhood of the centre lines. -/
theorem eventually_levels_subset (h : IsBandSystem (𝓡∂ 2) c a) {U : Set F}
    (hU : ∀ x ∈ relCoreSet c a, U ∈ 𝓝 x) : ∀ᶠ s in 𝓝 (0 : ℝ), (∀ i t, c i (t, s) ∈ U) ∧
      ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, a j (t, s) ∈ U := by
  refine (eventually_all.2 fun i => ?_).and (eventually_all.2 fun j => ?_)
  · have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, c i (t, s) ∈ U :=
      isCompact_Icc.eventually_forall_of_forall_eventually fun t _ =>
        ((h.1.1 i).continuous.comp continuous_swap).continuousAt (hU _ (Or.inl ⟨i, t, rfl⟩))
    filter_upwards [h1] with s hs t
    have h2 : Function.Periodic (fun t => c i (t, s)) 1 := fun t => h.1.2.1 i t s
    obtain ⟨t', ht', e⟩ := h2.exists_mem_Ico₀ one_pos t
    exact e ▸ hs t' (Ico_subset_Icc_self ht')
  · have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, (t, s) ∈ bandRect → a j (t, s) ∈ U :=
      isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => by
        have h2 := (h.2.1 j).continuousOn (t, 0) ⟨ht, by norm_num, zero_le_one⟩
          (hU _ (Or.inr ⟨j, t, ht.1, ht.2, rfl⟩))
        exact (continuous_swap.tendsto (0, t)).eventually
          (mem_nhdsWithin_iff_eventually.1 (mem_map.1 h2))
    filter_upwards [h1, Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) zero_lt_one] with s hs hs' t ht
    exact hs t ht ⟨ht, hs'⟩

end MixedLemmas.Skein
