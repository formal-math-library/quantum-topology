/-
Components of the intersection of two transverse meridional surfaces.
-/
import Canon.Lemmas.TopManifold.BoundaryCharts
import Canon.Published5.IntersectionGraph

/-!
# Arcs in which two meridional surfaces meet

Two transverse meridional surfaces meet in arcs and circles. An arc with its endpoints in the
boundary that lies in both surfaces is one of them: near each of its points the surfaces are two
coordinate planes of a half-space, and the arc covers a part of the line in which these meet.

## Main results

* `Links5.LevelGraph.component_eq_image`: such an arc is a component of the intersection.

This file contains auxiliary lemmas only.
-/

open Set Topology
open Published5 (MeridionalSurface)
open Published5.MeridionalSurface (IsTransverse component)

noncomputable section

namespace Links5.LevelGraph

/-- An injective continuous function on an interval is open onto its image near each interior point,
and so it is at an endpoint where it has its minimum zero. -/
theorem exists_isOpen_subset_image {g : ℝ → ℝ} {a b t : ℝ} (hab : a < b) (ht : t ∈ Icc a b)
    {J : Set ℝ} (hJ : J ∈ 𝓝 t) (hg : ContinuousOn g (J ∩ Icc a b)) (hinj : InjOn g (J ∩ Icc a b))
    (h0 : ∀ s ∈ J ∩ Icc a b, 0 ≤ g s) (hend : t = a ∨ t = b → g t = 0) :
    ∃ W, IsOpen W ∧ g t ∈ W ∧ ∀ r ∈ W, 0 ≤ r → r ∈ g '' (J ∩ Icc a b) := by
  obtain ⟨ε, hε, hεJ⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hJ
  rw [Real.closedBall_eq_Icc] at hεJ
  by_cases h : t = a ∨ t = b
  · obtain ⟨w, hw, hwt, hwε⟩ : ∃ w ∈ Icc a b, w ≠ t ∧ w ∈ Icc (t - ε) (t + ε) := by
      rcases h with rfl | rfl
      · have h1 : t < min b (t + ε) := lt_min hab (by linarith)
        exact ⟨min b (t + ε), ⟨h1.le, min_le_left _ _⟩, h1.ne', by linarith, min_le_right _ _⟩
      · have h1 : max a (t - ε) < t := max_lt hab (by linarith)
        exact ⟨max a (t - ε), ⟨le_max_left _ _, h1.le⟩, h1.ne, le_max_right _ _, by linarith⟩
    have hK : uIcc t w ⊆ J ∩ Icc a b := subset_inter
      ((uIcc_subset_Icc ⟨by linarith, by linarith⟩ hwε).trans hεJ) (uIcc_subset_Icc ht hw)
    have hgw : 0 < g w := lt_of_le_of_ne (h0 w (hK right_mem_uIcc)) fun h1 =>
      hwt (hinj (hK right_mem_uIcc) (hK left_mem_uIcc) (h1.symm.trans (hend h).symm))
    refine ⟨Iio (g w), isOpen_Iio, by rwa [mem_Iio, hend h], fun r hr hr0 => ?_⟩
    have h1 := intermediate_value_uIcc (hg.mono hK)
    rw [hend h, uIcc_of_le hgw.le] at h1
    exact image_mono hK (h1 ⟨hr0, (mem_Iio.1 hr).le⟩)
  · have hta : a < t := lt_of_le_of_ne ht.1 fun h1 => h (Or.inl h1.symm)
    have htb : t < b := lt_of_le_of_ne ht.2 fun h1 => h (Or.inr h1)
    obtain ⟨δ, hδ, hδε, hδa, hδb⟩ : ∃ δ > 0, δ ≤ ε ∧ δ ≤ t - a ∧ δ ≤ b - t :=
      ⟨min ε (min (t - a) (b - t)), by simp [hε, hta, htb], by simp, by simp, by simp⟩
    have hK : Icc (t - δ) (t + δ) ⊆ J ∩ Icc a b := subset_inter
      ((Icc_subset_Icc (by linarith) (by linarith)).trans hεJ)
      (Icc_subset_Icc (by linarith) (by linarith))
    have h1 : t - δ ∈ Icc (t - δ) (t + δ) := left_mem_Icc.2 (by linarith)
    have h2 : t ∈ Icc (t - δ) (t + δ) := ⟨by linarith, by linarith⟩
    have h3 : t + δ ∈ Icc (t - δ) (t + δ) := right_mem_Icc.2 (by linarith)
    rcases (hg.mono hK).strictMonoOn_of_injOn_Icc' (by linarith) (hinj.mono hK) with hm | hm
    · exact ⟨Ioo (g (t - δ)) (g (t + δ)), isOpen_Ioo,
        ⟨hm h1 h2 (by linarith), hm h2 h3 (by linarith)⟩, fun r hr _ => image_mono hK
          (intermediate_value_Icc (by linarith) (hg.mono hK) (Ioo_subset_Icc_self hr))⟩
    · exact ⟨Ioo (g (t + δ)) (g (t - δ)), isOpen_Ioo,
        ⟨hm h2 h3 (by linarith), hm h1 h2 (by linarith)⟩, fun r hr _ => image_mono hK
          (intermediate_value_Icc' (by linarith) (hg.mono hK) (Ioo_subset_Icc_self hr))⟩

variable {M M' X : Type*} [TopologicalSpace M] [TopologicalSpace M'] [TopologicalSpace X]
  {ν : Circle × ℂ → M} {ν' : Circle × ℂ → M'} {P : MeridionalSurface ν X}
  {Q : MeridionalSurface ν' X}

/-- An arc in the intersection of two transverse surfaces with its ends in the boundary is open in
the intersection. -/
theorem exists_isOpen_inter_subset (hPQ : IsTransverse P Q) {α : ℝ → X} (hα : Continuous α)
    {a b : ℝ} (hab : a < b) (hinj : InjOn α (Icc a b))
    (hm : MapsTo α (Icc a b) (P.surface ∩ Q.surface)) (ha : α a ∈ TopManifold.boundary 3 X)
    (hb : α b ∈ TopManifold.boundary 3 X) {t : ℝ} (ht : t ∈ Icc a b) :
    ∃ U, IsOpen U ∧ α t ∈ U ∧ U ∩ (P.surface ∩ Q.surface) ⊆ α '' Icc a b := by
  obtain ⟨Φ, hΦ, h⟩ := hPQ (α t) (hm ht)
  have key : ∀ y ∈ Φ.source, ∀ z ∈ Φ.source, y ∈ P.surface ∩ Q.surface →
      z ∈ P.surface ∩ Q.surface → (Φ y).1 0 = (Φ z).1 0 → y = z := by
    intro y hy z hz hy' hz' h0
    refine Φ.injOn hy hz (Subtype.ext (PiLp.ext fun i => ?_))
    fin_cases i
    · exact h0
    · exact ((h y hy).1.1 hy'.1).trans ((h z hz).1.1 hz'.1).symm
    · exact ((h y hy).2.1 hy'.2).trans ((h z hz).2.1 hz'.2).symm
  have hJ : α ⁻¹' Φ.source ∈ 𝓝 t := hα.continuousAt (Φ.open_source.mem_nhds hΦ)
  have hc : Continuous fun v : EuclideanHalfSpace 3 => v.1 0 := by fun_prop
  obtain ⟨W, hW, htW, hWr⟩ := exists_isOpen_subset_image (g := fun s => (Φ (α s)).1 0) hab ht hJ
    (hc.comp_continuousOn (Φ.continuousOn.comp hα.continuousOn fun s hs => hs.1))
    (fun s hs s' hs' h0 => hinj hs.2 hs'.2 (key _ hs.1 _ hs'.1 (hm hs.2) (hm hs'.2) h0))
    (fun s _ => (Φ (α s)).2) (by
      rintro (rfl | rfl)
      · exact (TopManifold.Charts.mem_boundary_iff_of_mem_source Φ hΦ).1 ha
      · exact (TopManifold.Charts.mem_boundary_iff_of_mem_source Φ hΦ).1 hb)
  refine ⟨_, Φ.isOpen_inter_preimage (hW.preimage hc), ⟨hΦ, htW⟩, fun y hy => ?_⟩
  obtain ⟨s, hs, hsy⟩ := hWr _ hy.1.2 (Φ y).2
  exact ⟨s, hs.2, key _ hs.1 _ hy.1.1 (hm hs.2) hy.2 hsy⟩

/-- A compact subset of a meridional surface is closed. -/
theorem isClosed_of_subset_surface {K : Set X} (hK : IsCompact K) (h : K ⊆ P.surface) :
    IsClosed K := by
  obtain ⟨-, j, hj⟩ := P.isPlanar
  have : T2Space P.surface := hj.t2Space
  have h1 : IsClosedEmbedding ((↑) : P.surface → X) :=
    P.isProperSubmanifold.2.1.isClosedEmbedding_subtypeVal
  have h2 := h1.isClosedMap _ (h1.isCompact_preimage hK).isClosed
  rwa [Subtype.image_preimage_coe, inter_eq_right.2 h] at h2

/-- **An arc in the intersection of two transverse surfaces with its ends in the boundary is a
component of the intersection.** -/
theorem component_eq_image (hPQ : IsTransverse P Q) {α : ℝ → X} (hα : Continuous α)
    {a b : ℝ} (hab : a < b) (hinj : InjOn α (Icc a b))
    (hm : MapsTo α (Icc a b) (P.surface ∩ Q.surface)) (ha : α a ∈ TopManifold.boundary 3 X)
    (hb : α b ∈ TopManifold.boundary 3 X) : component P Q (α a) = α '' Icc a b := by
  set A := α '' Icc a b
  have ha' : α a ∈ A := mem_image_of_mem _ (left_mem_Icc.2 hab.le)
  have hsub : A ⊆ P.surface ∩ Q.surface := hm.image_subset
  have hA : IsClosed A := isClosed_of_subset_surface (isCompact_Icc.image hα) fun y hy =>
    (hsub hy).1
  refine Subset.antisymm ?_
    ((isPreconnected_Icc.image α hα.continuousOn).subset_connectedComponentIn ha' hsub)
  have h1 : A ⊆ ⋃₀ {U | IsOpen U ∧ U ∩ (P.surface ∩ Q.surface) ⊆ A} := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨U, hU, htU, hUA⟩ := exists_isOpen_inter_subset hPQ hα hab hinj hm ha hb ht
    exact ⟨U, ⟨hU, hUA⟩, htU⟩
  have h2 : ∀ y ∈ component P Q (α a), y ∈ ⋃₀ {U | IsOpen U ∧ U ∩ (P.surface ∩ Q.surface) ⊆ A} →
      y ∈ A := fun y hy ⟨U, hU, hyU⟩ => hU.2 ⟨hyU, connectedComponentIn_subset _ _ hy⟩
  rcases isPreconnected_iff_subset_of_disjoint.1 (isPreconnected_connectedComponentIn
    (F := P.surface ∩ Q.surface) (x := α a)) _ Aᶜ (isOpen_sUnion fun U hU => hU.1) hA.isOpen_compl
    (fun y _ => (em (y ∈ A)).imp (fun h => h1 h) id)
    (eq_empty_of_forall_notMem fun y hy => hy.2.2 (h2 y hy.1 hy.2.1)) with h | h
  · exact fun y hy => h2 y hy (h hy)
  · exact absurd ha' (h (mem_connectedComponentIn (hsub ha')))

end Links5.LevelGraph

end
