/-
The two ends of an arc in adapted coordinates.
-/
import Canon.Lemmas.Skein.MullerShift.ArcChart
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# The ends of an arc as a graph

In coordinates `(z, c)` adapted to a band the second coordinate increases along the core near
both ends, so the two ends of the core and the segment between them form one graph `z = ℓ c`.
Near the ends the direction of the band across the core, taken modulo the core, has a nonzero
first coordinate close to a constant.

## Main statements

* `Skein.IsArcChart.exists_graph`: the graph.
* `Skein.IsArcChart.exists_normal`: the direction across the core near the two ends.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Skein

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- The middle of a band in coordinates. -/
def coreCoord (κ : S × ℝ → ℂ × ℝ) (b : ℝ × ℝ → S × ℝ) (t : ℝ) : ℂ × ℝ :=
  κ (b (t, 0))

/-- The differential of a band in coordinates, at a point of its middle. -/
def bandCoordDeriv (κ : S × ℝ → ℂ × ℝ) (b : ℝ × ℝ → S × ℝ) (t : ℝ) : ℝ × ℝ →L[ℝ] ℂ × ℝ :=
  fderivWithin ℝ (κ ∘ b) bandRect (t, 0)

/-- The first coordinate of the direction across the core, taken modulo the core. -/
def acrossCore (κ : S × ℝ → ℂ × ℝ) (b : ℝ × ℝ → S × ℝ) (t : ℝ) : ℂ :=
  (bandCoordDeriv κ b t (0, 1)).1 -
    ((bandCoordDeriv κ b t (0, 1)).2 / (bandCoordDeriv κ b t (1, 0)).2) •
      (bandCoordDeriv κ b t (1, 0)).1

namespace IsArcChart

variable {x₀ : S} {h₀ h₁ R : ℝ} {O : Set (S × ℝ)} {κ : S × ℝ → ℂ × ℝ} {χ : ℂ × ℝ → S × ℝ}
  {b : ℝ × ℝ → S × ℝ}

/-- The band in coordinates is smooth where it lies in the domain of the coordinates. -/
theorem contDiffWithinAt_comp_band (h : IsArcChart x₀ h₀ h₁ R O κ χ)
    (hb : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ b bandRect) :
    ContDiffOn ℝ ∞ (κ ∘ b) (bandRect ∩ b ⁻¹' O) :=
  contMDiffOn_iff_contDiffOn.1
    (h.contMDiffOn_toCoord.comp (hb.mono inter_subset_left) fun _ hp => hp.2)

/-- The part of the rectangle over the coordinates is a neighbourhood within the rectangle of
each of its points. -/
theorem inter_preimage_mem_nhdsWithin (h : IsArcChart x₀ h₀ h₁ R O κ χ)
    (hb : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ b bandRect) {p : ℝ × ℝ}
    (hp : p ∈ bandRect) (hpO : b p ∈ O) : bandRect ∩ b ⁻¹' O ∈ 𝓝[bandRect] p :=
  inter_mem self_mem_nhdsWithin
    ((hb.continuousOn.continuousWithinAt hp).preimage_mem_nhdsWithin (h.isOpen.mem_nhds hpO))

/-- A point of the coordinates which is not on `re = 0` lies over the interior. -/
theorem re_pos_of_notMem_boundary (h : IsArcChart x₀ h₀ h₁ R O κ χ) {y : S × ℝ} (hy : y ∈ O)
    (hi : y ∉ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S × ℝ)) : 0 < (κ y).1.re := by
  obtain ⟨hk, hky⟩ := h.toCoord_mem y hy
  refine lt_of_le_of_ne hk.1 fun he => hi ?_
  rw [← hky]
  exact (h.boundary_iff _ hk).2 he.symm

/-- **The two ends and the segment form a graph.** -/
theorem exists_graph (h : IsArcChart x₀ h₀ h₁ R O κ χ)
    (hb : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ b bandRect)
    (hbd : ∀ p ∈ bandRect, b p ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) ↔ p.1 = 0 ∨ p.1 = 1)
    (hend₀ : b (0, 0) = (x₀, h₀)) (hend₁ : b (1, 0) = (x₀, h₁)) {t₀ : ℝ} (ht₀ : 0 < t₀)
    (ht₀' : t₀ < 1 / 4)
    (h0 : ∀ t ∈ Icc 0 t₀, b (t, 0) ∈ O ∧
      0 < derivWithin (fun t => (κ (b (t, 0))).2) (Icc 0 t₀) t)
    (h1 : ∀ t ∈ Icc (1 - t₀) 1, b (t, 0) ∈ O ∧
      0 < derivWithin (fun t => (κ (b (t, 0))).2) (Icc (1 - t₀) 1) t) :
    ∃ ℓ : ℝ → ℂ, Continuous ℓ ∧ (∀ u ∈ Icc (0 : ℝ) 1, ℓ u = 0) ∧
      (∀ u, u ∉ Icc (0 : ℝ) 1 → 0 < (ℓ u).re) ∧ (∀ u, 0 ≤ (ℓ u).re ∧ ‖ℓ u‖ < R) ∧
      StrictMonoOn (fun t => (coreCoord κ b t).2) (Icc 0 t₀) ∧
      StrictMonoOn (fun t => (coreCoord κ b t).2) (Icc (1 - t₀) 1) ∧
      coreCoord κ b 0 = (0, 1) ∧ coreCoord κ b 1 = (0, 0) ∧
      ∀ t, t ∈ Icc 0 t₀ ∪ Icc (1 - t₀) 1 → ℓ (coreCoord κ b t).2 = (coreCoord κ b t).1 := by
  classical
  set G := coreCoord κ b
  have hin : MapsTo (fun t : ℝ => ((t, 0) : ℝ × ℝ)) (Icc 0 1) bandRect :=
    fun t ht => ⟨ht, by norm_num, by norm_num⟩
  have hc0 : Icc 0 t₀ ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right (by linarith)
  have hc1 : Icc (1 - t₀) 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_left (by linarith)
  have hcont : ∀ {A : Set ℝ}, A ⊆ Icc (0 : ℝ) 1 → (∀ t ∈ A, b (t, 0) ∈ O) → ContinuousOn G A :=
    fun hA hAO => h.contMDiffOn_toCoord.continuousOn.comp
      (hb.continuousOn.comp (by fun_prop) (hin.mono_left hA)) hAO
  have hG0 : ContinuousOn G (Icc 0 t₀) := hcont hc0 fun t ht => (h0 t ht).1
  have hG1 : ContinuousOn G (Icc (1 - t₀) 1) := hcont hc1 fun t ht => (h1 t ht).1
  have he0 : G 0 = (0, 1) := by
    have := (h.toCoord_segment 1).2
    rw [show h₁ + (h₀ - h₁) * 1 = h₀ by ring, ← hend₀] at this
    exact this
  have he1 : G 1 = (0, 0) := by
    have := (h.toCoord_segment 0).2
    rw [show h₁ + (h₀ - h₁) * 0 = h₁ by ring, ← hend₁] at this
    exact this
  have hm0 : StrictMonoOn (fun t => (G t).2) (Icc 0 t₀) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (continuous_snd.comp_continuousOn hG0)
      fun t ht => ?_
    rw [interior_Icc] at ht
    rw [← derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
    exact (h0 t (Ioo_subset_Icc_self ht)).2
  have hm1 : StrictMonoOn (fun t => (G t).2) (Icc (1 - t₀) 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (continuous_snd.comp_continuousOn hG1)
      fun t ht => ?_
    rw [interior_Icc] at ht
    rw [← derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
    exact (h1 t (Ioo_subset_Icc_self ht)).2
  -- the two branches and the segment
  set cL := (G (1 - t₀)).2
  set cR := (G t₀).2
  have hcL : cL < 0 := by
    have := hm1 ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith : 1 - t₀ < 1)
    simpa [he1] using this
  have hcR : 1 < cR := by
    have := hm0 ⟨le_rfl, ht₀.le⟩ ⟨ht₀.le, le_rfl⟩ ht₀
    simpa [he0] using this
  set K₁ : Set (ℂ × ℝ) := G '' Icc (1 - t₀) 1
  set K₀ : Set (ℂ × ℝ) := G '' Icc 0 t₀
  set Kₘ : Set (ℂ × ℝ) := (fun u : ℝ => ((0 : ℂ), u)) '' Icc 0 1
  set K := K₁ ∪ Kₘ ∪ K₀
  have hK : IsCompact K := ((isCompact_Icc.image_of_continuousOn hG1).union
    (isCompact_Icc.image (by fun_prop))).union (isCompact_Icc.image_of_continuousOn hG0)
  have hK1 : ∀ p ∈ K₁, p.2 ∈ Icc cL 0 ∧ (p.2 = 0 → p = (0, 0)) := by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨⟨hm1.monotoneOn ⟨le_rfl, by linarith⟩ ht ht.1, ?_⟩, fun he => ?_⟩
    · have := hm1.monotoneOn ht ⟨by linarith, le_rfl⟩ ht.2
      simpa [he1] using this
    · have : t = 1 := hm1.injOn ht ⟨by linarith, le_rfl⟩ (by simpa [he1] using he)
      rw [this, he1]
  have hK0 : ∀ p ∈ K₀, p.2 ∈ Icc 1 cR ∧ (p.2 = 1 → p = (0, 1)) := by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨⟨?_, hm0.monotoneOn ht ⟨ht₀.le, le_rfl⟩ ht.2⟩, fun he => ?_⟩
    · have := hm0.monotoneOn ⟨le_rfl, ht₀.le⟩ ht ht.1
      simpa [he0] using this
    · have : t = 0 := hm0.injOn ht ⟨le_rfl, ht₀.le⟩ (by simpa [he0] using he)
      rw [this, he0]
  have hKinj : InjOn Prod.snd K := by
    have key : ∀ p ∈ K, ∀ q ∈ K, p.2 = q.2 → p = q := by
      have hmid : ∀ p ∈ Kₘ, p.2 ∈ Icc (0 : ℝ) 1 ∧ p = (0, p.2) := by
        rintro _ ⟨u, hu, rfl⟩
        exact ⟨hu, rfl⟩
      have h11 : ∀ p ∈ K₁, ∀ q ∈ K₁, p.2 = q.2 → p = q := by
        rintro _ ⟨t, ht, rfl⟩ _ ⟨t', ht', rfl⟩ he
        rw [hm1.injOn ht ht' he]
      have h00 : ∀ p ∈ K₀, ∀ q ∈ K₀, p.2 = q.2 → p = q := by
        rintro _ ⟨t, ht, rfl⟩ _ ⟨t', ht', rfl⟩ he
        rw [hm0.injOn ht ht' he]
      have h1m : ∀ p ∈ K₁, ∀ q ∈ Kₘ, p.2 = q.2 → p = q := by
        intro p hp q hq he
        have e : p.2 = 0 := le_antisymm (hK1 p hp).1.2 (he ▸ (hmid q hq).1.1)
        rw [(hK1 p hp).2 e, (hmid q hq).2, ← he, e]
      have h0m : ∀ p ∈ K₀, ∀ q ∈ Kₘ, p.2 = q.2 → p = q := by
        intro p hp q hq he
        have e : p.2 = 1 := le_antisymm (he ▸ (hmid q hq).1.2) (hK0 p hp).1.1
        rw [(hK0 p hp).2 e, (hmid q hq).2, ← he, e]
      have h10 : ∀ p ∈ K₁, ∀ q ∈ K₀, p.2 = q.2 → p = q := fun p hp q hq he => by
        linarith [(hK1 p hp).1.2, (hK0 q hq).1.1]
      rintro p ((hp | hp) | hp) q ((hq | hq) | hq) he
      · exact h11 p hp q hq he
      · exact h1m p hp q hq he
      · exact h10 p hp q hq he
      · exact (h1m q hq p hp he.symm).symm
      · rw [(hmid p hp).2, (hmid q hq).2, he]
      · exact (h0m q hq p hp he.symm).symm
      · exact (h10 q hq p hp he.symm).symm
      · exact h0m p hp q hq he
      · exact h00 p hp q hq he
    exact fun p hp q hq => key p hp q hq
  have himg : Prod.snd '' K = Icc cL cR := by
    refine Subset.antisymm ?_ fun u hu => ?_
    · rintro _ ⟨p, (hp | ⟨u, hu, rfl⟩) | hp, rfl⟩
      · exact ⟨(hK1 p hp).1.1, by linarith [(hK1 p hp).1.2]⟩
      · exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
      · exact ⟨by linarith [(hK0 p hp).1.1], (hK0 p hp).1.2⟩
    · rcases le_total u 0 with h' | h'
      · obtain ⟨t, ht, he⟩ := intermediate_value_Icc (by linarith : 1 - t₀ ≤ 1)
          (continuous_snd.comp_continuousOn hG1) ⟨hu.1, by simpa [he1] using h'⟩
        exact ⟨G t, Or.inl (Or.inl ⟨t, ht, rfl⟩), he⟩
      rcases le_total u 1 with h'' | h''
      · exact ⟨(0, u), Or.inl (Or.inr ⟨u, ⟨h', h''⟩, rfl⟩), rfl⟩
      · obtain ⟨t, ht, he⟩ := intermediate_value_Icc ht₀.le
          (continuous_snd.comp_continuousOn hG0) ⟨by simpa [he0] using h'', hu.2⟩
        exact ⟨G t, Or.inr ⟨t, ht, rfl⟩, he⟩
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  let proj : K → Icc cL cR := fun p => ⟨p.1.2, himg ▸ mem_image_of_mem _ p.2⟩
  have hproj : Continuous proj := (continuous_snd.comp continuous_subtype_val).subtype_mk _
  have hbij : Function.Bijective proj := by
    refine ⟨fun p q hpq => Subtype.ext (hKinj p.2 q.2 (congrArg Subtype.val hpq)), fun u => ?_⟩
    obtain ⟨p, hp, he⟩ := (himg.symm ▸ u.2 : (u : ℝ) ∈ Prod.snd '' K)
    exact ⟨⟨p, hp⟩, Subtype.ext he⟩
  let e := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective proj hbij) hproj
  have hLR : cL ≤ cR := by linarith
  let ℓ : ℝ → ℂ := fun u => (e.symm (projIcc cL cR hLR u)).1.1
  have hval : ∀ p ∈ K, ℓ p.2 = p.1 := by
    intro p hp
    have hu : p.2 ∈ Icc cL cR := himg ▸ mem_image_of_mem _ hp
    show (e.symm (projIcc cL cR hLR p.2)).1.1 = p.1
    rw [projIcc_of_mem hLR hu, show (⟨p.2, hu⟩ : Icc cL cR) = e ⟨p, hp⟩ from rfl,
      e.symm_apply_apply]
  have hKdom : ∀ p ∈ K, 0 ≤ p.1.re ∧ ‖p.1‖ < R ∧ (p.2 ∉ Icc (0 : ℝ) 1 → 0 < p.1.re) := by
    rintro p ((⟨t, ht, rfl⟩ | ⟨u, hu, rfl⟩) | ⟨t, ht, rfl⟩)
    · have hk := (h.toCoord_mem _ (h1 t ht).1).1
      refine ⟨hk.1, hk.2, fun hn => h.re_pos_of_notMem_boundary (h1 t ht).1 fun hbo => hn ?_⟩
      rcases (hbd _ (hin (hc1 ht))).1 hbo with he | he
      · linarith [ht.1, show t = 0 from he]
      · rw [show t = 1 from he, he1]
        simp
    · exact ⟨le_of_eq (by simp), by simpa using h.pos, fun hn => absurd hu hn⟩
    · have hk := (h.toCoord_mem _ (h0 t ht).1).1
      refine ⟨hk.1, hk.2, fun hn => h.re_pos_of_notMem_boundary (h0 t ht).1 fun hbo => hn ?_⟩
      rcases (hbd _ (hin (hc0 ht))).1 hbo with he | he
      · rw [show t = 0 from he, he0]
        simp
      · linarith [ht.2, show t = 1 from he]
  refine ⟨ℓ, continuous_fst.comp (continuous_subtype_val.comp
    (e.symm.continuous.comp continuous_projIcc)), fun u hu => ?_, fun u hu => ?_, fun u => ?_,
    hm0, hm1, he0, he1, fun t ht => ?_⟩
  · exact hval (0, u) (Or.inl (Or.inr ⟨u, hu, rfl⟩))
  · set p := e.symm (projIcc cL cR hLR u)
    refine (hKdom p.1 p.2).2.2 ?_
    have hp2 : (p.1.2 : ℝ) = projIcc cL cR hLR u := congrArg Subtype.val (e.apply_symm_apply _)
    rw [hp2]
    intro h01
    apply hu
    rcases le_or_gt u cL with h' | h'
    · rw [projIcc_of_le_left hLR h'] at h01
      linarith [show (0 : ℝ) ≤ cL from h01.1]
    rcases le_or_gt cR u with h'' | h''
    · rw [projIcc_of_right_le hLR h''] at h01
      linarith [show cR ≤ (1 : ℝ) from h01.2]
    rwa [projIcc_of_mem hLR ⟨h'.le, h''.le⟩] at h01
  · exact ⟨(hKdom _ (e.symm (projIcc cL cR hLR u)).2).1,
      (hKdom _ (e.symm (projIcc cL cR hLR u)).2).2.1⟩
  · rcases ht with ht | ht
    · exact hval _ (Or.inr ⟨t, ht, rfl⟩)
    · exact hval _ (Or.inl (Or.inl ⟨t, ht, rfl⟩))

/-- **The direction across the core near an end.**  Near the end `t = e` of a band whose ends
are vertical over `x₀`, and where the second coordinate increases along the core, the first
coordinate of the direction across the core, modulo the core, stays in an open half-plane. -/
theorem exists_normal (h : IsArcChart x₀ h₀ h₁ R O κ χ)
    (hb : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ b bandRect)
    (hinj : ∀ p ∈ bandRect,
      Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) b bandRect p))
    {t : ℝ} (ht : t ∈ ({0, 1} : Set ℝ)) (hvert : ∀ s ∈ Icc (-1 : ℝ) 1, (b (t, s)).1 = x₀)
    (htO : b (t, 0) ∈ O) (hd : 0 < derivWithin (fun τ => (κ (b (τ, 0))).2) (Icc 0 1) t) :
    ∃ P : ℂ, ∀ᶠ τ in 𝓝[Icc 0 1] t, b (τ, 0) ∈ O ∧ 0 < (bandCoordDeriv κ b τ (1, 0)).2 ∧
      0 < (acrossCore κ b τ * (starRingEnd ℂ) P).re ∧
      HasFDerivWithinAt (κ ∘ b) (bandCoordDeriv κ b τ) bandRect (τ, 0) := by
  classical
  have htI : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> simp
  have hp : ((t, 0) : ℝ × ℝ) ∈ bandRect := ⟨htI, by norm_num, by norm_num⟩
  have hnb := h.inter_preimage_mem_nhdsWithin hb hp htO
  obtain ⟨U, hU, htU, hUs⟩ := mem_nhdsWithin.1 hnb
  have hsm : ContDiffOn ℝ ∞ (κ ∘ b) (U ∩ bandRect) :=
    (h.contDiffWithinAt_comp_band hb).mono hUs
  have hud : UniqueDiffOn ℝ (U ∩ bandRect) := by
    rw [inter_comm]
    exact HalfPlaneBand.uniqueDiffOn_bandRect.inter hU
  have hDc : ContinuousWithinAt (fun p => fderivWithin ℝ (κ ∘ b) (U ∩ bandRect) p)
      (U ∩ bandRect) (t, 0) :=
    hsm.continuousOn_fderivWithin hud (by simp) _ ⟨htU, hp⟩
  have hDeq : ∀ p ∈ U ∩ bandRect, fderivWithin ℝ (κ ∘ b) (U ∩ bandRect) p =
      fderivWithin ℝ (κ ∘ b) bandRect p := fun p hq => by
    rw [inter_comm]
    exact fderivWithin_inter (hU.mem_nhds hq.1)
  have hF : ∀ p ∈ U ∩ bandRect,
      HasFDerivWithinAt (κ ∘ b) (fderivWithin ℝ (κ ∘ b) bandRect p) bandRect p := fun p hq =>
    (((hsm.differentiableOn (by simp)) p hq).mono_of_mem_nhdsWithin (by
      rw [inter_comm]
      exact inter_mem_nhdsWithin _ (hU.mem_nhds hq.1))).hasFDerivWithinAt
  set D := bandCoordDeriv κ b t
  have hD : HasFDerivWithinAt (κ ∘ b) D bandRect (t, 0) := hF _ ⟨htU, hp⟩
  have hDinj : Function.Injective D := by
    have hχ : MDifferentiableWithinAt 𝓘(ℝ, ℂ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) χ (arcBox R)
        (κ (b (t, 0))) :=
      (h.contMDiffOn_ofCoord _ (h.toCoord_mem _ htO).1).mdifferentiableWithinAt (by simp)
    have hcomp := hχ.hasMFDerivWithinAt.comp (t, (0 : ℝ))
      (hD.hasMFDerivWithinAt.mono (inter_subset_left : bandRect ∩ b ⁻¹' O ⊆ bandRect))
      (by intro p hq; exact (h.toCoord_mem _ hq.2).1)
    have hcomp' := (hcomp.congr_of_eventuallyEq (f₁ := b)
      (eventually_of_mem self_mem_nhdsWithin fun p hq => ((h.toCoord_mem _ hq.2).2).symm)
      ((h.toCoord_mem _ htO).2).symm).mono_of_mem_nhdsWithin hnb
    have hb' := hcomp'.mfderivWithin (HalfPlaneBand.uniqueDiffOn_bandRect _ hp).uniqueMDiffWithinAt
    intro v w hvw
    refine hinj (t, 0) hp ?_
    rw [hb']
    show (mfderivWithin 𝓘(ℝ, ℂ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) χ (arcBox R) (κ (b (t, 0)))) (D v) =
      (mfderivWithin 𝓘(ℝ, ℂ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) χ (arcBox R) (κ (b (t, 0)))) (D w)
    rw [hvw]
  have hline : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ D' : ℝ × ℝ →L[ℝ] ℂ × ℝ,
      HasFDerivWithinAt (κ ∘ b) D' bandRect (τ, 0) →
        HasDerivWithinAt (fun τ => (κ (b (τ, 0))).2) (D' (1, 0)).2 (Icc 0 1) τ := by
    intro τ _ D' hD'
    exact (ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivWithinAt τ
      (hD'.comp_hasDerivWithinAt (x := τ) (f := fun τ : ℝ => ((τ, 0) : ℝ × ℝ))
        ((hasDerivWithinAt_id _ _).prodMk (hasDerivWithinAt_const _ _ (0 : ℝ)))
        fun τ hτ => ⟨hτ, by norm_num, by norm_num⟩)
  have hc : 0 < (D (1, 0)).2 := by
    rwa [(hline t htI D hD).derivWithin (uniqueDiffOn_Icc one_pos t htI)] at hd
  have hz : (D (0, 1)).1 = 0 := by
    have hd1 : HasDerivWithinAt (fun s : ℝ => (κ (b (t, s))).1) (D (0, 1)).1
        (Icc (-1 : ℝ) 1 ∩ (fun s : ℝ => b (t, s)) ⁻¹' O) 0 :=
      ((ContinuousLinearMap.fst ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivWithinAt 0
        (hD.comp_hasDerivWithinAt (x := (0 : ℝ)) (f := fun s : ℝ => ((t, s) : ℝ × ℝ))
          ((hasDerivWithinAt_const _ _ t).prodMk (hasDerivWithinAt_id _ _))
          fun s hs => ⟨htI, hs⟩)).mono inter_subset_left
    have hval : ∀ s, s ∈ Icc (-1 : ℝ) 1 → (κ (b (t, s))).1 = 0 := by
      intro s hs
      obtain ⟨u, hu⟩ : ∃ u, (b (t, s)).2 = h₁ + (h₀ - h₁) * u := by
        by_cases hh : h₀ - h₁ = 0
        · exfalso
          have e0 := h.toCoord_segment 0
          have e1 := h.toCoord_segment 1
          rw [hh, zero_mul] at e0 e1
          exact zero_ne_one (congrArg Prod.snd (e0.2.symm.trans e1.2))
        · exact ⟨((b (t, s)).2 - h₁) / (h₀ - h₁), by field_simp; ring⟩
      rw [show b (t, s) = (x₀, h₁ + (h₀ - h₁) * u) from Prod.ext (hvert s hs) hu,
        (h.toCoord_segment u).2]
    have hd2 : HasDerivWithinAt (fun s : ℝ => (κ (b (t, s))).1) 0
        (Icc (-1 : ℝ) 1 ∩ (fun s : ℝ => b (t, s)) ⁻¹' O) 0 :=
      (hasDerivWithinAt_const _ _ (0 : ℂ)).congr (fun s hs => hval s hs.1)
        (hval 0 ⟨by norm_num, by norm_num⟩)
    have hu : UniqueDiffWithinAt ℝ (Icc (-1 : ℝ) 1 ∩ (fun s : ℝ => b (t, s)) ⁻¹' O) 0 := by
      refine ((uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1)) 0
        ⟨by norm_num, by norm_num⟩).mono_nhds ?_
      refine (nhdsWithin_inter_of_mem' ?_).ge
      exact (hb.continuousOn.comp (f := fun s : ℝ => ((t, s) : ℝ × ℝ)) (by fun_prop)
        (fun s hs => ⟨htI, hs⟩)).continuousWithinAt ⟨by norm_num, by norm_num⟩
        |>.preimage_mem_nhdsWithin (h.isOpen.mem_nhds htO)
    exact hu.eq_deriv _ hd1 hd2
  have hP : acrossCore κ b t ≠ 0 := by
    intro h0'
    have hv2 : (D (0, 1)).2 ≠ 0 := fun h2 => by
      have := congrArg Prod.snd (hDinj ((Prod.ext hz h2 : D (0, 1) = 0).trans (map_zero D).symm))
      simp at this
    rw [acrossCore, hz, zero_sub, neg_eq_zero, smul_eq_zero] at h0'
    rcases h0' with h0' | h0'
    · exact (div_ne_zero hv2 hc.ne') h0'
    · have hw : D ((D (0, 1)).2 • ((1 : ℝ), (0 : ℝ)) - (D (1, 0)).2 • ((0 : ℝ), (1 : ℝ))) =
          D 0 := by
        rw [map_sub, map_smul, map_smul, map_zero]
        exact Prod.ext (by simp [h0', hz, D]) (by simp [mul_comm])
      have := congrArg Prod.fst (hDinj hw)
      simp at this
      exact hv2 this
  refine ⟨acrossCore κ b t, ?_⟩
  have hmap : Tendsto (fun τ : ℝ => ((τ, 0) : ℝ × ℝ)) (𝓝[Icc 0 1] t)
      (𝓝[U ∩ bandRect] (t, 0)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨((continuous_id.prodMk continuous_const).tendsto _).mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds ((hU.preimage (continuous_id.prodMk continuous_const)).mem_nhds htU)]
      with τ h1 h2
    exact ⟨h2, h1, by norm_num, by norm_num⟩
  have hcontD : ContinuousWithinAt (fun τ => bandCoordDeriv κ b τ) (Icc 0 1) t := by
    have h1 : Tendsto (fun τ : ℝ => fderivWithin ℝ (κ ∘ b) (U ∩ bandRect) (τ, 0))
        (𝓝[Icc 0 1] t) (𝓝 (fderivWithin ℝ (κ ∘ b) (U ∩ bandRect) (t, 0))) := hDc.tendsto.comp hmap
    rw [hDeq _ ⟨htU, hp⟩] at h1
    refine h1.congr' ?_
    filter_upwards [tendsto_nhdsWithin_iff.1 hmap |>.2] with τ hτ
    exact hDeq _ hτ
  have happly : ∀ v : ℝ × ℝ, ContinuousWithinAt (fun τ => bandCoordDeriv κ b τ v) (Icc 0 1) t :=
    fun v => (ContinuousLinearMap.apply ℝ (ℂ × ℝ) v).continuous.continuousAt.comp_continuousWithinAt
      hcontD
  have hcontP : ContinuousWithinAt (acrossCore κ b) (Icc 0 1) t :=
    (continuous_fst.continuousAt.comp_continuousWithinAt (happly _)).sub
      (((continuous_snd.continuousAt.comp_continuousWithinAt (happly _)).div
        (continuous_snd.continuousAt.comp_continuousWithinAt (happly _)) hc.ne').smul
        (continuous_fst.continuousAt.comp_continuousWithinAt (happly _)))
  have hpos : 0 < (acrossCore κ b t * (starRingEnd ℂ) (acrossCore κ b t)).re := by
    rw [Complex.mul_conj, Complex.ofReal_re]
    exact Complex.normSq_pos.2 hP
  filter_upwards [(continuous_snd.continuousAt.comp_continuousWithinAt
      (happly (1, 0))).eventually_const_lt hc,
    (Complex.continuous_re.continuousAt.comp_continuousWithinAt
      (hcontP.mul continuousWithinAt_const)).eventually_const_lt hpos,
    tendsto_nhdsWithin_iff.1 hmap |>.2] with τ h1 h2 h3
  exact ⟨(hUs h3).2, h1, h2, hF _ h3⟩

end IsArcChart

end Skein

end
