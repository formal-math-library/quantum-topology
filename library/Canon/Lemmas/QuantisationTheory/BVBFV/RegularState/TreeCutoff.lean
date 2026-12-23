/-
Forms on the blow-up space and forms in tree coordinates.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.OnePoint.Piece
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularState.TreeReading

/-!
# Forms of compact support in a tree chart

A smooth form on the blow-up space with compact support in the domain of a tree chart is, on the
configurations, a smooth form of compact support in the tree coordinates, and conversely.

## Main results

* `QuantisationTheory.BVBFV.TreeChart.exists_reading_blowupPull_eq`: from the blow-up space to
  coordinates.
* `QuantisationTheory.BVBFV.TreeChart.exists_blowupPull`: from coordinates to the blow-up space.
-/

open Module Set Function Filter
open scoped Manifold ContDiff Topology
open FieldTheoryResults.BVBFV _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.TreeChart

variable {n m d D : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ε : N → EuclideanSpace ℝ (Fin D)} (C : TreeChart (n := n) ε m)

/-- The coordinates whose extended blow-up lies in the domain. -/
def region : Set (PowerVector n m) :=
  C.coords ∩ C.blowup ⁻¹' C.domain

omit [IsManifold (𝓡 n) ∞ N] in
theorem isOpen_region : IsOpen C.region :=
  C.contDiffOn_blowup.continuousOn.isOpen_inter_preimage C.isOpen_coords C.isOpen_domain

/-- **A form on the blow-up space in tree coordinates**, cut off. -/
theorem exists_reading_blowupPull_eq (h₁ : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ∞ ε)
    (h₂ : Injective ε)
    {Θ : BlowupSpace D m → BlowupSpace D m [⋀^Fin d]→L[ℝ] ℝ} (hΘ : ContDiff ℝ ∞ Θ)
    (hΘc : HasCompactSupport Θ) (hsupp : tsupport Θ ⊆ C.domain) :
    ∃ K : PowerVector n m → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ,
      ContDiff ℝ ∞ K ∧ HasCompactSupport K ∧ tsupport K ⊆ C.region ∧
        ∀ q ∈ C.inner, C.reading (blowupPull ε Θ) q = K q := by
  have hK : IsCompact (C.toCoords '' tsupport Θ) :=
    hΘc.isCompact.image_of_continuousOn (C.contDiffOn_toCoords.continuousOn.mono hsupp)
  obtain ⟨L, hL, hKL, hLc⟩ := exists_compact_between hK C.isOpen_coords
    (by rintro _ ⟨z, hz, rfl⟩; exact C.mapsTo_toCoords (hsupp hz))
  obtain ⟨χ, hχ, -, hχ1, hχ0⟩ := exists_contDiff_one_nhds_of_subset_interior hK.isClosed hKL
  set K : PowerVector n m → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ := fun q =>
    χ q • (Θ (C.blowup q)).compContinuousLinearMap (fderiv ℝ C.blowup q)
  have hts : tsupport K ⊆ L := closure_minimal (fun q (hq : K q ≠ 0) => by_contra fun h => hq (by
    simp only [K, hχ0 q h, zero_smul])) hL.isClosed
  refine ⟨K, contDiff_of_tsupport_subset C.isOpen_coords (hχ.contDiffOn.smul
    (Manifold.contDiff_alternating_compContinuousLinearMap.comp_contDiffOn
      ((hΘ.comp_contDiffOn C.contDiffOn_blowup).prodMk
        (C.contDiffOn_blowup.fderiv_of_isOpen C.isOpen_coords (by simp))))) (hts.trans hLc),
    IsCompact.of_isClosed_subset hL (isClosed_tsupport _) hts, fun q hq => ⟨hLc (hts hq), ?_⟩,
    fun q hq => ?_⟩
  · refine hsupp (by_contra fun h => notMem_tsupport_iff_eventuallyEq.2 ?_ hq)
    filter_upwards [(C.contDiffOn_blowup.continuousOn.continuousAt
      (C.isOpen_coords.mem_nhds (hLc (hts hq)))).eventually
        (notMem_tsupport_iff_eventuallyEq.1 h)] with q' hq'
    simp only [K, hq', Pi.zero_apply]
    exact smul_zero _
  · rw [reading_blowupPull h₁ h₂ Θ hq]
    by_cases h0 : Θ (C.blowup q) = 0
    · simp only [K, h0]
      exact (smul_zero _).symm
    · have hz := subset_tsupport Θ h0
      simp only [K, hχ1.self_of_nhdsSet q ⟨_, hz, toCoords_blowup hq (hsupp hz)⟩, one_smul]

/-- **A form in tree coordinates on the blow-up space.** -/
theorem exists_blowupPull (h₁ : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ∞ ε)
    (h₂ : Injective ε)
    {G : PowerVector n m → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ} (hG : ContDiffOn ℝ ∞ G C.coords)
    {Z : Set (PowerVector n m)} (hZ : IsCompact Z) (hZC : Z ⊆ C.region)
    (hGZ : ∀ q ∈ C.inner, G q ≠ 0 → q ∈ Z) :
    ∃ Θ : BlowupSpace D m → BlowupSpace D m [⋀^Fin d]→L[ℝ] ℝ,
      ContDiff ℝ ∞ Θ ∧ tsupport Θ ⊆ C.domain ∧
        ∀ q ∈ C.inner, C.reading (blowupPull ε Θ) q = G q := by
  have hK : IsCompact (C.blowup '' Z) :=
    hZ.image_of_continuousOn (C.contDiffOn_blowup.continuousOn.mono fun q hq => (hZC hq).1)
  obtain ⟨L, hL, hKL, hLd⟩ := exists_compact_between hK C.isOpen_domain
    (by rintro _ ⟨q, hq, rfl⟩; exact (hZC hq).2)
  obtain ⟨χ, hχ, -, hχ1, hχ0⟩ := exists_contDiff_one_nhds_of_subset_interior hK.isClosed hKL
  have hχs : tsupport χ ⊆ C.domain :=
    (closure_minimal (fun z (hz : χ z ≠ 0) => by_contra fun h => hz (hχ0 z h)) hL.isClosed).trans
      hLd
  set Θ : BlowupSpace D m → BlowupSpace D m [⋀^Fin d]→L[ℝ] ℝ := fun z =>
    χ z • (G (C.toCoords z)).compContinuousLinearMap (fderiv ℝ C.toCoords z)
  have hts : tsupport Θ ⊆ C.domain := (tsupport_smul_subset_left _ _).trans hχs
  refine ⟨Θ, contDiff_of_tsupport_subset C.isOpen_domain (hχ.contDiffOn.smul
    (Manifold.contDiff_alternating_compContinuousLinearMap.comp_contDiffOn
      ((hG.comp C.contDiffOn_toCoords C.mapsTo_toCoords).prodMk
        (C.contDiffOn_toCoords.fderiv_of_isOpen C.isOpen_domain (by simp))))) hts, hts,
    fun q hq => ?_⟩
  rw [reading_blowupPull h₁ h₂ Θ hq]
  by_cases hd : C.blowup q ∈ C.domain
  · have hev : C.toCoords ∘ C.blowup =ᶠ[𝓝 q] id := by
      filter_upwards [C.isOpen_inner.mem_nhds hq, C.isOpen_region.mem_nhds ⟨hq.1, hd⟩] with q' h h'
      exact toCoords_blowup h h'.2
    have hD := fderiv_comp q ((C.contDiffOn_toCoords.contDiffAt (C.isOpen_domain.mem_nhds
      hd)).differentiableAt (by simp)) ((C.contDiffOn_blowup.contDiffAt
        (C.isOpen_coords.mem_nhds hq.1)).differentiableAt (by simp))
    rw [hev.fderiv_eq, fderiv_id] at hD
    have h1 : (Θ (C.blowup q)).compContinuousLinearMap (fderiv ℝ C.blowup q) =
        χ (C.blowup q) • G q := by
      refine Eq.trans (b := χ (C.blowup q) • (G (C.toCoords (C.blowup q))).compContinuousLinearMap
        ((fderiv ℝ C.toCoords (C.blowup q)).comp (fderiv ℝ C.blowup q))) rfl ?_
      rw [← hD, toCoords_blowup hq hd]
      rfl
    rw [h1]
    by_cases h0 : G q = 0
    · rw [h0, smul_zero]
    · rw [hχ1.self_of_nhdsSet _ ⟨q, hGZ q hq h0, rfl⟩, one_smul]
  · have h0 : G q = 0 := by_contra fun h => hd (hZC (hGZ q hq h)).2
    have h1 : Θ (C.blowup q) = 0 := image_eq_zero_of_notMem_tsupport fun h => hd (hts h)
    rw [h0, h1]
    rfl

end QuantisationTheory.BVBFV.TreeChart

end
