import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Circles
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Crossed.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.BandCoordinates

/-!
# Circles of a crossed sheet on the discs

A sheet that crosses the cores of a frame in cross-sections can be swapped for one that crosses
them in some of the same cross-sections, meets the rim of the discs in the same points and has no
circle on the discs.

Route: the swap to arcs keeps the sheet near what is left of it on the cores, and a cross-section
is connected, being a disc, so it stays or goes as a whole.

## Main results

* `Canon.Sutured.Frame.isPreconnected_section`
* `Canon.Sutured.Frame.exists_swap_arcs_sectioned`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.Frame

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [T2Space N] [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N]
  {O : Set N} {P : Piece N} {F : Frame O P} {φ φ₁ : N → ℂ}

/-- The cross-sections of a band are connected. -/
theorem isPreconnected_section {i : Fin F.card} {η t : ℝ} (hη : 0 < η)
    (hhk : ∀ x, P.height x ∈ Icc 0 η → F.core i x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, F.core i y)) x))
    (hdh : ∀ x, P.height x ∈ Icc 0 η → 0 ≤ F.core i x →
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height x ≠ 0) (ht : t ∈ Icc 0 η) :
    IsPreconnected {x | P.height x = t ∧ 0 ≤ F.core i x} := by
  obtain ⟨m⟩ := F.mouth i
  have hk := (F.isStage i).isCompactSide.contMDiff
  obtain ⟨E, -, hEs, -, hE, hEsurj, -⟩ := exists_bandCoordinates P.isCompactSide.contMDiff hk
    (q := fun _ => (0 : ℝ)) contMDiff_const hη
    (P.isCompact_side.of_isClosed_subset ((isClosed_Icc.preimage P.continuous_height).inter
      (isClosed_le continuous_const hk.continuous)) fun x hx => hx.1.1)
    (Z := ∅) isClosed_empty P.isCompactSide.regular (F.core_transverse i) hdh hhk
    (fun x hx => hx.elim) (fun x hx => hx.elim) (fun x hx => hx.elim) m
  have heq : {x | P.height x = t ∧ 0 ≤ F.core i x} =
      (fun z => E (z, t)) '' closedBall (0 : ℂ) 1 := by
    refine Subset.antisymm (fun x hx => ?_) ?_
    · obtain ⟨z, hz, hzx⟩ := hEsurj x (hx.1 ▸ ht) hx.2
      exact ⟨z, hz, hx.1 ▸ hzx⟩
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨h1, h2, -⟩ := (hE (z, t) ⟨hz, ht⟩).self_of_nhds
      exact ⟨h1, h2.2 (mem_closedBall_zero_iff.1 hz)⟩
  rw [heq]
  exact (convex_closedBall _ _).isPreconnected.image _
    (hEs.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn

/-- A sheet that is the same near its points on a sectioned core is sectioned by some of the
sections. -/
theorem IsSectioned.of_eventuallyEq {i : Fin F.card} (h : F.IsSectioned φ i)
    (hφ₁ : Continuous φ₁)
    (hev : ∀ x, 0 ≤ P.height x → 0 ≤ F.core i x → φ₁ x = 1 → φ₁ =ᶠ[𝓝 x] φ) :
    F.IsSectioned φ₁ i ∧
      (P.height '' {x | 0 ≤ P.height x ∧ 0 ≤ F.core i x ∧ φ₁ x = 1}).ncard ≤
        (P.height '' {x | 0 ≤ P.height x ∧ 0 ≤ F.core i x ∧ φ x = 1}).ncard := by
  classical
  obtain ⟨η, hη, hhk, hdh, T, hT, hiff, hclimb⟩ := h
  have hsub : {x | 0 ≤ P.height x ∧ 0 ≤ F.core i x ∧ φ₁ x = 1} ⊆
      {x | 0 ≤ P.height x ∧ 0 ≤ F.core i x ∧ φ x = 1} := fun x ⟨h0, hi, h1⟩ =>
    ⟨h0, hi, (hev x h0 hi h1).eq_of_nhds ▸ h1⟩
  have hfin : (P.height '' {x | 0 ≤ P.height x ∧ 0 ≤ F.core i x ∧ φ x = 1}).Finite :=
    T.finite_toSet.subset (by
      rintro _ ⟨x, ⟨h0, hi, h1⟩, rfl⟩
      exact (hiff x h0 hi).1 h1)
  refine ⟨⟨η, hη, hhk, hdh,
    T.filter fun t => ∃ y, P.height y = t ∧ 0 ≤ F.core i y ∧ φ₁ y = 1,
    (Finset.coe_subset.2 (Finset.filter_subset _ _)).trans hT, fun x h0 hi => ⟨fun h1 => ?_,
      fun hx => ?_⟩, fun x h0 hi h1 => ?_⟩, ncard_le_ncard (image_mono hsub) hfin⟩
  · exact Finset.mem_filter.2 ⟨(hiff x h0 hi).1 (hsub ⟨h0, hi, h1⟩).2.2, x, rfl, hi, h1⟩
  · obtain ⟨ht, y, hy, hyi, hy1⟩ := Finset.mem_filter.1 hx
    -- the ones of the new map are open and closed in the section
    set S := {z | P.height z = P.height x ∧ 0 ≤ F.core i z}
    have hS1 : ∀ z ∈ S, φ z = 1 := fun z hz => (hiff z (hz.1 ▸ h0) hz.2).2 (hz.1 ▸ ht)
    by_contra hx1
    obtain ⟨z, hzS, hz, hz1⟩ := isPreconnected_section hη hhk hdh
      (Ioo_subset_Icc_self (hT ht)) (interior {z | φ₁ z = φ z}) {z | φ₁ z ≠ 1} isOpen_interior
      (isOpen_ne_fun hφ₁ continuous_const)
      (fun z hz => (em (φ₁ z = 1)).imp
        (fun h1 => mem_interior_iff_mem_nhds.2 (hev z (hz.1 ▸ h0) hz.2 h1)) id)
      ⟨y, ⟨hy, hyi⟩, mem_interior_iff_mem_nhds.2 (hev y (hy ▸ h0) hyi hy1)⟩
      ⟨x, ⟨rfl, hi⟩, hx1⟩
    have hzφ : z ∈ {w | φ₁ w = φ w} := interior_subset hz
    exact hz1 ((hzφ : φ₁ z = φ z).trans (hS1 z hzS))
  · obtain ⟨a, ha, hda⟩ := hclimb x h0 hi (hsub ⟨h0, hi, h1⟩).2.2
    exact ⟨a, ha, ((hev x h0 hi h1).fun_comp Complex.im).mfderiv_eq.trans hda⟩

variable [SimplyConnectedSpace N]

/-- **The swap of a crossed sheet.** A sheet that crosses a frame can be swapped for one that
crosses it in no more sections, meets the rim of the discs in the same points and all whose
components on the discs reach the edge or a core. -/
theorem exists_swap_arcs_sectioned (hN : IsOrientableManifold 3 N) (h : F.IsCrossed φ)
    (hφ : P.IsSheet φ) (hm : P.MeetsEdge φ) :
    ∃ φ₁, P.IsSwapOf φ φ₁ ∧ F.IsCrossed φ₁ ∧ F.sectionCount φ₁ ≤ F.sectionCount φ ∧
      F.rimCount φ₁ = F.rimCount φ ∧ ∀ x ∈ discSet P F.core F.disc, φ₁ x = 1 →
        (connectedComponentIn (discSet P F.core F.disc ∩ φ₁ ⁻¹' {1}) x ∩
          {y | P.height y = 0 ∨ ∃ i, F.core i y = 0}).Nonempty := by
  obtain ⟨φ₁, hφ₁, hm₁, hfree, hedge, hθ, hχ, htr, htre, harcs, hev⟩ :=
    F.isCoredDiscSystem.exists_swap_arcs_off_mouths hN hφ hm (fun i x h0 hi h1 => by
      obtain ⟨η, -, -, -, T, hT, hiff, -⟩ := h.sectioned i
      exact absurd ((hiff x h0.ge hi).1 h1) fun ht => (hT ht).1.ne' h0)
      h.transverse h.transverse_edge
  have hsec := fun i => (h.sectioned i).of_eventuallyEq hφ₁.contMDiff.continuous
    fun x h0 hi h1 => hev x ⟨h0, h1⟩ (.inr (.inr ⟨i, hi⟩))
  refine ⟨φ₁, ⟨hφ₁, hm₁, hedge, hθ, .inr hfree, hχ⟩,
    ⟨fun i => (hsec i).1, fun i => let ⟨η, h1, h2, h3⟩ := h.upright i
      ⟨η, h1, h2, fun x h0 hi hx => h3 x h0 hi
        ((hev x ⟨h0, hx⟩ (.inr (.inr ⟨i, hi⟩))).eq_of_nhds.symm.trans hx)⟩, htr, htre,
      fun x hx hs h1 => h.off_sutures x hx hs ((hedge hs.1).symm.trans h1)⟩,
    Finset.sum_le_sum fun i _ => (hsec i).2, ?_, harcs⟩
  unfold rimCount
  congr 1
  exact Set.ext fun x => and_congr_right fun hx => by simp [hedge hx.2]

end Canon.Sutured.Frame

end
