import Canon.Other.Proofs.Lemmas.Manifold.ConvexBody
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Sheet
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutGlue.ProductCut
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.SheetDisc

/-!
# A disc sheet as a meridian disc

A sheet that is a disc is the middle disc of a meridian chart of the piece, in which the plane is
the zero set of the imaginary part of the sheet map.

## Main results

* `Canon.Sutured.Piece.IsSheet.exists_discChart`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {P : Piece N} {φ : N → ℂ}

/-- A disc sheet is the middle disc of a meridian chart of the piece. -/
theorem IsSheet.exists_discChart (hφ : P.IsSheet φ)
    (hdisc : Nonempty (P.sheet φ ≃ₜ closedBall (0 : ℂ) 1)) :
    ∃ e : OpenPartialHomeomorph (ℂ × ℝ) N, Chartwise.IsMeridianChart P.height e ∧
      (∀ p ∈ e.source, 0 < (φ (e p)).re ∧ ((φ (e p)).im = 0 ↔ p.2 = 0)) ∧
      (fun z => e (z, 0)) '' closedBall 0 1 = P.sheet φ := by
  classical
  have : SecondCountableTopology N :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  obtain ⟨d⟩ := hdisc
  let f : ℂ → N := fun w => if hw : w ∈ closedBall (0 : ℂ) 1 then d.symm ⟨w, hw⟩
    else d.symm ⟨0, mem_closedBall_self zero_le_one⟩
  have hf : ∀ w (hw : w ∈ closedBall (0 : ℂ) 1), f w = d.symm ⟨w, hw⟩ := fun w hw => dif_pos hw
  have hfS : f '' closedBall 0 1 = P.sheet φ := by
    refine Subset.antisymm ?_ fun y hy => ⟨d ⟨y, hy⟩, (d ⟨y, hy⟩).2, by
      rw [hf _ (d ⟨y, hy⟩).2, Subtype.coe_eta, d.symm_apply_apply]⟩
    rintro _ ⟨w, hw, rfl⟩
    rw [hf w hw]
    exact (d.symm ⟨w, hw⟩).2
  have hfd : IsDiscMap f := by
    refine ⟨?_, fun a ha b hb hab => ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      exact (continuous_subtype_val.comp d.symm.continuous).congr fun w => (hf w w.2).symm
    · rw [hf a ha, hf b hb] at hab
      exact congrArg Subtype.val (d.symm.injective (Subtype.ext hab))
  obtain ⟨-, hb⟩ := isTopologicalManifoldWithBoundary_levelPart P.isCompactSide hφ.contMDiff_im
    (isOpen_lt continuous_const (Complex.continuous_re.comp hφ.contMDiff.continuous)) hφ.sheet_eq
    hφ.isCompact_sheet (fun x hx => hφ.regular x hx.1 hx.2)
    (fun x hx h0 => surjective_mfderiv_swap_pair (hφ.contMDiff_im.mdifferentiableAt (by simp))
      (P.isCompactSide.contMDiff.mdifferentiableAt (by simp))
      (hφ.transverse x h0 hx.2))
  have hedge : ∀ w ∈ sphere (0 : ℂ) 1, P.height (f w) = 0 := fun w hw => by
    have hwc := sphere_subset_closedBall hw
    have h := mem_image_of_mem d.symm
      ((mem_manifoldBoundary_closedDisc_iff ⟨w, hwc⟩).2 (mem_sphere_zero_iff_norm.1 hw))
    rw [image_manifoldBoundary d.symm, hb] at h
    rw [hf w hwc]
    exact h
  have hre : IsOpen {x : N | 0 < (φ x).re} :=
    isOpen_lt continuous_const (Complex.continuous_re.comp hφ.contMDiff.continuous)
  set O : Set N := {x | 0 < (φ x).re} ∩
    interior {x | (φ x).im = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) x ≠ 0}
  have hsheet : ∀ x ∈ P.sheet φ, x ∈ O ∧ (φ x).im = 0 := fun x hx => by
    refine ⟨⟨by simp [hx.2], mem_interior_iff_mem_nhds.2 ?_⟩, by simp [hx.2]⟩
    exact (eventually_mfderiv_ne_zero hφ.contMDiff_im (hφ.regular x hx.1 hx.2)).mono
      fun y hy _ => hy
  have hfm : ∀ z ∈ closedBall (0 : ℂ) 1, f z ∈ P.sheet φ := fun z hz =>
    hfS ▸ mem_image_of_mem f hz
  obtain ⟨σ, e, hσ, he, htgt, hplane, hin⟩ := Chartwise.exists_meridianChart_of_levelDisc
    (hre.inter isOpen_interior) hφ.contMDiff_im (fun x hx =>
      interior_subset (s := {x | (φ x).im = 0 →
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) x ≠ 0}) hx.2)
    P.isCompactSide.contMDiff hfd (fun z hz => hsheet _ (hfm z hz)) hedge fun z hz h0 =>
      surjective_mfderiv_swap_pair (hφ.contMDiff_im.mdifferentiableAt (by simp))
        (P.isCompactSide.contMDiff.mdifferentiableAt (by simp))
        (hφ.transverse _ h0 (hfm z hz).2)
  rw [hfS] at hin
  have h1 : σ = 1 := by
    have h0 := (he.pos_iff ((0 : ℂ), (0 : ℝ))
      (he.disc_subset ⟨mem_closedBall_self zero_le_one, rfl⟩)).2 (by simp)
    rcases hσ with rfl | rfl
    · rfl
    · simp only [neg_one_mul] at h0
      linarith [(hin 0 (mem_closedBall_self zero_le_one)).1]
  subst h1
  simp only [one_mul] at he
  refine ⟨e, he, fun p hp => ⟨(htgt (e.map_source hp)).1, hplane p hp⟩, ?_⟩
  set S : Set N := (fun z => e (z, 0)) '' closedBall 0 1
  have hsub : S ⊆ P.sheet φ := image_subset_iff.2 hin
  have hSc : IsCompact S := (isCompact_closedBall _ _).image_of_continuousOn
    (e.continuousOn.comp (by fun_prop) fun z hz => he.disc_subset ⟨hz, rfl⟩)
  have hmeet : P.sheet φ ∩ e.target ⊆ S := fun x hx => by
    have hp := e.map_target hx.2
    have h2 : (e.symm x).2 = 0 := (hplane _ hp).1 (by
      rw [e.right_inv hx.2]; exact (hsheet x hx.1).2)
    refine ⟨(e.symm x).1, mem_closedBall_zero_iff.2 ?_, ?_⟩
    · have h3 := he.pos_iff _ hp
      have h4 := he.eq_zero_iff _ hp
      rw [e.right_inv hx.2] at h3 h4
      rcases (show 0 ≤ P.height x from hx.1.1).eq_or_lt with h | h
      · exact (h4.1 h.symm).le
      · exact (h3.1 h).le
    · show e ((e.symm x).1, 0) = x
      rw [← h2]
      exact e.right_inv hx.2
  have hconn : IsPreconnected (P.sheet φ) :=
    hfS ▸ (convex_closedBall (0 : ℂ) 1).isPreconnected.image _ hfd.continuousOn
  refine Subset.antisymm hsub fun x hx => ?_
  by_contra hxS
  obtain ⟨y, hy, hyT, hyS⟩ := hconn e.target Sᶜ e.open_target hSc.isClosed.isOpen_compl
    (fun z _ => (em (z ∈ S)).imp (fun ⟨w, hw, hwz⟩ =>
      hwz ▸ e.map_source (he.disc_subset ⟨hw, rfl⟩)) id)
    ⟨e (0, 0), hsub ⟨0, mem_closedBall_self zero_le_one, rfl⟩,
      e.map_source (he.disc_subset ⟨mem_closedBall_self zero_le_one, rfl⟩)⟩ ⟨x, hx, hxS⟩
  exact hyS (hmeet ⟨hy, hyT⟩)

end Canon.Sutured.Piece

end
