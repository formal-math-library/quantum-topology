/-
Every puncture of a finite set of punctures has a loop around it.
-/
import Canon.Lemmas.Skein.RogerYang.Span.Ends
import Canon.Lemmas.Skein.RogerYang.Span.Merge.Ball
import Canon.Lemmas.Skein.BandFamilyMap
import Canon.Lemmas.Skein.RibbonGrid
import Canon.Lemmas.Surface.Cut.WallCut

/-!
# Loops around punctures on any surface

In a chart centred at a puncture the image of the standard flat annulus under a puncture ball is
a knot that goes once around that puncture.  In particular closed surfaces with finitely many
punctures have instances of the puncture relation.

## Main result

* `Skein.RogerYang.exists_isPunctureLoopUnion_empty`.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.RogerYang

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar]

/-- For a finite set of punctures, each puncture has a small loop around it added to the empty
link, and this loop is not the empty link. -/
theorem exists_isPunctureLoopUnion_empty (o : Manifold.Orientation (𝓡 2) Sbar) {V : Set Sbar}
    (hV : V.Finite) {v : Sbar} (hv : v ∈ V) :
    ∃ P : Link V, IsPunctureLoopUnion o v (Link.empty V) P ∧ P ≠ Link.empty V := by
  obtain ⟨χ, hχ⟩ := Straighten.exists_isEndChart (V := V) v
    (hV.subset sdiff_subset).isClosed
  obtain ⟨σ, r₀, -, hr₀, H⟩ := Merge.exists_isPunctureBall o hχ hv
  obtain ⟨φ, hφ, -, -⟩ := H r₀ ⟨hr₀, le_rfl⟩ id contDiff_id fun t => by simp
  obtain ⟨hball, ψ, h, -, -, -, hfib⟩ := id hφ
  have hsub : standardAnnulus ⊆ standardBall := by
    rintro p ⟨h2, -, h⟩ k
    have h0 := mul_self_nonneg (p 0)
    have h1 := mul_self_nonneg (p 1)
    refine abs_le.2 ?_
    fin_cases k <;> constructor <;> simp <;> nlinarith
  obtain ⟨n, b, hb, he⟩ := RibbonCurl.annulusLink.exists_bands_image hball.1
    (hball.2.2.mono (RibbonCurl.coe_annulusLink ▸ hsub))
    (fun x _ => hball.2.1.injective_mfderiv x)
    (fun _ _ => BoundarylessManifold.isInteriorPoint)
  rw [RibbonCurl.coe_annulusLink] at he
  have hmiss : ∀ p ∈ bandSet b, p.1 ∉ V := by
    rw [← he]
    rintro _ ⟨q, hq, rfl⟩ hqV
    obtain ⟨h0, h1⟩ := (hfib q (hsub hq)).1 hqV
    have h := hq.2.1
    rw [h0, h1] at h
    norm_num at h
  let P : Link V := ⟨bandSet b, n, 0, b, fun j => j.elim0, ⟨hb, hmiss, fun j => j.elim0,
    fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0,
    by simp [arcBandSet]⟩, by simp [bandSystemSet, arcBandSet]⟩
  refine ⟨P, ⟨φ, hφ, disjoint_empty _, ?_⟩, fun e => ?_⟩
  · exact (empty_union _).symm ▸ he.symm
  · have hmem : φ !₂[(1 : ℝ), 0, 0] ∈ P.1 := by
      show _ ∈ bandSet b
      rw [← he]
      exact ⟨_, by simp [standardAnnulus], rfl⟩
    rw [e] at hmem
    exact hmem.elim

end Skein.RogerYang
