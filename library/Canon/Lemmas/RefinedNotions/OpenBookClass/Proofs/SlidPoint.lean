/-
A point slid along the frontier of a side of a three-manifold.
-/
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.AxesExist
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.SurfaceFlow
import Canon.Lemmas.Manifold.SupportedHomogeneity
import Canon.Manifold.CompactIsotopy

/-!
# Points slid on a placed surface

A point of the frontier of a side of a three-manifold can be carried to another point of a connected
open part of the frontier.  An isotopy of the manifold does it, which keeps the side and moves
nothing on the frontier outside this part.

* `RefinedNotions.OpenBookClass.exists_isotopy_apply_eq`: the isotopy.
-/

open Set Function FloerAnalysis FloerAnalysis.Link
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions.OpenBookClass

/-- **A point slides on a placed surface** to another point of a connected open set. -/
theorem exists_isotopy_apply_eq {M : Canon.ClosedOrientedManifold 3} {U : Set M.carrier} {S : Type}
    [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] [IsManifold 𝓘(ℂ) ω S]
    {e : S → M.carrier} (hU : MOV.IsSide U) (hemb : Topology.IsEmbedding e)
    (he : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ e)
    (himm : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) e x)) (hr : range e = frontier U) {C : Set S}
    (hC : IsOpen C) (hCc : IsPreconnected C) {p q : S} (hp : p ∈ C) (hq : q ∈ C) :
    ∃ (h : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S) (Φ : ℝ → M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier),
      h p = q ∧ (∀ y ∉ C, h y = y) ∧ Manifold.IsCompactlySupportedIsotopy (𝓡 3) Φ ∧
        (∀ t, Φ t '' U = U) ∧ ∀ y, Φ 1 (e y) = e (h y) := by
  have := hemb.t2Space
  rcases eq_or_ne p q with rfl | hpq
  · exact ⟨.refl _ _ _, fun _ => .refl _ _ _, rfl, fun _ _ => rfl,
      ⟨contMDiff_snd, rfl, ∅, isCompact_empty, fun _ _ _ => rfl⟩, fun _ => image_id U, fun _ => rfl⟩
  obtain ⟨ψ, O, hψ, hO, hψp, hψq, hψC⟩ := exists_axis_of_isPreconnected hC hCc hp hq hpq
  -- a connected part of the disc, round the axis
  have hG : IsOpen (O ∩ ψ ⁻¹' C) := hψ.contMDiffOn.continuousOn.isOpen_inter_preimage hψ.isOpen hC
  have h1 : ∀ s ∈ Icc (-1 : ℝ) 1, (s : ℂ) ∈ axisSeg := fun s hs => mem_image_of_mem _ hs
  have ha : (-1 : ℂ) ∈ axisSeg := by simpa using h1 (-1) (by simp)
  have hb : (1 : ℂ) ∈ axisSeg := by simpa using h1 1 (by simp)
  have hsub : axisSeg ⊆ connectedComponentIn (O ∩ ψ ⁻¹' C) (-1) :=
    (isPreconnected_Icc.image _ Complex.continuous_ofReal.continuousOn).subset_connectedComponentIn
      ha fun z hz => ⟨hO hz, hψC (mem_image_of_mem ψ hz)⟩
  have hle := connectedComponentIn_subset (O ∩ ψ ⁻¹' C) (-1)
  obtain ⟨Θ, hΘ, hΘ1⟩ := Manifold.exists_isSupportedFamily_apply_eq hG.connectedComponentIn
    isPreconnected_connectedComponentIn (hsub ha) (hsub hb)
  obtain ⟨h, Φ, -, hh, hfix, hΦ, hΦ0, hΦU, hΦ1⟩ := exists_ambientIsotopy hU hemb he himm hr
    (hψ.mono hG.connectedComponentIn fun _ hz => (hle hz).1) hΘ
  refine ⟨h, Φ, ?_, fun y hy => hfix y ?_, ⟨hΦ, Diffeomorph.ext hΦ0, univ, isCompact_univ,
    fun _ _ hx => absurd (mem_univ _) hx⟩, hΦU, hΦ1⟩
  · rw [← hψp, hh _ (hsub ha), hΘ1, hψq]
  · rintro ⟨z, hz, rfl⟩
    exact hy (hle hz).2

end RefinedNotions.OpenBookClass
