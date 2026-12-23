/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Teichmuller.Penner.MappingClassTransport
import Canon.Teichmuller.TwistCoordinate

/-!
# Seam feet are carried by homeomorphisms

A homeomorphism of a punctured surface carries seams to seams, and one isotopic to the identity
carries every closed curve to a homotopic one.

## Main statements

* `Teichmuller.IsSeamFoot.homeomorph_comp`: seams are carried to seams.
* `Surface.homotopic_comp_of_isotopicB`: curves are moved inside their homotopy class.
-/

open UpperHalfPlane Topology Filter
open scoped MatrixGroups

noncomputable section

namespace Teichmuller

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar} {g n : ℕ}

/-- **Seams are carried to seams.** -/
theorem IsSeamFoot.homeomorph_comp (hS : Surface.IsPuncturedSurface ι g n) (h : S ≃ₜ S)
    {q : ℍ → S} {U : Set S} {ε : ℝ} {R : {R : ℝ // 0 < R}} (hR : IsSeamFoot ι q U ε R) :
    IsSeamFoot ι (h ∘ q) (h '' U) ε R := by
  have hmem : ∀ s, h s ∈ h '' U ↔ s ∈ U := fun s => h.injective.mem_set_image
  rcases hR with ⟨hinj, hU, v, hv, hlim⟩ | ⟨L, hL, hinj, hU, ⟨a, ha, hend⟩, hback⟩
  · refine Or.inl ⟨fun s hs t ht e => hinj hs ht (h.injective e), fun s hs => by
      simpa [hmem] using hU s hs,
      _, (DecoratedSpace.punctureMap ι h ⟨v, hv⟩).2, ?_⟩
    exact (DecoratedSpace.tendsto_punctureMap hS h ⟨v, hv⟩).comp (tendsto_comap_iff.2 hlim)
  · refine Or.inr ⟨L, hL, fun s hs t ht e => hinj hs ht (h.injective e), fun s hs => by
      simpa [hmem] using hU s hs, ⟨a, fun r => by simpa [hmem] using ha r, hend⟩, ?_⟩
    exact fun ⟨R', hR'⟩ => hback ⟨R', fun s hs => h.injective (hR' s hs)⟩

end Teichmuller

namespace Surface

/-- A homeomorphism isotopic to the identity moves a curve inside its homotopy class. -/
theorem homotopic_comp_of_isotopicB {X S : Type*} [TopologicalSpace X] [TopologicalSpace S]
    {h : S ≃ₜ S} (hh : h.IsotopicB (Homeomorph.refl S)) (γ : C(X, S)) :
    ((⟨h, h.continuous⟩ : C(S, S)).comp γ).Homotopic γ := by
  obtain ⟨H⟩ := hh
  have e : (⟨h, h.continuous⟩ : C(S, S)).Homotopic (ContinuousMap.id S) := ⟨H.toHomotopy⟩
  simpa using e.comp (ContinuousMap.Homotopic.refl γ)

end Surface
