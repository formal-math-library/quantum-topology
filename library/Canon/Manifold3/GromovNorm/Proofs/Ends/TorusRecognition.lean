/-
Closed orientable surfaces that are homotopy equivalent are homeomorphic.
-/
import Canon.Bridge.Proofs.Surface.OrientableType
import Canon.Lemmas.Surface.ClosedHomology
import Canon.Lemmas.Surface.TorusType
import Canon.Other.Proofs.Lemmas.Manifold.FibredClass.SurfaceTypes
import Canon.Other.Proofs.Lemmas.QuantumInvariant.QuantumRep.Transport

/-!
# Recognition of closed surfaces

Closed orientable surfaces of one genus are homeomorphic, and the genus is half the rank of the
abelianised fundamental group, an invariant of the homotopy type.

## Main results

* `Manifold3.GromovThurston.nonempty_homeomorph_of_homotopyEquiv`: homotopy equivalent closed
  orientable surfaces are homeomorphic.
* `Manifold3.GromovThurston.nonempty_homeomorph_torus`: a closed connected orientable surface
  homotopy equivalent to `S¹ × S¹` is homeomorphic to it.
-/

noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace Manifold3.GromovThurston

/-- Closed orientable surfaces of one genus are homeomorphic. -/
theorem nonempty_homeomorph_of_isSurfaceOfType {g : ℕ} {A B : Type} [TopologicalSpace A]
    [TopologicalSpace B] (hA : Canon.IsSurfaceOfType g 0 A) (hB : Canon.IsSurfaceOfType g 0 B) :
    Nonempty (A ≃ₜ B) := by
  suffices h : ∀ (C : Type) [TopologicalSpace C], Canon.IsSurfaceOfType g 0 C →
      Nonempty (C ≃ₜ Canon.HandlebodyProfile.Surface g) by
    obtain ⟨a⟩ := h A hA
    obtain ⟨b⟩ := h B hB
    exact ⟨a.trans b.symm⟩
  intro C _ hC
  have := hC.compactSpace
  have := hC.orientable.1.t2Space
  obtain ⟨σ⟩ := hC.boundaryComponents
  have hint : Canon.manifoldInterior 2 C = univ := eq_univ_of_forall fun x => by_contra fun hx =>
    (σ (ConnectedComponents.mk ⟨x, hx⟩)).elim0
  obtain ⟨cs, hcs⟩ := Canon.exists_chartedSpace_isManifold_of_surface hint
  obtain ⟨o⟩ := hC.orientable.isSmoothlyOrientable
  obtain ⟨e, -⟩ := Canon.QuantumRep.exists_diffeomorph_standardSurface_of_isSurfaceOfType o hC
  exact ⟨e.toHomeomorph⟩

/-- A closed connected orientable surface has a genus. -/
theorem exists_isSurfaceOfType_zero {S : Type} [TopologicalSpace S] [CompactSpace S]
    [ConnectedSpace S] (hS : Canon.IsOrientableManifold 2 S)
    (hint : Canon.manifoldInterior 2 S = univ) : ∃ g, Canon.IsSurfaceOfType g 0 S := by
  obtain ⟨x⟩ : Nonempty S := ConnectedSpace.toNonempty
  obtain ⟨g, b, hgb, -⟩ := hS.exists_isSurfaceOfType x
  obtain rfl : b = 0 := by
    obtain ⟨σ⟩ := hgb.boundaryComponents
    rcases b with _ | b
    · rfl
    · obtain ⟨y, -⟩ := ConnectedComponents.surjective_coe (σ.symm 0)
      exact absurd (hint.symm ▸ mem_univ (y : S) : (y : S) ∈ Canon.manifoldInterior 2 S) y.2
  exact ⟨g, hgb⟩

/-- Homotopy equivalent closed orientable surfaces are homeomorphic. -/
theorem nonempty_homeomorph_of_homotopyEquiv {g k : ℕ} {A B : Type} [TopologicalSpace A]
    [TopologicalSpace B] (hA : Canon.IsSurfaceOfType g 0 A) (hB : Canon.IsSurfaceOfType k 0 B)
    (e : ContinuousMap.HomotopyEquiv A B) : Nonempty (A ≃ₜ B) := by
  have := hA.connectedSpace
  obtain ⟨x⟩ : Nonempty A := ConnectedSpace.toNonempty
  obtain rfl : g = k := by
    obtain ⟨f⟩ := hA.firstHomology x
    obtain ⟨f'⟩ := hB.firstHomology (e x)
    have := ((f.symm.trans
      (FundamentalGroup.mulEquivOfHomotopyEquiv e x).abelianizationCongr.toAdditive).trans
        f').toIntLinearEquiv.finrank_eq
    simp only [Module.finrank_pi, Fintype.card_fin] at this
    omega
  exact nonempty_homeomorph_of_isSurfaceOfType hA hB

/-- The torus is the closed orientable surface of genus one. -/
theorem isSurfaceOfType_torus : Canon.IsSurfaceOfType 1 0 (Circle × Circle) := by
  have hT := Surface.isOfType_torus
  have := hT.connectedSpace
  have hint : Canon.manifoldInterior 2 (Circle × Circle) = univ := eq_univ_of_forall fun y => by
    have h0 := hT.topManifold_boundary_eq_empty_iff.2 rfl
    rw [hT.topManifold_boundary_eq_setOf_not_isPlanarAt] at h0
    exact not_not.1 fun hy => (h0.le (hy : ¬ Surface.IsPlanarAt y) :)
  obtain ⟨g, hg⟩ := exists_isSurfaceOfType_zero hT.isOrientableManifold_other hint
  obtain ⟨a⟩ := hT.nonempty_addEquiv_abelianization_of_closed (1, 1)
  obtain ⟨b⟩ := hg.firstHomology (1, 1)
  have e := (b.symm.trans a).toIntLinearEquiv.finrank_eq
  simp only [Module.finrank_pi, Fintype.card_fin] at e
  exact (show g = 1 by omega) ▸ hg

/-- A closed connected orientable surface homotopy equivalent to the torus is a torus. -/
theorem nonempty_homeomorph_torus {S : Type} [TopologicalSpace S] [CompactSpace S]
    [ConnectedSpace S] (hS : Canon.IsOrientableManifold 2 S)
    (hint : Canon.manifoldInterior 2 S = univ)
    (e : ContinuousMap.HomotopyEquiv S (Circle × Circle)) :
    Nonempty (S ≃ₜ Circle × Circle) := by
  obtain ⟨g, hg⟩ := exists_isSurfaceOfType_zero hS hint
  exact nonempty_homeomorph_of_homotopyEquiv hg isSurfaceOfType_torus e

end Manifold3.GromovThurston

end
