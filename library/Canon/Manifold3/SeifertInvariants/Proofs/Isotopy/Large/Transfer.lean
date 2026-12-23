/-
The large case read on a smooth model in the lowest universe.
-/
import Canon.Lemmas.Manifold3.SeifertFibred.Transport
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.SweepOut

/-!
# Uniqueness on a smooth model

A closed oriented manifold is homeomorphic to a smooth one in the lowest universe. Invariants go
over with the fibrations and isotopies come back, so uniqueness need only be shown there.

## Main results

* `Manifold3.SeifertIsotopy.isotopicTo_of_smoothModel`
-/

open Set Topology
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

/-- Isotopy of homeomorphisms to the identity is carried along a homeomorphism. -/
theorem isotopicThrough_conj (e : M ≃ₜ N) {f : N ≃ₜ N}
    (hf : Homeomorph.IsotopicThrough ⊤ f 1) :
    Homeomorph.IsotopicThrough ⊤ ((e.trans f).trans e.symm) 1 := by
  obtain ⟨H, h0, h1, hH⟩ := Homeomorph.isotopicThrough_iff.1 hf
  refine Homeomorph.isotopicThrough_iff.2
    ⟨⟨fun p => e.symm (H (p.1, e p.2)), by fun_prop⟩, fun x => ?_, fun x => ?_, fun t => ?_⟩
  · simp [h0]
  · simp [h1]
  · obtain ⟨k, -, hk⟩ := hH t
    exact ⟨(e.trans k).trans e.symm, Subgroup.mem_top _, fun x => by simp [hk]⟩

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M] [T2Space M]
  [CompactSpace M] [ConnectedSpace M]

/-- Uniqueness of fibrations with non-excluded invariants on the smooth manifolds in the lowest
universe gives it on all manifolds. -/
theorem isotopicTo_of_smoothModel (o : Manifold.Orientation (𝓡 3) M)
    (key : ∀ (N : Type) [TopologicalSpace N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
      (oN : Manifold.Orientation (𝓡 3) N),
      (∀ (S : SeifertFibration N) (J : SeifertSymbol),
        J.IsNormalised → S.HasInvariants oN J → ¬J.IsIsotopyExcluded) →
      ∀ (S S' : SeifertFibration N) (J J' : SeifertSymbol),
        J.IsNormalised → S.HasInvariants oN J → ¬J.IsSmallBase →
        J'.IsNormalised → S'.HasInvariants oN J' → S.IsotopicTo S')
    (hexcl : ∀ (S : SeifertFibration M) (J : SeifertSymbol),
      J.IsNormalised → S.HasInvariants o J → ¬J.IsIsotopyExcluded)
    (S S' : SeifertFibration M) (J J' : SeifertSymbol) (hJ : J.IsNormalised)
    (hS : S.HasInvariants o J) (hJs : ¬J.IsSmallBase)
    (hJ' : J'.IsNormalised) (hS' : S'.HasInvariants o J') : S.IsotopicTo S' := by
  obtain ⟨N, _, _, _, _, _, _, oN, e, he⟩ := exists_smoothModel o
  have hto : ∀ {R : SeifertFibration M} {K : SeifertSymbol}, R.HasInvariants o K →
      (R.map e).HasInvariants oN K := fun {R} _ h => h.of_homeomorph e (fun x y => by
        show _ ↔ R.fibres (e.symm (e x)) (e.symm (e y))
        rw [e.symm_apply_apply, e.symm_apply_apply]) he
  have hback : ∀ {R : SeifertFibration N} {K : SeifertSymbol}, R.HasInvariants oN K →
      (R.map e.symm).HasInvariants o K := fun {R} _ h => h.of_homeomorph e.symm (fun x y => by
        show _ ↔ R.fibres (e.symm.symm (e.symm x)) (e.symm.symm (e.symm y))
        simp)
      (he.symm_of_isInteriorPoint fun y _ => BoundarylessManifold.isInteriorPoint)
  obtain ⟨g, hg, hfib⟩ := key N oN (fun R K hK hR => hexcl _ K hK (hback hR)) _ _ J J' hJ
    (hto hS) hJs hJ' (hto hS')
  refine SeifertFibration.isotopicTo_of_isotopicThrough
    (isotopicThrough_conj e (Homeomorph.mem_isotopicToOne.1 hg)) fun x y => ?_
  have h : S.fibres (e.symm (e x)) (e.symm (e y)) ↔ _ := hfib (e x) (e y)
  rw [e.symm_apply_apply, e.symm_apply_apply] at h
  exact h

end Manifold3.SeifertIsotopy
