/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.FareyHiatt.SurfaceMarking

/-!
# Lifts of a triangulation with its characteristic maps

A marking of a triangulation re-indexed by `Fin n` is a lift of the triangulation itself, and its
characteristic maps are those of the triangulation.

## Main statements

* `Teichmuller.Penner.exists_lift_with_faces`: the lift.
-/

namespace Teichmuller.Penner

open FareySet FareySet.IdealTriangulation

/-- A lift of a triangulation whose faces are those of the triangulation re-indexed. -/
theorem exists_lift_with_faces {S : Type*} [TopologicalSpace S] [ConnectedSpace S] {F K : Type*}
    (lam : Surface.IdealTriangulation S F K) :
    ∃ (G C X : Type) (_ : Group G) (_ : CircularOrder C) (_ : MulAction G C)
      (_ : TopologicalSpace X) (_ : MulAction G X) (_ : SimplyConnectedSpace X) (p : X → S)
      (cusp : C → Filter X) (T : FareySet.IdealTriangulation G p cusp K) (n : ℕ)
      (T₀ : Surface.IdealTriangulation S (Fin n) K) (π : C × C × C → Fin n × Fin 3)
      (ε : F ≃ Fin n),
      T.IsLiftOfSide lam.side ∧ IsCornerMap G T.label T₀.side π ∧
        HasFaceLifts p cusp T.label T₀ π ∧ (∀ e, T₀.edgeSet e = lam.edgeSet e) ∧
        ∀ f z, lam.faceMap f z = T₀.faceMap (ε f) z := by
  have := lam.finite_faces
  obtain ⟨n, ⟨ε⟩⟩ := Finite.exists_equiv_fin F
  obtain ⟨G, C, X, _, _, _, _, _, _, p, cusp, T, π, hπ, hlift⟩ :=
    exists_marking_of_connected (lam.reindexBoth ε.symm (Equiv.refl K))
  refine ⟨G, C, X, _, _, _, _, _, _, p, cusp, T, n, _, π, ε, ?_, hπ, hlift, fun e => ?_,
    fun f z => ?_⟩
  · refine ⟨fun q => (ε.symm (π q).1, (π q).2), fun v x y hc => hπ.label_eq v x y hc,
      fun v x y hc => by simp only [hπ.rotate v x y hc], fun q => ?_,
      fun v x y v' x' y' hc hc' => ?_⟩
    · obtain ⟨v, x, y, hc, hq⟩ := hπ.surj (ε q.1, q.2)
      exact ⟨v, x, y, hc, by simp only [hq, Equiv.symm_apply_apply]⟩
    · rw [← hπ.eq_iff v x y v' x' y' hc hc']
      exact ⟨fun he => Prod.ext (ε.symm.injective (Prod.mk.inj he).1) (Prod.mk.inj he).2,
        fun he => by simp only [he]⟩
  · rw [Surface.IdealTriangulation.reindexBoth_edgeSet]
    rfl
  · rw [Surface.IdealTriangulation.reindexBoth_faceMap, Equiv.symm_apply_apply]

end Teichmuller.Penner
