import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.EvenSpinPresentation
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.TraceSpin

/-!
# Spin manifolds bound spin manifolds

A connected spin three-manifold is surgery on a link with even framings, with the spin structure of
the empty sublink, and so bounds the trace of that link, or the ball if the link is empty, as a
spin manifold.

## Main results

* `Canon.ClosedOrientedManifold.exists_spinFilling`
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon.ClosedOrientedManifold

/-- A connected spin three-manifold bounds a connected spin four-manifold. -/
theorem exists_spinFilling (M : ClosedOrientedManifold 3) [ConnectedSpace M.carrier]
    (s : ManifoldSpinStructure M.orientation 3) :
    ∃ W : Bordism M (empty 3), ConnectedSpace W.carrier ∧
      ∃ τ : ManifoldSpinStructure W.orientation 4, W.IsSpinExtension τ s := by
  obtain ⟨E, heven, τE, ψ, σ, hτ, g, hpar⟩ := M.exists_even_presentsSpin s
  have hC : IsCharacteristicSet E.linkingMatrix ∅ := (isCharacteristicSet_empty_iff _).2 fun i => by
    simpa [SpatialFramedLink.linkingMatrix] using heven i
  have huniq : ∀ s', E.HasSublinkParity ∅ s' ψ → s' = s := fun s' h =>
    (E.existsUnique_spin_of_isCharacteristicSet hτ g hC).unique h hpar
  by_cases h : E.numComponents = 0
  · obtain ⟨s', hs'⟩ := (RokhlinTrace.ballFilling g h).exists_isSpinExtension
      SpinBall.ballSpinStructure
    obtain ⟨C, -, hp⟩ := E.exists_sublink hτ g s'
    rw [Finset.eq_empty_of_forall_notMem (s := C) fun i => (Fin.cast h i).elim0] at hp
    exact ⟨_, inferInstance, _, huniq s' hp ▸ hs'⟩
  · have : NeZero E.numComponents := ⟨h⟩
    obtain ⟨τW, s', hs', hp⟩ := RokhlinTrace.exists_isSpinExtension_traceBordism hτ g heven
    exact ⟨_, inferInstance, τW, huniq s' hp ▸ hs'⟩

end Canon.ClosedOrientedManifold

end
