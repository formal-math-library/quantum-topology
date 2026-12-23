import Canon.Lemmas.Links3.Proofs.Virtual.PairedPointMoves

/-!
# The Gauss diagram of paired points

Paired points `Canon.PairedPoints` on circles realise a Gauss diagram, in the sense of
`Canon.PairedPoints.Realises`, when the ends of its arrows can be placed on the visits of the
crossings. All the Gauss diagrams that the same points realise are isomorphic, and every Gauss
diagram is realised. So the relation says that a diagram is the Gauss diagram of the points, up to
the official isomorphisms `Published3.GaussDiagram.IsIso`.

## Main results

* `Published3.Links.RealisedDiagrams.exists_realises_iff_isIso`
* `Published3.Links.RealisedDiagrams.exists_realises`
-/

open Canon Published3.Links.GaussDiagrams

namespace Published3.Links.RealisedDiagrams

/-- **The Gauss diagram of paired points.** Finitely many paired points `D` on the circles of a
permutation `τ` have a Gauss diagram `A`: they realise exactly the Gauss diagrams that are
isomorphic to `A`. -/
theorem exists_realises_iff_isIso {P : Type} [Finite P] (τ : Equiv.Perm P) (D : PairedPoints P) :
    ∃ A : LinkGaussDiagram, ∀ B : LinkGaussDiagram,
      (∃ f, D.Realises τ (linkGaussEquiv B) f) ↔ GaussDiagram.IsIso A B := by
  obtain ⟨G, f, hf⟩ := PairedPoints.exists_realises τ D
  obtain ⟨A, rfl⟩ := linkGaussEquiv.surjective G
  refine ⟨A, fun B => ⟨fun ⟨g, hg⟩ => ?_, fun h => ?_⟩⟩
  · exact (isIso_linkGaussEquiv_iff A B).1 (hf.isIso hg)
  · exact hf.of_isIso ((isIso_linkGaussEquiv_iff A B).2 h)

/-- Every Gauss diagram is realised by finitely many paired points. -/
theorem exists_realises (A : LinkGaussDiagram) :
    ∃ (P : Type) (_ : Finite P) (τ : Equiv.Perm P) (D : PairedPoints P) (f : _),
      D.Realises τ (linkGaussEquiv A) f := by
  obtain ⟨D, hD⟩ := PairedPointMoves.exists_realises_inl (linkGaussEquiv A)
  exact ⟨_, inferInstance, _, D, _, hD⟩

end Published3.Links.RealisedDiagrams
