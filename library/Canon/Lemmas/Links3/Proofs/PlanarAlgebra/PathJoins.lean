import Canon.Lemmas.Links3.Proofs.PlanarAlgebra.HoleGluing

/-!
# The ends of a path through the holes

Two points that remain after pieces have been placed into the holes of an arc diagram are the ends
of one path exactly when the official composition of wiring diagrams pairs them.

## Main result

* `Published3.Links.HoleGluing.pathJoins_iff`
-/

namespace Published3.Links.HoleGluing

open Canon.ArcCode BarNatan BarNatan.ArcDiagram

universe u v

/-- Two remaining points are the ends of one path exactly when the composition of the wiring
diagrams `D'` and `E i` of the arc diagram and of the pieces pairs them. The hypotheses say that the
arcs of `D'` and `E i` are those of the arc diagram and of the pieces. -/
theorem pathJoins_iff {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} {A : Fin d → Type u} {κ : Fin d → Type v}
    {ls : ∀ i, κ i → ℕ} {φ : ∀ i, A i ≃ Σ j, Fin (ls i j)}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    {D : Canon.ArcCode ks k} {e : ∀ i, Equiv.Perm (A i ⊕ Fin (ks i))}
    {D' : ArcDiagram (Fin d) ks k} {E : ∀ i, ArcDiagram (κ i) (ls i) (ks i)}
    (hD : ∀ x, D'.pair x.swap = (D.arc x).swap)
    (hE : ∀ i x, (E i).pair (piecePoint (ks i) (φ i) x) = piecePoint (ks i) (φ i) (e i x))
    {a b : Remaining k A} : D.PathJoins e a b ↔
      (D'.subst E).pair (remainingEquiv k φ a) = remainingEquiv k φ b := by
  have he : ∀ i x, e i (e i x) = x := fun i x => (piecePoint (ks i) (φ i)).injective <| by
    rw [← hE, ← hE, (E i).pair_pair]
  have hne : ∀ i x, e i x ≠ x := fun i x h => (E i).pair_ne (piecePoint (ks i) (φ i) x) <| by
    rw [hE, h]
  rw [subst_pair_remainingEquiv hD hE he hne, EmbeddingLike.apply_eq_iff_eq,
    D.pathPartner_eq_iff he hne]

end Published3.Links.HoleGluing
