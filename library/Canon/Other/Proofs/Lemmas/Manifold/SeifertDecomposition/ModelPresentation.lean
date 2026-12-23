import Canon.Other.Proofs.Lemmas.Manifold.SeifertDecomposition.Presentation

/-!
# Links on the model pieces present a Seifert decomposition

A framed link on the pieces of the model, with the framings of the model, presents the decomposed
manifold as soon as the base is glued from the sphere and the handles.

## Main results

* `Canon.SeifertDecomposition.isPresentedBy_of_pieces`.
-/

noncomputable section

open Set Metric Topology Sum
open scoped Manifold

namespace Canon

namespace SeifertDecomposition

variable {M : ClosedOrientedManifold 3} (D : SeifertDecomposition M)

/-- A framed link on the pieces of the model presents the decomposed manifold. -/
theorem isPresentedBy_of_pieces {cs : List (List ℤ)} (hlen : cs.length = D.count)
    (hcol : ∀ i : Fin D.count,
      (chainMatrix (cs.get (Fin.cast hlen.symm i)) 0 0 = D.p i ∧
        chainMatrix (cs.get (Fin.cast hlen.symm i)) 1 0 = D.q i) ∨
      (chainMatrix (cs.get (Fin.cast hlen.symm i)) 0 0 = -(D.p i : ℤ) ∧
        chainMatrix (cs.get (Fin.cast hlen.symm i)) 1 0 = -D.q i))
    {y : Fin (cs.length + 1 + D.genus) → ℂ} {ρ : ℝ} (hy : IsBlockPlacing y ρ)
    (L : SpatialFramedLink) (π : SeifertPiece cs D.genus ≃ Fin L.numComponents)
    (hπ : ∀ x, range (L.curve (π x)) = pieceCore y ρ x ∧
      L.framingNumber (π x) = pieceFraming x)
    (F : SeifertHandle.Filling) {c : ℂ → (StandardCollar.surface D.genus).carrier}
    (hc : IsPositiveDiscChart _ c) (hc0 : ∀ i, D.chart i 0 ∉ range c)
    (hbase : ∀ {d : ℂ → Torus}, ContinuousOn d (closedBall 0 2) → InjOn d (closedBall 0 2) →
      ∃ (e : OnePoint ℂ → (StandardCollar.surface D.genus).carrier)
        (f : Fin D.genus → Torus → (StandardCollar.surface D.genus).carrier),
        IsBaseGluing (Sum.elim
          (fun i => y (Fin.castAdd D.genus (Fin.cast hlen.symm i).castSucc))
          fun k => y (Fin.natAdd (cs.length + 1) k)) ρ d D.chart e f ∧
        ∀ x ∈ closedBall (0 : ℂ) 1,
          e ↑(y (Fin.castAdd D.genus (Fin.last cs.length)) + ρ * x) = c x) :
    M.IsPresentedBy L := by
  obtain ⟨d, r, hr, hr', hr20, hd, hdi, jP, hP, hg, hbd⟩ := F.exists_handleFilling
  obtain ⟨R, L', τ, π', hiso, hτ⟩ := exists_modelTubes hy hr hr20 L π hπ
  obtain ⟨e, f, base, hspare⟩ := hbase hd hdi
  exact D.isPresentedBy_of_modelTubes hlen hcol hy hg hbd hiso hτ base hc hc0 hspare

end SeifertDecomposition

end Canon

end
