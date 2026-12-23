import Canon.Other.Proofs.LinkHomology.BarNatan.TangleCobordismMaps

/-!
# Maps of a cobordism of tangle diagrams seen in link diagrams

The maps that, placed into link diagrams, give the maps of movies. There is one for each cobordism
up to homotopy and sign, and together they are the morphism of canopolies of Theorem 5.

## Main definitions

* `Canon.TangleCobordism.IsMap`: such a map.
-/

noncomputable section

open CategoryTheory Set

namespace Canon.TangleCobordism

open BarNatan LinkHomology

/-- A map of a cobordism between tangle diagrams in `Kob/±h`: a chain map between their brackets
that, placed into any link diagrams joined by a cobordism with the same part over the disc, is up
to homotopy and sign the map of every movie of that cobordism. -/
def IsMap {X₀ Y₀ : DrawnDiagram} {c : ℝ × ℝ} {r : ℝ} {b : ℕ} {W W' : DrawnTangle b}
    (C : TangleCobordism X₀ Y₀ c r W W') (f : W.MapTo W') : Prop :=
  ∀ (X Y : DrawnDiagram) (S : LinkCobordism X.link Y.link),
    S.IsSupportedOver c r →
    (∀ p : SpaceTime, shadowPoint p ∈ roundDisc c r → (p ∈ S.carrier ↔ p ∈ C.carrier)) →
    (∀ p u v, shadowPoint p ∈ openRoundDisc c r →
      (S.IsPositiveFrame p u v ↔ C.IsPositiveFrame p u v)) →
    ∀ (c' : ℝ × ℝ) (r' : ℝ)
      (I : DrawnTangle.Insertion X Y c c' r r' W W' X.asTangle Y.asTangle),
      (∀ i s, X.link.shadow i s ∈ openRoundDisc c' r') →
      ∀ (S' : LinkCobordism X.link Y.link), S.IsIsotopicRelBoundary S' →
        ∀ (J : X.MovieBetween Y S') (φ : _), J.IsFormalMovieMap ℤ X.drawing.isPlanar_ofLinkDiagram
            Y.drawing.isPlanar_ofLinkDiagram φ →
          (toKobUpToSign ℤ).map (I.map f) = (toKobUpToSign ℤ).map φ

end Canon.TangleCobordism

end
