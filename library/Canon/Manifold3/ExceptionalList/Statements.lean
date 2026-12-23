/-
The classification of closed Seifert manifolds that are not exceptional: statement.
-/
import Canon.Manifold.OrientedHomeomorphic
import Canon.Manifold3.SeifertExceptional

/-!
# Closed Seifert manifolds that are not exceptional

* `FurtherTheory.exists_homeomorph_iff_invariants_eq`: apart from the manifolds fibred over one of
  a few small bases, normalised Seifert invariants classify closed oriented manifolds up to
  homeomorphism.
-/

open Manifold3
open scoped Manifold

namespace FurtherTheory

/-- **Normalised invariants classify non-exceptional closed Seifert manifolds.**  Let closed
connected oriented manifolds `(M, o)` and `(M', o')` carry Seifert fibrations `S` and `S'`.  Each
fibration has exactly one normalised tuple of invariants.  If the two tuples are equal, then an
orientation-preserving homeomorphism carries the fibres of `S` onto those of `S'`, whatever the
manifolds are.  If `M` is not exceptional, that is, not on the list of the Seifert manifolds whose
fibrations are not unique up to isomorphism (`FurtherTheory.isExceptionalSeifert_iff`), then an
orientation-preserving homeomorphism between the manifolds, which need not respect the fibrations,
exists if and only if the two tuples have the same `b`, `ε`, `g`, the same number `r` of pairs and
the same multiset of pairs.

Any fibration tells by its invariants whether the manifold is exceptional
(`FurtherTheory.isExceptionalManifold_iff_isSymbol`), and those of an exceptional manifold are of
one of the six kinds of `SeifertSymbol.IsExceptional`
(`FurtherTheory.isExceptional_of_isExceptionalManifold`).  So the theorem classifies all manifolds
without a fibration of these kinds, and more: `RP³ # RP³`, the Hantzsche–Wendt manifold and the
manifolds with Nil geometry fibred over a base of one of the last three kinds are not exceptional
either.  The cited page excepts the manifolds covered by `S³`, `S² × ℝ` or the 3-torus.  All
exceptional manifolds are among them, but not conversely: the Poincaré sphere and the 3-torus are
classified here.  With the tori oriented as boundary of the remainder both tuples are those of the
reversed manifolds (`Manifold3.SeifertFibration.HasInvariants.neg_sub`).

First proved or stated (we believe): Seifert (1933), Topologie dreidimensionaler gefaserter Räume (fibred classification); Orlik, Vogt, Zieschang (1967), Zur Topologie gefaserter dreidimensionaler Mannigfaltigkeiten (up to homeomorphism).
See more: wilkes-profinite-rigidity-seifert p.24
Convention: each torus is oriented as boundary of its tube, `Q · H = 1` there; as boundary of the remainder `(b; β) ↦ (-b - r; α - β)` in both symbols: same claim. Excepted: all `M` with a fibration of the six kinds, any `b`; on p.24 all covered by S³, S²×ℝ, T³. C¹ atlases orient manifolds, local degrees maps.
More exactly: fewer `M` are excepted than those fibred by one of the six kinds, or those covered by
S³, S²×ℝ, T³ (p.24), so more is claimed than in either reading.

Catalogue: qt-thm-w-seifert-invariants-classify-non-exceptional-clos -/
theorem exists_homeomorph_iff_invariants_eq {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] {M' : Type*} [TopologicalSpace M']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) 1 M'] [T2Space M']
    [CompactSpace M'] [ConnectedSpace M'] (o : Manifold.Orientation (𝓡 3) M)
    (o' : Manifold.Orientation (𝓡 3) M')
    (S : SeifertFibration M) (S' : SeifertFibration M') :
    ((∃! I : SeifertSymbol, I.IsNormalised ∧ S.HasInvariants o I) ∧
      (∃! I' : SeifertSymbol, I'.IsNormalised ∧ S'.HasInvariants o' I')) ∧
    ∀ I I' : SeifertSymbol, I.IsNormalised → S.HasInvariants o I →
      I'.IsNormalised → S'.HasInvariants o' I' →
      (I = I' → ∃ h : M ≃ₜ M', o.HomeomorphPreserves o' h ∧
        ∀ x y, S.fibres x y ↔ S'.fibres (h x) (h y)) ∧
      (¬IsExceptionalSeifert o →
        ((∃ h : M ≃ₜ M', o.HomeomorphPreserves o' h) ↔
          I.b = I'.b ∧ I.orientableBase = I'.orientableBase ∧ I.genus = I'.genus ∧
            Multiset.card I.pairs = Multiset.card I'.pairs ∧ I.pairs = I'.pairs)) :=
  sorry

end FurtherTheory
