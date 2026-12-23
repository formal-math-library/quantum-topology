/-
The classification of Seifert fibrations of closed orientable 3-manifolds: statements.
-/
import Canon.Manifold.OrientedHomeomorphic
import Canon.Manifold3.ConnectedSum
import Canon.Manifold3.HalfTurnManifold
import Canon.Manifold3.HantzscheWendt
import Canon.Manifold3.LensSpace
import Canon.Manifold3.RealProjectiveSpace
import Canon.Manifold3.SeifertInvariants
import Canon.Topology.IsotopyClasses

/-!
# Seifert fibrations of closed orientable 3-manifolds

* `Manifold3.existsUnique_normalised_invariants`: normalised Seifert invariants exist and do not
  depend on the choices.
* `Manifold3.exists_fibrewise_homeomorph_iff_invariants_eq`: they classify oriented Seifert
  fibrations up to fibre-preserving homeomorphism.
* `Manifold3.seifertFibrations_isotopic`: apart from an explicit list of manifolds, a closed
  orientable manifold has at most one Seifert fibration up to isotopy.
-/

open scoped Manifold ContDiff

namespace Manifold3

/-- **Normalised Seifert invariants exist and are well defined.**  Let `M` be a closed connected
3-manifold oriented by `o` with a Seifert fibration `S`.  There is a system of fibred tubes
around a regular fibre and all the exceptional fibres, finitely many of them; for each such
system there is a section outside it for which `0 < β_i < α_i` at every exceptional fibre, with
`α_i` and `β_i` coprime; and exactly one normalised tuple is a Seifert invariant of `(M, o, S)`:
it is independent of the tubes, of the regular fibre, of the section and of the orientations of
fibres, up to the order of the pairs.  The fibres and tubes need not be differentiable: positivity
of a tube is read by local degree.

First proved or stated (we believe): Seifert (1933), Topologie dreidimensionaler gefaserter Räume.
See more: wilkes-profinite-rigidity-seifert p.24
Convention: M carries a C¹ atlas only for its orientation; fibrations and tubes are topological, a tube being positive when its chart expression has local degree one, a condition on homeomorphisms that uses no derivative; Orlik's orientations as in `SeifertFibration.HasInvariants`.

Catalogue: qt-thm-w-existence-and-well-definedness-of-normalised-sei -/
theorem existsUnique_normalised_invariants {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] (o : Manifold.Orientation (𝓡 3) M)
    (S : SeifertFibration M) :
    (∃ (r : ℕ) (V : Fin (r + 1) → S.FibredTube),
      S.IsTubeSystem V ∧ ∀ i, (V i).IsPositive o) ∧
    (∀ (r : ℕ) (V : Fin (r + 1) → S.FibredTube), S.IsTubeSystem V → (∀ i, (V i).IsPositive o) →
      ∃ (σ : Set M) (β : Fin (r + 1) → ℤ), S.IsSectionOff V σ ∧
        (∀ i, (V i).HasBoundaryPair σ (β i)) ∧
        ∀ i : Fin r, 0 < β i.succ ∧ β i.succ < ((V i.succ).α : ℤ) ∧
          IsCoprime ((V i.succ).α : ℤ) (β i.succ)) ∧
    ∃! I : SeifertSymbol, I.IsNormalised ∧ S.HasInvariants o I :=
  sorry

/-- **Normalised Seifert invariants classify closed oriented Seifert fibrations.**  Every Seifert
fibration of a closed connected oriented 3-manifold has exactly one normalised Seifert invariant,
the pairs being unordered, and two of them are related by an orientation-preserving
homeomorphism carrying each fibre onto a fibre if and only if the invariants are equal.

First proved or stated (we believe): Seifert (1933), Topologie dreidimensionaler gefaserter Räume.
See more: cmmn-complexity-non-orientable p.10
Convention: closed oriented case, normalised by 0 < β < α with b unrestricted; M carries a C¹ atlas for its orientation, homeomorphisms are topological and preserve orientation by local degree.

Catalogue: qt-thm-w-classification-of-closed-orientable-seifert-fibr -/
theorem exists_fibrewise_homeomorph_iff_invariants_eq {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] {M' : Type*} [TopologicalSpace M']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) 1 M'] [T2Space M']
    [CompactSpace M'] [ConnectedSpace M'] (o : Manifold.Orientation (𝓡 3) M)
    (o' : Manifold.Orientation (𝓡 3) M') (S : SeifertFibration M) (S' : SeifertFibration M') :
    (∃! I : SeifertSymbol, I.IsNormalised ∧ S.HasInvariants o I) ∧
    (∃! I' : SeifertSymbol, I'.IsNormalised ∧ S'.HasInvariants o' I') ∧
    ∀ I I' : SeifertSymbol, I.IsNormalised → S.HasInvariants o I →
      I'.IsNormalised → S'.HasInvariants o' I' →
      ((∃ h : M ≃ₜ M', o.HomeomorphPreserves o' h ∧
          ∀ x y, S.fibres x y ↔ S'.fibres (h x) (h y)) ↔ I = I') :=
  sorry

/-- **Seifert fibrations are unique up to isotopy, with a list of exceptions.**  Let the closed
connected orientable 3-manifold `M` admit a Seifert fibration, and let it be homeomorphic to
none of: (a) the 3-sphere or a lens space `L(p, q)` with `p ≥ 2`; (b) `S² × S¹` or `RP³ # RP³`;
(c) a prism manifold, one with a Seifert fibration over the 2-sphere with exactly three
exceptional fibres, of multiplicities `2`, `2`, `n`; (d) the 3-torus, the mapping torus of `-id`
on the 2-torus, the Hantzsche–Wendt manifold.  Then any two Seifert fibrations of `M` are
isotopic: a homeomorphism isotopic to the identity carries every fibre of the one onto a fibre of
the other.

First proved or stated (we believe): Waldhausen (1967), Eine Klasse von 3-dimensionalen Mannigfaltigkeiten II [sufficiently large case]; Scott (1985), Homotopy implies isotopy for some Seifert fibre spaces [most small cases with infinite group]; Boileau, Otal (1991), Scindements de Heegaard et groupe des homéotopies des petites variétés de Seifert [last cases].
See more: wilkes-profinite-rigidity-seifert p.24
Convention: the source's vague hypothesis is replaced by the explicit list; M carries a C¹ atlas in which it is orientable (no restriction in dimension three); fibrations, homeomorphisms and isotopies are topological.

Catalogue: qt-thm-w-uniqueness-up-to-isotopy-of-seifert-fibrations-o -/
theorem seifertFibrations_isotopic {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] (hor : Manifold.IsOrientableB (𝓡 3) M)
    (hfib : Nonempty (SeifertFibration M))
    (hsphere : IsEmpty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hlens : ∀ (p : ℕ) (q : ℤ), 2 ≤ p → IsCoprime (p : ℤ) q → IsEmpty (M ≃ₜ LensSpace p q))
    (hproduct : IsEmpty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle))
    (hprojSum : ∀ (A : Type) [TopologicalSpace A] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) A]
      [IsManifold (𝓡 3) ∞ A] (A' : Type) [TopologicalSpace A']
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) A'] [IsManifold (𝓡 3) ∞ A'] (P : Type)
      [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P]
      [T2Space A] [T2Space A'] [T2Space P]
      (oA : Manifold.Orientation (𝓡 3) A) (oA' : Manifold.Orientation (𝓡 3) A')
      (oP : Manifold.Orientation (𝓡 3) P),
      IsRealProjectiveSpace (𝓡 3) A → IsRealProjectiveSpace (𝓡 3) A' →
        IsConnectedSum oA oA' oP → IsEmpty (M ≃ₜ P))
    (hprism : ¬∃ (S : SeifertFibration M) (V : Fin 4 → S.FibredTube) (n : ℕ), 2 ≤ n ∧
      Surface.IsOfType (Quotient S.fibres) 0 0 0 ∧ S.IsTubeSystem V ∧
      (V 1).α = 2 ∧ (V 2).α = 2 ∧ (V 3).α = n)
    (htorus : IsEmpty (M ≃ₜ Circle × Circle × Circle))
    (hhalfTurn : ¬IsHalfTurnManifold M)
    (hhw : ¬IsHantzscheWendt M) :
    ∀ S S' : SeifertFibration M, ∃ h : (⊤ : Subgroup (M ≃ₜ M)),
      h ∈ Homeomorph.isotopicToOne ⊤ ∧
        ∀ x y, S.fibres x y ↔ S'.fibres ((h : M ≃ₜ M) x) ((h : M ≃ₜ M) y) :=
  sorry

end Manifold3
