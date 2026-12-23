/-
Oriented Dehn surgery on a second countable 3-manifold gives a second countable 3-manifold.
-/
import Canon.Manifold.OrientedManifold
import Canon.Lemmas.Manifold3.OrientedSurgeryClosed

/-!
# Oriented Dehn surgery keeps second countability

The result of an oriented Dehn surgery is covered by a copy of the link complement and finitely
many solid tori, so it is second countable when the given manifold is
(`Manifold3.secondCountableTopology_of_isOrientedDehnSurgery`).  Hence surgery on an oriented
3-manifold in the sense of `Manifold.OrientedManifold`, compact or not, has a result of the same
kind (`Manifold3.exists_orientedManifold_isOrientedDehnSurgery`).
-/

open scoped Manifold ContDiff

namespace Manifold3

/-- The result of an oriented Dehn surgery on a second countable 3-manifold is second
countable. -/
theorem secondCountableTopology_of_isOrientedDehnSurgery {n : ℕ} {Y : Type*}
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] {oY : Manifold.Orientation (𝓡 3) Y} {L : Knot.Link (𝓡 3) Y n}
    {T : Knot.Tube L} {p q : Fin n → ℤ} {oN : Manifold.Orientation (𝓡 3) N}
    (h : IsOrientedDehnSurgery oY T p q oN) : SecondCountableTopology N := by
  obtain ⟨-, -, e, g, r, s, he, -, -, hg, -, hcov, -, -⟩ := h
  have : LocallyCompactSpace Y := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) Y
  have : LocallyCompactSpace L.complement := L.complement.isOpen.locallyCompactSpace
  have h1 : IsSigmaCompact (Set.range e) := isSigmaCompact_range he.continuous
  have h2 : ∀ i, IsSigmaCompact (Set.range (g i)) := fun i =>
    isSigmaCompact_range (hg i).continuous
  have h3 : IsSigmaCompact (Set.univ : Set N) := by
    rw [← hcov, Set.union_eq_iUnion]
    refine isSigmaCompact_iUnion _ fun b => ?_
    cases b
    · exact isSigmaCompact_iUnion _ h2
    · exact h1
  have : SigmaCompactSpace N := isSigmaCompact_univ_iff.1 h3
  exact ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N

/-- On an oriented 3-manifold, compact or not, oriented Dehn surgery along a tube which
preserves orientation, with coprime coefficients, has a result which is an oriented
3-manifold. -/
theorem exists_orientedManifold_isOrientedDehnSurgery (Y : Manifold.OrientedManifold.{0} (𝓡 3))
    {n : ℕ} {L : Knot.Link (𝓡 3) Y.carrier n} (T : Knot.Tube L)
    (hT : T.PreservesOrientation Y.orientation) {p q : Fin n → ℤ}
    (hpq : ∀ i, IsCoprime (p i) (q i)) :
    ∃ N : Manifold.OrientedManifold.{0} (𝓡 3),
      IsOrientedDehnSurgery Y.orientation T p q N.orientation := by
  obtain ⟨r, s, hdet⟩ := exists_det_eq_one_of_isCoprime hpq
  obtain ⟨oM, h⟩ := exists_isOrientedDehnSurgery Y.orientation T hT hdet
  have : T2Space (surgeryRegluing T p q r s hdet).Space := h.1
  have : SecondCountableTopology (surgeryRegluing T p q r s hdet).Space :=
    secondCountableTopology_of_isOrientedDehnSurgery h
  exact ⟨{ carrier := (surgeryRegluing T p q r s hdet).Space, orientation := oM }, h⟩

end Manifold3
