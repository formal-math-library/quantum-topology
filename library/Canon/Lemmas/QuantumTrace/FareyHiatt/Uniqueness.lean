/-
Hiatt's coordinate change between two ideal triangulations of a connected surface is unique.
-/
import Canon.Lemmas.QuantumTrace.FareyHiatt.GeometricLift

/-!
# Uniqueness of Hiatt's coordinate changes on a connected surface

The relation `Skein.IsHiattChange ω lam lam' θ` says that `θ` is a composition of the coordinate
changes of Hiatt along a sequence of diagonal exchanges and re-indexings from the ideal
triangulation `lam` to the ideal triangulation `lam'`.  On a connected space, the composition
depends only on `lam` and `lam'`.

The proof reads the sequence on the Farey set of the space.  The development of the table of
sides of `lam` gives the universal cover of the space with its cusps
(`FareySet.IdealTriangulation.exists_isLiftOfSide_hasFaceLifts`).  Every ideal triangulation of
the sequence has a geometric lift to the Farey set, a diagonal exchange being lifted by a
diagonal exchange and an isotopy by a re-indexing
(`FareySet.IdealTriangulation.IsGeometricLift.exists_isFlip`,
`FareySet.IdealTriangulation.IsGeometricLift.of_isIsotopic`), and on the Farey set the
coordinate changes form one compatible family (`Skein.IsHiattChange.eq_of_fareyModel`).

## Main statement

* `Skein.IsHiattChange.eq_of_connectedSpace`: two coordinate changes of Hiatt between the same
  two ideal triangulations of a connected space are equal.
-/

namespace Skein

open FareySet FareySet.IdealTriangulation

/-- **Hiatt's coordinate change between two ideal triangulations is unique.**  Let `lam` and
`lam'` be ideal triangulations of a connected space, with the same index sets of faces and of
edges.  Two isomorphisms between their square root fraction algebras which are compositions of
coordinate changes of Hiatt along sequences of diagonal exchanges and re-indexings from `lam` to
`lam'` are equal: the composition does not depend on the sequence. -/
theorem IsHiattChange.eq_of_connectedSpace {S : Type*} [TopologicalSpace S] [ConnectedSpace S]
    {F E : Type*} [Fintype F] [DecidableEq F] [DecidableEq E] {R : Type*} [CommRing R]
    [IsDomain R] {ω : Rˣ} {lam lam' : Surface.IdealTriangulation S F E}
    {θ θ' : ChekhovFock.balancedFraction ω lam'.side ≃ₐ[R]
      ChekhovFock.balancedFraction ω lam.side}
    (h : IsHiattChange ω lam lam' θ) (h' : IsHiattChange ω lam lam' θ') : θ = θ' := by
  classical
  obtain ⟨G, C, X, _, _, _, _, _, _, p, cusp, T₁, n, lam₀, π, hside, hπ, hlift, he⟩ :=
    exists_isLiftOfSide_hasFaceLifts lam
  have := T₁.isFareyAction
  -- the triangulations with a geometric lift, and their lifts
  let D : Surface.IdealTriangulation S F E → Prop := fun mu =>
    ∃ T : FareySet.IdealTriangulation G p cusp E, T.IsLiftOfSide mu.side ∧ T.IsGeometricLift mu
  let L : Surface.IdealTriangulation S F E → FareySet.IdealTriangulation G p cusp E :=
    fun mu => if h : D mu then h.choose else T₁
  have hD : ∀ mu, D mu → (L mu).IsLiftOfSide mu.side ∧ (L mu).IsGeometricLift mu := by
    intro mu hmu
    simp only [L, dif_pos hmu]
    exact hmu.choose_spec
  have hL : ∀ (mu : Surface.IdealTriangulation S F E)
      (T : FareySet.IdealTriangulation G p cusp E), T.IsLiftOfSide mu.side →
      T.IsGeometricLift mu → D mu ∧ L mu = T := by
    intro mu T hs hg
    have hmu : D mu := ⟨T, hs, hg⟩
    exact ⟨hmu, (hD mu hmu).2.unique hg⟩
  have h₁ : T₁.IsGeometricLift lam := ⟨n, lam₀, π, hπ, hlift, he⟩
  obtain ⟨hDlam, hLlam⟩ := hL lam T₁ hside h₁
  refine IsHiattChange.eq_of_fareyModel D L ?_ ?_ hDlam (hLlam ▸ hside) h h'
  · intro mu mu' f₁ k₁ f₂ k₂ hmu hf hex
    obtain ⟨hs, hg⟩ := hD mu hmu
    obtain ⟨T', hF, hg'⟩ := hg.exists_isFlip hs hf hex
    have hs' : T'.IsLiftOfSide mu'.side := by
      rw [hex.2.2.1]
      exact hs.of_isFlip mu.side_surjective mu.side_le_two hf hex.2.1 hF
    obtain ⟨hD', hLT⟩ := hL mu' T' hs' hg'
    exact ⟨hD', hLT ▸ hF⟩
  · intro mu mu' σ τ r hmu hiso hsides
    obtain ⟨hs, hg⟩ := hD mu hmu
    exact hL mu' _ (hs.reindex σ τ r hsides) (hg.of_isIsotopic hiso fun s => rfl)

end Skein
