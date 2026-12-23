/-
Proofs of the classification of closed oriented Seifert fibrations by their normalised invariants.
-/
import Canon.Lemmas.Manifold3.SeifertFibred.Classification
import Canon.Lemmas.Manifold3.SeifertFibred.ExistsNormalised
import Canon.Lemmas.Manifold3.SeifertFibred.Transport
import Canon.Manifold3.SeifertInvariants.Statements

/-!
# Normalised Seifert invariants: proofs

## Main results

* `Manifold3.existsUnique_normalised_invariants_proved`
* `Manifold3.exists_fibrewise_homeomorph_iff_invariants_eq_proved`
-/

open scoped Manifold

namespace Manifold3

/-- **Normalised Seifert invariants exist and are well defined.**

Route: the source gives no proof and refers to Brin, Scott, and Neumann and Raymond; here it is the
classical argument recorded by Orlik. The exceptional fibres are finitely many
(`Manifold3.SeifertFibration.finite_compl_regularPart_inter`) and have disjoint fibred tubes
(`Manifold3.SeifertFibration.exists_tubeSystem`); the base is a closed surface
(`Manifold3.SeifertFibration.nonempty_chartedSpace_fibreSpace`), so it has exactly one type
(`Surface.exists_closedType`, `Surface.closedType_unique`). A section exists off them and a regular
fibre, with any prescribed models at the exceptional ones
(`Manifold3.SeifertFibration.exists_isSectionOn_univ`); so each `β_i` can be the residue in
`0 < β < α` with `α a + β p = 1` (`Manifold3.SeifertFibration.exists_normalised_section`), which
depends only on the tube (`Manifold3.SeifertFibration.IsTubeChart.exists_det_index`). That a change
of the section keeps the sum of the indices, hence `b`, is
`Manifold3.SeifertFibration.finsum_sectionIndex_eq`. Departure: sections are built and compared disc
by disc over the regular part, without homology and triangulations. -/
theorem existsUnique_normalised_invariants_proved {M : Type*} [TopologicalSpace M]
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
  ⟨S.exists_tubeSystem o, fun _ _ hV hpos => SeifertFibration.exists_normalised_section hV hpos,
    S.existsUnique_normalised o⟩

/-- **Normalised Seifert invariants classify closed oriented Seifert fibrations.**

Route: for closed spaces the source cites Theorem 2 of Fintushel's paper on local circle actions;
here its oriented case is proved. The remark on reversed orientations, which the source cites as
well, is not needed, as the homeomorphisms preserve the orientations. A normalised invariant exists
and is the only one (`Manifold3.SeifertFibration.existsUnique_normalised`). The invariants are
carried by a fibre-preserving homeomorphism
(`Manifold3.SeifertFibration.HasInvariants.of_homeomorph`) and unique
(`Manifold3.SeifertFibration.HasInvariants.unique`), which gives one direction. Conversely
(`Manifold3.SeifertFibration.HasInvariants.exists_homeomorph`) the spaces of fibres have one type
and so are homeomorphic (`Surface.nonempty_homeomorph_of_closedType`), by homogeneity of the surface
with the exceptional points going to those of equal pairs
(`SurfaceHomogeneous.exists_homeo_comp_eq`); off them the sections and fibre coordinates made
isometric by averaging give the map of the circle bundles, and on each solid torus the equality of
the pairs makes the difference from the standard map liftable to the line, so that it is cut off to
the identity at the core (`Manifold3.SeifertFibration.exists_homeomorph_over`). -/
theorem exists_fibrewise_homeomorph_iff_invariants_eq_proved {M : Type*} [TopologicalSpace M]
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
          ∀ x y, S.fibres x y ↔ S'.fibres (h x) (h y)) ↔ I = I') := by
  refine ⟨S.existsUnique_normalised o, S'.existsUnique_normalised o',
    fun I I' hI hS hI' hS' => ⟨?_, ?_⟩⟩
  · rintro ⟨h, hh, hfib⟩
    exact SeifertFibration.HasInvariants.unique hI (hS.of_homeomorph h hfib hh) hI' hS'
  · rintro rfl
    exact hS.exists_homeomorph hS'

end Manifold3
