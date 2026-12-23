/-
The classification of closed Seifert manifolds that are not exceptional: proof.
-/
import Canon.Manifold3.ExceptionalList.Proofs.OffList
import Canon.Manifold3.ExceptionalList.Statements

/-!
# Closed Seifert manifolds that are not exceptional

Two fibrations with one normalised tuple of invariants are carried onto each other by a positive
homeomorphism.  Every positive homeomorphism of a manifold that is not exceptional keeps the
normalised tuple.

## Main results

* `FurtherTheory.exists_homeomorph_iff_invariants_eq_proved`
-/

open Manifold3
open scoped Manifold

namespace FurtherTheory

/-- **Normalised invariants classify non-exceptional closed Seifert manifolds.**

Route: the source states the classification without proof and refers to Brin and Scott.  Invariants
exist and are unique (`Manifold3.SeifertFibration.existsUnique_normalised`), and equal ones give a
fibre-preserving homeomorphism (`Manifold3.SeifertFibration.HasInvariants.exists_homeomorph`).
Departures: for the converse the uniqueness of the fibration is not used, so no incompressible
tori, no Nielsen realisation and no fibred replacement of the given homeomorphism.  Instead the
fundamental group tells the kinds of symbols off the list apart (`FurtherTheory.group_cases`).
Where the subgroup of the fibre is characteristic and the orbifold group infinite, the
homeomorphism is lifted to covers by the plane times the circle, where its winding at infinity is
the sign by which it changes both the fibre and the Euler number
(`NormalSurfaces.SeifertClass.eq_of_markedCovers`).  Over the spherical triangles the order of the
homology and its linking form decide (`NormalSurfaces.SeifertClass.eq_of_baseChar_pos`). -/
theorem exists_homeomorph_iff_invariants_eq_proved {M : Type*} [TopologicalSpace M]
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
            Multiset.card I.pairs = Multiset.card I'.pairs ∧ I.pairs = I'.pairs)) := by
  refine ⟨⟨S.existsUnique_normalised o, S'.existsUnique_normalised o'⟩,
    fun I I' hI hS hI' hS' => ⟨?_, fun hX => ⟨?_, ?_⟩⟩⟩
  · rintro rfl
    exact hS.exists_homeomorph hS'
  · rintro ⟨h, hh⟩
    obtain rfl := eq_of_homeomorphPreserves_of_not_isExceptionalManifold hI hS hI' hS' hX hh
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · rintro ⟨hb, hε, hg, -, hp⟩
    obtain rfl : I = I' := SeifertSymbol.ext hb hε hg hp
    obtain ⟨h, hh, -⟩ := hS.exists_homeomorph hS'
    exact ⟨h, hh⟩

end FurtherTheory
