import Canon.Other.Proofs.Knot.SurgeryCoefficient
import Canon.Other.Proofs.Lemmas.Knot.Genus.Exists
import Canon.Other.Proofs.Lemmas.Manifold.Irreducible.Transport
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Transport
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Type
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FillingOfGluingMaps
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CyclicStack.Bound
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.SmoothSurface
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceHomology.ZeroSurgeryClosed
import Canon.Other.Proofs.Lemmas.Manifold.ZeroSurgeryGenus.Nonseparating

/-!
# The genus bound in zero surgery from a taut cap

A taut cap is a smooth non-separating sheet of the genus of the knot whose slab is taut. Where one
exists for a genus at least two, non-separating surfaces in zero surgery bound the genus.

## Main definitions

* `Canon.Sutured.HasTautCap`

## Main results

* `Canon.IsZeroSurgery.of_homeomorph`
* `Canon.IsZeroSurgery.exists_seifertGenus_le_of_hasTautCap`
-/

noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace Canon

namespace Sutured

/-- A taut cap of the knot in a space: for a genus `h ≥ 2` of the knot, on a smooth model of the
space a connected non-separating sheet of genus `h` with taut slab. -/
def HasTautCap (K : Knot) (N : Type) [TopologicalSpace N] : Prop :=
  ∀ h, 2 ≤ h → K.1.HasSeifertGenus h →
    ∃ (M : ClosedOrientedManifold 3) (φ : M.carrier → ℂ), Nonempty (N ≃ₜ M.carrier) ∧
      IsCircleSheet φ ∧ IsSurfaceOfType h 0 {x | φ x = 1} ∧ IsConnected {x | φ x = 1}ᶜ ∧
      IsTautSlab φ

end Sutured

/-- Zero surgery passes along a homeomorphism. -/
theorem IsZeroSurgery.of_homeomorph {K : Set SphereThree} {N N' : Type*} [TopologicalSpace N]
    [TopologicalSpace N'] (hN : IsZeroSurgery K N) (e : N ≃ₜ N') : IsZeroSurgery K N' := by
  obtain ⟨τ, hτ, hs, hK, hfam, j, h, hd⟩ := hN
  exact ⟨τ, hτ, hs, hK, hfam, _, _, hd.map_homeomorph e⟩

open Sutured in
/-- Where zero surgery on a knot has a taut cap, its non-separating surfaces bound the genus of the
knot. -/
theorem IsZeroSurgery.exists_seifertGenus_le_of_hasTautCap {K : Knot} {N : Type}
    [TopologicalSpace N] (hN : IsZeroSurgery K.1.sphereImage N) (ht : HasTautCap K N) (g : ℕ)
    (Q : Set N) (hQ : IsSurfaceOfType g 0 Q) (h2 : IsTwoSided Q) (hns : IsConnected Qᶜ) :
    ∃ k ≤ g, K.1.HasSeifertGenus k := by
  obtain ⟨h, hh⟩ := K.exists_hasSeifertGenus
  refine ⟨h, ?_, hh⟩
  rcases Nat.eq_zero_or_pos h with rfl | h1
  · exact Nat.zero_le g
  have hg := hN.one_le_genus_of_nonseparating hN.closedOrientable.1 hh h1 hQ h2 hns
  rcases Nat.lt_or_ge h 2 with hlt | hge
  · omega
  obtain ⟨M, φ, ⟨e⟩, hφ, hR, hRns, hslab⟩ := ht h hge hh
  obtain ⟨f, hf, hfn, hfr, hQ', hQns⟩ := exists_smooth_surface (hQ.of_homeomorph (e.image Q))
    (h2.image e) (by rw [← e.image_compl]; exact hns.image e e.continuous.continuousOn)
  exact le_of_isTautSlab (hN.of_homeomorph e) hge hφ hR hRns hslab
    ((hN.isIrreducible_of_hasSeifertGenus hh h1).of_homeomorph e) ⟨hf, hfn, hfr⟩ hQ' hQns

end Canon

end
