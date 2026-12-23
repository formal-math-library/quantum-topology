/-
The “to” homology of a spin-c structure does not depend on the data.
-/
import Canon.Lemmas.MonopoleFloer.ChernClass
import Canon.Lemmas.MonopoleFloer.Push.CheckHomology
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Reduction.Unique

/-!
# Uniqueness of the “to” homology

The monopole Floer group `\widecheck{HM}` of a spin-c structure on a closed connected
three-manifold, with coefficients in any commutative ring, is unique as a module over the
polynomials in `U`.

## Main result

* `MonopoleFloer.nonempty_linearEquiv_of_isCheckHomology`
-/

open scoped Manifold ContDiff Polynomial
open Set Manifold
open FurtherProofs.MonopoleKnot (SliceDatum)

namespace MonopoleFloer

/-- **The “to” homology** does not depend on the data. -/
theorem nonempty_linearEquiv_of_isCheckHomology {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
    [ConnectedSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
    {R : Type*} [CommRing R] {V V' : ModuleCat R[X]} (hV : IsCheckHomology o s V)
    (hV' : IsCheckHomology o s V') : Nonempty (V ≃ₗ[R[X]] V') := by
  by_cases hc : ∃ (θ : Y → ℂ) (k : ℤ), k ≠ 0 ∧ HasChernValue o s θ k
  · obtain ⟨θ, k, hk, hθ⟩ := hc
    exact nonempty_linearEquiv_of_hasChernValue hk hθ hV hV'
  let _ : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  obtain ⟨-, e, he, u, q, ⟨ho, ⟨hu, hs⟩, hus, hq, ha⟩, d, p, σ, ⟨φ⟩⟩ := hV
  obtain ⟨-, e', he', u', q', ⟨ho', ⟨hu', hs'⟩, hus', hq', ha'⟩, d', p', σ', ⟨φ'⟩⟩ := hV'
  let D : SliceDatum := ⟨Y, e, he, u, hus, hu.2.1, q, hq, univ, fun _ _ _ _ => trivial⟩
  let D' : SliceDatum := ⟨Y, e', he', u', hus', hu'.2.1, q', hq', univ, fun _ _ _ _ => trivial⟩
  have h : D.IsOver o s (.refl (𝓡 3) Y ∞) := hs ▸ D.isOver_refl ho hu
  have h' : D'.IsOver o s (.refl (𝓡 3) Y ∞) := hs' ▸ D'.isOver_refl ho' hu'
  have hf := (hasFlatConnection_or_exists_hasChernValue he ho hu hs hus).resolve_right hc
  have hf' := (hasFlatConnection_or_exists_hasChernValue he' ho' hu' hs' hus').resolve_right hc
  obtain ⟨deg, hdeg, -⟩ := SliceDatum.exists_isDegree_lifts (D := D) hf ha
  obtain ⟨deg', hdeg', -⟩ := SliceDatum.exists_isDegree_lifts (D := D') hf' ha'
  obtain ⟨f⟩ := SliceDatum.nonempty_linearEquiv_of_hasFlatConnection (D := D) (D' := D') h h' hf hf'
    ha ha' d d' σ σ' (Int.castRingHom R)
  rw [SliceDatum.mapEntries_checkAction hdeg, SliceDatum.mapEntries_checkDifferential hdeg d σ,
    SliceDatum.mapEntries_checkAction hdeg', SliceDatum.mapEntries_checkDifferential hdeg' d' σ']
    at f
  exact ⟨φ.symm.trans (f.trans φ')⟩

end MonopoleFloer
