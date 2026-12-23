/-
Monopole Floer homology modulo two from the integral groups.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.Orientations
import Canon.Lemmas.MonopoleFloer.Complexes
import Canon.Lemmas.MonopoleFloer.ModTwo.Counts

/-!
# Monopole Floer homology modulo two

The integral homology groups determine those over the field with two elements, as the complexes
modulo two are the reductions of the integral ones.

## Main results

* `MonopoleFloer.hasChainAction`: the map `U` commutes with the differential modulo two.
* `MonopoleFloer.exists_isCheckHomology_modTwo`: **the “to” homology**.
-/

open scoped Manifold ContDiff Polynomial
open Set Manifold

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}

/-- Data for the monopole Floer groups can be oriented. -/
theorem IsFloerDatum.nonempty_orientationData [MeasurableSpace Y] [BorelSpace Y]
    {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} (h : IsFloerDatum o s he u q) :
    Nonempty (OrientationData he u q) := by
  obtain ⟨-, ⟨hu, -⟩, hus, hq, ha⟩ := h
  exact MonopoleFloer.nonempty_orientationData hus hu.2.1 hq ha.1

/-- **The map `U` modulo two** commutes with the differential. -/
theorem hasChainAction (o : Manifold.Orientation (𝓡 3) Y) (s : Manifold.VectorFieldClass (𝓡 3) Y) :
    HasChainAction o s := by
  borelize Y
  intro e he u q h p σ hσ
  obtain ⟨d⟩ := h.nonempty_orientationData
  obtain ⟨h1, h2, -⟩ := isComplex_checkMatrix h d
  obtain ⟨h3, h4, h5⟩ := commute_checkMapMatrix h d ⟨σ, hσ⟩
  rw [checkMatrix_modTwo h.2.2.2.1 h.2.2.2.2 d h2,
    checkMapMatrix_modTwo h.2.2.2.1 h.2.2.2.2 d ⟨σ, hσ⟩ h4]
  exact commute_matrixEndomorphism_modTwo h1 h3 h5

/-- **The “to” homology modulo two** is determined by the integral one. -/
theorem exists_isCheckHomology_modTwo {B : ModuleCat.{0} (ZMod 2)[X]}
    (hB : IsCheckHomologyModTwo o s B) :
    ∃ V : ModuleCat.{0} ℤ[X], IsCheckHomology o s V ∧ Nonempty (B ≃+ ModTwo V) := by
  borelize Y
  have hc := hasChainAction o s
  obtain ⟨-, e, he, u, q, h, p, σ, hσ, ⟨φ⟩⟩ := hB
  obtain ⟨d⟩ := h.nonempty_orientationData
  refine ⟨_, ⟨‹_›, e, he, u, q, h, d, p, ⟨σ, hσ⟩, ⟨LinearEquiv.refl _ _⟩⟩, ?_⟩
  obtain ⟨f⟩ := HeegaardFloer.PolynomialHomology.nonempty_addEquiv (hc e he u q h p σ hσ)
  obtain ⟨h1, h2, h3⟩ := isComplex_checkMatrix h d
  obtain ⟨g⟩ := nonempty_matrixHomology_modTwo h1 h3
  obtain ⟨k⟩ := HeegaardFloer.PolynomialHomology.nonempty_addEquiv
    (commute_checkMapMatrix h d ⟨σ, hσ⟩).2.2
  obtain ⟨k⟩ := nonempty_modTwo_congr k
  simp only [Int.cast_id]
  rw [← checkMatrix_modTwo h.2.2.2.1 h.2.2.2.2 d h2] at g
  exact ⟨φ.symm.toAddEquiv.trans (f.symm.trans (g.trans k))⟩

end MonopoleFloer
