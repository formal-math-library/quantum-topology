/-
Non-empty framed links exist in every oriented 3-manifold with an interior point.
-/
import Canon.Lemmas.Skein.BallExistence
import Canon.Lemmas.Skein.ComponentCountUnion
import Canon.Lemmas.Skein.Functoriality
import Canon.Lemmas.Skein.TwistedBand

/-!
# Non-empty framed links

Around every interior point of an oriented manifold of dimension three there is a framed link
with one component: the image of an annulus around the unit circle of `ℝ³` under an oriented
chart.  In a Hausdorff manifold it has exactly one connected component.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- An oriented manifold of dimension three with an interior point has a framed link which is not
empty. -/
theorem FramedLink.exists_nonempty [T2Space M] (o : Manifold.Orientation I M)
    (hE : Module.finrank ℝ E = 3) {x : M} (hx : I.IsInteriorPoint x) :
    ∃ L : FramedLink I M, (L : Set M).Nonempty := by
  obtain ⟨φ, hφ, hinj, hpres, -, -⟩ :=
    exists_contMDiff_injective_preserves o hE hx Filter.univ_mem
  let K : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) :=
    ⟨_, 1, _, isBandFamily_twistedBand 0, rfl⟩
  have hK : (K : Set (EuclideanSpace ℝ (Fin 3))).Nonempty :=
    ⟨twistedBand 0 (0, 0), 0, 0, 0, by simp, rfl⟩
  refine ⟨K.map φ, ?_⟩
  rw [FramedLink.coe_map hφ hinj hpres K]
  exact hK.image φ

/-- An oriented manifold of dimension three with an interior point has a framed link different
from the empty link. -/
theorem FramedLink.exists_ne_empty [T2Space M] (o : Manifold.Orientation I M)
    (hE : Module.finrank ℝ E = 3) {x : M} (hx : I.IsInteriorPoint x) :
    ∃ L : FramedLink I M, L ≠ ∅ := by
  obtain ⟨L, hL⟩ := FramedLink.exists_nonempty o hE hx
  refine ⟨L, fun h => ?_⟩
  rw [h] at hL
  exact Set.not_nonempty_empty hL

/-- A Hausdorff oriented manifold of dimension three with an interior point has a framed link
with exactly one component. -/
theorem FramedLink.exists_numComponents_eq_one [T2Space M] (o : Manifold.Orientation I M)
    (hE : Module.finrank ℝ E = 3) {x : M} (hx : I.IsInteriorPoint x) :
    ∃ L : FramedLink I M, L.numComponentsB = 1 := by
  obtain ⟨φ, hφ, hinj, hpres, -, -⟩ :=
    exists_contMDiff_injective_preserves o hE hx Filter.univ_mem
  let K : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) :=
    ⟨_, 1, _, isBandFamily_twistedBand 0, rfl⟩
  have hK : K.numComponentsB = 1 := FramedLink.numComponents_eq (isBandFamily_twistedBand 0) rfl
  exact ⟨K.map φ, (FramedLink.numComponents_eq_of_image_of_injective hφ.continuous hinj
    (FramedLink.coe_map hφ hinj hpres K)).trans hK⟩

end Skein
