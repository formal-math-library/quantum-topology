/-
The cores of a presentation of a lens space are tubed circles.
-/
import Canon.Lemmas.Skein.LensSpace.Swap
import Canon.Lemmas.Skein.LensSpace.CoreTopology
import Canon.Lemmas.Skein.TwoCores.Isotopy
import Canon.Lemmas.Skein.ChebyshevFrobenius.TubeTwist

/-!
# The cores of a lens space are tubed circles

A subset of a three-manifold is a tubed circle (`Skein.IsTubedCircle`) when each of its
neighbourhoods contains a tube around it.  The core of any tube, the image of the first axis
under a covering `ℝ³ → M` with the integer translations along that axis as periods, is a tubed
circle (`Skein.IsLatticeCover.isTubedCircle`): the flat band along the axis is a band around the
core, and the core of a band has arbitrarily thin tubes.

For a presentation `π` of a Hausdorff oriented manifold as the lens space `L(p, q)`, the tube
chart is such a tube around the first core, and the tube chart of the exchanged presentation is
one around the second core.  So the two cores are tubed circles.

## Main results

* `Skein.IsLatticeCover.isTubedCircle`.
* `Skein.Lens.IsCover.isTubedCircle_coreA`, `Skein.Lens.IsCover.isTubedCircle_coreB`.
-/

open Metric Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The core of a tube of an oriented Hausdorff three-manifold is a tubed circle: the flat band
`(s, t) ↦ π (s, t, 0)` is a band around it. -/
theorem IsLatticeCover.isTubedCircle [T2Space M] (o : Manifold.Orientation I M)
    (hE : Module.finrank ℝ E = 3) {π : EuclideanSpace ℝ (Fin 3) → M}
    (hπ : IsLatticeCover I π
      (AddSubgroup.zmultiples (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)))) :
    IsTubedCircle I (π '' {p : EuclideanSpace ℝ (Fin 3) | p 1 = 0 ∧ p 2 = 0}) := by
  have hband : IsBandFamilyMod KCF.axisLattice fun _ : Fin 1 =>
      KCF.radialBand (fun p : ℝ × ℝ => p.2)
        (fun _ : ℝ => (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 3))) :=
    KCF.isBandFamilyMod_radialBand contDiff_snd (fun _ _ => rfl)
      (fun s t => by simp) contDiff_const (fun _ => rfl) (fun _ => by simp)
      (fun _ => by simp)
  have h := isTubedCircle_of_isBandFamily o hE (hπ.isBandFamily hband)
  have hset : (range fun s : ℝ => π (KCF.radialBand (fun p : ℝ × ℝ => p.2)
      (fun _ : ℝ => (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 3))) (s, 0))) =
      π '' {p : EuclideanSpace ℝ (Fin 3) | p 1 = 0 ∧ p 2 = 0} := by
    ext x
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨_, ⟨by simp [KCF.radialBand], by simp [KCF.radialBand]⟩, rfl⟩
    · rintro ⟨p, ⟨hp1, hp2⟩, rfl⟩
      refine ⟨p 0, ?_⟩
      show π _ = π p
      congr 1
      ext j
      fin_cases j
      · simp [KCF.radialBand]
      · simp [KCF.radialBand, hp1]
      · simp [KCF.radialBand, hp2]
  rw [← hset]
  exact h

namespace Lens

attribute [local instance] Quaternion.fact_finrank_euclideanSpace_four

namespace IsCover

variable {p : ℕ} {q : ℤ} {o : Manifold.Orientation I M}
  {π : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}

/-- The first core of a presentation of a Hausdorff manifold as a lens space is a tubed
circle. -/
theorem isTubedCircle_coreA [T2Space M] (h : IsCover p q o π) (hp : p ≠ 0) :
    IsTubedCircle I (coreA π) := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hl := h.isLatticeCover_tube hp hpi
  rw [div_self hpi.ne'] at hl
  rw [← h.image_tube_axis hp hpi.ne']
  exact hl.isTubedCircle o h.finrank_eq

/-- The second core of a presentation of a Hausdorff manifold as a lens space `L(p, q)` is a
tubed circle; the integers `a`, `b` with `a q - b p = -1` give the presentation with the two
sides exchanged. -/
theorem isTubedCircle_coreB [T2Space M] (h : IsCover p q o π) (hp : p ≠ 0) {a b : ℤ}
    (hdet : a * q - b * p = -1) : IsTubedCircle I (coreB π) := by
  rw [← coreA_comp_swap]
  exact (h.comp_swap hdet).isTubedCircle_coreA hp

end IsCover

end Lens

end Skein
