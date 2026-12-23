/-
Parallel copies of a curve of an oriented surface.
-/
import Canon.Lemmas.Skein.ThreadedDiagram
import Canon.Lemmas.Skein.Pushoff
import Canon.Lemmas.Skein.SurfaceFraming

/-!
# Parallel copies of a curve of an oriented surface

On an oriented surface every smooth simple closed curve has parallel copies: the levels of a band
around it.  A curve and a parallel copy cobound a smooth annulus and are isotopic.  If the curve
bounds no smooth disc, the two together are a smooth multicurve that is not a primitive diagram,
while each of them alone, with an integer, is a diagram, and the two diagrams are isotopic.

## Main results

* `Skein.exists_parallel_copy`: a curve that bounds no smooth disc has a parallel copy, with
  which it cobounds a smooth annulus, to which it is isotopic, and with which it forms a smooth
  multicurve that is not a smooth primitive diagram.
* `Skein.ThreadedDiagram.exists_isotopic_disjoint`: a diagram with one curve is isotopic to a
  diagram whose curve is disjoint from its own.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

open Surface

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [T2Space F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- On an oriented surface, a smooth simple closed curve `S` that bounds no smooth disc has a
parallel copy `S'`: the two curves cobound a smooth annulus, an isotopy of the surface carries
`S` onto `S'`, and together they form a smooth multicurve that is not a smooth primitive
diagram. -/
theorem exists_parallel_copy (o : Manifold.Orientation (𝓡∂ 2) F) {S : Set F}
    (hS : IsSmoothSimpleClosedCurve S) (hd : ¬ BoundsSmoothDisk S) :
    ∃ S' : Set F, CoboundSmoothAnnulus S S' ∧ SmoothIsotopic S S' ∧
      IsSmoothMulticurve (S ∪ S') ∧ ¬ IsSmoothPrimitiveDiagram (S ∪ S') := by
  obtain ⟨b, hb, hlev⟩ := exists_isBandFamily_range_eq o (c := fun _ : Fin 1 => S)
    (fun _ => hS) fun i j hij => absurd (Subsingleton.elim i j) hij
  have h0 : bandLevel (b 0) 0 = S := hlev 0
  have hcob : CoboundSmoothAnnulus S (bandLevel (b 0) (1 / 2)) := by
    rw [← h0]
    exact coboundSmoothAnnulus_bandLevel hb 0 (by norm_num) (by norm_num) (by norm_num)
  have hiso : SmoothIsotopic (bandLevel (b 0) (1 / 2)) S := by
    rw [← h0]
    exact smoothIsotopic_bandLevel_zero hb 0 (by norm_num)
  have hS' := hcob.isSmoothSimpleClosedCurve_right
  have hd' : ¬ BoundsSmoothDisk (bandLevel (b 0) (1 / 2)) := fun h =>
    hd (hiso.boundsSmoothDisk h)
  exact ⟨_, hcob, hiso.symm,
    (hS.isSmoothMulticurve hd).union (hS'.isSmoothMulticurve hd') hcob.disjoint,
    fun h => h.2 S _ subset_union_left subset_union_right hS hS' hcob⟩

/-- On an oriented surface, a diagram with one curve is isotopic to a diagram with the same
integer whose curve is disjoint from the curve of the first: a parallel copy. -/
theorem ThreadedDiagram.exists_isotopic_disjoint (o : Manifold.Orientation (𝓡∂ 2) F)
    (w : ThreadedDiagram F) (hn : w.n = 1) :
    ∃ w' : ThreadedDiagram F, w.IsotopicB w' ∧ Disjoint w.curves.carrier w'.curves.carrier := by
  have i : Fin w.n := Fin.cast hn.symm 0
  have hsub : Subsingleton (Fin w.n) := hn ▸ (inferInstance : Subsingleton (Fin 1))
  have hc := w.range_eq_carrier hn i
  have hS : IsSmoothSimpleClosedCurve w.curves.carrier :=
    hc ▸ w.isSmoothSimpleClosedCurve_range i
  have hd : ¬ BoundsSmoothDisk w.curves.carrier := hc ▸ w.not_boundsSmoothDisk_range i
  obtain ⟨S', hcob, hiso, -, -⟩ := exists_parallel_copy o hS hd
  obtain ⟨w', hn', hw', hk'⟩ := exists_of_curve hcob.isSmoothSimpleClosedCurve_right
    (fun h => hd (hiso.symm.boundsSmoothDisk h)) (w.colour i)
  refine ⟨w', isotopic_of_smoothIsotopic hn hn' (hw' ▸ hiso) fun i' j => ?_, ?_⟩
  · rw [hk' j, Subsingleton.elim i' i]
  · rw [hw']
    exact hcob.disjoint

end Skein
