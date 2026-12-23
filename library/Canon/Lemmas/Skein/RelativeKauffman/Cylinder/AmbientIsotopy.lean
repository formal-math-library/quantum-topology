/-
Isotopy of tangles in the cylinder over a disc is ambient isotopy.
-/
import Canon.Lemmas.Manifold.RegularSublevelChart
import Canon.Lemmas.Skein.Relative.Ambient.Region
import Canon.Lemmas.Skein.RelativeKauffman.Cylinder.EndBlend.Convex

/-!
# Isotopy of tangles in the cylinder is ambient isotopy

Let the framed points lie on the open lateral surface of the cylinder `D² × [0, 1]` in `ℝ³`.  Two
relative framed links of the cylinder are isotopic (`Skein.RelIsotopic`) exactly when an ambient
isotopy of the cylinder which fixes every point of its boundary carries one to the other.

## Main results

* `Skein.relIsotopic_cylinder_iff`.
-/

open scoped Manifold ContDiff
open Set Module Manifold

namespace Skein

open RelKauffmanCylinder (cyl isClosed_cyl)

/-- The boundary of the cylinder is smooth at the points of its open lateral surface. -/
theorem exists_regionChart_cyl {x : EuclideanSpace ℝ (Fin 3)} (hx : x 0 ^ 2 + x 1 ^ 2 = 1)
    (h0 : 0 < x 2) (h1 : x 2 < 1) :
    ∃ c : RegionChart (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) cyl, x ∈ c.source := by
  have hd : fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 3) => 1 - (p 0 ^ 2 + p 1 ^ 2)) x x = -2 := by
    have h := fun i : Fin 3 =>
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt (x := x)).pow 2
    have h2 := ((h 0).add (h 1)).const_sub 1
    rw [HasFDerivAt.fderiv (f := fun p : EuclideanSpace ℝ (Fin 3) => 1 - (p 0 ^ 2 + p 1 ^ 2)) h2]
    simp
    linarith
  have hO : IsOpen {p : EuclideanSpace ℝ (Fin 3) | 0 < p 2 ∧ p 2 < 1} :=
    isOpen_Ioo.preimage (f := fun p : EuclideanSpace ℝ (Fin 3) => p 2) (by fun_prop)
  obtain ⟨c, hc⟩ := DomainChart.exists_of_regular (n := 3)
    (K := (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x).target ∩
      (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x).symm ⁻¹' cyl)
    (by simp) hO ⟨h0, h1⟩
    (F := fun p => 1 - (p 0 ^ 2 + p 1 ^ 2)) (by fun_prop) (fun h => by simp [h] at hd)
    fun y hy => by
      rw [extChartAt_model_space_eq_id]
      exact ⟨fun h => sub_nonneg.2 h.2.1, fun h => ⟨trivial, sub_nonneg.1 h, hy.1.le, hy.2.le⟩⟩
  exact ⟨.ofDomainChart c, mem_extChartAt_source x, hc⟩

/-- **Isotopy of tangles in the cylinder over a disc is ambient isotopy which fixes the boundary**,
if the framed points lie on the open lateral surface. -/
theorem relIsotopic_cylinder_iff {k : ℕ} {ξ : Fin k → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hξ : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t 0 ^ 2 + ξ i t 1 ^ 2 = 1 ∧ 0 < ξ i t 2 ∧ ξ i t 2 < 1)
    {L L' : RelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) cyl ξ} :
    RelIsotopic 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) cyl ξ L L' ↔
      ∃ Φ : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
        IsRegionIsotopy 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) cyl Φ ∧ Φ 1 '' L.1 = L'.1 :=
  relIsotopic_iff_exists_isRegionIsotopy (n := 3) (by simp) isClosed_cyl fun i t ht =>
    ⟨⟨(hξ i t ht).1.le, (hξ i t ht).2.1.le, (hξ i t ht).2.2.le⟩,
      exists_regionChart_cyl (hξ i t ht).1 (hξ i t ht).2.1 (hξ i t ht).2.2⟩

end Skein
