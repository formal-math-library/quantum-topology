import Canon.Lemmas.Port.Manifold.Chart.Degree
import Canon.Lemmas.Port.Notions.Manifold.Torsion.CellularComplex
import Canon.Lemmas.Port.Notions.Manifold.TopologicalOrientation

/-!
# Oriented charts of the maximal abelian covering of an oriented manifold

Composing the local inverses of the projection with the charts of an oriented atlas gives charts
of the covering with orientation preserving changes, permuted by the deck transformations.
-/

noncomputable section

open Set Topology Metric Filter

namespace Port

/-- Orientation preservation at a point only depends on the map near it. -/
theorem IsOrientationPreservingAt.congr_of_eventuallyEq {n : ℕ}
    {f g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {p : EuclideanSpace ℝ (Fin n)}
    (hf : IsOrientationPreservingAt f p) (h : f =ᶠ[𝓝 p] g) : IsOrientationPreservingAt g p := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 h
  filter_upwards [hf, Ioo_mem_nhdsGT hε] with r ⟨F, hF, hFh⟩ hr
  refine ⟨F, fun u ↦ ?_, hFh⟩
  rw [hF u, hball (show dist p p < ε by rwa [dist_self]), hball]
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr.1,
    mem_sphere_zero_iff_norm.1 u.2, mul_one]
  exact hr.2

variable {X : Type} [TopologicalSpace X] {x : X} (P : MaximalAbelianCover X x) {m : ℕ}
  {H : Type} [TopologicalSpace H]

namespace MaximalAbelianCover

/-- A point of the covering is in the interior exactly when the point below is. -/
theorem mem_manifoldInterior_iff {n : ℕ} {p : P.Total} :
    p ∈ manifoldInterior n P.Total ↔ P.proj p ∈ manifoldInterior n X := by
  obtain ⟨s, hps, hs⟩ := P.isQuotientCoveringMap.isCoveringMap.isLocalHomeomorph p
  rw [show P.proj p = s p by rw [hs]]
  refine ⟨fun ⟨f, hf⟩ ↦ ⟨s.symm.trans f, s.map_source hps, ?_⟩,
    fun ⟨f, hf⟩ ↦ ⟨s.trans f, hps, hf⟩⟩
  show s.symm (s p) ∈ f.source
  rwa [s.left_inv hps]

end MaximalAbelianCover

end Port

end
