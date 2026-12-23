import Canon.Other.Proofs.Lemmas.Manifold.Chart.Degree
import Canon.Other.Proofs.Manifold.Torsion.CellularComplex
import Canon.Other.Proofs.Manifold.TopologicalOrientation

/-!
# Oriented charts of the maximal abelian covering of an oriented manifold

Composing the local inverses of the projection with the charts of an oriented atlas gives charts
of the covering with orientation preserving changes, permuted by the deck transformations.
-/

noncomputable section

open Set Topology Metric Filter

namespace Canon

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

/-- The total space of the covering of a Hausdorff space is Hausdorff. -/
theorem t2Space_total [T2Space X] : T2Space P.Total := by
  refine ⟨fun e e' hne ↦ ?_⟩
  by_cases h : P.proj e = P.proj e'
  · exact P.isQuotientCoveringMap.isCoveringMap.isSeparatedMap e e' h hne
  · exact separated_by_continuous P.isQuotientCoveringMap.continuous h

/-- The charts of the covering that are a local inverse of the projection followed by a chart of
the given set. -/
def liftedCharts (A : Set (OpenPartialHomeomorph X H)) :
    Set (OpenPartialHomeomorph P.Total H) :=
  {e' | ∃ e ∈ A, ∃ s : OpenPartialHomeomorph P.Total X, ⇑s = P.proj ∧ e' = s.trans e}

/-- Around every point over a chart there is a lifted chart. -/
theorem exists_mem_liftedCharts {A : Set (OpenPartialHomeomorph X H)} {p : P.Total}
    {e : OpenPartialHomeomorph X H} (he : e ∈ A) (hp : P.proj p ∈ e.source) :
    ∃ e' ∈ P.liftedCharts A, p ∈ e'.source := by
  obtain ⟨s, hps, hs⟩ := P.isQuotientCoveringMap.isCoveringMap.isLocalHomeomorph p
  exact ⟨s.trans e, ⟨e, he, s, hs.symm, rfl⟩, hps, show s p ∈ e.source from hs ▸ hp⟩

/-- Lifted charts change coordinates as the charts below do. -/
theorem changesPreserveOrientation_liftedCharts
    {A : Set (OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin (m + 1))))}
    (h : ∀ e ∈ A, ∀ e' ∈ A, ∀ y ∈ e.source ∩ e'.source,
      IsOrientationPreservingAt (e' ∘ e.symm) (e y)) :
    ChangesPreserveOrientation (P.liftedCharts A) := by
  rintro _ ⟨e, he, s, hs, rfl⟩ _ ⟨f, hf, t, ht, rfl⟩ y ⟨⟨hys, hye⟩, ⟨-, hyf⟩⟩
  replace hye : s y ∈ e.source := hye
  replace hyf : t y ∈ f.source := hyf
  rw [ht, ← hs] at hyf
  refine (h e he f hf (s y) ⟨hye, hyf⟩).congr_of_eventuallyEq ?_
  filter_upwards [(e.isOpen_image_of_subset_source
    (e.open_source.inter s.open_target) inter_subset_left).mem_nhds
      ⟨s y, ⟨hye, s.map_source hys⟩, rfl⟩] with q ⟨p, ⟨hpe, hps⟩, hpq⟩
  show f (e.symm q) = f (t (s.symm (e.symm q)))
  rw [← hpq, e.left_inv hpe, ht, ← hs, s.right_inv hps]

/-- The deck transformation of a class, as a homeomorphism. -/
def deckHomeomorph (g : Abelianization (FundamentalGroup X x)) : P.Total ≃ₜ P.Total :=
  haveI := P.isQuotientCoveringMap.toContinuousConstSMul
  Homeomorph.smul g

/-- The lifted charts are permuted by the deck transformations. -/
theorem symm_trans_mem_liftedCharts {A : Set (OpenPartialHomeomorph X H)}
    (g : Abelianization (FundamentalGroup X x)) {e' : OpenPartialHomeomorph P.Total H}
    (he' : e' ∈ P.liftedCharts A) :
    (P.deckHomeomorph g).symm.toOpenPartialHomeomorph.trans e' ∈ P.liftedCharts A := by
  obtain ⟨e, he, s, hs, rfl⟩ := he'
  refine ⟨e, he, (P.deckHomeomorph g).symm.toOpenPartialHomeomorph.trans s, funext fun p ↦ ?_,
    (OpenPartialHomeomorph.trans_assoc _ _ _).symm⟩
  show s ((P.deckHomeomorph g).symm p) = P.proj p
  rw [hs]
  exact P.isQuotientCoveringMap.map_smul g⁻¹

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

end Canon

end
