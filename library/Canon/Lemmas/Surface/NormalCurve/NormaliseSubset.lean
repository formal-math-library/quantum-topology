/-
Removing the returning pieces of a curve system adds no point on the edges.
-/
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Surface.NormalCurve.CurveSystem
import Canon.Lemmas.Surface.NormalCurve.Face
import Canon.Lemmas.Surface.NormalCurve.UTurn

/-!
# Normal position without new points on the edges

The U-turn moves which remove the returning pieces of an edge-transverse curve system of a
triangulated surface only take points off the edges.  So the curve system without returning
pieces that they lead to meets the edges in a subset of the points in which the given system
meets them.  For an ideal triangulation of an open subset `U` of a surface `S` and curves none
of which is null-homotopic in `S`, the result is a normal curve system of `U`.

## Main statements

* `Surface.IdealTriangulation.exists_hasNoReturn_loopHomotopic_subset`: an edge-transverse curve
  system is freely homotopic, curve by curve, to one without returning pieces which meets the
  edges in a subset of the points of the given one.
* `Surface.IdealTriangulation.exists_isNormalSystem_loopHomotopic_subset`: in an open subset of
  a surface, an edge-transverse curve system whose curves are not null-homotopic in the surface
  is freely homotopic there, curve by curve, to a normal curve system which meets the edges in
  a subset of the points of the given one.
-/

open scoped Manifold ContDiff
open TopologicalSpace Set

namespace Surface

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [BoundarylessManifold (𝓡∂ 2) S] {F E : Type*}

/-- An edge-transverse curve system can be moved, each curve within its free homotopy class, to
an edge-transverse curve system without returning pieces which meets the edges only in points
in which the given system meets them. -/
theorem exists_hasNoReturn_loopHomotopic_subset {lam : IdealTriangulation S F E}
    {o : Manifold.Orientation (𝓡∂ 2) S} (h : lam.IsSmooth (𝓡∂ 2) o) {n : ℕ}
    {γ : Fin n → ℝ → S} (hγ : IsCurveSystem γ) (ht : ∀ i, lam.IsEdgeTransverse (γ i)) :
    ∃ γ' : Fin n → ℝ → S, IsCurveSystem γ' ∧ (∀ i, lam.IsEdgeTransverse (γ' i)) ∧
      (∀ i, lam.HasNoReturn (γ' i)) ∧ (∀ i, LoopHomotopic (γ i) (γ' i)) ∧
      (⋃ i, range (γ' i)) ∩ ⋃ e, lam.edgeSet e ⊆ (⋃ i, range (γ i)) ∩ ⋃ e, lam.edgeSet e := by
  suffices H : ∀ (N : ℕ) (γ : Fin n → ℝ → S), IsCurveSystem γ →
      (∀ i, lam.IsEdgeTransverse (γ i)) →
      ((⋃ j, range (γ j)) ∩ ⋃ e, lam.edgeSet e).ncard = N →
      ∃ γ' : Fin n → ℝ → S, IsCurveSystem γ' ∧ (∀ i, lam.IsEdgeTransverse (γ' i)) ∧
        (∀ i, lam.HasNoReturn (γ' i)) ∧ (∀ i, LoopHomotopic (γ i) (γ' i)) ∧
        (⋃ i, range (γ' i)) ∩ ⋃ e, lam.edgeSet e ⊆
          (⋃ i, range (γ i)) ∩ ⋃ e, lam.edgeSet e from
    H _ γ hγ ht rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro γ hγ ht hN
    by_cases hr : ∀ i, lam.HasNoReturn (γ i)
    · exact ⟨γ, hγ, ht, hr, fun i =>
        LoopHomotopic.refl (hγ.contMDiff i).continuous (hγ.periodic i), Subset.rfl⟩
    · obtain ⟨i, hi⟩ := not_forall.1 hr
      obtain ⟨γ₁, hγ₁, ht₁, hH₁, hlt⟩ := exists_ssubset_of_not_hasNoReturn h hγ ht hi
      have hlt' := Set.ncard_lt_ncard hlt (finite_iUnion_range_inter_iUnion_edgeSet hγ ht)
      obtain ⟨γ₂, hγ₂, ht₂, hr₂, hH₂, hsub⟩ := ih _ (hN ▸ hlt') γ₁ hγ₁ ht₁ rfl
      exact ⟨γ₂, hγ₂, ht₂, hr₂, fun i => (hH₁ i).trans (hH₂ i), hsub.trans hlt.subset⟩

/-- **Normal position without new points on the edges.**  Let `lam` be a smooth ideal
triangulation of an open subset `U` of the oriented surface `S` without boundary.  An
edge-transverse curve system of `U` none of whose curves is null-homotopic in `S` can be moved,
each curve within its free homotopy class in `S`, to a normal curve system of `U` which meets
the edges only in points in which the given system meets them. -/
theorem exists_isNormalSystem_loopHomotopic_subset {o : Manifold.Orientation (𝓡∂ 2) S}
    {U : Opens S} {lam : IdealTriangulation U F E}
    (h : lam.IsSmooth (𝓡∂ 2) (o.restrictOpens U)) {n : ℕ} {γ : Fin n → ℝ → U}
    (hγ : IsCurveSystem γ) (ht : ∀ i, lam.IsEdgeTransverse (γ i))
    (hess : ∀ i z, ¬ LoopHomotopic (fun s => (γ i s : S)) fun _ => z) :
    ∃ γ' : Fin n → ℝ → U, lam.IsNormalSystem γ' ∧
      (∀ i, LoopHomotopic (fun s => (γ i s : S)) fun s => (γ' i s : S)) ∧
      (⋃ i, range (γ' i)) ∩ ⋃ e, lam.edgeSet e ⊆ (⋃ i, range (γ i)) ∩ ⋃ e, lam.edgeSet e := by
  obtain ⟨γ', hγ', ht', hr', hH, hsub⟩ := exists_hasNoReturn_loopHomotopic_subset h hγ ht
  have hH' : ∀ i, LoopHomotopic (fun s => (γ i s : S)) fun s => (γ' i s : S) := fun i =>
    (hH i).comp continuous_subtype_val
  refine ⟨γ', ⟨hγ', fun i => ?_, ht', hr'⟩, hH', hsub⟩
  -- a curve which meets no edge is null-homotopic in `U`, hence in `S`
  by_contra hne
  push Not at hne
  obtain ⟨x, hx⟩ := exists_nullHomotopy_of_forall_notMem_edgeSet (lam := lam)
    (hγ'.contMDiff i).continuous (hγ'.periodic i) hne
  exact hess i x ((hH' i).trans (hx.comp continuous_subtype_val))

end IdealTriangulation

end Surface
