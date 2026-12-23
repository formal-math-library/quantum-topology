import Canon.Bordism.Higher.StructureGroup.Proofs.AssociatedBundle
import Canon.Published3.Topology.AssociatedVectorBundle

/-!
# The vector bundle associated to a principal bundle with a left action

The proofs about structure groups take the charts of a principal bundle with a left action of `G`
that is left multiplication in every chart (`CobordismGeneral.StructureGroup.LeftCharts`).  So the
changes of charts are right translations.  Followed by the inversion of `G` these charts are an
official atlas, with left translations as changes of charts.  The transition functions are then
inverse to each other, and the associated vector bundle and the frames are the same.

## Main results

* `Published3.Links.LeftCharts.transition_atlas`: the transition functions.
* `Published3.Links.LeftCharts.core_eq_associatedBundle`: the associated vector bundle.
* `Published3.Links.LeftCharts.frame_eq`: the frames.
-/

open Bundle CobordismGeneral.StructureGroup

namespace Published3.Links.LeftCharts

variable {G P X : Type*} [Group G] [TopologicalSpace G] [ContinuousInv G] [TopologicalSpace P]
  [TopologicalSpace X] [MulAction G P] {pr : P → X} (T : LeftCharts G pr)

/-- In the charts followed by the inversion of the group, the changes of charts are the left
translations by the inverses of the elements by which the charts of the proofs differ. -/
theorem coordChange_eq {i j b : X} (hi : b ∈ (T.chart i).baseSet) (hj : b ∈ (T.chart j).baseSet)
    (g : G) : ((T.chart i).transFiberHomeomorph (.inv G)).coordChange
      ((T.chart j).transFiberHomeomorph (.inv G)) b g = (T.change i j b)⁻¹ * g := by
  have hb : pr ((T.chart i).toOpenPartialHomeomorph.symm (b, g⁻¹)) = b :=
    (T.chart i).proj_symm_apply' hi
  change ((T.chart j) ((T.chart i).toOpenPartialHomeomorph.symm (b, g⁻¹))).2⁻¹ = _
  rw [T.chart_snd_eq (i := i) (by rwa [hb]) (by rwa [hb]), hb, (T.chart i).apply_symm_apply' hi,
    mul_inv_rev, inv_inv]

/-- The charts of a principal bundle with a left action, followed by the inversion of the group, as
an official atlas. -/
def atlas : PrincipalAtlas G pr X where
  chart x := (T.chart x).transFiberHomeomorph (.inv G)
  indexAt := id
  mem_baseSet_at := T.mem
  coordChange_eq_mul hi hj g := by
    rw [coordChange_eq T hi hj, coordChange_eq T hi hj, mul_one]

/-- **The transition functions** of the official atlas are inverse to the changes of charts of the
proofs, which multiply on the right. -/
theorem transition_atlas (i j x : X) : (atlas T).transition i j x = (T.change i j x)⁻¹ := by
  change ((T.chart j) ((T.chart i).toOpenPartialHomeomorph.symm (x, 1⁻¹))).2⁻¹ = _
  rw [inv_one]
  rfl

variable {n : ℕ} (χ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ)

/-- **The associated vector bundle** of a homomorphism to the orthogonal group.  The proofs change
its charts by the transposed matrices, which are the inverse ones, and so by those of the official
bundle. -/
theorem core_eq_associatedBundle : T.core χ = (atlas T).associatedBundle χ := by
  have h : (fun i j x => rowMap (χ (T.change i j x))) = fun i j x =>
      Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (χ ((atlas T).transition i j x)) := by
    funext i j x
    rw [transition_atlas, map_inv]
    rfl
  unfold LeftCharts.core PrincipalAtlas.associatedBundle
  simp only [h]
  rfl

/-- **The frame of a point** of the principal bundle: the rows of a matrix, in the proofs, are the
columns of its inverse.  The fibres of both vector bundles are `ℝⁿ`. -/
theorem frame_eq (p : P) : (T.frame χ p).proj = ((atlas T).frame χ p).proj ∧
    ∀ j, (show EuclideanSpace ℝ (Fin n) from (T.frame χ p).basis j) =
      (show EuclideanSpace ℝ (Fin n) from ((atlas T).frame χ p).basis j) := by
  have h (j : Fin n) : rotateBasis (χ (T.chart (pr p) p).2) (EuclideanSpace.basisFun (Fin n) ℝ) j =
      precompBasis (χ (T.chart (pr p) p).2⁻¹) (EuclideanSpace.basisFun (Fin n) ℝ) j := by
    rw [map_inv]
    rfl
  exact ⟨show pr p = pr p from rfl, h⟩

end Published3.Links.LeftCharts
