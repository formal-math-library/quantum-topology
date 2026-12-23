import Canon.Lemmas.Bordism.MorseChart
import Canon.Lemmas.Manifold.Orientation.EuclideanDet
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Lemmas.Manifold.SignedZeros.Atlas

/-!
# Oriented families of charts of an oriented manifold

The interior of an oriented manifold, with or without boundary, has charts in Euclidean space that
preserve the orientation.  They form an oriented family of charts in the sense of
`SignedZeros.IsOrientedAtlas`.

## Main results

* `Manifold.Orientation.exists_isPositiveChart`: orientation-preserving charts exist.
* `Manifold.Orientation.isOrientedAtlas_subtypeRestr`: they form an oriented family.
-/

open Set Filter Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold.Orientation

variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {o : Orientation I M}
  {φ ψ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}

/-- The chart `φ` is smooth and preserves the orientation. -/
structure IsPositiveChart (o : Orientation I M)
    (φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) : Prop where
  contMDiffOn : ContMDiffOn I (𝓡 n) ∞ φ φ.source
  contMDiffOn_symm : ContMDiffOn (𝓡 n) I ∞ φ.symm φ.target
  preservesAt : ∀ x ∈ φ.source, o.PreservesAt (euclidean n) φ x

namespace IsPositiveChart

theorem contMDiffAt_comp_symm (hφ : o.IsPositiveChart φ) (hψ : o.IsPositiveChart ψ) {z : M}
    (h : z ∈ φ.source) (h' : z ∈ ψ.source) : ContMDiffAt (𝓡 n) (𝓡 n) ∞ (ψ ∘ φ.symm) (φ z) := by
  refine ContMDiffAt.comp _ ?_
    (hφ.contMDiffOn_symm.contMDiffAt (φ.open_target.mem_nhds (φ.map_source h)))
  rw [φ.left_inv h]
  exact hψ.contMDiffOn.contMDiffAt (ψ.open_source.mem_nhds h')

/-- Changes of coordinates have positive Jacobian determinant. -/
theorem det_pos (hφ : o.IsPositiveChart φ) (hψ : o.IsPositiveChart ψ) {z : M}
    (h : z ∈ φ.source) (h' : z ∈ ψ.source) : 0 < (fderiv ℝ (ψ ∘ φ.symm) (φ z)).det := by
  refine euclidean_preservesAt_iff_fderiv_det_pos.1 ((hφ.preservesAt z h).of_comp_right
    ((hψ.preservesAt z h').congr_of_eventuallyEq ?_)
    ((hφ.contMDiffAt_comp_symm hψ h h').mdifferentiableAt (by simp))
    ((hφ.contMDiffOn.contMDiffAt (φ.open_source.mem_nhds h)).mdifferentiableAt (by simp)))
  filter_upwards [φ.open_source.mem_nhds h] with y hy
  simp [φ.left_inv hy]

end IsPositiveChart

/-- **Orientation-preserving charts form an oriented family** on an open subset. -/
theorem isOrientedAtlas_subtypeRestr {U : TopologicalSpace.Opens M}
    {φ : U → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (hφ : ∀ x, o.IsPositiveChart (φ x)) (hx : ∀ x, x.1 ∈ (φ x).source) :
    SignedZeros.IsOrientedAtlas fun x => (φ x).subtypeRestr ⟨x⟩ := by
  have key : ∀ {x y z : U}, z ∈ ((φ x).subtypeRestr ⟨x⟩).source →
      z ∈ ((φ y).subtypeRestr ⟨y⟩).source →
      (φ y).subtypeRestr ⟨y⟩ ∘ ((φ x).subtypeRestr ⟨x⟩).symm =ᶠ[𝓝 ((φ x).subtypeRestr ⟨x⟩ z)]
        φ y ∘ (φ x).symm := fun {x y z} h _ => by
    filter_upwards [((φ x).subtypeRestr ⟨x⟩).open_target.mem_nhds
      (((φ x).subtypeRestr ⟨x⟩).map_source h)] with p hp
    exact congrArg (φ y) ((φ x).subtypeRestr_symm_apply ⟨x⟩ hp)
  refine ⟨fun x => by simpa using hx x, fun {x y z} h h' => ?_, fun {x y z} h h' => ?_⟩
  · exact (contMDiffAt_iff_contDiffAt.1 ((hφ x).contMDiffAt_comp_symm (hφ y) (by simpa using h)
      (by simpa using h'))).congr_of_eventuallyEq (key h h')
  · rw [(key h h').fderiv_eq]
    exact (hφ x).det_pos (hφ y) (by simpa using h) (by simpa using h')

/-- A smooth chart with connected domain preserves the orientation, perhaps after an isometry. -/
theorem exists_isPositiveChart_transHomeomorph (hn : n ≠ 0) (o : Orientation I M)
    (h : ContMDiffOn I (𝓡 n) ∞ φ φ.source) (h' : ContMDiffOn (𝓡 n) I ∞ φ.symm φ.target)
    (hc : IsPreconnected φ.source) :
    ∃ R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      o.IsPositiveChart (φ.transHomeomorph R.toHomeomorph) := by
  have hR (R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
      ContMDiff (𝓡 n) (𝓡 n) ∞ R := R.contDiff.contMDiff
  obtain ⟨R, h1⟩ : ∃ R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      ∀ x ∈ φ.source, o.PreservesAt (euclidean n) (R ∘ φ) x := by
    rcases o.forall_preservesAt_or_forall_neg (euclidean n) (n := ∞) (by simp) hc
      (fun x hx => isLocalDiffeomorphAt_of_contMDiffOn h h' hx) with h1 | h1
    · exact ⟨.refl ℝ _, h1⟩
    · let v : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero hn⟩ 1
      refine ⟨(Submodule.span ℝ {v})ᗮ.reflection, fun x hx => PreservesAt.comp
        (euclidean_reverses_reflection v (by simp [v]) (φ x)).of_neg_right (h1 x hx)
        ((hR _).mdifferentiable (by simp) _)
        ((h.contMDiffAt (φ.open_source.mem_nhds hx)).mdifferentiableAt (by simp))⟩
  exact ⟨R, (hR R).comp_contMDiffOn h,
    h'.comp (hR R.symm).contMDiffOn fun y hy => hy, h1⟩

/-- Every interior point lies in an orientation-preserving chart. -/
theorem exists_isPositiveChart (hn : n ≠ 0) (o : Orientation I M) {x : M}
    (hx : I.IsInteriorPoint x) :
    ∃ φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)),
      o.IsPositiveChart φ ∧ x ∈ φ.source := by
  let φ := interiorChartAt I x
  have hxs : x ∈ φ.source := mem_interiorChartAt_source_self hx
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 φ.open_target _ (φ.map_source hxs)
  let ψ := φ.symm.restrOpen (ball (φ x) r) isOpen_ball
  have hψ : ψ.source = ball (φ x) r := inter_eq_right.2 hb
  have hψs : ψ.target ⊆ φ.source := inter_subset_left
  obtain ⟨R, hR⟩ := exists_isPositiveChart_transHomeomorph hn o (φ := ψ.symm)
    ((contMDiffOn_extChartAt (I := I) (x := x) (n := ∞)).mono fun y hy => by
      simpa using (hψs hy).1)
    ((contMDiffOn_extChartAt_symm (I := I) (n := ∞) x).mono fun y hy => hy.1.1)
    (by
      rw [OpenPartialHomeomorph.symm_source, ← ψ.image_source_eq_target, hψ]
      exact (convex_ball _ _).isPreconnected.image _ (ψ.continuousOn.mono hψ.ge))
  refine ⟨_, hR, ?_⟩
  have h := ψ.map_source (hψ.ge (mem_ball_self hr))
  rwa [show ψ (φ x) = x from φ.left_inv hxs] at h

end Manifold.Orientation
