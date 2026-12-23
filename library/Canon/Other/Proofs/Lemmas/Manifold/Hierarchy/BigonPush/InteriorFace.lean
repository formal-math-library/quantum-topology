import Canon.Other.Proofs.Lemmas.Manifold.InvarianceOfDomain
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold
import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Interior points spread along a face

A finite complex is mapped injectively into a manifold. If a point of a face is on none of the
smaller faces and its image is interior to that of the space, this stays so when the point is moved
towards any point of the face, by invariance of domain.

## Main results

* `Canon.mem_interior_image_of_homothety`
-/

open Set Geometry

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : SimplicialComplex ℝ E}

/-- If the image of a point `z` of a finite complex, mapped continuously and injectively into a
manifold, is interior to the image of the space and `z` is in a face `s` and in the hull of none
of its proper parts, then so are the images of the points between it and a point of the face. -/
theorem mem_interior_image_of_homothety {N : Type*} [TopologicalSpace N] [T2Space N] {n : ℕ}
    [NeZero n] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] {φ : E → N} (hK : K.faces.Finite)
    (hφ : ContinuousOn φ K.space) (hinj : Set.InjOn φ K.space) {s : Finset E} (hs : s ∈ K.faces)
    {y z : E} (hz : φ z ∈ interior (φ '' K.space)) (hzs : z ∈ convexHull ℝ (s : Set E))
    (hmin : ∀ t ⊂ s, z ∉ convexHull ℝ (t : Set E)) (hy : y ∈ convexHull ℝ (s : Set E))
    {μ : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1) : φ (y + μ • (z - y)) ∈ interior (φ '' K.space) := by
  classical
  have hKc : IsCompact K.space :=
    hK.isCompact_biUnion fun t _ => t.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  set B : Set E := ⋃ t ∈ {t ∈ K.faces | z ∉ convexHull ℝ (t : Set E)}, convexHull ℝ (t : Set E)
  have hB : IsCompact B := (hK.subset fun t ht => ht.1).isCompact_biUnion fun t _ =>
    t.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  have hBK : B ⊆ K.space := iUnion₂_subset fun t ht => K.convexHull_subset_space ht.1
  set U : Set N := interior (φ '' K.space) \ φ '' B
  have hU : IsOpen U :=
    isOpen_interior.sdiff (hB.image_of_continuousOn (hφ.mono hBK)).isClosed
  have hzK := K.convexHull_subset_space hs hzs
  have hzU : φ z ∈ U := ⟨hz, fun ⟨w, hw, he⟩ => by
    obtain ⟨t, ht, hwt⟩ := mem_iUnion₂.1 hw
    exact ht.2 (hinj (hBK hw) hzK he ▸ hwt)⟩
  have : CompactSpace K.space := isCompact_iff_compactSpace.1 hKc
  let e : K.space ≃ₜ φ '' K.space :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.Set.imageOfInjOn φ K.space hinj)
      (hφ.domRestrict.subtype_mk _)
  have hUK : U ⊆ φ '' K.space := fun Y hY => interior_subset hY.1
  -- the homothety, read in the manifold
  let w : U → E := fun Y => y + μ • ((e.symm ⟨Y, hUK Y.2⟩ : E) - y)
  have he : ∀ Y : U, φ (e.symm ⟨Y, hUK Y.2⟩ : E) = Y := fun Y => by
    conv_rhs => rw [show (Y : N) = ((e (e.symm ⟨Y, hUK Y.2⟩) : φ '' K.space) : N) by
      rw [e.apply_symm_apply]]
    rfl
  have hw : ∀ Y, w Y ∈ K.space := fun Y => by
    obtain ⟨t, ht, hXt⟩ := SimplicialComplex.mem_space_iff.1 (e.symm ⟨Y, hUK Y.2⟩).2
    have hzt : z ∈ convexHull ℝ (t : Set E) := by
      by_contra h
      exact Y.2.2 ⟨_, mem_iUnion₂.2 ⟨t, ⟨ht, h⟩, hXt⟩, he Y⟩
    have hst : s ⊆ t := fun v hv => by
      by_contra hvt
      refine hmin (s ∩ t) (Finset.ssubset_iff_subset_ne.2 ⟨Finset.inter_subset_left,
        fun h => hvt (Finset.mem_inter.1 (h.symm ▸ hv)).2⟩) ?_
      rw [Finset.coe_inter]
      exact K.inter_subset_convexHull hs ht ⟨hzs, hzt⟩
    exact SimplicialComplex.mem_space_iff.2 ⟨t, ht, (convex_convexHull ℝ _).add_smul_sub_mem
      (convexHull_mono (Finset.coe_subset.2 hst) hy) hXt ⟨hμ.le, hμ1⟩⟩
  have hwc : Continuous w := continuous_const.add (((continuous_subtype_val.comp
    (e.symm.continuous.comp (continuous_subtype_val.subtype_mk _))).sub
      continuous_const).const_smul μ)
  have hwi : Function.Injective fun Y => φ (w Y) := fun Y Y' h => by
    have h1 := smul_right_injective E hμ.ne' (add_left_cancel (hinj (hw Y) (hw Y') h))
    exact Subtype.ext ((he Y).symm.trans ((congrArg φ (sub_left_injective h1)).trans (he Y')))
  have hopen : IsOpenMap fun Y => φ (w Y) := by
    let : ChartedSpace (EuclideanSpace ℝ (Fin n)) U :=
      inferInstanceAs (ChartedSpace (EuclideanSpace ℝ (Fin n)) (⟨U, hU⟩ : TopologicalSpace.Opens N))
    exact isOpenMap_of_injective_interior (n := n)
      (fun Y => manifoldInterior_eq_univ_of_chartedSpace (n := n) (M := U) ▸ mem_univ Y)
      (fun Y => manifoldInterior_eq_univ_of_chartedSpace (n := n) (M := N) ▸ mem_univ Y)
      (hφ.comp_continuous hwc hw) hwi
  refine interior_maximal ?_ hopen.isOpen_range ⟨⟨φ z, hzU⟩, ?_⟩
  · rintro _ ⟨Y, rfl⟩
    exact mem_image_of_mem φ (hw Y)
  · show φ (y + μ • ((e.symm ⟨φ z, hUK hzU⟩ : E) - y)) = _
    rw [show e.symm ⟨φ z, hUK hzU⟩ = ⟨z, hzK⟩ from e.symm_apply_eq.2 (Subtype.ext rfl)]

end Canon
