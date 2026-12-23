/-
Submanifold charts at the level of a function affine on faces.
-/
import Canon.Lemmas.TopManifold.SubtypeChart
import Canon.Other.Proofs.Lemmas.Manifold.PL.Straighten
import Canon.Other.Proofs.Lemmas.Manifold.PL.TopologicalChart
import Canon.TopManifold.Submanifold

/-!
# Charts of a level

Where a polyhedron is a piecewise-linear 3-manifold, a function affine on the faces that is not
constant on the face of a point is a coordinate near it, and not the first one on the boundary.
So a set that is near the point the zero level of such a function has submanifold charts there.

## Main results

* `NormalSurfaces.Haken.Hierarchy.hasFlatChartAt_or_hasBoundaryChartAt_level`.
-/

open Set Function Topology Geometry Filter

namespace NormalSurfaces.Haken.Hierarchy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {K : SimplicialComplex ℝ E}

/-- **Charts at a level.** -/
theorem hasFlatChartAt_or_hasBoundaryChartAt_level {X : Set E} (hKX : K.space = X)
    (hK : K.faces.Finite) (hX : Canon.IsPLManifoldSet 3 K.space) {P : E → ℝ} {x : X}
    (hx : Canon.vertexMap K P x = 0)
    (hP : ∀ t ∈ K.faces, (x : E) ∈ Canon.openFace t → ∀ v ∈ t, P v ≠ 0) {S : Set X}
    (hS : ∀ᶠ y in 𝓝 x, y ∈ S ↔ Canon.vertexMap K P y = 0) :
    TopManifold.HasFlatChartAt 3 2 S x ∨ TopManifold.HasBoundaryChartAt 3 2 S x := by
  classical
  subst hKX
  obtain ⟨U, f, hf, hxU⟩ := hX x.1 x.2
  obtain ⟨s, hs, hxs⟩ := Canon.exists_face_mem_openFace K x.2
  obtain ⟨v₀, h₀, v₁, h₁, hne⟩ : ∃ v₀ ∈ s, ∃ v₁ ∈ s, P v₀ ≠ P v₁ := by
    by_contra! h
    obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces hs
    refine hP s hs hxs v hv ?_
    have hsx := Canon.openFace_subset_convexHull s hxs
    rw [← hx, Canon.vertexMap_eq_sum hs hsx, Finset.sum_congr rfl fun w hw => by rw [h w hw v hv],
      ← Finset.sum_smul, (Canon.bary_spec hs hsx).2.2.1, one_smul]
  obtain ⟨W, W', g, h, i, q, hW, hW', hxW, hg, hh, hgm, hhm, hhg, hgh, hq, hg0, hval⟩ :=
    Canon.exists_affine_levelCoordinates hK P hs hxs h₀ h₁ hne hf hxU
  have hpl : Canon.IsPLChartOn 3 K.space W g := {
    isOpen := hW
    isPiecewiseAffineOn := hg
    isEmbedding := IsEmbedding.subtypeVal.comp
      (LeftInverse.isEmbedding (f := hhm.restrict h _ (K.space ∩ W))
        (g := hgm.restrict g (K.space ∩ W) _) (fun a => Subtype.ext (hhg a.2))
        (hh.mapsToRestrict hhm) (hg.1.mapsToRestrict hgm))
    exists_isOpen := ⟨W', hW', (hgm.image_subset.trans (inter_comm _ _).subset).antisymm
      fun u hu => ⟨h u, hhm ⟨hu.2, hu.1⟩, hgh ⟨hu.2, hu.1⟩⟩⟩ }
  obtain ⟨e, hes, hev⟩ := hpl.exists_halfSpace_chart x
  obtain ⟨O, hOS, hO, hxO⟩ := eventually_nhds_iff.1 hS
  let e₁ := e.restrOpen O hO
  have he₁ : ∀ y ∈ e₁.source, y ∈ e.source ∧ y ∈ O := fun y hy => by
    simpa [e₁, OpenPartialHomeomorph.restrOpen_source] using hy
  have hxe : x ∈ e₁.source := by simp [e₁, hes, hxW, hxO]
  set σ : Equiv.Perm (Fin 3) := Equiv.swap i 2 with hσ
  let c : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 fun j => if j = 2 then (e x).1 i else 0
  let A : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ).toHomeomorph.trans (Homeomorph.subRight c)
  have hA : ∀ u j, A u j = u (σ j) - c j := fun u j => by
    simp [A, hσ, Equiv.symm_swap]
  have hlev : ∀ y ∈ e₁.source, y ∈ S ↔ A (e y).1 ∈ TopManifold.coordPlane 3 2 := fun y hy => by
    obtain ⟨hye, hyO⟩ := he₁ y hy
    have hyW : (y : E) ∈ W := by rwa [hes] at hye
    have hcoord : ∀ z ∈ e.source, (e z).1 i = g z.1 i := fun z hz => congrFun (hev z hz) i
    have h1 := hval y.1 ⟨y.2, hyW⟩
    rw [hx, sub_zero] at h1
    have hd : A (e y).1 2 = g y.1 i - g x.1 i := by
      rw [hA, ← hcoord y hye, ← hcoord x (he₁ x hxe).1]
      simp [hσ, c]
    rw [hOS y hyO, h1]
    constructor
    · intro h j hj
      obtain rfl : j = 2 := Fin.ext (by omega)
      rw [hd]
      exact (mul_eq_zero.1 h).resolve_left hq
    · intro h
      rw [← hd, h 2 le_rfl, mul_zero]
  by_cases h0 : (e x).1 0 = 0
  · refine Or.inr ⟨by norm_num, ?_⟩
    have hi : i ≠ 0 := hg0 ((congrFun (hev x (he₁ x hxe).1) 0).symm.trans h0)
    have hA0 : ∀ u, A u 0 = u 0 := fun u => by
      simp [hA, hσ, c, Equiv.swap_apply_of_ne_of_ne hi.symm (by decide : (0 : Fin 3) ≠ 2)]
    let A' : EuclideanHalfSpace 3 ≃ₜ EuclideanHalfSpace 3 :=
      A.subtype fun u => by
        show 0 ≤ u 0 ↔ 0 ≤ A u 0
        rw [hA0]
    refine ⟨e₁.trans A'.toOpenPartialHomeomorph, by simpa using hxe, (hA0 _).trans h0,
      TopManifold.image_source_inter_eq_of_mem_iff _ _ _ fun y hy => ?_⟩
    exact hlev y (by simpa using hy)
  · refine Or.inl ?_
    let ι : OpenPartialHomeomorph (EuclideanHalfSpace 3) (EuclideanSpace ℝ (Fin 3)) := {
      toFun := Subtype.val
      invFun := fun v => if hv : 0 ≤ v 0 then ⟨v, hv⟩ else ⟨0, le_rfl⟩
      source := {u | 0 < u.1 0}
      target := {v | 0 < v 0}
      map_source' := fun u hu => hu
      map_target' := fun v hv => by
        show 0 < (dite (0 ≤ v 0) _ _ : EuclideanHalfSpace 3).1 0
        rw [dif_pos (le_of_lt hv)]
        exact hv
      left_inv' := fun u hu => dif_pos u.2
      right_inv' := fun v hv => by rw [dif_pos (le_of_lt hv)]
      open_source := isOpen_lt continuous_const (by fun_prop)
      open_target := isOpen_lt continuous_const (by fun_prop)
      continuousOn_toFun := continuous_subtype_val.continuousOn
      continuousOn_invFun := IsInducing.subtypeVal.continuousOn_iff.2
        (continuousOn_id.congr fun v hv => by
          show (dite (0 ≤ v 0) _ _ : EuclideanHalfSpace 3).1 = v
          rw [dif_pos (le_of_lt hv)]) }
    refine ⟨(e₁.trans ι).trans A.toOpenPartialHomeomorph, ?_,
      TopManifold.image_source_inter_eq_of_mem_iff _ _ _ fun y hy => ?_⟩
    · simpa [ι] using ⟨hxe, lt_of_le_of_ne (e x).2 (Ne.symm h0)⟩
    · exact hlev y (by simpa using hy.1.1)

end NormalSurfaces.Haken.Hierarchy
