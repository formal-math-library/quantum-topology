/-
The identification of two glued boundary sides of a smoothly triangulated surface, read in the
parameters of the sides, is an increasing diffeomorphism of the interval.
-/
import Canon.Lemmas.Surface.WallSideSlope
import Canon.Lemmas.Surface.EdgeGluingSides
import Canon.Lemmas.QuantumTrace.Reindex.Enlarge

/-!
# The seam of an edge gluing in the parameters of two boundary sides

Let `pr : S₀ → S` glue the boundary edges `a` and `b` of a surface `S₀`
(`Surface.IsEdgeGluing`), and let `S₀` have a smooth ideal triangulation in which `a` is the
boundary side `k₁` of a face `f₁` and `b` the boundary side `k₂` of a face `f₂`.  Each side is
parametrised by the open interval from `0` to `1`, and `pr` identifies the points of the two
sides; so it induces a bijection of the interval.  Here this bijection is shown to be a
diffeomorphism, which is increasing once the parameter of the second side is reversed: the two
sides are glued with their directions opposed.

In a chart of the glued surface at a point of the seam the two faces next to the seam are two
triangles on different sides of a curve, with Jacobians of the same sign since `pr` preserves
the orientations; the statement is then the plane computation
`Surface.exists_hasDerivAt_pos_of_opposite_sides`.

## Main statements

* `Surface.IsEdgeGluing.exists_hasFDerivWithinAt_extChartAt_comp`: a face followed by the
  projection, in a chart of the glued surface.
* `Surface.IsEdgeGluing.exists_hasDerivAt_pos_of_isSidePoint`: the local statement.
* `Surface.IsEdgeGluing.exists_seam_param`: the identification of the two sides in their
  parameters.
-/

open scoped Manifold ContDiff Topology
open Set Filter Module

universe u v w

noncomputable section

namespace Surface.IsEdgeGluing

variable {S₀ S : Type u} [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
  [IsManifold (𝓡∂ 2) ∞ S₀] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o₀ : Manifold.Orientation (𝓡∂ 2) S₀}
  {o : Manifold.Orientation (𝓡∂ 2) S} {a b : Set S₀} {pr : S₀ → S}

variable {F : Type v} {E : Type w} {lam : IdealTriangulation S₀ F E}

open IdealTriangulation in
/-- A face of a smooth ideal triangulation of the surface that is glued, followed by the
projection and read in the chart of the glued surface at the image `p` of a point of the plane
triangle, side points included: the plane map is smooth within the plane triangle at that
point, and its derivative within the plane triangle carries the standard basis of the plane to
a basis that defines the orientation at `p`. -/
theorem exists_hasFDerivWithinAt_extChartAt_comp (hpr : IsEdgeGluing o₀ o a b pr)
    (h : lam.IsSmooth (𝓡∂ 2) o₀) (f : F) {q : EuclideanSpace ℝ (Fin 2)}
    (hq : planeToTriangle q ∈ idealTriangle) {p : S}
    (hp : pr (lam.faceMap f ⟨planeToTriangle q, hq⟩) = p) :
    ∃ (g : EuclideanSpace ℝ (Fin 2) → S)
      (D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (bas : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)))
      (hdim : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2),
      (∀ (q' : EuclideanSpace ℝ (Fin 2)) (hq' : planeToTriangle q' ∈ idealTriangle),
        g q' = pr (lam.faceMap f ⟨planeToTriangle q', hq'⟩)) ∧
      ContinuousWithinAt g (planeToTriangle ⁻¹' idealTriangle) q ∧
      ContDiffWithinAt ℝ ∞ (extChartAt (𝓡∂ 2) p ∘ g) (planeToTriangle ⁻¹' idealTriangle) q ∧
      HasFDerivWithinAt (extChartAt (𝓡∂ 2) p ∘ g) D (planeToTriangle ⁻¹' idealTriangle) q ∧
      (∀ i, bas i = D (EuclideanSpace.single i 1)) ∧
      (bas.reindex (finCongr hdim.symm)).orientation = o.toFun p := by
  subst hp
  obtain ⟨g, hg1, hg2, hg3⟩ :=
    h.exists_planeMap_comp hpr.contMDiff hpr.2.2.2.2.1 finrank_euclideanSpace_fin f
  have hgw : ContMDiffWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) ∞ g
      (planeToTriangle ⁻¹' idealTriangle) q := hg2 q hq
  obtain ⟨bas, hb, hbo⟩ := hg3 q hq
  have hgq : g q = pr (lam.faceMap f ⟨planeToTriangle q, hq⟩) := hg1 q hq
  rw [← hgq]
  refine ⟨g, mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) g
    (planeToTriangle ⁻¹' idealTriangle) q, bas, finrank_euclideanSpace_fin, hg1,
    hgw.continuousWithinAt, ?_, ?_, hb, hbo⟩
  · have h1 := (contMDiffWithinAt_iff.1 hgw).2
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
      Function.comp_id, modelWithCornersSelf_coe, range_id, id_eq, preimage_id,
      inter_univ] at h1
    exact h1
  · have h2 := (hgw.mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt.2
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
      PartialEquiv.refl_coe, Function.comp_id, modelWithCornersSelf_coe, range_id, id_eq,
      preimage_id, inter_univ] at h2
    exact h2

open IdealTriangulation in
/-- **The identification of two glued boundary sides is smooth and increasing, locally.**  Let
`pr` glue the boundary edges `a` and `b` of a surface with a smooth ideal triangulation, `a`
being the boundary side `k₁` of the face `f₁` and `b` the side `k₂` of the face `f₂`, and let
`u` be a function such that the point at the parameter `u τ` of the first side is glued to the
point at the parameter `1 - τ` of the second.  Then at every `t` between `0` and `1` the
function `u` is smooth and has a positive derivative. -/
theorem exists_hasDerivAt_pos_of_isSidePoint (hpr : IsEdgeGluing o₀ o a b pr)
    (h : lam.IsSmooth (𝓡∂ 2) o₀) {f₁ f₂ : F} {k₁ k₂ : Fin 3}
    (h₁ : lam.IsBoundaryEdge (lam.side f₁ k₁)) (ha : a = lam.edgeSet (lam.side f₁ k₁))
    (hb : b = lam.edgeSet (lam.side f₂ k₂)) {u : ℝ → ℝ} (hu01 : MapsTo u (Ioo 0 1) (Ioo 0 1))
    (hu : ∀ τ ∈ Ioo (0 : ℝ) 1, ∀ s s', lam.IsSidePoint f₁ k₁ (u τ) s →
      lam.IsSidePoint f₂ k₂ (1 - τ) s' → pr s = pr s') {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∃ c, 0 < c ∧ HasDerivAt u c t ∧ ContDiffAt ℝ ∞ u t := by
  have hflip : ∀ τ ∈ Ioo (0 : ℝ) 1, 1 - τ ∈ Ioo (0 : ℝ) 1 := fun τ hτ =>
    ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  have hut := hu01 ht
  have hIoo : Ioo (0 : ℝ) 1 ∈ 𝓝 t := Ioo_mem_nhds ht.1 ht.2
  have hIoo' : Ioo (0 : ℝ) 1 ∈ 𝓝 (u t) := Ioo_mem_nhds hut.1 hut.2
  set A : Set (EuclideanSpace ℝ (Fin 2)) := planeToTriangle ⁻¹' idealTriangle with hA
  -- the points of the sides, read in the plane
  have hside : ∀ (f : F) (k : Fin 3) (τ : ℝ) (hτ : τ ∈ Ioo (0 : ℝ) 1),
      lam.IsSidePoint f k τ
        (lam.faceMap f ⟨planeToTriangle (sideLine k τ), sideLine_mem k hτ⟩) := by
    intro f k τ hτ
    have e : (⟨planeToTriangle (sideLine k τ), sideLine_mem k hτ⟩ : idealTriangle) =
        ⟨sideAt k τ, sideAt_mem k hτ.1 hτ.2⟩ := Subtype.ext (planeToTriangle_sideLine k τ)
    rw [e]
    exact lam.isSidePoint_faceMap_sideAt f k hτ.1 hτ.2
  set q₁ : EuclideanSpace ℝ (Fin 2) := sideLine k₁ (u t) with hq₁
  set q₂ : EuclideanSpace ℝ (Fin 2) := sideLine k₂ (1 - t) with hq₂
  have hq₁A : planeToTriangle q₁ ∈ idealTriangle := sideLine_mem k₁ hut
  have hq₂A : planeToTriangle q₂ ∈ idealTriangle := sideLine_mem k₂ (hflip t ht)
  set x : S₀ := lam.faceMap f₁ ⟨planeToTriangle q₁, hq₁A⟩ with hx
  set y : S₀ := lam.faceMap f₂ ⟨planeToTriangle q₂, hq₂A⟩ with hy
  have hxs : lam.IsSidePoint f₁ k₁ (u t) x := hside f₁ k₁ (u t) hut
  have hys : lam.IsSidePoint f₂ k₂ (1 - t) y := hside f₂ k₂ (1 - t) (hflip t ht)
  have hmema : ∀ τ (hτ : τ ∈ Ioo (0 : ℝ) 1),
      lam.faceMap f₁ ⟨planeToTriangle (sideLine k₁ τ), sideLine_mem k₁ hτ⟩ ∈ a := fun τ hτ => by
    rw [ha]
    exact mem_edgeSet_iff_isSidePoint.2 ⟨f₁, k₁, _, rfl, hside f₁ k₁ τ hτ⟩
  have hmemb : ∀ τ (hτ : τ ∈ Ioo (0 : ℝ) 1),
      lam.faceMap f₂ ⟨planeToTriangle (sideLine k₂ τ), sideLine_mem k₂ hτ⟩ ∈ b := fun τ hτ => by
    rw [hb]
    exact mem_edgeSet_iff_isSidePoint.2 ⟨f₂, k₂, _, rfl, hside f₂ k₂ τ hτ⟩
  have hxa : x ∈ a := hmema (u t) hut
  have hyb : y ∈ b := hmemb (1 - t) (hflip t ht)
  have hxy : pr x = pr y := hu t ht x y hxs hys
  -- the wall function at the common image, and the two faces in the chart there
  obtain ⟨V, g, hVo, hpV, hg, hzero, hℓ, hnn, hnp⟩ :=
    hpr.exists_wallFunction_nonneg_nonpos hxa hyb hxy
  obtain ⟨g₁, D₁, b₁, hd₁, hg₁, hg₁c, hg₁w, hg₁D, hb₁, hbo₁⟩ :=
    hpr.exists_hasFDerivWithinAt_extChartAt_comp h f₁ hq₁A (rfl : pr x = pr x)
  obtain ⟨g₂, D₂, b₂, hd₂, hg₂, hg₂c, hg₂w, hg₂D, hb₂, hbo₂⟩ :=
    hpr.exists_hasFDerivWithinAt_extChartAt_comp h f₂ hq₂A hxy.symm
  have hg₁q : g₁ q₁ = pr x := hg₁ q₁ hq₁A
  have hg₂q : g₂ q₂ = pr x := (hg₂ q₂ hq₂A).trans hxy.symm
  -- the two faces in the surface that is glued
  obtain ⟨hdim, hf⟩ := h
  obtain ⟨γ₁, hγ₁, hγ₁s, -⟩ := hf f₁
  obtain ⟨γ₂, hγ₂, hγ₂s, -⟩ := hf f₂
  have hγ₁t : Tendsto γ₁ (𝓝[A] q₁) (𝓝 x) := by
    have h1 := (hγ₁s q₁ hq₁A).continuousWithinAt.tendsto
    rwa [hγ₁ q₁ hq₁A] at h1
  have hγ₂t : Tendsto γ₂ (𝓝[A] q₂) (𝓝 y) := by
    have h1 := (hγ₂s q₂ hq₂A).continuousWithinAt.tendsto
    rwa [hγ₂ q₂ hq₂A] at h1
  have hg₁t : Tendsto g₁ (𝓝[A] q₁) (𝓝 (pr x)) := by
    have h1 := hg₁c.tendsto
    rwa [hg₁q] at h1
  have hg₂t : Tendsto g₂ (𝓝[A] q₂) (𝓝 (pr x)) := by
    have h1 := hg₂c.tendsto
    rwa [hg₂q] at h1
  have hl₁ : Tendsto (sideLine k₁) (𝓝 (u t)) (𝓝[A] q₁) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(hasDerivAt_sideLine k₁ (u t)).continuousAt.tendsto, ?_⟩
    filter_upwards [hIoo'] with τ hτ using sideLine_mem k₁ hτ
  have hl₂ : Tendsto (fun τ : ℝ => sideLine k₂ (1 - τ)) (𝓝 t) (𝓝[A] q₂) := by
    have hc : Continuous fun τ : ℝ => sideLine k₂ (1 - τ) :=
      (contDiff_sideLine k₂).continuous.comp (continuous_const.sub continuous_id)
    refine tendsto_nhdsWithin_iff.2 ⟨hc.tendsto t, ?_⟩
    filter_upwards [hIoo] with τ hτ using sideLine_mem k₂ (hflip τ hτ)
  -- the two bases define the same orientation
  have ho : b₁.orientation = b₂.orientation := by
    have h1 : (b₁.reindex (finCongr hd₁.symm)).orientation =
        (b₂.reindex (finCongr hd₁.symm)).orientation := hbo₁.trans hbo₂.symm
    rw [Basis.orientation_reindex, Basis.orientation_reindex] at h1
    exact (Orientation.reindex ℝ _ (finCongr hd₁.symm)).injective h1
  have hpos : 0 < D₁.det * D₂.det := Basis.det_mul_det_pos_of_orientation_eq
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis b₁ b₂ (D := (D₁ : _ →ₗ[ℝ] _))
    (D' := (D₂ : _ →ₗ[ℝ] _)) (fun i => by simpa using hb₁ i) (fun i => by simpa using hb₂ i) ho
  -- the two side curves agree
  have hrel : ∀ᶠ τ in 𝓝 t, (extChartAt (𝓡∂ 2) (pr x) ∘ g₁) (sideLine k₁ (u τ)) =
      (extChartAt (𝓡∂ 2) (pr x) ∘ g₂) (sideLine k₂ (1 - τ)) := by
    filter_upwards [hIoo] with τ hτ
    simp only [Function.comp_apply]
    rw [hg₁ _ (sideLine_mem k₁ (hu01 hτ)), hg₂ _ (sideLine_mem k₂ (hflip τ hτ))]
    exact congrArg _ (hu τ hτ _ _ (hside f₁ k₁ (u τ) (hu01 hτ))
      (hside f₂ k₂ (1 - τ) (hflip τ hτ)))
  -- the change of parameter is continuous
  have hucont : ContinuousAt u t := by
    have hcy : Tendsto (fun τ : ℝ => γ₂ (sideLine k₂ (1 - τ))) (𝓝 t) (𝓝 y) := hγ₂t.comp hl₂
    have hc : Tendsto (fun τ : ℝ => γ₁ (sideLine k₁ (u τ))) (𝓝 t) (𝓝 x) := by
      rw [tendsto_iff_forall_eventually_mem]
      intro U hU
      filter_upwards [hcy.eventually (hpr.eventually_exists_mem_left hxa hyb hxy hU), hIoo]
        with τ hτ hτI
      have e₂ : γ₂ (sideLine k₂ (1 - τ)) = lam.faceMap f₂
          ⟨planeToTriangle (sideLine k₂ (1 - τ)), sideLine_mem k₂ (hflip τ hτI)⟩ := hγ₂ _ _
      have e₁ : γ₁ (sideLine k₁ (u τ)) = lam.faceMap f₁
          ⟨planeToTriangle (sideLine k₁ (u τ)), sideLine_mem k₁ (hu01 hτI)⟩ := hγ₁ _ _
      obtain ⟨x', ⟨hx'a, hx'U⟩, hx'⟩ := hτ (e₂ ▸ hmemb (1 - τ) (hflip τ hτI))
      have e : x' = γ₁ (sideLine k₁ (u τ)) := by
        refine hpr.injOn_left hx'a (e₁ ▸ hmema (u τ) (hu01 hτI)) (hx'.trans ?_)
        rw [e₁, e₂]
        exact (hu τ hτI _ _ (hside f₁ k₁ (u τ) (hu01 hτI))
          (hside f₂ k₂ (1 - τ) (hflip τ hτI))).symm
      exact e ▸ hx'U
    have hx₀ : ((⟨planeToTriangle q₁, hq₁A⟩ : idealTriangle) : Fin 3 → ℝ) (k₁ + 2) = 0 := by
      change planeToTriangle (sideLine k₁ (u t)) (k₁ + 2) = 0
      rw [planeToTriangle_sideLine, sideAt_add_two]
    obtain ⟨ξ, hξt, hξe⟩ := exists_tendsto_of_isBoundaryEdge h₁ hx₀ hc
    have hξu : ∀ᶠ τ in 𝓝 t, ((ξ τ : idealTriangle) : Fin 3 → ℝ) (k₁ + 1) = u τ := by
      filter_upwards [hξe, hIoo] with τ hτ hτI
      have e₁ : γ₁ (sideLine k₁ (u τ)) = lam.faceMap f₁
          ⟨planeToTriangle (sideLine k₁ (u τ)), sideLine_mem k₁ (hu01 hτI)⟩ := hγ₁ _ _
      have hz : planeToTriangle (sideLine k₁ (u τ)) (k₁ + 2) = 0 := by
        rw [planeToTriangle_sideLine, sideAt_add_two]
      have hpos := idealTriangle_pos_of_side (sideLine_mem k₁ (hu01 hτI)) hz
      have hξτ := (eq_of_faceMap_eq_of_pos_of_isBoundaryEdge h₁
        (x := ⟨planeToTriangle (sideLine k₁ (u τ)), sideLine_mem k₁ (hu01 hτI)⟩) hpos
        (hτ.trans e₁)).2
      rw [hξτ]
      change planeToTriangle (sideLine k₁ (u τ)) (k₁ + 1) = u τ
      rw [planeToTriangle_sideLine, sideAt_add_one]
    have h1 : Tendsto (fun τ => ((ξ τ : idealTriangle) : Fin 3 → ℝ) (k₁ + 1)) (𝓝 t)
        (𝓝 (planeToTriangle q₁ (k₁ + 1))) :=
      (((continuous_apply (k₁ + 1)).comp continuous_subtype_val).tendsto
        (⟨planeToTriangle q₁, hq₁A⟩ : idealTriangle)).comp hξt
    have h2 : planeToTriangle q₁ (k₁ + 1) = u t := by
      rw [hq₁, planeToTriangle_sideLine, sideAt_add_one]
    rw [h2] at h1
    exact h1.congr' hξu
  -- the wall function in the chart
  have hint : (𝓡∂ 2).IsInteriorPoint (pr x) := hpr.image_subset_interior ⟨x, hxa, rfl⟩
  have hsrc : (extChartAt (𝓡∂ 2) (pr x)).source ∈ 𝓝 (pr x) := extChartAt_source_mem_nhds (pr x)
  have hγd : HasFDerivAt (g ∘ (extChartAt (𝓡∂ 2) (pr x)).symm)
      (mfderiv (𝓡∂ 2) 𝓘(ℝ) g (pr x)) ((extChartAt (𝓡∂ 2) (pr x) ∘ g₁) q₁) := by
    have hgd : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ) g (pr x) :=
      (hg.contMDiffAt (hVo.mem_nhds hpV)).mdifferentiableAt (by simp)
    have h1 := hgd.hasMFDerivAt.2
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      Function.id_comp] at h1
    rw [Function.comp_apply, hg₁q]
    exact h1.hasFDerivAt (mem_interior_iff_mem_nhds.1 hint)
  have hγval : ∀ z ∈ (extChartAt (𝓡∂ 2) (pr x)).source,
      (g ∘ (extChartAt (𝓡∂ 2) (pr x)).symm) (extChartAt (𝓡∂ 2) (pr x) z) = g z := fun z hz => by
    rw [Function.comp_apply, (extChartAt (𝓡∂ 2) (pr x)).left_inv hz]
  have hγ₀ : ∀ᶠ τ in 𝓝 (u t), (g ∘ (extChartAt (𝓡∂ 2) (pr x)).symm)
      ((extChartAt (𝓡∂ 2) (pr x) ∘ g₁) (sideLine k₁ τ)) = 0 := by
    have h1 : Tendsto (fun τ => g₁ (sideLine k₁ τ)) (𝓝 (u t)) (𝓝 (pr x)) := hg₁t.comp hl₁
    filter_upwards [h1.eventually (hVo.eventually_mem hpV), h1.eventually hsrc, hIoo']
      with τ hτV hτs hτI
    rw [Function.comp_apply (f := extChartAt (𝓡∂ 2) (pr x)), hγval _ hτs]
    have h2 : g₁ (sideLine k₁ τ) ∈ {z ∈ V | g z = 0} := by
      rw [← hzero]
      refine ⟨?_, hτV⟩
      rw [hg₁ _ (sideLine_mem k₁ hτI)]
      exact mem_image_of_mem pr (hmema τ hτI)
    exact h2.2
  have hγ₁' : ∀ᶠ q in 𝓝[A] q₁, 0 ≤ (g ∘ (extChartAt (𝓡∂ 2) (pr x)).symm)
      ((extChartAt (𝓡∂ 2) (pr x) ∘ g₁) q) := by
    filter_upwards [hγ₁t.eventually hnn, hg₁t.eventually hsrc, self_mem_nhdsWithin]
      with q hq1 hq2 hqA
    rw [Function.comp_apply (f := extChartAt (𝓡∂ 2) (pr x)), hγval _ hq2, hg₁ q hqA,
      ← hγ₁ q hqA]
    exact hq1
  have hγ₂' : ∀ᶠ q in 𝓝[A] q₂, (g ∘ (extChartAt (𝓡∂ 2) (pr x)).symm)
      ((extChartAt (𝓡∂ 2) (pr x) ∘ g₂) q) ≤ 0 := by
    filter_upwards [hγ₂t.eventually hnp, hg₂t.eventually hsrc, self_mem_nhdsWithin]
      with q hq1 hq2 hqA
    rw [Function.comp_apply (f := extChartAt (𝓡∂ 2) (pr x)), hγval _ hq2, hg₂ q hqA,
      ← hγ₂ q hqA]
    exact hq1
  exact exists_hasDerivAt_pos_of_opposite_sides ht hut hucont hg₁w hg₁D hg₂w hg₂D hpos hrel hγd
    hℓ hγ₀ hγ₁' hγ₂'

open IdealTriangulation in
/-- **The identification of two glued boundary sides, in their parameters.**  Let `pr` glue the
boundary edges `a` and `b` of a surface with a smooth ideal triangulation, `a` being the
boundary side `k₁` of the face `f₁` and `b` the boundary side `k₂` of the face `f₂`.  Then the
point at the parameter `1 - t` of the second side is glued to the point at the parameter `σ t`
of the first, for an increasing diffeomorphism `σ` of the open interval from `0` to `1`: `σ` is
smooth with positive derivative and maps the interval onto itself.  The two sides are glued
with their directions opposed, as the orientations are preserved. -/
theorem exists_seam_param (hpr : IsEdgeGluing o₀ o a b pr) (h : lam.IsSmooth (𝓡∂ 2) o₀)
    {f₁ f₂ : F} {k₁ k₂ : Fin 3} (h₁ : lam.IsBoundaryEdge (lam.side f₁ k₁))
    (h₂ : lam.IsBoundaryEdge (lam.side f₂ k₂)) (ha : a = lam.edgeSet (lam.side f₁ k₁))
    (hb : b = lam.edgeSet (lam.side f₂ k₂)) :
    ∃ σ : ℝ → ℝ, ContDiffOn ℝ ∞ σ (Ioo 0 1) ∧ (∀ t ∈ Ioo (0 : ℝ) 1, 0 < deriv σ t) ∧
      MapsTo σ (Ioo 0 1) (Ioo 0 1) ∧ SurjOn σ (Ioo 0 1) (Ioo 0 1) ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, ∀ s s', lam.IsSidePoint f₁ k₁ (σ t) s →
        lam.IsSidePoint f₂ k₂ (1 - t) s' → pr s = pr s' := by
  have hflip : ∀ τ ∈ Ioo (0 : ℝ) 1, 1 - τ ∈ Ioo (0 : ℝ) 1 := fun τ hτ =>
    ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  -- the points of the two edges have parameters on the two sides
  have hpa : ∀ s ∈ a, ∃ v, lam.IsSidePoint f₁ k₁ v s := by
    intro s hs
    rw [ha] at hs
    obtain ⟨f, k, v, he, hv⟩ := mem_edgeSet_iff_isSidePoint.1 hs
    obtain ⟨p₀, -, huniq⟩ := h₁
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((huniq (f, k) he).trans (huniq (f₁, k₁) rfl).symm)
    exact ⟨v, hv⟩
  have hpb : ∀ s ∈ b, ∃ v, lam.IsSidePoint f₂ k₂ v s := by
    intro s hs
    rw [hb] at hs
    obtain ⟨f, k, v, he, hv⟩ := mem_edgeSet_iff_isSidePoint.1 hs
    obtain ⟨p₀, -, huniq⟩ := h₂
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((huniq (f, k) he).trans (huniq (f₂, k₂) rfl).symm)
    exact ⟨v, hv⟩
  have hmema : ∀ {v s}, lam.IsSidePoint f₁ k₁ v s → s ∈ a := fun hv => by
    rw [ha]
    exact mem_edgeSet_iff_isSidePoint.2 ⟨f₁, k₁, _, rfl, hv⟩
  have hmemb : ∀ {v s}, lam.IsSidePoint f₂ k₂ v s → s ∈ b := fun hv => by
    rw [hb]
    exact mem_edgeSet_iff_isSidePoint.2 ⟨f₂, k₂, _, rfl, hv⟩
  -- the parameter of the partner
  have hex : ∀ τ : ℝ, ∃ v : ℝ, τ ∈ Ioo (0 : ℝ) 1 → v ∈ Ioo (0 : ℝ) 1 ∧
      ∀ s s', lam.IsSidePoint f₁ k₁ v s → lam.IsSidePoint f₂ k₂ (1 - τ) s' → pr s = pr s' := by
    intro τ
    by_cases hτ : τ ∈ Ioo (0 : ℝ) 1
    · have hy := lam.isSidePoint_faceMap_sideAt f₂ k₂ (hflip τ hτ).1 (hflip τ hτ).2
      obtain ⟨x, hxa, hxy⟩ : pr (lam.faceMap f₂ ⟨sideAt k₂ (1 - τ),
          sideAt_mem k₂ (hflip τ hτ).1 (hflip τ hτ).2⟩) ∈ pr '' a := by
        rw [hpr.image_eq]
        exact mem_image_of_mem pr (hmemb hy)
      obtain ⟨v, hv⟩ := hpa x hxa
      refine ⟨v, fun _ => ⟨hv.pos_lt_one, fun s s' hs hs' => ?_⟩⟩
      rw [← hv.eq hs, ← hy.eq hs']
      exact hxy
    · exact ⟨0, fun h => absurd h hτ⟩
  choose σ hσ using hex
  have hmaps : MapsTo σ (Ioo 0 1) (Ioo 0 1) := fun τ hτ => (hσ τ hτ).1
  have hrel : ∀ τ ∈ Ioo (0 : ℝ) 1, ∀ s s', lam.IsSidePoint f₁ k₁ (σ τ) s →
      lam.IsSidePoint f₂ k₂ (1 - τ) s' → pr s = pr s' := fun τ hτ => (hσ τ hτ).2
  have hloc := fun t ht =>
    hpr.exists_hasDerivAt_pos_of_isSidePoint h h₁ ha hb hmaps hrel (t := t) ht
  refine ⟨σ, fun t ht => ?_, fun t ht => ?_, hmaps, fun v hv => ?_, hrel⟩
  · obtain ⟨c, -, -, hc⟩ := hloc t ht
    exact hc.contDiffWithinAt
  · obtain ⟨c, hc0, hc, -⟩ := hloc t ht
    rw [hc.deriv]
    exact hc0
  · have hx := lam.isSidePoint_faceMap_sideAt f₁ k₁ hv.1 hv.2
    obtain ⟨y, hyb, hyx⟩ : pr (lam.faceMap f₁ ⟨sideAt k₁ v, sideAt_mem k₁ hv.1 hv.2⟩) ∈
        pr '' b := by
      rw [← hpr.image_eq]
      exact mem_image_of_mem pr (hmema hx)
    obtain ⟨w, hw⟩ := hpb y hyb
    have hτ := hflip w hw.pos_lt_one
    refine ⟨1 - w, hτ, ?_⟩
    have hs := lam.isSidePoint_faceMap_sideAt f₁ k₁ (hmaps hτ).1 (hmaps hτ).2
    have hw' : lam.IsSidePoint f₂ k₂ (1 - (1 - w)) y := by
      rw [sub_sub_cancel]
      exact hw
    have e := hpr.injOn_left (hmema hs) (hmema hx) ((hrel (1 - w) hτ _ y hs hw').trans hyx)
    exact (e ▸ hs).param_eq hx

end Surface.IsEdgeGluing
