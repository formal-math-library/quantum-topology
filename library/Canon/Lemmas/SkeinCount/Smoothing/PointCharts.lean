/-
Charts of a surface with boundary, centred at given points.
-/
import Canon.Lemmas.Surface.EulerArcCut
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Charts of a surface with boundary, centred at given points

A point of a surface with boundary has arbitrarily small neighbourhoods which are open embedded
planes, or half-planes `Re z ≥ 0` if it is on the boundary, with the point in the centre.

## Main results

* `Surface.exists_isOpenEmbedding_modelAt`: the charts.
* `Surface.eulerCharacteristic_modelAt`: the Euler characteristic of the model with and without its
  centre.
-/

open Set Topology AlgebraicTopology
open scoped Manifold

noncomputable section

namespace Surface

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- The model of a surface at the point `p`: the plane, or the half-plane `Re z ≥ 0` if `p` is on
the boundary. -/
def modelAt (p : S) : Set ℂ :=
  {z | p ∈ (𝓡∂ 2).boundary S → 0 ≤ z.re}

/-- The centre of the model. -/
instance (p : S) : Zero (modelAt p) :=
  ⟨⟨0, fun _ => le_rfl⟩⟩

/-- A point `p` has a chart with centre `p` in a given neighbourhood. -/
theorem exists_isOpenEmbedding_modelAt (p : S) {U : Set S} (hU : U ∈ 𝓝 p) :
    ∃ φ : modelAt p → S, IsOpenEmbedding φ ∧ φ 0 = p ∧ range φ ⊆ U := by
  let c := chartAt (EuclideanHalfSpace 2) p
  have hp : p ∈ c.source := mem_chart_source _ _
  set v := (c p).1
  have hbd : p ∈ (𝓡∂ 2).boundary S ↔ 0 = v 0 := by
    rw [ModelWithCorners.boundary, mem_ofPred_eq, ModelWithCorners.isBoundaryPoint_iff,
      frontier_range_modelWithCornersEuclideanHalfSpace]
    rfl
  have hN : c.target ∩ c.symm ⁻¹' U ∈ 𝓝 (c p) :=
    Filter.inter_mem (c.open_target.mem_nhds (c.map_source hp))
      ((c.continuousAt_symm (c.map_source hp)).preimage_mem_nhds (by rwa [c.left_inv hp]))
  obtain ⟨t, ht, hts⟩ := (mem_nhds_subtype _ (c p) _).1 hN
  obtain ⟨ε, hε, hεt⟩ := Metric.mem_nhds_iff.1 ht
  obtain ⟨δ, hδ, hδε, hδv⟩ : ∃ δ > 0, δ ≤ ε ∧ (p ∉ (𝓡∂ 2).boundary S → δ ≤ v 0) := by
    by_cases h : p ∈ (𝓡∂ 2).boundary S
    · exact ⟨ε, hε, le_rfl, fun h' => absurd h h'⟩
    · have h0 : 0 < v 0 := lt_of_le_of_ne (c p).2 fun h' => h (hbd.2 h')
      exact ⟨min ε (v 0), lt_min hε h0, min_le_left _ _, fun _ => min_le_right _ _⟩
  let B : OpenPartialHomeomorph ℂ ℂ := OpenPartialHomeomorph.univUnitBall
  let K : ℂ → EuclideanSpace ℝ (Fin 2) := fun z =>
    v + δ • Complex.orthonormalBasisOneI.repr (B z)
  have hK : IsOpenEmbedding K :=
    ((Homeomorph.addLeft v).isOpenEmbedding.comp
      (Homeomorph.smulOfNeZero δ hδ.ne').isOpenEmbedding).comp
        (Complex.orthonormalBasisOneI.repr.toHomeomorph.isOpenEmbedding.comp
          (B.isOpenEmbedding rfl))
  have hB1 : ∀ z, ‖B z‖ < 1 := fun z => mem_ball_zero_iff.1 (B.map_source (mem_univ z))
  have hK0 : ∀ z, K z 0 = v 0 + δ * (B z).re := fun z => rfl
  have hre : ∀ z, (B z).re = (√(1 + ‖z‖ ^ 2))⁻¹ * z.re := fun z => Complex.re_ofReal_mul _ _
  have hmem : K ⁻¹' {x | 0 ≤ x 0} = modelAt p := by
    ext z
    show 0 ≤ K z 0 ↔ (p ∈ (𝓡∂ 2).boundary S → 0 ≤ z.re)
    rw [hK0]
    by_cases h : p ∈ (𝓡∂ 2).boundary S
    · rw [← hbd.1 h, zero_add, hre]
      have h1 : 0 < (√(1 + ‖z‖ ^ 2))⁻¹ := by positivity
      rw [mul_nonneg_iff_of_pos_left hδ, mul_nonneg_iff_of_pos_left h1]
      exact ⟨fun h' _ => h', fun h' => h' h⟩
    · have h1 := (abs_le.1 ((Complex.abs_re_le_norm (B z)).trans (hB1 z).le)).1
      have h2 := hδv h
      exact iff_of_true (by nlinarith) fun h' => absurd h' h
  let g : modelAt p → EuclideanHalfSpace 2 := fun z => ⟨K z, hmem.ge z.2⟩
  have hv : Continuous (Subtype.val : EuclideanHalfSpace 2 → _) := continuous_subtype_val
  have hgK : Subtype.val ∘ g = K ∘ Subtype.val := rfl
  have hg : IsOpenEmbedding g := by
    refine ⟨IsEmbedding.of_comp ((hK.continuous.comp continuous_subtype_val).subtype_mk _) hv
      (hgK ▸ hK.isEmbedding.comp IsEmbedding.subtypeVal), ?_⟩
    have h : range g = Subtype.val ⁻¹' range K := by
      ext x
      constructor
      · rintro ⟨z, rfl⟩
        exact ⟨z, rfl⟩
      · rintro ⟨z, hz⟩
        exact ⟨⟨z, hmem.le (by rw [mem_preimage, hz]; exact x.2)⟩, Subtype.ext hz⟩
    exact h ▸ hK.isOpen_range.preimage hv
  have hgN : ∀ z, g z ∈ c.target ∩ c.symm ⁻¹' U := fun z => hts (hεt (by
    rw [Metric.mem_ball, dist_eq_norm]
    show ‖v + δ • Complex.orthonormalBasisOneI.repr (B z) - v‖ < ε
    rw [add_sub_cancel_left, norm_smul, LinearIsometryEquiv.norm_map, Real.norm_of_nonneg hδ.le]
    nlinarith [hB1 z, norm_nonneg (B z)]))
  let P : OpenPartialHomeomorph (modelAt p) S := (hg.toOpenPartialHomeomorph g).trans c.symm
  have hP : P.source = univ := eq_univ_of_forall fun z => ⟨mem_univ z, (hgN z).1⟩
  refine ⟨P, P.isOpenEmbedding hP, ?_, ?_⟩
  · show c.symm (g 0) = p
    have h0 : g 0 = c p := Subtype.ext (by
      show v + δ • Complex.orthonormalBasisOneI.repr (B 0) = v
      simp [B])
    rw [h0, c.left_inv hp]
  · rintro _ ⟨z, rfl⟩
    exact (hgN z).2

/-- The model at a point has Euler characteristic one. -/
theorem eulerCharacteristic_modelAt (p : S) :
    IsHomologyFinite (modelAt p) 1 ∧ eulerCharacteristic (modelAt p) = 1 := by
  refine eulerCharacteristic_starConvex (x := 0) (Convex.starConvex ?_ fun _ => le_rfl)
    ⟨0, fun _ => le_rfl⟩
  by_cases h : p ∈ (𝓡∂ 2).boundary S
  · simpa [modelAt, h] using convex_halfSpace_re_ge 0
  · simpa [modelAt, h] using convex_univ

open Classical in
/-- Without its centre the model has Euler characteristic zero at an interior point, and one at a
boundary point. -/
theorem eulerCharacteristic_compl_zero (p : S) :
    IsHomologyFinite ↥({0}ᶜ : Set (modelAt p)) 3 ∧ eulerCharacteristic ↥({0}ᶜ : Set (modelAt p)) =
      if p ∈ (𝓡∂ 2).boundary S then 1 else 0 := by
  let e : ↥({0}ᶜ : Set (modelAt p)) ≃ₜ ↥(modelAt p \ {0}) :=
    SingularHomology.subspaceHomeomorph _ sdiff_subset fun z =>
      ⟨fun h => ⟨z.2, fun h' => h (Subtype.ext h')⟩, fun h h' => h.2 (congrArg Subtype.val h')⟩
  have key : IsHomologyFinite ↥(modelAt p \ {0}) 3 ∧ eulerCharacteristic ↥(modelAt p \ {0}) =
      if p ∈ (𝓡∂ 2).boundary S then 1 else 0 := by
    split_ifs with h
    · have h1 : StarConvex ℝ (1 : ℂ) (modelAt p \ {0}) := fun y hy a b ha hb hab => by
        have h2 : 0 ≤ b * y.re := mul_nonneg hb (hy.1 h)
        have h3 : (a • (1 : ℂ) + b • y).re = a + b * y.re := by simp
        refine ⟨fun _ => by rw [h3]; linarith, fun h0 => hy.2 ?_⟩
        rw [mem_singleton_iff] at h0 ⊢
        obtain rfl : a = 0 := by
          rw [h0, Complex.zero_re] at h3
          linarith
        simpa [(zero_add b).symm.trans hab] using h0
      have h2 := eulerCharacteristic_starConvex h1 ⟨1, fun _ => by simp, one_ne_zero⟩
      exact ⟨h2.1.mono (by norm_num), h2.2⟩
    · have h1 : modelAt p \ {0} = {0}ᶜ := by simp [modelAt, h, compl_eq_univ_sdiff]
      rw [h1]
      exact eulerCharacteristic_compl_origin
  exact ⟨key.1.of_homeomorph e.symm, (eulerCharacteristic_eq_of_homeomorph e).trans key.2⟩

end Surface
