/-
Immersions of a manifold without boundary in the boundary of a manifold of one more dimension.
-/
import Canon.Lemmas.Manifold.CodimensionZero
import Mathlib.Geometry.Manifold.SmoothEmbedding

/-!
# Immersions in the boundary

Let `W` be a smooth manifold modelled on `ℝⁿ × [0, ∞)` and let `f : M → W` be an immersion of a
smooth `n`-manifold `M` without boundary whose image lies in the boundary of `W`.  Then the image
of `f` is open in the boundary of `W`.

## Main results

* `Manifold.halfSpaceHeight_extend_eq_zero`: a chart of the maximal atlas sends a boundary
  point of `W` to a point of height `0`.
* `Manifold.exists_isOpen_inter_boundary_subset_range`: every point of the image of `f` has an
  open neighbourhood in `W` whose boundary points lie in the image.
* `Manifold.isClosed_of_union_range_eq_boundary`: if the boundary of `W` is the disjoint union of
  a set `V` and the image of `f`, then `V` is closed.
-/

open Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

section Boundary

variable {n : ℕ} {M W : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [TopologicalSpace W]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) W]
  [IsManifold ((𝓡 n).prod (𝓡∂ 1)) ∞ W]

/-- The height `(a, t) ↦ t 0` on the model vector space `ℝⁿ × ℝ` of `ℝⁿ × [0, ∞)`. -/
def halfSpaceHeight (n : ℕ) : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ :=
  (EuclideanSpace.proj (0 : Fin 1)).comp (ContinuousLinearMap.snd ℝ _ _)

/-- The model `ℝⁿ × [0, ∞)` is the set of points of height at least `0` in `ℝⁿ × ℝ`. -/
theorem range_prod_halfSpace (n : ℕ) :
    range ((𝓡 n).prod (𝓡∂ 1)) = {p | 0 ≤ halfSpaceHeight n p} := by
  rw [ModelWithCorners.range_prod, range_modelWithCornersEuclideanHalfSpace,
    (𝓡 n).range_eq_univ]
  ext p
  simp [halfSpaceHeight]

/-- A chart of the maximal atlas sends a boundary point to a point of height `0`. -/
theorem halfSpaceHeight_extend_eq_zero
    {ψ : OpenPartialHomeomorph W (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1))}
    (hψ : ψ ∈ IsManifold.maximalAtlas ((𝓡 n).prod (𝓡∂ 1)) ∞ W) {q : W} (hq : q ∈ ψ.source)
    (hqb : q ∈ ((𝓡 n).prod (𝓡∂ 1)).boundary W) :
    halfSpaceHeight n (ψ.extend ((𝓡 n).prod (𝓡∂ 1)) q) = 0 := by
  have hrange : ψ.extend ((𝓡 n).prod (𝓡∂ 1)) q ∈ {p | 0 ≤ halfSpaceHeight n p} :=
    range_prod_halfSpace n ▸ mem_range_self _
  by_contra hne
  have hpos : 0 < halfSpaceHeight n (ψ.extend ((𝓡 n).prod (𝓡∂ 1)) q) :=
    lt_of_le_of_ne hrange (Ne.symm hne)
  have hint : ((𝓡 n).prod (𝓡∂ 1)) (ψ q) ∈ interior (range ((𝓡 n).prod (𝓡∂ 1))) :=
    mem_interior.2 ⟨{p | 0 < halfSpaceHeight n p},
      fun p (hp : 0 < halfSpaceHeight n p) => by rw [range_prod_halfSpace]; exact hp.le,
      isOpen_lt continuous_const (halfSpaceHeight n).continuous, hpos⟩
  have h1 : ψ.extend ((𝓡 n).prod (𝓡∂ 1)) q ∈ interior (ψ.extend ((𝓡 n).prod (𝓡∂ 1))).target :=
    ψ.mem_interior_extend_target (ψ.map_source hq) hint
  have h2 := mem_interior_extend_target_of_mem_maximalAtlas (by simp) hψ
    (IsManifold.chart_mem_maximalAtlas q) hq (mem_chart_source _ q) h1
  exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint q).1
    (ModelWithCorners.isInteriorPoint_iff.2 h2) hqb

/-- Let `f : M → W` be an immersion at `x₀` of a manifold modelled on `ℝⁿ` in a manifold
modelled on `ℝⁿ × [0, ∞)`, with image in the boundary of `W`.  Then `f x₀` has an open
neighbourhood `O` in `W` all of whose boundary points lie in the image of `f`. -/
theorem exists_isOpen_inter_boundary_subset_range {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : M → W} {x₀ : M}
    (h : IsImmersionAtOfComplement F (𝓡 n) ((𝓡 n).prod (𝓡∂ 1)) ∞ f x₀)
    (hfb : ∀ x, f x ∈ ((𝓡 n).prod (𝓡∂ 1)).boundary W) :
    ∃ O : Set W, IsOpen O ∧ f x₀ ∈ O ∧ O ∩ ((𝓡 n).prod (𝓡∂ 1)).boundary W ⊆ range f := by
  set φ := h.domChart with hφ
  set ψ := h.codChart with hψ
  set U := (φ.extend (𝓡 n)).target with hU
  have hUo : IsOpen U := φ.isOpen_extend_target
  have hx₀s : x₀ ∈ (φ.extend (𝓡 n)).source := by
    rw [φ.extend_source]; exact h.mem_domChart_source
  have hx₀U : φ.extend (𝓡 n) x₀ ∈ U := (φ.extend (𝓡 n)).map_source hx₀s
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1) :=
    (h.equiv : _ →L[ℝ] _).comp (ContinuousLinearMap.inl ℝ _ F)
  have hL : ∀ u ∈ U, L u = ψ.extend ((𝓡 n).prod (𝓡∂ 1)) (f ((φ.extend (𝓡 n)).symm u)) :=
    fun u hu => by
      have := h.writtenInCharts hu
      simpa [L] using this.symm
  have hsrc : ∀ u ∈ U, (φ.extend (𝓡 n)).symm u ∈ φ.source := fun u hu => by
    have := (φ.extend (𝓡 n)).map_target hu
    rwa [φ.extend_source] at this
  have hψsrc : ∀ u ∈ U, f ((φ.extend (𝓡 n)).symm u) ∈ ψ.source := fun u hu =>
    h.source_subset_preimage_source (hsrc u hu)
  have hzeroU : ∀ u ∈ U, halfSpaceHeight n (L u) = 0 := fun u hu => by
    rw [hL u hu]
    exact halfSpaceHeight_extend_eq_zero h.codChart_mem_maximalAtlas (hψsrc u hu) (hfb _)
  have hzero : ∀ v, halfSpaceHeight n (L v) = 0 := by
    intro v
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hUo _ hx₀U
    have hlt : ‖v‖ / (2 * (‖v‖ + 1)) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith [norm_nonneg v]
    have htpos : 0 < ε / (2 * (‖v‖ + 1)) := by positivity
    have hmem : φ.extend (𝓡 n) x₀ + (ε / (2 * (‖v‖ + 1))) • v ∈ U := hball (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg htpos.le]
      calc ε / (2 * (‖v‖ + 1)) * ‖v‖ = ε * (‖v‖ / (2 * (‖v‖ + 1))) := by ring
        _ < ε * 1 := mul_lt_mul_of_pos_left hlt hε
        _ = ε := mul_one ε)
    have h1 := hzeroU _ hmem
    rw [map_add, map_add, hzeroU _ hx₀U, zero_add, map_smul, map_smul, smul_eq_mul] at h1
    exact (mul_eq_zero.1 h1).resolve_left htpos.ne'
  have hLinj : Function.Injective L :=
    h.equiv.injective.comp fun a b hab => congrArg Prod.fst hab
  have hle : LinearMap.range L.toLinearMap ≤ LinearMap.ker (halfSpaceHeight n).toLinearMap := by
    rintro _ ⟨v, rfl⟩
    exact hzero v
  have hsurj : Function.Surjective (halfSpaceHeight n).toLinearMap := fun r =>
    ⟨(0, EuclideanSpace.single 0 r), by simp [halfSpaceHeight]⟩
  have hfin : Module.finrank ℝ (LinearMap.range L.toLinearMap) =
      Module.finrank ℝ (LinearMap.ker (halfSpaceHeight n).toLinearMap) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (halfSpaceHeight n).toLinearMap
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_self, Module.finrank_prod,
      finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at h1
    rw [LinearMap.finrank_range_of_inj hLinj, finrank_euclideanSpace_fin]
    omega
  have heq := Submodule.eq_of_le_of_finrank_eq hle hfin
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective L.toLinearMap
    (LinearMap.ker_eq_bot.2 hLinj)
  have hgL : ∀ u, g (L u) = u := fun u => DFunLike.congr_fun hg u
  refine ⟨ψ.source ∩ ψ.extend ((𝓡 n).prod (𝓡∂ 1)) ⁻¹' (g ⁻¹' U),
    ψ.isOpen_extend_preimage (hUo.preimage (LinearMap.continuous_of_finiteDimensional g)),
    ⟨h.mem_codChart_source, ?_⟩, ?_⟩
  · have h0 : ψ.extend ((𝓡 n).prod (𝓡∂ 1)) (f x₀) = L (φ.extend (𝓡 n) x₀) := by
      rw [hL _ hx₀U, (φ.extend (𝓡 n)).left_inv hx₀s]
    change g (ψ.extend ((𝓡 n).prod (𝓡∂ 1)) (f x₀)) ∈ U
    rw [h0, hgL]
    exact hx₀U
  · rintro q ⟨⟨hqs, hqU⟩, hqb⟩
    have hk : ψ.extend ((𝓡 n).prod (𝓡∂ 1)) q ∈ LinearMap.ker (halfSpaceHeight n).toLinearMap :=
      halfSpaceHeight_extend_eq_zero h.codChart_mem_maximalAtlas hqs hqb
    rw [← heq] at hk
    obtain ⟨u', hu'⟩ := hk
    have hu'U : u' ∈ U := by
      have : g (ψ.extend ((𝓡 n).prod (𝓡∂ 1)) q) ∈ U := hqU
      rwa [← hu', show g (L.toLinearMap u') = u' from hgL u'] at this
    refine ⟨(φ.extend (𝓡 n)).symm u', ?_⟩
    have hpq : ψ.extend ((𝓡 n).prod (𝓡∂ 1)) (f ((φ.extend (𝓡 n)).symm u')) =
        ψ.extend ((𝓡 n).prod (𝓡∂ 1)) q := by
      rw [← hL u' hu'U]
      exact hu'
    exact (ψ.extend ((𝓡 n).prod (𝓡∂ 1))).injOn (by rw [ψ.extend_source]; exact hψsrc u' hu'U)
      (by rw [ψ.extend_source]; exact hqs) hpq

/-- If the boundary of a manifold `W` modelled on `ℝⁿ × [0, ∞)` is the disjoint union of a set
`V` and the image of an immersion `f` of a manifold modelled on `ℝⁿ`, then `V` is closed. -/
theorem isClosed_of_union_range_eq_boundary {f : M → W}
    (hf : IsImmersion (𝓡 n) ((𝓡 n).prod (𝓡∂ 1)) ∞ f) {V : Set W} (hd : Disjoint V (range f))
    (hu : V ∪ range f = ((𝓡 n).prod (𝓡∂ 1)).boundary W) : IsClosed V := by
  obtain ⟨F, _, _, hF⟩ := hf
  have hfb : ∀ x, f x ∈ ((𝓡 n).prod (𝓡∂ 1)).boundary W := fun x =>
    hu ▸ Or.inr (mem_range_self x)
  choose O hO using fun x => exists_isOpen_inter_boundary_subset_range (hF x) hfb
  have hV : V = ((𝓡 n).prod (𝓡∂ 1)).boundary W ∩ (⋃ x, O x)ᶜ := by
    ext w
    constructor
    · intro hw
      refine ⟨hu ▸ Or.inl hw, fun hwO => ?_⟩
      obtain ⟨x, hx⟩ := mem_iUnion.1 hwO
      exact disjoint_left.1 hd hw ((hO x).2.2 ⟨hx, hu ▸ Or.inl hw⟩)
    · rintro ⟨hwb, hwO⟩
      rcases (hu ▸ hwb : w ∈ V ∪ range f) with hw | ⟨x, rfl⟩
      · exact hw
      · exact (hwO (mem_iUnion.2 ⟨x, (hO x).2.1⟩)).elim
  rw [hV]
  exact (ModelWithCorners.isClosed_boundary (n := ∞) (by simp)).inter
    (isOpen_iUnion fun x => (hO x).1).isClosed_compl

end Boundary

end Manifold
