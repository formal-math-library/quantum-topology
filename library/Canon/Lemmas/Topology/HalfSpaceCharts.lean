import Canon.Lemmas.Brouwer.InvarianceOfDimension
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Charts in half-spaces

A chart of a topological space at an interior or a boundary point is an open embedding of
`{x | 0 ≤ L x}`, where `L` is a linear functional on a finite-dimensional real normed space: a
closed half-space, or the whole space if `L = 0`.

* An open embedding of the part of a half-space in a ball round the origin gives an open embedding
  of a half-space of `ℝⁿ` with the same value at the origin (`exists_halfSpaceChart`).
* Two such charts with images that meet have the same dimension (`finrank_eq_of_halfSpaceCharts`).
-/

open Set Metric Topology Module OpenPartialHomeomorph

namespace HalfSpaceCharts

/-- The homeomorphism of `K` with the ball of radius `ρ` moves every vector along its ray: it
multiplies it by a positive number. -/
theorem exists_univBall_eq_smul {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] {ρ : ℝ}
    (hρ : 0 < ρ) (x : K) : ∃ c : ℝ, 0 < c ∧ univBall (0 : K) ρ x = c • x := by
  refine ⟨ρ * (√(1 + ‖x‖ ^ 2))⁻¹, by positivity, ?_⟩
  rw [univBall, dif_pos hρ]
  change ρ • ((√(1 + ‖x‖ ^ 2))⁻¹ • x) +ᵥ (0 : K) = _
  rw [vadd_eq_add, add_zero, smul_smul]

/-- An open embedding of the vectors `x` of length less than `ρ` with `0 ≤ L x` gives an open
embedding of a half-space of `ℝⁿ`, or of `ℝⁿ` if `L = 0`, with the same value at the origin. -/
theorem exists_halfSpaceChart {K X : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    [FiniteDimensional ℝ K] [TopologicalSpace X] {ρ : ℝ} (hρ : 0 < ρ) {L : K →L[ℝ] ℝ} {n : ℕ}
    (hn : finrank ℝ K = n) {Φ : ↥(ball (0 : K) ρ ∩ {x | 0 ≤ L x}) → X} (hΦ : IsOpenEmbedding Φ) :
    ∃ (L' : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (Ψ : {x // 0 ≤ L' x} → X), IsOpenEmbedding Ψ ∧
      (L = 0 → L' = 0) ∧ ∀ x y, x.1 = 0 → y.1 = 0 → Ψ x = Φ y := by
  have e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] K :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_euclideanSpace_fin, hn])
  have hs (v : K) : 0 ≤ L (univBall (0 : K) ρ v) ↔ 0 ≤ L v := by
    obtain ⟨c, hc, h⟩ := exists_univBall_eq_smul hρ v
    rw [h, map_smul, smul_eq_mul, mul_nonneg_iff_of_pos_left hc]
  have hr (y : K) (hy : y ∈ ball (0 : K) ρ) :
      univBall (0 : K) ρ ((univBall (0 : K) ρ).symm y) = y :=
    (univBall (0 : K) ρ).right_inv (univBall_target (0 : K) hρ ▸ hy)
  let g : {x // 0 ≤ (L ∘L (e : EuclideanSpace ℝ (Fin n) →L[ℝ] K)) x} ≃ₜ
      ↥(ball (0 : K) ρ ∩ {x | 0 ≤ L x}) :=
    { toFun := fun x ↦ ⟨univBall (0 : K) ρ (e x),
        univBall_target (0 : K) hρ ▸ (univBall (0 : K) ρ).map_source (by simp), (hs _).2 x.2⟩
      invFun := fun y ↦ ⟨e.symm ((univBall (0 : K) ρ).symm y), by
        have h := (hs ((univBall (0 : K) ρ).symm y)).1 (by rw [hr _ y.2.1]; exact y.2.2)
        simpa using h⟩
      left_inv := fun x ↦ Subtype.ext (by simp)
      right_inv := fun y ↦ Subtype.ext (by simpa using hr _ y.2.1)
      continuous_toFun :=
        ((continuous_univBall 0 ρ).comp (e.continuous.comp continuous_subtype_val)).subtype_mk _
      continuous_invFun := by
        refine (e.symm.continuous.comp ?_).subtype_mk _
        exact (continuousOn_univBall_symm 0 ρ).comp_continuous continuous_subtype_val
          fun y ↦ y.2.1 }
  refine ⟨_, Φ ∘ g, hΦ.comp g.isOpenEmbedding, fun h ↦ by rw [h, ContinuousLinearMap.zero_comp],
    fun x y hx hy ↦ congrArg Φ (Subtype.ext ?_)⟩
  change univBall (0 : K) ρ (e x) = y
  rw [hx, hy, map_zero, univBall_apply_zero]

/-- The interior of `{x | 0 ≤ L x}` is dense in it. -/
theorem subset_closure_interior {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) : {x | 0 ≤ L x} ⊆ closure (interior {x | 0 ≤ L x}) := by
  have hc : Convex ℝ {x | 0 ≤ L x} := convex_halfSpace_ge L.toLinearMap.isLinear 0
  have hn : (interior {x | 0 ≤ L x}).Nonempty := by
    by_cases h : L = 0
    · simp [h]
    · obtain ⟨x, hx⟩ := DFunLike.ne_iff.1 h
      have ho : IsOpen {x | 0 < L x} := isOpen_lt continuous_const L.continuous
      have hi : {x | 0 < L x} ⊆ interior {x | 0 ≤ L x} :=
        interior_maximal (fun x (hx : 0 < L x) ↦ hx.le) ho
      rcases lt_or_gt_of_ne hx with hx | hx
      · exact ⟨-x, hi (by simpa using hx)⟩
      · exact ⟨x, hi hx⟩
  rw [hc.closure_interior_eq_closure_of_nonempty_interior hn]
  exact subset_closure

/-- The chart restricted to the interior of its half-space. -/
theorem isOpenEmbedding_interior {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    {s : Set E} {Φ : s → X} (hΦ : IsOpenEmbedding Φ) :
    IsOpenEmbedding (Φ ∘ inclusion (interior_subset (s := s))) := by
  refine hΦ.comp ⟨IsEmbedding.inclusion interior_subset, ?_⟩
  rw [range_inclusion]
  exact isOpen_interior.preimage continuous_subtype_val

/-- An open set that meets the image of a chart meets the image of the interior of the
half-space. -/
theorem nonempty_inter_range_interior {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] {L : E →L[ℝ] ℝ} {Φ : {x // 0 ≤ L x} → X} (hΦ : Continuous Φ) {O : Set X}
    (hO : IsOpen O) (h : (O ∩ range Φ).Nonempty) :
    (O ∩ range (Φ ∘ inclusion (interior_subset (s := {x | 0 ≤ L x})))).Nonempty := by
  obtain ⟨_, hx, x, rfl⟩ := h
  obtain ⟨U, hU, hUO⟩ := isOpen_induced_iff.1 (hO.preimage hΦ)
  obtain ⟨y, hyU, hy⟩ := mem_closure_iff.1 (subset_closure_interior L x.2) U hU
    (show x ∈ Subtype.val ⁻¹' U from hUO ▸ hx)
  exact ⟨_, show inclusion interior_subset ⟨y, hy⟩ ∈ Φ ⁻¹' O from hUO ▸ hyU, ⟨y, hy⟩, rfl⟩

/-- Invariance of dimension for charts in half-spaces: if the images of two of them meet, then the
half-spaces have the same dimension. -/
theorem finrank_eq_of_halfSpaceCharts {E F X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [TopologicalSpace X] {L : E →L[ℝ] ℝ} {L' : F →L[ℝ] ℝ}
    {Φ : {x // 0 ≤ L x} → X} {Ψ : {x // 0 ≤ L' x} → X} (hΦ : IsOpenEmbedding Φ)
    (hΨ : IsOpenEmbedding Ψ) (h : (range Φ ∩ range Ψ).Nonempty) : finrank ℝ E = finrank ℝ F := by
  have hi := isOpenEmbedding_interior hΦ
  have hj := isOpenEmbedding_interior hΨ
  obtain ⟨z, hz⟩ := nonempty_inter_range_interior hΨ.continuous hi.isOpen_range <| by
    rw [inter_comm] at h ⊢
    exact nonempty_inter_range_interior hΦ.continuous hΨ.isOpen_range h
  obtain ⟨x, rfl⟩ := hz.1
  set i := Φ ∘ inclusion (interior_subset (s := {x | 0 ≤ L x}))
  set j := Ψ ∘ inclusion (interior_subset (s := {x | 0 ≤ L' x}))
  have ho : IsOpen (range i ∩ range j) := hi.isOpen_range.inter hj.isOpen_range
  have hij : i '' (i ⁻¹' (range i ∩ range j)) = j '' (j ⁻¹' (range i ∩ range j)) := by
    rw [image_preimage_eq_of_subset inter_subset_left,
      image_preimage_eq_of_subset inter_subset_right]
  exact Brouwer.finrank_eq_of_homeomorph
    (isOpen_interior.isOpenMap_subtype_val _ (ho.preimage hi.continuous))
    (isOpen_interior.isOpenMap_subtype_val _ (ho.preimage hj.continuous))
    ⟨x, mem_image_of_mem _ hz⟩
    ((IsEmbedding.subtypeVal.homeomorphImage _).symm.trans <|
      (hi.isEmbedding.homeomorphImage _).trans <| (Homeomorph.setCongr hij).trans <|
      (hj.isEmbedding.homeomorphImage _).symm.trans (IsEmbedding.subtypeVal.homeomorphImage _))

end HalfSpaceCharts
