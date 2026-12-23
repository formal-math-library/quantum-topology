/-
Closed curves are made transverse to hypersurfaces by motions that rest near their boundaries.
-/
import Canon.Lemmas.Manifold.HypersurfaceFamily
import Canon.Lemmas.Manifold.SupportedExtension

/-!
# General position away from the boundary

Let `g` be a proper map of a manifold with boundary, and `U` an open set that contains no boundary
value.  A closed curve in `U` is made transverse to `g` by a motion of the ambient manifold that
takes place in `U` and rests near the other points.

## Main result

* `Manifold.exists_motion_transverse_of_isOpen`: the motion.
-/

open Module Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {n : ℕ} [NeZero n] {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace n) S]
  [IsManifold (𝓡∂ n) ∞ S] [T2Space S]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN} [IN.Boundaryless]
  {N : Type} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N] [T2Space N]
  {v : ℝ → N} {g : S → N} {U : Set N}

/-- **General position away from the boundary**, by a motion of the ambient manifold. -/
theorem exists_motion_transverse_of_isOpen (oS : Orientation (𝓡∂ n) S) (oN : Orientation IN N)
    (hdim : 1 + n = finrank ℝ EN) (hv : ContMDiff 𝓘(ℝ, ℝ) IN ∞ v) (hper : ∀ θ, v (θ + 1) = v θ)
    (hg : ContMDiff (𝓡∂ n) IN ∞ g) (hgp : IsProperMap g) (hU : IsOpen U) (hvU : ∀ θ, v θ ∈ U)
    (hgU : ∀ b ∈ (𝓡∂ n).boundary S, g b ∉ U) :
    ∃ Φ : ℝ × N → N, ContMDiff (𝓘(ℝ, ℝ).prod IN) IN ∞ Φ ∧ (∀ x, Φ (0, x) = x) ∧
      (∀ t, ∀ x ∈ U, Φ (t, x) ∈ U) ∧
      (∃ C ⊆ U, IsClosed C ∧ ∀ t, ∀ x ∉ C, Φ (t, x) = x) ∧
      Transverse 𝓘(ℝ, ℝ) (𝓡∂ n) IN (fun θ => Φ (1, v θ)) g := by
  let U' : TopologicalSpace.Opens N := ⟨U, hU⟩
  let V : TopologicalSpace.Opens S := ⟨g ⁻¹' U, hU.preimage hg.continuous⟩
  have : BoundarylessManifold (𝓡∂ n) V := boundarylessManifold_of_subset_interior n V fun b hb =>
    by_contra fun h => hgU b (((𝓡∂ n).isBoundaryPoint_iff_not_isInteriorPoint b).2 h) hb
  let j := partInclusion n V
  have hj : ContMDiff (𝓡 n) (𝓡∂ n) ∞ j := contMDiff_partInclusion n V
  have hjr : range j = V := range_partInclusion n V
  have hje : Topology.IsEmbedding j := isEmbedding_partInclusion n V
  let g' : OverEuclidean n V → U' := fun b => ⟨g (j b), hjr.le (mem_range_self b)⟩
  have hg' : ContMDiff (𝓡 n) IN ∞ g' := contMDiff_opens_iff.2 (hg.comp hj)
  have : LocallyCompactSpace N := Manifold.locallyCompact_of_finiteDimensional IN
  have hgp' : IsProperMap g' :=
    isProperMap_of_isEmbedding hU hje hgp (fun q hq => hjr.ge hq) fun _ => rfl
  let v' : ℝ → U' := fun θ => ⟨v θ, hvU θ⟩
  have hv' : ContMDiff 𝓘(ℝ, ℝ) IN ∞ v' := contMDiff_opens_iff.2 hv
  obtain ⟨ψ, ⟨hψ, hψ0, C, hC, hψC⟩, ht⟩ := exists_isotopy_transverse_curve
    (oS.comap j (hj.of_le (by simp)) (bijective_mfderiv_partInclusion n V))
    (oN.restrictOpens U') (by rw [finrank_euclideanSpace_fin, hdim]) hg' hgp' hv'
    fun θ => Subtype.ext (hper θ)
  have : Nonempty U' := ⟨v' 0⟩
  obtain ⟨Φ, hΦ, hΦψ, hΦ0, hΦC⟩ := exists_diffeomorph_family_extend (I := IN) (J := IN)
    (ψ := (Subtype.val : U' → N)) (g := fun t => ψ t) hU.isOpenEmbedding_subtypeVal
    contMDiff_subtype_val (fun p => by rw [mfderiv_opens_subtype_val]; exact bijective_id) hψ
    (fun t => (ψ t).bijective)
    (fun t p => ((ψ t).mfderivToContinuousLinearEquiv (by simp) p).bijective) hC hψC
  refine ⟨fun q => Φ q.1 q.2, hΦ, hΦ0 0 (by rw [hψ0]; rfl), fun t x hx => ?_,
    ⟨Subtype.val '' C, ?_, (hC.image continuous_subtype_val).isClosed, hΦC⟩, fun θ b he => ?_⟩
  · show Φ t x ∈ U
    rw [show Φ t x = _ from hΦψ t ⟨x, hx⟩]
    exact (ψ t ⟨x, hx⟩).2
  · rintro _ ⟨x, -, rfl⟩
    exact x.2
  · have e : (fun θ => Φ 1 (v θ)) = fun θ => (ψ 1 (v' θ) : N) := funext fun θ => hΦψ 1 (v' θ)
    change Φ 1 (v θ) = g b at he
    rw [show Φ 1 (v θ) = _ from congrFun e θ] at he
    obtain ⟨b, rfl⟩ : b ∈ range j := hjr.ge (he ▸ (ψ 1 (v' θ)).2 : g b ∈ U)
    have h1 := ht θ b (Subtype.ext he)
    have hd : MDifferentiableAt 𝓘(ℝ, ℝ) IN (fun θ => ψ 1 (v' θ)) θ :=
      ((ψ 1).contMDiff.comp hv').mdifferentiableAt (by simp)
    rw [← sumDeriv_opens_target hd (hg'.mdifferentiableAt (by simp))] at h1
    intro y
    obtain ⟨⟨u, w⟩, hy⟩ := h1 y
    have h2 := mfderiv_comp b (hg.mdifferentiableAt (x := j b) (by simp))
      (hj.mdifferentiableAt (by simp))
    refine ⟨(u, mfderiv (𝓡 n) (𝓡∂ n) j b w), Eq.trans ?_ hy⟩
    show sumDeriv 𝓘(ℝ, ℝ) (𝓡∂ n) IN (fun θ => Φ 1 (v θ)) g θ (j b) _ = _
    rw [e]
    exact congrArg ((show EN from mfderiv 𝓘(ℝ, ℝ) IN (fun θ => (ψ 1 (v' θ) : N)) θ u) + ·)
      (DFunLike.congr_fun h2 w).symm

end Manifold
