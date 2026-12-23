import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.HalfSpaceInverse
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.Regular
import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt

/-!
# Charts adapted to a regular level

At a point where a smooth function is regular, and regular on the boundary if the point lies
there, some chart of the smooth structure has the function as its third coordinate. So a smooth
two-sided surface is, chart by chart, the plane where the third coordinate vanishes.

## Main results

* `exists_levelChart`: a chart whose third coordinate is a given regular function.
* `IsSmoothTwoSidedSurface.exists_chart`: a chart flattening a surface.
-/

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon

noncomputable section

/-- The map to three coordinates: two of the standard ones and a functional. -/
def coordinateMap (i j : Fin 3) (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => !₂[v i, v j, L v]
      map_add' := fun v w => by ext k; fin_cases k <;> simp
      map_smul' := fun a v => by ext k; fin_cases k <;> simp }

/-- Two coordinates and a functional that is non-zero on the remaining basis vector give a linear
isomorphism. -/
theorem exists_equiv_coordinateMap (i j k : Fin 3) (h : ∀ l, l = i ∨ l = j ∨ l = k)
    (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (hL : L (EuclideanSpace.single k 1) ≠ 0) :
    ∃ A : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3),
      (A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) = coordinateMap i j L := by
  have hinj : Function.Injective (coordinateMap i j L).toLinearMap := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h0 : v i = 0 := by simpa [coordinateMap] using congrArg (fun p => p.ofLp 0) hv
    have h1 : v j = 0 := by simpa [coordinateMap] using congrArg (fun p => p.ofLp 1) hv
    have h2 : L v = 0 := by simpa [coordinateMap] using congrArg (fun p => p.ofLp 2) hv
    have hvk : v = v k • EuclideanSpace.single k 1 := by
      ext l
      by_cases hl : l = k
      · simp [hl]
      · rcases h l with rfl | rfl | rfl <;> simp_all
    rw [hvk, map_smul, smul_eq_mul, mul_eq_zero, or_iff_left hL] at h2
    rw [hvk, h2, zero_smul]
  exact ⟨(LinearEquiv.ofInjectiveEndo _ hinj).toContinuousLinearEquiv,
    ContinuousLinearMap.ext fun v => rfl⟩

/-- A smooth function up to the hyperplane with a differential that is non-zero, and non-zero on
the hyperplane at points of it, is the third coordinate of a smooth coordinate change of the
half-space. -/
theorem exists_halfSpaceChart_of_regular {g : EuclideanSpace ℝ (Fin 3) → ℝ}
    {W : Set (EuclideanSpace ℝ (Fin 3))} (hW : IsOpen W)
    (hg : ContDiffOn ℝ ∞ g (W ∩ upperHalf)) {p : EuclideanHalfSpace 3} (hp : p.val ∈ W)
    {L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ} (hL : HasFDerivWithinAt g L (W ∩ upperHalf) p.val)
    (hreg : ∃ v : EuclideanSpace ℝ (Fin 3), (p.val 0 = 0 → v 0 = 0) ∧ L v ≠ 0) :
    ∃ e : OpenPartialHomeomorph (EuclideanHalfSpace 3) (EuclideanHalfSpace 3),
      p ∈ e.source ∧ e ∈ contDiffGroupoid ∞ (𝓡∂ 3) ∧
      ∀ q ∈ e.source, q.val ∈ W ∧ (e q).val 2 = g q.val := by
  obtain ⟨v, hv0, hv⟩ := hreg
  have hsum : v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 +
      v 2 • EuclideanSpace.single 2 (1 : ℝ) := by
    ext l; fin_cases l <;> simp
  -- the coordinates `(i, j)` kept, a translation, and the open set used
  obtain ⟨i, j, k, hijk, hk, K, W', hW', hW'W, hpW', hpos⟩ : ∃ (i j k : Fin 3),
      (∀ l, l = i ∨ l = j ∨ l = k) ∧ L (EuclideanSpace.single k 1) ≠ 0 ∧
      ∃ (K : ℝ) (W' : Set (EuclideanSpace ℝ (Fin 3))), IsOpen W' ∧ W' ⊆ W ∧ p.val ∈ W' ∧
        ∀ q ∈ W' ∩ upperHalf, 0 ≤ q i + K ∧ (q i + K = 0 ↔ q 0 = 0) := by
    by_cases h2 : L (EuclideanSpace.single 2 1) ≠ 0
    · exact ⟨0, 1, 2, by decide, h2, 0, W, hW, subset_rfl, hp,
        fun q hq => ⟨by simpa [upperHalf] using hq.2, by simp⟩⟩
    by_cases h1 : L (EuclideanSpace.single 1 1) ≠ 0
    · exact ⟨0, 2, 1, by decide, h1, 0, W, hW, subset_rfl, hp,
        fun q hq => ⟨by simpa [upperHalf] using hq.2, by simp⟩⟩
    push Not at h1 h2
    have hvL : L v = v 0 * L (EuclideanSpace.single 0 1) := by
      conv_lhs => rw [hsum]
      simp [h1, h2]
    have hp0 : 0 < p.val 0 :=
      lt_of_le_of_ne p.2 fun h => hv (by rw [hvL, hv0 h.symm, zero_mul])
    refine ⟨1, 2, 0, by decide, fun h => hv (by rw [hvL, h, mul_zero]), 1 - p.val 1,
      W ∩ {q : EuclideanSpace ℝ (Fin 3) | 0 < q 0 ∧ 0 < q 1 + (1 - p.val 1)},
      hW.inter ((isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).inter
        (isOpen_lt continuous_const ((PiLp.continuous_apply 2 _ 1).add continuous_const))),
      inter_subset_left, ⟨hp, hp0, by simp⟩, fun q hq => ⟨hq.1.2.2.le,
        iff_of_false hq.1.2.2.ne' hq.1.2.1.ne'⟩⟩
  obtain ⟨A, hA⟩ := exists_equiv_coordinateMap i j k hijk L hk
  let F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun q =>
    !₂[q i + K, q j, g q]
  have hsub : W' ∩ upperHalf ⊆ W ∩ upperHalf := inter_subset_inter_left _ hW'W
  have hF : ContDiffOn ℝ ∞ F (W' ∩ upperHalf) := contDiffOn_euclidean.2 fun l => by
    fin_cases l
    · simpa [F] using ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffOn.add contDiffOn_const)
    · simpa [F] using (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffOn
    · simpa [F] using hg.mono hsub
  have hFd : HasFDerivWithinAt F (coordinateMap i j L) (W' ∩ upperHalf) p.val :=
    (hasFDerivWithinAt_euclidean (𝕜 := ℝ)).2 fun l => by
      fin_cases l
      · have := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivWithinAt
          (s := W' ∩ upperHalf) (x := p.val)).add_const K
        refine (this.congr (fun z _ => ?_) ?_).congr_fderiv
          (ContinuousLinearMap.ext fun u => ?_) <;>
          simp [F, coordinateMap]
      · have := (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivWithinAt
          (s := W' ∩ upperHalf) (x := p.val)
        refine (this.congr (fun z _ => ?_) ?_).congr_fderiv
          (ContinuousLinearMap.ext fun u => ?_) <;>
          simp [F, coordinateMap]
      · refine ((hL.mono hsub).congr (fun z _ => ?_) ?_).congr_fderiv
          (ContinuousLinearMap.ext fun u => ?_) <;> simp [F, coordinateMap]
  obtain ⟨e, hpe, hem, he⟩ := exists_openPartialHomeomorph_halfSpace hW' hF hpW' A (hA ▸ hFd)
    fun q hq => by simpa [F] using hpos q hq
  exact ⟨e, hpe, hem, fun q hq => ⟨hW'W (he q hq).1, by rw [(he q hq).2]; simp [F]⟩⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- A chart of the maximal atlas followed by a change of coordinates is again such a chart. -/
theorem trans_mem_maximalAtlas {c : OpenPartialHomeomorph M (EuclideanHalfSpace 3)}
    {e : OpenPartialHomeomorph (EuclideanHalfSpace 3) (EuclideanHalfSpace 3)}
    (hc : c ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ M) (he : e ∈ contDiffGroupoid ∞ (𝓡∂ 3)) :
    c.trans e ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ M := by
  intro d hd
  obtain ⟨h1, h2⟩ := hc d hd
  constructor
  · rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.trans_assoc]
    exact StructureGroupoid.trans _ (StructureGroupoid.symm _ he) h1
  · rw [← OpenPartialHomeomorph.trans_assoc]
    exact StructureGroupoid.trans _ h2 he

/-- At a regular point of a smooth function some chart of the smooth structure has the function as
its third coordinate. -/
theorem exists_levelChart {U : Set M} {f : M → ℝ} (hU : IsOpen U)
    (hf : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f U) {x : M} (hx : x ∈ U)
    (hreg : ∃ v : EuclideanSpace ℝ (Fin 3), (x ∈ (𝓡∂ 3).boundary M → v 0 = 0) ∧
      mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f x v ≠ (0 : ℝ)) :
    ∃ e ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ M, x ∈ e.source ∧ e.source ⊆ U ∧
      ∀ y ∈ e.source, (e y).val 2 = f y := by
  set c := chartAt (EuclideanHalfSpace 3) x
  have hxc : x ∈ c.source := mem_chart_source _ x
  set W : Set (EuclideanSpace ℝ (Fin 3)) := (𝓡∂ 3).symm ⁻¹' (c.target ∩ c.symm ⁻¹' U) with hW_def
  have hW : IsOpen W := (c.isOpen_inter_preimage_symm hU).preimage (𝓡∂ 3).continuous_symm
  have hrange : range (𝓡∂ 3) = upperHalf := range_modelWithCornersEuclideanHalfSpace 3
  set g : EuclideanSpace ℝ (Fin 3) → ℝ := f ∘ (extChartAt (𝓡∂ 3) x).symm with hg_def
  have hWsub : W ∩ upperHalf ⊆ (extChartAt (𝓡∂ 3) x).target := fun z hz => by
    rw [extChartAt_target, hrange]
    exact ⟨hz.1.1, hz.2⟩
  have hg : ContDiffOn ℝ ∞ g (W ∩ upperHalf) :=
    (hf.comp ((contMDiffOn_extChartAt_symm x).mono hWsub) fun z hz => hz.1.2).contDiffOn
  have hval : (𝓡∂ 3).symm (c x).val = c x := (𝓡∂ 3).left_inv (c x)
  have hp : (c x).val ∈ W := by
    rw [hW_def, mem_preimage, hval]
    exact ⟨c.map_source hxc, by rwa [mem_preimage, c.left_inv hxc]⟩
  have hmd : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) f x :=
    (hf.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  obtain ⟨L, hL, hLeq⟩ : ∃ L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ,
      HasFDerivWithinAt g L (W ∩ upperHalf) (c x).val ∧
      ∀ v : EuclideanSpace ℝ (Fin 3), mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f x v = L v := by
    refine ⟨mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f x, ?_, fun v => rfl⟩
    have h := hmd.hasMFDerivAt.2
    rw [hrange] at h
    refine (h.mono inter_subset_right).congr (fun z _ => ?_) ?_ <;> rfl
  obtain ⟨v, hv0, hv⟩ := hreg
  obtain ⟨e, hpe, hem, he⟩ := exists_halfSpaceChart_of_regular hW hg hp hL
    ⟨v, fun h => hv0 ((mem_boundary_iff_chart_zero c hxc).2 h), (hLeq v) ▸ hv⟩
  refine ⟨c.trans e, trans_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x) hem,
    ⟨hxc, hpe⟩, fun y hy => ?_, fun y hy => ?_⟩
  · have h : ((𝓡∂ 3).symm (c y).val) ∈ c.target ∩ c.symm ⁻¹' U := (he (c y) hy.2).1
    rw [show (𝓡∂ 3).symm (c y).val = c y from (𝓡∂ 3).left_inv (c y)] at h
    simpa [c.left_inv hy.1] using h.2
  · rw [show (c.trans e) y = e (c y) from rfl, (he (c y) hy.2).2]
    show f ((extChartAt (𝓡∂ 3) x).symm ((extChartAt (𝓡∂ 3) x) y)) = f y
    rw [(extChartAt (𝓡∂ 3) x).left_inv (by rw [extChartAt_source]; exact hy.1)]

/-- A smooth two-sided surface is flat in a chart of the smooth structure around each of its
points. -/
theorem IsSmoothTwoSidedSurface.exists_chart {S : Set M} (hS : IsSmoothTwoSidedSurface S) {x : M}
    (hx : x ∈ S) : ∃ e ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ M, x ∈ e.source ∧
      ∀ y ∈ e.source, y ∈ S ↔ (e y).val 2 = 0 := by
  obtain ⟨-, U, f, hU, hf, rfl, hreg⟩ := hS
  obtain ⟨e, he, hxe, hsub, heq⟩ := exists_levelChart hU hf hx.1 (hreg x hx)
  exact ⟨e, he, hxe, fun y hy => by rw [heq y hy]; exact and_iff_right (hsub hy)⟩

end

end Canon
