/-
A fundamental cycle of the closed unit ball.
-/
import Canon.Manifold.Models.ClosedBallFrame
import Canon.Manifold.FundamentalCycle
import Canon.Lemmas.AlgebraicTopology.Prism

/-!
# A fundamental cycle of the closed ball

The closed unit ball of `ℝⁿ`, with its standard orientation, has a fundamental cycle: the
singular simplex obtained from an affine simplex that contains the ball by pushing the points
outside the ball radially onto the unit sphere.

The simplex has the vertices `bigVertex n k`, with barycentre the origin and with the boundary
outside the open unit ball, so the faces of the singular simplex lie in the unit sphere.  At an
interior point `x` of the ball, the affine simplex of the definition of a fundamental cycle has
the vertices `φ x + A (ε v_k)` in the chart `φ` at `x`, where `A` is the inverse of the
differential of the inclusion of the ball into `ℝⁿ`: read in `ℝⁿ` it is the small simplex
`x + ε v` up to an error of half its size, so the straight segments from it to the singular
simplex miss `x` over the boundary of the standard simplex, and the prism over this homotopy
gives the chains of the definition.

## Main definitions

* `Manifold.ClosedBall.radialRetraction`: the radial retraction of a normed space onto its
  closed unit ball.
* `Manifold.ClosedBall.bigVertex n`: the vertices of a simplex of `ℝⁿ` around the unit ball.
* `Manifold.ClosedBall.ballChain n`: the singular simplex of the closed ball obtained from that
  simplex by the radial retraction, as a singular chain.

## Main results

* `Manifold.ClosedBall.isFundamentalCycle_ballChain`: this chain is a fundamental cycle of the
  closed ball with its standard orientation.
* `Manifold.ClosedBall.exists_isFundamentalCycle`: the closed ball has a fundamental cycle.
-/

open scoped Manifold Topology
open AlgebraicTopology CategoryTheory Simplicial Opposite Module

noncomputable section

namespace Manifold

namespace ClosedBall

section Retraction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The radial retraction of a normed space onto its closed unit ball: the points of norm at
most one stay where they are, and the others are divided by their norm. -/
def radialRetraction (y : E) : E := (max 1 ‖y‖)⁻¹ • y

/-- The radial retraction is continuous. -/
theorem continuous_radialRetraction : Continuous (radialRetraction : E → E) :=
  ((continuous_const.max continuous_norm).inv₀ fun y =>
    (lt_of_lt_of_le one_pos (le_max_left 1 ‖y‖)).ne').smul continuous_id

/-- The radial retraction takes its values in the closed unit ball. -/
theorem norm_radialRetraction_le (y : E) : ‖radialRetraction y‖ ≤ 1 := by
  have hpos : 0 < max 1 ‖y‖ := lt_of_lt_of_le one_pos (le_max_left 1 ‖y‖)
  rw [radialRetraction, norm_smul, norm_inv, Real.norm_of_nonneg hpos.le, inv_mul_le_iff₀ hpos,
    mul_one]
  exact le_max_right 1 ‖y‖

/-- The radial retraction of a vector of norm at least one is that vector divided by its
norm. -/
theorem radialRetraction_of_one_le {y : E} (h : 1 ≤ ‖y‖) : radialRetraction y = ‖y‖⁻¹ • y := by
  rw [radialRetraction, max_eq_right h]

/-- The radial retraction sends the vectors of norm at least one to the unit sphere. -/
theorem norm_radialRetraction_of_one_le {y : E} (h : 1 ≤ ‖y‖) : ‖radialRetraction y‖ = 1 := by
  have hpos : 0 < ‖y‖ := lt_of_lt_of_le one_pos h
  rw [radialRetraction_of_one_le h, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']

/-- **The segments of the homotopy miss the centre.**  Let `x` be a point of the open unit ball,
`v` a vector of norm at least one and `p` a point at distance at most `ε ‖v‖ / 2` from
`x + ε v`.  Then the segment from `p` to the radial projection of `v` does not pass
through `x`. -/
theorem segment_radialRetraction_ne {x p v : E} {ε s : ℝ} (hx : ‖x‖ < 1) (hε : 0 < ε)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hv : 1 ≤ ‖v‖) (hp : ‖p - x - ε • v‖ ≤ ‖ε • v‖ / 2) :
    (1 - s) • p + s • radialRetraction v ≠ x := by
  intro h
  rw [radialRetraction_of_one_le hv] at h
  have hvpos : 0 < ‖v‖ := lt_of_lt_of_le one_pos hv
  have key : ((1 - s) * ε + s * ‖v‖⁻¹) • v = s • x - (1 - s) • (p - x - ε • v) := by
    have h' : s • ‖v‖⁻¹ • v = x - (1 - s) • p := eq_sub_of_add_eq' h
    rw [add_smul, mul_smul, mul_smul, h']
    module
  have hnorm := congrArg norm key
  rw [norm_smul, Real.norm_of_nonneg (add_nonneg (mul_nonneg (sub_nonneg.2 hs1) hε.le)
    (mul_nonneg hs0 (inv_nonneg.2 hvpos.le)))] at hnorm
  have hle : ‖s • x - (1 - s) • (p - x - ε • v)‖ ≤ s * ‖x‖ + (1 - s) * (‖ε • v‖ / 2) := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hs0, Real.norm_of_nonneg (sub_nonneg.2 hs1)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hp (sub_nonneg.2 hs1))
  rw [norm_smul, Real.norm_of_nonneg hε.le] at hle
  have h1 : ((1 - s) * ε + s * ‖v‖⁻¹) * ‖v‖ = (1 - s) * (ε * ‖v‖) + s := by
    field_simp
  have h2 : 0 < ε * ‖v‖ := mul_pos hε hvpos
  rw [← hnorm, h1] at hle
  rcases hs1.eq_or_lt with rfl | hs
  · linarith
  · have h3 : 0 < (1 - s) * (ε * ‖v‖) := mul_pos (sub_pos.2 hs) h2
    have h4 : s * ‖x‖ ≤ s := mul_le_of_le_one_right hs0 hx.le
    linarith

/-- A map of a normed space with derivative the identity at the origin moves the points near the
origin by at most half their norm, up to the translation by its value at the origin. -/
theorem eventually_norm_sub_le_of_hasFDerivAt_id {G : E → E}
    (hG : HasFDerivAt G (ContinuousLinearMap.id ℝ E) 0) :
    ∀ᶠ y in 𝓝 (0 : E), ‖G y - G 0 - y‖ ≤ ‖y‖ / 2 := by
  have h := hG.isLittleO.def (half_pos one_pos)
  filter_upwards [h] with y hy
  simpa [div_eq_inv_mul] using hy

end Retraction

section Vertices

variable (n : ℕ)

/-- The vertices of a simplex of `ℝⁿ` around the closed unit ball: the `i`-th coordinate of the
vertex `k` is `n²` if `k = i + 1` and `-n` otherwise.  The barycentre of the simplex is the
origin, and its edge vectors at the vertex `0` are `n² + n` times the standard basis. -/
def bigVertex (k : Fin (n + 1)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n => if k = i.succ then (n : ℝ) ^ 2 else -(n : ℝ)

variable {n}

/-- The coordinates of the vertices. -/
theorem bigVertex_apply (k : Fin (n + 1)) (i : Fin n) :
    bigVertex n k i = if k = i.succ then (n : ℝ) ^ 2 else -(n : ℝ) := rfl

/-- The coordinates of a combination of the vertices. -/
theorem sum_smul_bigVertex_apply (t : Fin (n + 1) → ℝ) (i : Fin n) :
    (∑ k, t k • bigVertex n k) i = (n : ℝ) * ((n + 1) * t i.succ - ∑ k, t k) := by
  have h : ∀ k : Fin (n + 1), t k * bigVertex n k i =
      (if k = i.succ then t k * ((n : ℝ) ^ 2 + n) else 0) + t k * (-(n : ℝ)) := by
    intro k
    rw [bigVertex_apply]
    split_ifs <;> ring
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_congr rfl fun k _ => h k, Finset.sum_add_distrib, Finset.sum_ite_eq',
    if_pos (Finset.mem_univ _), ← Finset.sum_mul]
  ring

/-- The barycentre of the simplex is the origin. -/
theorem sum_bigVertex : ∑ k, bigVertex n k = 0 := by
  ext i
  have h := sum_smul_bigVertex_apply (fun _ : Fin (n + 1) => (1 : ℝ)) i
  simp only [one_smul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, Nat.cast_add, Nat.cast_one, sub_self, mul_zero] at h
  exact h

/-- The edge vectors of the simplex at the vertex `0` are positive multiples of the vectors of
the standard basis. -/
theorem bigVertex_succ_sub_zero (i : Fin n) :
    bigVertex n i.succ - bigVertex n 0 = ((n : ℝ) ^ 2 + n) • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  simp only [PiLp.sub_apply, bigVertex_apply, Fin.succ_inj, PiLp.smul_apply,
    PiLp.single_apply, smul_eq_mul, (Fin.succ_ne_zero j).symm, if_false]
  by_cases hij : i = j
  · rw [if_pos hij, if_pos hij.symm]
    ring
  · rw [if_neg hij, if_neg (Ne.symm hij)]
    ring

/-- A point of the boundary of the simplex has norm at least one. -/
theorem one_le_norm_sum_smul_bigVertex [NeZero n] (t : stdSimplex ℝ (Fin (n + 1)))
    (h : ∃ j, (t : Fin (n + 1) → ℝ) j = 0) :
    1 ≤ ‖∑ k, (t : Fin (n + 1) → ℝ) k • bigVertex n k‖ := by
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast NeZero.one_le
  have hcoord : ∀ i : Fin n, (∑ k, (t : Fin (n + 1) → ℝ) k • bigVertex n k) i =
      (n : ℝ) * ((n + 1) * (t : Fin (n + 1) → ℝ) i.succ - 1) := fun i => by
    rw [sum_smul_bigVertex_apply, stdSimplex.sum_eq_one t]
  have hle : ∀ i : Fin n, |(∑ k, (t : Fin (n + 1) → ℝ) k • bigVertex n k) i| ≤
      ‖∑ k, (t : Fin (n + 1) → ℝ) k • bigVertex n k‖ := fun i => by
    rw [← Real.norm_eq_abs]
    exact PiLp.norm_apply_le _ i
  obtain ⟨j, hj⟩ := h
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
  · -- the face opposite the vertex `0`: some other coordinate is at least `1 / n`
    have hsum : ∑ i : Fin n, (t : Fin (n + 1) → ℝ) i.succ = 1 := by
      have h1 := stdSimplex.sum_eq_one t
      rw [Fin.sum_univ_succ] at h1
      linarith
    obtain ⟨i, -, hi⟩ := Finset.exists_le_of_sum_le (s := (Finset.univ : Finset (Fin n)))
      (f := fun _ => (n : ℝ)⁻¹) (g := fun i => (t : Fin (n + 1) → ℝ) i.succ)
      ⟨⟨0, NeZero.pos n⟩, Finset.mem_univ _⟩ (by
        rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_inv_cancel₀ (by positivity)])
    refine le_trans ?_ (hle i)
    rw [hcoord]
    refine le_trans ?_ (le_abs_self _)
    have h3 : 1 ≤ (n : ℝ) * (t : Fin (n + 1) → ℝ) i.succ := by
      have h4 := mul_le_mul_of_nonneg_left hi (le_trans zero_le_one hn)
      rwa [mul_inv_cancel₀ (by positivity)] at h4
    nlinarith [mul_nonneg (sub_nonneg.2 h3) (le_trans zero_le_one hn)]
  · -- a face through the vertex `0`: a coordinate equals `-n`
    refine le_trans ?_ (hle i)
    rw [hcoord, hj, mul_zero, zero_sub, mul_neg, mul_one, abs_neg, abs_of_nonneg (by positivity)]
    exact hn

/-- The points of the simplex have norm at most the sum of the norms of the vertices. -/
theorem norm_sum_smul_bigVertex_le (t : stdSimplex ℝ (Fin (n + 1))) :
    ‖∑ k, (t : Fin (n + 1) → ℝ) k • bigVertex n k‖ ≤ ∑ k, ‖bigVertex n k‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_smul, Real.norm_of_nonneg (stdSimplex.zero_le t k)]
  exact mul_le_of_le_one_left (norm_nonneg _) (stdSimplex.le_one t k)

end Vertices

section Chain

variable (n : ℕ)

/-- The singular simplex of the closed unit ball of `ℝⁿ` obtained from the affine simplex with
the vertices `bigVertex n` by the radial retraction onto the ball. -/
def bigSimplex : C(stdSimplex ℝ (Fin (n + 1)), ClosedBall n) where
  toFun t := mk (radialRetraction (∑ k, (t : Fin (n + 1) → ℝ) k • bigVertex n k))
    (norm_radialRetraction_le _)
  continuous_toFun := isEmbedding_val.continuous_iff.2
    (continuous_radialRetraction.comp (continuous_finsetSum _ fun k _ =>
      ((continuous_apply k).comp continuous_subtype_val).smul continuous_const))

/-- The singular chain of the closed unit ball of `ℝⁿ` consisting of the singular simplex
`bigSimplex n`: an affine simplex around the ball, pushed radially onto the ball. -/
def ballChain : singularChain (ClosedBall n) n :=
  Finsupp.single (SingularSimplex.ofMap (bigSimplex n)) 1

variable {n} [NeZero n]

/-- The boundary of the chain `ballChain n` is carried by the boundary of the ball. -/
theorem singularChainBoundary_ballChain_mem :
    singularChainBoundary (ClosedBall n) n (ballChain n) ∈
      singularChainsIn (ClosedBall n) ((𝓡∂ n).boundary (ClosedBall n)) (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := NeZero.pos n; omega⟩
  rw [ballChain, singularChainBoundary_single_succ]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  refine single_mem_singularChainsIn_of_forall_mem _ (fun t => ?_) 1
  rw [SingularSimplex.δ_ofMap, SingularSimplex.toMap_ofMap, boundary_eq]
  exact norm_radialRetraction_of_one_le (one_le_norm_sum_smul_bigVertex _
    ⟨i, stdSimplex_map_apply_eq_zero _ t i fun j => Fin.succAbove_ne i j⟩)

end Chain

variable {n : ℕ} [NeZero n]

/-- The inverse of the chart at an interior point of the ball, read in `ℝⁿ`, is differentiable at
the image of the point, with the differential of the inclusion as its derivative. -/
theorem hasFDerivAt_val_extChartAt_symm (x : ClosedBall n) (hx : (𝓡∂ n).IsInteriorPoint x) :
    HasFDerivAt (fun p : EuclideanSpace ℝ (Fin n) => ((extChartAt (𝓡∂ n) x).symm p).val)
      (derivEquiv x : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
      (extChartAt (𝓡∂ n) x x) := by
  have h := ((contMDiff_val (n := n) x).mdifferentiableAt (by simp)).hasMFDerivAt
  exact h.2.hasFDerivAt (mem_interior_iff_mem_nhds.1 hx)

/-- **Linearisation at an interior point.**  Near an interior point `x` of the ball, the point
of the ball whose coordinates in the chart `φ` at `x` are `φ x + A y`, with `A` the inverse of
the differential of the inclusion, lies at `x + y` up to an error of at most half the norm
of `y`. -/
theorem exists_forall_norm_val_sub_le (x : ClosedBall n) (hx : (𝓡∂ n).IsInteriorPoint x) :
    ∃ δ > 0, ∀ y : EuclideanSpace ℝ (Fin n), ‖y‖ < δ →
      extChartAt (𝓡∂ n) x x + (derivEquiv x).symm y ∈ (extChartAt (𝓡∂ n) x).target ∧
      ‖((extChartAt (𝓡∂ n) x).symm (extChartAt (𝓡∂ n) x x + (derivEquiv x).symm y)).val -
        x.val - y‖ ≤ ‖y‖ / 2 := by
  have hnhd : (extChartAt (𝓡∂ n) x).target ∈ 𝓝 (extChartAt (𝓡∂ n) x x) :=
    mem_interior_iff_mem_nhds.1 ((𝓡∂ n).isInteriorPoint_iff.1 hx)
  have hA : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) =>
      extChartAt (𝓡∂ n) x x + (derivEquiv x).symm y)
      ((derivEquiv x).symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) 0 :=
    ((derivEquiv x).symm.hasFDerivAt).const_add _
  have hg := hasFDerivAt_val_extChartAt_symm x hx
  have hG : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) =>
      ((extChartAt (𝓡∂ n) x).symm (extChartAt (𝓡∂ n) x x + (derivEquiv x).symm y)).val)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) 0 := by
    have h0 : extChartAt (𝓡∂ n) x x + (derivEquiv x).symm 0 = extChartAt (𝓡∂ n) x x := by
      rw [map_zero, add_zero]
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) =>
        ((extChartAt (𝓡∂ n) x).symm (extChartAt (𝓡∂ n) x x + (derivEquiv x).symm y)).val)
        ((derivEquiv x : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).comp
          ((derivEquiv x).symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))) 0 :=
      HasFDerivAt.comp (g := fun p : EuclideanSpace ℝ (Fin n) =>
        ((extChartAt (𝓡∂ n) x).symm p).val) (0 : EuclideanSpace ℝ (Fin n))
        (by rw [h0]; exact hg) hA
    exact h1.congr_fderiv (by ext v; simp)
  have h1 := eventually_norm_sub_le_of_hasFDerivAt_id hG
  have h2 : ∀ᶠ y in 𝓝 (0 : EuclideanSpace ℝ (Fin n)),
      extChartAt (𝓡∂ n) x x + (derivEquiv x).symm y ∈ (extChartAt (𝓡∂ n) x).target :=
    hA.continuousAt.preimage_mem_nhds (by rw [map_zero, add_zero]; exact hnhd)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (h2.and h1)
  refine ⟨δ, hδ, fun y hy => ?_⟩
  have h3 := hball (show dist y 0 < δ by rwa [dist_zero_right])
  refine ⟨h3.1, ?_⟩
  have h4 := h3.2
  simp only [map_zero, add_zero] at h4
  rwa [(extChartAt (𝓡∂ n) x).left_inv (mem_extChartAt_source x)] at h4

/-- At every point of the ball, the preimages under the differential of the inclusion of a
positive multiple of the standard basis of `ℝⁿ` form a positively oriented basis of the tangent
space. -/
theorem exists_basis_orientation_eq (x : ClosedBall n) {c : ℝ} (hc : 0 < c) :
    ∃ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ (TangentSpace (𝓡∂ n) x),
      (∀ i, b i = (derivEquiv x).symm
        (c • EuclideanSpace.single (finCongr finrank_euclideanSpace_fin i) (1 : ℝ))) ∧
      b.orientation = (orientation n).toFun x := by
  let e : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let b₀ : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ (EuclideanSpace ℝ (Fin n)) :=
    (e.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n))).symm).map
      (derivEquiv x).symm.toLinearEquiv
  have hu : ∀ _ : Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))), IsUnit c := fun _ =>
    isUnit_iff_ne_zero.2 hc.ne'
  have hb : ∀ i, b₀.isUnitSMul hu i = (derivEquiv x).symm
      (c • EuclideanSpace.single (finCongr finrank_euclideanSpace_fin i) (1 : ℝ)) := by
    intro i
    rw [Basis.isUnitSMul_apply, map_smul]
    simp [b₀, e]
  obtain ⟨b, hb'⟩ : ∃ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ
      (TangentSpace (𝓡∂ n) x), ∀ i, b i = (derivEquiv x).symm
        (c • EuclideanSpace.single (finCongr finrank_euclideanSpace_fin i) (1 : ℝ)) :=
    ⟨b₀.isUnitSMul hu, hb⟩
  refine ⟨b, hb', ?_⟩
  rw [orientation_eq_iff_det_pos]
  have hfam : (fun i : Fin n => mvfderiv (𝓡∂ n) (val : ClosedBall n → EuclideanSpace ℝ (Fin n)) x
      (b (finCongr finrank_euclideanSpace_fin.symm i))) =
      e.isUnitSMul (fun _ : Fin n => isUnit_iff_ne_zero.2 hc.ne') := by
    funext i
    rw [hb', ← derivEquiv_apply, ContinuousLinearEquiv.apply_symm_apply, Basis.isUnitSMul_apply]
    simp [e]
  rw [hfam, Basis.det_isUnitSMul, Finset.prod_const]
  exact pow_pos hc _

/-- **A fundamental cycle of the closed ball.**  The singular simplex of the closed unit ball of
`ℝⁿ`, `n ≥ 1`, obtained from an affine simplex around the ball by the radial retraction is a
fundamental cycle of the ball with its standard orientation. -/
theorem isFundamentalCycle_ballChain (n : ℕ) [NeZero n] :
    IsFundamentalCycle (orientation n) (ballChain n) := by
  refine ⟨finrank_euclideanSpace_fin, singularChainBoundary_ballChain_mem, fun x hx => ?_⟩
  have hx1 : ‖x.val‖ < 1 := (isInteriorPoint_iff x).1 hx
  obtain ⟨δ, hδ, hest⟩ := exists_forall_norm_val_sub_le x hx
  -- the size of the small simplex around `x`
  have hV : 0 ≤ ∑ k, ‖bigVertex n k‖ := Finset.sum_nonneg fun k _ => norm_nonneg _
  obtain ⟨ε, hε, hεδ⟩ : ∃ ε > 0, ε * ∑ k, ‖bigVertex n k‖ < δ := by
    refine ⟨δ / (2 * (∑ k, ‖bigVertex n k‖ + 1)), by positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  have hsmall : ∀ t : stdSimplex ℝ (Fin (n + 1)),
      ‖ε • ∑ k, (t : Fin (n + 1) → ℝ) k • bigVertex n k‖ < δ := fun t => by
    rw [norm_smul, Real.norm_of_nonneg hε.le]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (norm_sum_smul_bigVertex_le t) hε.le) hεδ
  -- the vertices of the affine simplex in the chart
  let a : Fin (n + 1) → EuclideanSpace ℝ (Fin n) := fun k =>
    extChartAt (𝓡∂ n) x x + (derivEquiv x).symm (ε • bigVertex n k)
  have hsum : ∀ t : Fin (n + 1) → ℝ, ∑ k, t k = 1 → ∑ k, t k • a k =
      extChartAt (𝓡∂ n) x x + (derivEquiv x).symm (ε • ∑ k, t k • bigVertex n k) := by
    intro t ht
    simp only [a, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, ht, one_smul,
      Finset.smul_sum, map_sum, map_smul]
    congr 1
    exact Finset.sum_congr rfl fun k _ => smul_comm _ _ _
  have htgt : ∀ t : stdSimplex ℝ (Fin (n + 1)),
      ∑ k, (t : Fin (n + 1) → ℝ) k • a k ∈ (extChartAt (𝓡∂ n) x).target := fun t => by
    rw [hsum _ (stdSimplex.sum_eq_one t)]
    exact (hest _ (hsmall t)).1
  -- the affine simplex read through the inverse of the chart
  let τ : C(stdSimplex ℝ (Fin (n + 1)), ClosedBall n) :=
    ⟨fun t => (extChartAt (𝓡∂ n) x).symm (∑ k, (t : Fin (n + 1) → ℝ) k • a k),
      (continuousOn_extChartAt_symm x).comp_continuous
        (continuous_finsetSum _ fun k _ =>
          ((continuous_apply k).comp continuous_subtype_val).smul continuous_const) htgt⟩
  have hτ : ∀ t : stdSimplex ℝ (Fin (n + 1)),
      ‖(τ t).val - x.val - ε • ∑ k, (t : Fin (n + 1) → ℝ) k • bigVertex n k‖ ≤
        ‖ε • ∑ k, (t : Fin (n + 1) → ℝ) k • bigVertex n k‖ / 2 := fun t => by
    have h := (hest _ (hsmall t)).2
    rwa [← hsum _ (stdSimplex.sum_eq_one t)] at h
  -- the straight homotopy in the ball from the affine simplex to the big simplex
  have hnorm : ∀ p : stdSimplex ℝ (Fin (n + 1)) × unitInterval,
      ‖(1 - (p.2 : ℝ)) • (τ p.1).val + (p.2 : ℝ) •
        radialRetraction (∑ k, (p.1 : Fin (n + 1) → ℝ) k • bigVertex n k)‖ ≤ 1 := fun p =>
    mem_closedBall_zero_iff.1 ((convex_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
      (mem_closedBall_zero_iff.2 (τ p.1).norm_val_le)
      (mem_closedBall_zero_iff.2 (norm_radialRetraction_le _))
      (sub_nonneg.2 p.2.2.2) p.2.2.1 (sub_add_cancel 1 _))
  let H : C(stdSimplex ℝ (Fin (n + 1)) × unitInterval, ClosedBall n) :=
    ⟨fun p => mk _ (hnorm p), isEmbedding_val.continuous_iff.2
      (((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).smul
        (continuous_val.comp (τ.continuous.comp continuous_fst))).add
        ((continuous_subtype_val.comp continuous_snd).smul
          (continuous_radialRetraction.comp (continuous_finsetSum _ fun k _ =>
            ((continuous_apply k).comp (continuous_subtype_val.comp continuous_fst)).smul
              continuous_const))))⟩
  have hH : ∀ t : stdSimplex ℝ (Fin (n + 1)), (∃ i, (t : Fin (n + 1) → ℝ) i = 0) →
      ∀ s, H (t, s) ∈ ({x}ᶜ : Set (ClosedBall n)) := by
    intro t ht s hxs
    exact segment_radialRetraction_ne hx1 hε s.2.1 s.2.2 (one_le_norm_sum_smul_bigVertex t ht)
      (hτ t) (congrArg val (Set.mem_singleton_iff.1 hxs))
  obtain ⟨w, u, hu, hw⟩ := exists_boundary_eq_sub_of_homotopy ({x}ᶜ : Set (ClosedBall n)) H hH
  -- the positively oriented basis of edge vectors
  obtain ⟨b, hb, hbo⟩ := exists_basis_orientation_eq x
    (c := ε * ((n : ℝ) ^ 2 + n))
    (mul_pos hε (add_pos_of_nonneg_of_pos (by positivity) (Nat.cast_pos.2 (NeZero.pos n))))
  refine ⟨a, b, stdSimplex.barycenter, SingularSimplex.ofMap τ, w, u, 1, ?_, Or.inl ⟨hbo, rfl⟩,
    ?_, ?_, fun t => ⟨htgt t, ?_⟩, hu, ?_⟩
  · intro i k hk
    have hk' : k = (finCongr finrank_euclideanSpace_fin i).succ := Fin.ext (by simpa using hk)
    have h1 : a (finCongr finrank_euclideanSpace_fin i).succ - a 0 = (derivEquiv x).symm
        ((ε * ((n : ℝ) ^ 2 + n)) •
          EuclideanSpace.single (finCongr finrank_euclideanSpace_fin i) (1 : ℝ)) := by
      simp only [a, add_sub_add_left_eq_sub, ← map_sub, ← smul_sub, bigVertex_succ_sub_zero,
        smul_smul]
    rw [hb, hk']
    exact h1.symm
  · intro k
    rw [stdSimplex.barycenter_apply]
    positivity
  · rw [hsum (stdSimplex.barycenter : stdSimplex ℝ (Fin (n + 1))).1
      (stdSimplex.barycenter : stdSimplex ℝ (Fin (n + 1))).2.2]
    simp only [stdSimplex.barycenter_apply, ← Finset.smul_sum, sum_bigVertex, smul_zero,
      map_zero, add_zero]
  · have h1 : TopCat.toSSetObjEquiv (TopCat.of (ClosedBall n)) (op ⦋n⦌)
        (SingularSimplex.ofMap τ) = τ := SingularSimplex.toMap_ofMap τ
    rw [h1]
    rfl
  · rw [hw, ballChain]
    congr 2
    · refine congrArg (fun σ => Finsupp.single (SingularSimplex.ofMap σ) (1 : ℤ))
        (ContinuousMap.ext fun t => ClosedBall.ext ?_)
      change (1 - ((1 : unitInterval) : ℝ)) • (τ t).val + ((1 : unitInterval) : ℝ) •
        radialRetraction (∑ k, (t : Fin (n + 1) → ℝ) k • bigVertex n k) = _
      rw [Set.Icc.coe_one, sub_self, zero_smul, zero_add, one_smul]
      rfl
    · refine congrArg (fun σ => Finsupp.single (SingularSimplex.ofMap σ) (1 : ℤ))
        (ContinuousMap.ext fun t => ClosedBall.ext ?_)
      change (1 - ((0 : unitInterval) : ℝ)) • (τ t).val + ((0 : unitInterval) : ℝ) •
        radialRetraction (∑ k, (t : Fin (n + 1) → ℝ) k • bigVertex n k) = _
      rw [Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]

/-- The closed unit ball of `ℝⁿ`, `n ≥ 1`, with its standard orientation has a fundamental
cycle. -/
theorem exists_isFundamentalCycle (n : ℕ) [NeZero n] :
    ∃ z : singularChain (ClosedBall n) n, IsFundamentalCycle (orientation n) z :=
  ⟨ballChain n, isFundamentalCycle_ballChain n⟩

end ClosedBall

end Manifold
