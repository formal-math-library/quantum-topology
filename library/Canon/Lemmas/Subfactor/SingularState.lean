import Canon.Lemmas.Subfactor.ScalarExpectation
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# A state that is not normal

For an orthonormal sequence `e` in a Hilbert space, the limit of the diagonal coefficients
`⟪e n, x (e n)⟫` along a free ultrafilter on `ℕ` is a state on the bounded operators
(`Subfactor.diagonalLimit`).  It vanishes on each of the finite-rank projections
`∑ k < n, |e k⟩⟨e k|` (`Subfactor.partialProj`) and takes the value `1` at their least upper
bound: it is the standard example of a state that is not normal.

## Main results

* `Subfactor.diagonalLimit_add`, `diagonalLimit_smul`, `diagonalLimit_nonneg`,
  `diagonalLimit_one`: the diagonal limit is a state.
* `Subfactor.exists_isLUB_partialProj_diagonalLimit`: the projections `partialProj e n` increase
  to an operator `T` with `diagonalLimit e T = 1`, while `diagonalLimit e (partialProj e n) = 0`.
-/

open Filter Topology

open scoped ComplexOrder InnerProductSpace

namespace Subfactor

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The limit of the diagonal coefficients `⟪e n, x (e n)⟫` of a bounded operator `x` along the
free ultrafilter `Filter.hyperfilter ℕ`. -/
noncomputable def diagonalLimit (e : ℕ → H) (x : H →L[ℂ] H) : ℂ :=
  limUnder (hyperfilter ℕ : Filter ℕ) fun n => ⟪e n, x (e n)⟫_ℂ

/-- The diagonal limit is the limit of the diagonal coefficients along the ultrafilter as soon as
these converge. -/
theorem diagonalLimit_eq_of_tendsto {e : ℕ → H} {x : H →L[ℂ] H} {c : ℂ}
    (h : Tendsto (fun n => ⟪e n, x (e n)⟫_ℂ) (hyperfilter ℕ : Filter ℕ) (𝓝 c)) :
    diagonalLimit e x = c :=
  h.limUnder_eq

/-- Along a sequence of vectors of norm at most one, the diagonal coefficients of a bounded
operator converge along the ultrafilter, to the diagonal limit. -/
theorem tendsto_diagonalLimit {e : ℕ → H} (he : ∀ n, ‖e n‖ ≤ 1) (x : H →L[ℂ] H) :
    Tendsto (fun n => ⟪e n, x (e n)⟫_ℂ) (hyperfilter ℕ : Filter ℕ) (𝓝 (diagonalLimit e x)) := by
  have hb : ∀ n, ⟪e n, x (e n)⟫_ℂ ∈ Metric.closedBall (0 : ℂ) ‖x‖ := fun n => by
    rw [mem_closedBall_zero_iff]
    calc ‖⟪e n, x (e n)⟫_ℂ‖ ≤ ‖e n‖ * ‖x (e n)‖ := norm_inner_le_norm _ _
      _ ≤ 1 * (‖x‖ * 1) :=
          mul_le_mul (he n) ((x.le_opNorm _).trans (by gcongr; exact he n)) (norm_nonneg _)
            zero_le_one
      _ = ‖x‖ := by ring
  obtain ⟨c, -, hc⟩ := (isCompact_closedBall (0 : ℂ) ‖x‖).ultrafilter_le_nhds
    ((hyperfilter ℕ).map fun n => ⟪e n, x (e n)⟫_ℂ)
    (by
      rw [le_principal_iff, Ultrafilter.mem_coe, Ultrafilter.mem_map]
      exact Filter.univ_mem' hb)
  have h : Tendsto (fun n => ⟪e n, x (e n)⟫_ℂ) (hyperfilter ℕ : Filter ℕ) (𝓝 c) := hc
  rwa [diagonalLimit_eq_of_tendsto h]

/-- If the diagonal coefficients of `x` are eventually equal to `c`, the diagonal limit is `c`. -/
theorem diagonalLimit_eq_of_eventually {e : ℕ → H} {x : H →L[ℂ] H} {c : ℂ}
    (h : ∀ᶠ n in atTop, ⟪e n, x (e n)⟫_ℂ = c) : diagonalLimit e x = c :=
  diagonalLimit_eq_of_tendsto
    (tendsto_const_nhds.congr' (Nat.hyperfilter_le_atTop (h.mono fun _ hn => hn.symm)))

/-- The diagonal limit is additive. -/
theorem diagonalLimit_add {e : ℕ → H} (he : ∀ n, ‖e n‖ ≤ 1) (x y : H →L[ℂ] H) :
    diagonalLimit e (x + y) = diagonalLimit e x + diagonalLimit e y :=
  diagonalLimit_eq_of_tendsto
    (((tendsto_diagonalLimit he x).add (tendsto_diagonalLimit he y)).congr fun n => by
      simp [inner_add_right])

/-- The diagonal limit is homogeneous. -/
theorem diagonalLimit_smul {e : ℕ → H} (he : ∀ n, ‖e n‖ ≤ 1) (c : ℂ) (x : H →L[ℂ] H) :
    diagonalLimit e (c • x) = c * diagonalLimit e x :=
  diagonalLimit_eq_of_tendsto
    (((tendsto_diagonalLimit he x).const_mul c).congr fun n => by simp [inner_smul_right])

/-- The diagonal limit is positive. -/
theorem diagonalLimit_nonneg {e : ℕ → H} (he : ∀ n, ‖e n‖ ≤ 1) {x : H →L[ℂ] H} (hx : 0 ≤ x) :
    0 ≤ diagonalLimit e x :=
  ge_of_tendsto' (tendsto_diagonalLimit he x) fun n =>
    ((ContinuousLinearMap.nonneg_iff_isPositive _).mp hx).inner_nonneg_right (e n)

/-- The diagonal limit along a sequence of unit vectors takes the value `1` at the identity. -/
theorem diagonalLimit_one {e : ℕ → H} (he : ∀ n, ‖e n‖ = 1) : diagonalLimit e 1 = 1 :=
  diagonalLimit_eq_of_eventually (Eventually.of_forall fun n => by
    simp [inner_self_eq_norm_sq_to_K, he])

/-- The finite-rank operator `∑ k < n, |e k⟩⟨e k|`; for an orthonormal sequence `e` it is the
orthogonal projection onto the span of `e 0, …, e (n - 1)`. -/
noncomputable def partialProj (e : ℕ → H) (n : ℕ) : H →L[ℂ] H :=
  ∑ k ∈ Finset.range n, InnerProductSpace.rankOne ℂ (e k) (e k)

/-- The diagonal coefficients of `partialProj e n` along an orthonormal sequence. -/
theorem inner_partialProj_apply {e : ℕ → H} (he : Orthonormal ℂ e) (n m : ℕ) :
    ⟪e m, partialProj e n (e m)⟫_ℂ = if m < n then 1 else 0 := by
  simp only [partialProj, FunLike.coe_sum, Finset.sum_apply,
    InnerProductSpace.rankOne_apply, inner_sum, inner_smul_right, orthonormal_iff_ite.mp he]
  simp

variable [CompleteSpace H]

/-- The operators `partialProj e n` increase with `n`. -/
theorem partialProj_monotone (e : ℕ → H) : Monotone (partialProj e) :=
  monotone_nat_of_le_succ fun n => by
    rw [partialProj, partialProj, Finset.sum_range_succ, le_add_iff_nonneg_right]
    exact (ContinuousLinearMap.nonneg_iff_isPositive _).mpr
      (InnerProductSpace.isPositive_rankOne_self _)

/-- For an orthonormal sequence, `partialProj e n` is self-adjoint. -/
theorem star_partialProj (e : ℕ → H) (n : ℕ) : star (partialProj e n) = partialProj e n := by
  simp [partialProj, ContinuousLinearMap.star_eq_adjoint]

omit [CompleteSpace H] in
/-- For an orthonormal sequence, `partialProj e n` is idempotent. -/
theorem partialProj_mul_self {e : ℕ → H} (he : Orthonormal ℂ e) (n : ℕ) :
    partialProj e n * partialProj e n = partialProj e n := by
  simp only [partialProj, Finset.sum_mul_sum, ContinuousLinearMap.mul_def,
    InnerProductSpace.rankOne_comp_rankOne, orthonormal_iff_ite.mp he, ite_smul, one_smul,
    zero_smul, Finset.sum_ite_eq, Finset.mem_range]
  exact Finset.sum_congr rfl fun k hk => by rw [if_pos (Finset.mem_range.mp hk)]

/-- For an orthonormal sequence, `partialProj e n` is at most the identity. -/
theorem partialProj_le_one {e : ℕ → H} (he : Orthonormal ℂ e) (n : ℕ) : partialProj e n ≤ 1 := by
  rw [← sub_nonneg]
  have h : star (1 - partialProj e n) * (1 - partialProj e n) = 1 - partialProj e n := by
    rw [star_sub, star_one, star_partialProj, sub_mul, mul_sub, mul_sub, one_mul, mul_one,
      one_mul, partialProj_mul_self he, sub_self, sub_zero]
  rw [← h]
  exact star_mul_self_nonneg _

/-- **A state that is not normal.** Along an orthonormal sequence `e` the projections
`partialProj e n` form an increasing sequence with a least upper bound `T` among the bounded
operators; the diagonal limit vanishes on every `partialProj e n` and takes the value `1`
at `T`. -/
theorem exists_isLUB_partialProj_diagonalLimit {e : ℕ → H} (he : Orthonormal ℂ e) :
    ∃ T : H →L[ℂ] H, IsLUB (Set.range (partialProj e)) T ∧
      (∀ n, diagonalLimit e (partialProj e n) = 0) ∧ diagonalLimit e T = 1 := by
  obtain ⟨T, hT, -⟩ := VonNeumannAlgebra.exists_isLUB_and_tendsto_apply
    (Set.range_nonempty (partialProj e)) (partialProj_monotone e).directed_le.directedOn_range
    ⟨1, by rintro _ ⟨n, rfl⟩; exact partialProj_le_one he n⟩
  refine ⟨T, hT, fun n => ?_, ?_⟩
  · refine diagonalLimit_eq_of_eventually ?_
    filter_upwards [eventually_ge_atTop n] with m hm
    rw [inner_partialProj_apply he, if_neg (not_lt.mpr hm)]
  · refine diagonalLimit_eq_of_eventually (Eventually.of_forall fun m => ?_)
    have h1 : partialProj e (m + 1) ≤ T := hT.1 ⟨m + 1, rfl⟩
    have h2 : T ≤ 1 := hT.2 (by rintro _ ⟨n, rfl⟩; exact partialProj_le_one he n)
    have h3 := ((ContinuousLinearMap.nonneg_iff_isPositive _).mp
      (sub_nonneg.mpr h1)).inner_nonneg_right (e m)
    have h4 := ((ContinuousLinearMap.nonneg_iff_isPositive _).mp
      (sub_nonneg.mpr h2)).inner_nonneg_right (e m)
    rw [FunLike.coe_sub, Pi.sub_apply, inner_sub_right, sub_nonneg,
      inner_partialProj_apply he, if_pos (Nat.lt_succ_self m)] at h3
    rw [FunLike.coe_sub, Pi.sub_apply, inner_sub_right, sub_nonneg,
      one_apply_eq_self, inner_self_eq_norm_sq_to_K, he.1 m] at h4
    exact le_antisymm (by simpa using h4) h3

end Subfactor
