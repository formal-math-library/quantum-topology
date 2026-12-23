import Canon.Lemmas.VonNeumann.Centre
import Canon.Lemmas.VonNeumann.Functional
import Canon.Lemmas.VonNeumann.Trace
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# A faithful tracial state on the diagonal operators that is not weakly continuous

On the algebra of diagonal operators of `ℓ²(ℕ)` the limit of the diagonal entries along a free
ultrafilter is a state that vanishes on every coordinate projection. Its average with the
faithful state `DiagonalOperators.geomState` is a strictly positive normalised linear functional
(`DiagonalOperators.mixedState`) on a commutative algebra whose values on the coordinate
projections add up to `1 / 2` and not to `1`. It separates the notion of tracial state from the
same notion without the continuity clause.

## Main statements

* `DiagonalOperators.tendsto_diagLim`: the diagonal entries converge along the ultrafilter.
* `DiagonalOperators.mixedState_pos`: the functional is strictly positive.
* `DiagonalOperators.hasSum_mixedState_coordProj`: its values on the coordinate projections add
  up to `1 / 2`.
-/

open scoped InnerProductSpace ComplexOrder Topology

open Filter

namespace DiagonalOperators

/-- The `n`-th diagonal entry `⟪e_n, x e_n⟫` of a bounded operator `x` on `ℓ²(ℕ)`. -/
noncomputable def diagEntry (x : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2) (n : ℕ) :
    ℂ :=
  ⟪(lp.single 2 n (1 : ℂ) : lp (fun _ : ℕ => ℂ) 2), x (lp.single 2 n (1 : ℂ))⟫_ℂ

/-- The diagonal entries of a bounded operator are bounded by its norm. -/
theorem norm_diagEntry_le (x : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2) (n : ℕ) :
    ‖diagEntry x n‖ ≤ ‖x‖ := by
  have h1 := norm_inner_le_norm (𝕜 := ℂ) (lp.single 2 n (1 : ℂ) : lp (fun _ : ℕ => ℂ) 2)
    (x (lp.single 2 n (1 : ℂ)))
  have h2 := x.le_opNorm (lp.single 2 n (1 : ℂ))
  rw [norm_single_one, mul_one] at h2
  rw [norm_single_one, one_mul] at h1
  exact h1.trans h2

/-- The limit of the diagonal entries of a bounded operator on `ℓ²(ℕ)` along a free ultrafilter
on `ℕ`. -/
noncomputable def diagLim (x : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2) : ℂ :=
  limUnder (hyperfilter ℕ : Filter ℕ) (diagEntry x)

/-- The diagonal entries of a bounded operator converge along the ultrafilter: they lie in a
compact ball. -/
theorem tendsto_diagLim (x : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2) :
    Tendsto (diagEntry x) (hyperfilter ℕ : Filter ℕ) (𝓝 (diagLim x)) := by
  refine tendsto_nhds_limUnder ?_
  have hb : ∀ n, diagEntry x n ∈ Metric.closedBall (0 : ℂ) ‖x‖ := fun n =>
    mem_closedBall_zero_iff.mpr (norm_diagEntry_le x n)
  obtain ⟨L, -, hL⟩ := (isCompact_closedBall (0 : ℂ) ‖x‖).ultrafilter_le_nhds
    ((hyperfilter ℕ).map (diagEntry x)) (by
      rw [le_principal_iff, Ultrafilter.mem_coe, Ultrafilter.mem_map]
      exact Filter.univ_mem' hb)
  exact ⟨L, hL⟩

/-- The limit of the diagonal entries is additive. -/
theorem diagLim_add (x y : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2) :
    diagLim (x + y) = diagLim x + diagLim y := by
  refine tendsto_nhds_unique (tendsto_diagLim (x + y)) ?_
  refine ((tendsto_diagLim x).add (tendsto_diagLim y)).congr fun n => ?_
  simp only [diagEntry, add_apply, inner_add_right]

/-- The limit of the diagonal entries is homogeneous. -/
theorem diagLim_smul (c : ℂ) (x : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2) :
    diagLim (c • x) = c * diagLim x := by
  refine tendsto_nhds_unique (tendsto_diagLim (c • x)) ?_
  refine ((tendsto_diagLim x).const_mul c).congr fun n => ?_
  simp only [diagEntry, smul_apply, inner_smul_right]

/-- The limit of the diagonal entries of the identity is `1`. -/
theorem diagLim_one : diagLim (1 : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2) = 1 := by
  refine tendsto_nhds_unique (tendsto_diagLim 1) ?_
  refine tendsto_const_nhds.congr fun n => ?_
  simp only [diagEntry]
  rw [one_apply_eq_self, inner_self_eq_norm_sq_to_K, norm_single_one]
  simp

/-- The limit of the diagonal entries of a coordinate projection is `0`. -/
theorem diagLim_coordProj (k : ℕ) : diagLim (coordProj ℕ k) = 0 := by
  refine tendsto_nhds_unique (tendsto_diagLim (coordProj ℕ k)) ?_
  refine tendsto_const_nhds.congr' ?_
  have hmem : {n : ℕ | n ≠ k} ∈ (hyperfilter ℕ : Filter ℕ) := by
    apply mem_hyperfilter_of_finite_compl
    have h : {n : ℕ | n ≠ k}ᶜ = {k} := by
      ext n
      simp
    rw [h]
    exact Set.finite_singleton k
  filter_upwards [hmem] with n hn
  simp only [diagEntry]
  rw [inner_single_coordProj, if_neg hn]

/-- The limit of the diagonal entries of `star b * b` is nonnegative. -/
theorem diagLim_star_mul_self_nonneg
    (b : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2) : 0 ≤ diagLim (star b * b) := by
  refine ge_of_tendsto' (tendsto_diagLim (star b * b)) fun n => ?_
  simp only [diagEntry]
  rw [inner_single_star_mul_self]
  exact Complex.zero_le_real.mpr (by positivity)

/-- The state `geomState` is a trace on the diagonal operators in the sense of
`VonNeumannAlgebra.IsTrace`. -/
theorem isTrace_geomState : (diagonal ℕ).IsTrace geomState :=
  ⟨⟨geomVec, summable_norm_sq_geomVec, fun _ _ => rfl⟩, geomState_one,
    fun x hx y hy => by rw [mul_comm_of_mem_diagonal hx hy],
    fun _ _ h0 => eq_zero_of_geomState_star_mul_self h0⟩

/-- The average of the faithful state `geomState` and of the limit of the diagonal entries along
a free ultrafilter, as a linear functional on the diagonal operators of `ℓ²(ℕ)`. -/
noncomputable def mixedState : (diagonal ℕ).toStarSubalgebra →ₗ[ℂ] ℂ where
  toFun x := (1 / 2 : ℂ) * geomState x + (1 / 2 : ℂ) * diagLim x
  map_add' x y := by
    change (1 / 2 : ℂ) * geomState (x.1 + y.1) + (1 / 2 : ℂ) * diagLim (x.1 + y.1) = _
    rw [isTrace_geomState.map_add x.2 y.2, diagLim_add]
    ring
  map_smul' c x := by
    change (1 / 2 : ℂ) * geomState (c • x.1) + (1 / 2 : ℂ) * diagLim (c • x.1) = _
    rw [isTrace_geomState.map_smul c x.2, diagLim_smul, RingHom.id_apply, smul_eq_mul]
    ring

/-- The functional `mixedState` sends `x` to the average of `geomState x` and `diagLim x`. -/
theorem mixedState_apply (x : (diagonal ℕ).toStarSubalgebra) :
    mixedState x = (1 / 2 : ℂ) * geomState x + (1 / 2 : ℂ) * diagLim x := rfl

/-- The functional `mixedState` takes the value `1` at the identity. -/
theorem mixedState_one : mixedState 1 = 1 := by
  rw [mixedState_apply]
  change (1 / 2 : ℂ) * geomState 1 + (1 / 2 : ℂ) * diagLim 1 = 1
  rw [geomState_one, diagLim_one]
  norm_num

/-- The functional `mixedState` is strictly positive on the nonzero positive diagonal
operators. -/
theorem mixedState_pos (a : (diagonal ℕ).toStarSubalgebra)
    (ha : 0 < (a : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2)) : 0 < mixedState a := by
  obtain ⟨b, hbM, hb0, hab⟩ :=
    VonNeumannAlgebra.exists_eq_star_mul_self_of_pos (diagonal ℕ) a.2 ha
  rw [mixedState_apply, hab]
  have h1 : 0 ≤ geomState (star b * b) := isTrace_geomState.star_mul_self_nonneg hbM
  have h2 : geomState (star b * b) ≠ 0 := fun h => hb0 (eq_zero_of_geomState_star_mul_self h)
  have h3 : 0 < geomState (star b * b) := lt_of_le_of_ne h1 h2.symm
  have h4 : 0 ≤ diagLim (star b * b) := diagLim_star_mul_self_nonneg b
  have h5 : (0 : ℂ) < 1 / 2 := by norm_num
  exact add_pos_of_pos_of_nonneg (mul_pos h5 h3) (mul_nonneg h5.le h4)

/-- The functional `mixedState` vanishes on commutators: the diagonal operators commute. -/
theorem mixedState_commutator (a b : (diagonal ℕ).toStarSubalgebra) :
    mixedState (a * b - b * a) = 0 := by
  have hab : a * b - b * a = 0 := by
    apply Subtype.ext
    change a.1 * b.1 - b.1 * a.1 = 0
    rw [mul_comm_of_mem_diagonal a.2 b.2, sub_self]
  rw [hab, map_zero]

/-- The value of `mixedState` on a coordinate projection. -/
theorem mixedState_coordProj (k : ℕ) :
    mixedState ⟨coordProj ℕ k, coordProj_mem_diagonal k⟩ = 8 / 25 * (9 / 25 : ℂ) ^ k := by
  rw [mixedState_apply]
  change (1 / 2 : ℂ) * geomState (coordProj ℕ k) + (1 / 2 : ℂ) * diagLim (coordProj ℕ k) = _
  rw [diagLim_coordProj, mul_zero, add_zero]
  have h : geomState (coordProj ℕ k) = 16 / 25 * (9 / 25 : ℂ) ^ k := by
    unfold geomState
    rw [tsum_eq_single k]
    · rw [inner_geomVec, inner_single_coordProj, if_pos rfl, mul_one]
    · intro n hn
      rw [inner_geomVec, inner_single_coordProj, if_neg hn, mul_zero]
  rw [h]
  ring

/-- The values of `mixedState` on the coordinate projections add up to `1 / 2`. -/
theorem hasSum_mixedState_coordProj :
    HasSum (fun k : ℕ => mixedState ⟨coordProj ℕ k, coordProj_mem_diagonal k⟩) (1 / 2) := by
  simp only [mixedState_coordProj]
  have hlt : ‖(9 / 25 : ℂ)‖ < 1 := by
    rw [show (9 / 25 : ℂ) = ((9 / 25 : ℝ) : ℂ) by norm_num, Complex.norm_real]
    norm_num
  have h := (hasSum_geometric_of_norm_lt_one hlt).mul_left (8 / 25 : ℂ)
  have h2 : (8 / 25 : ℂ) * (1 - 9 / 25)⁻¹ = 1 / 2 := by norm_num
  rw [h2] at h
  exact h

end DiagonalOperators
