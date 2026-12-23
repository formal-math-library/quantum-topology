/-
The weak Hodge lemma: signs of middle pairings without regularity.
-/
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Operator.LinearIsometry

/-!
# The weak Hodge lemma

The forms of middle degree `m` form a Hilbert space `H` and those of degree `m + 2` a space `H'`;
`D`, `D'` are the exact forms and `D₂` the coexact ones.  A vector orthogonal to `D` and `D₂` is
weakly harmonic.  If a Lefschetz map `L` and an isometry `J` preserve weak harmonicity and the
pairing of a primitive vector `h` is `s ⟪J h, h⟫`, then a weakly closed `y` that `J` fixes and
that `L` maps to the closure of the exact forms has `0 ≤ s P(y, y)`: the harmonic part `h` of `y`
is primitive, and `⟪J h, h⟫ = ⟪J h, y⟫ = ‖h‖²` as `J` is an isometry fixing `y`.  Weak
harmonicity passes through `L` and `J` by approximation with smooth forms whose differential and
codifferential tend to zero.

## Main results

* `HodgeRiemann.exists_weakHarmonic`: the harmonic part of a weakly closed vector.
* `HodgeRiemann.mul_pairing_nonneg_of_weakHarmonic`: the sign of the pairing.
* `HodgeRiemann.mem_orthogonal_range_of_tendsto`: orthogonality to exact forms in the limit.
* `HodgeRiemann.weakHarmonic_transfer`: weak harmonicity through `L` and `J`.
-/

open Filter Topology
open scoped InnerProductSpace

namespace HodgeRiemann

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H']

/-- A vector orthogonal to `D₂` is the sum of a vector of the closure of `D` and a vector
orthogonal to `D` and `D₂`, if `D` is orthogonal to `D₂`. -/
theorem exists_weakHarmonic [CompleteSpace H] {D D₂ : Submodule ℝ H} (hD : D ≤ D₂ᗮ) {y : H}
    (hy : y ∈ D₂ᗮ) : ∃ h, h ∈ Dᗮ ∧ h ∈ D₂ᗮ ∧ y - h ∈ D.topologicalClosure := by
  have : CompleteSpace D.topologicalClosure :=
    D.isClosed_topologicalClosure.completeSpace_coe
  obtain ⟨e, he, h, hh, rfl⟩ := D.topologicalClosure.exists_add_mem_mem_orthogonal y
  refine ⟨h, Submodule.orthogonal_le D.le_topologicalClosure hh, ?_, by simpa using he⟩
  have he₂ : e ∈ D₂ᗮ :=
    D.topologicalClosure_minimal hD D₂.isClosed_orthogonal he
  simpa using sub_mem hy he₂

/-- The sign of the pairing of a closed vector that a Lefschetz map sends to exact vectors. -/
theorem mul_pairing_nonneg_of_weakHarmonic [CompleteSpace H] {D D₂ : Submodule ℝ H}
    {D' : Submodule ℝ H'} {L : H →L[ℝ] H'} {J : H →ₗᵢ[ℝ] H} {P : H →L[ℝ] H →L[ℝ] ℝ} {s : ℝ}
    (hD : D ≤ D₂ᗮ) (hLD : ∀ e ∈ D, L e ∈ D'.topologicalClosure)
    (hL : ∀ h ∈ Dᗮ, h ∈ D₂ᗮ → L h ∈ D'ᗮ) (hJ : ∀ h ∈ Dᗮ, h ∈ D₂ᗮ → J h ∈ Dᗮ)
    (hPD : ∀ e ∈ D, ∀ z ∈ D₂ᗮ, P e z = 0 ∧ P z e = 0)
    (hprim : ∀ h, L h = 0 → P h h = s * ⟪J h, h⟫_ℝ)
    {y : H} (hy : y ∈ D₂ᗮ) (hJy : J y = y) (hLy : L y ∈ D'.topologicalClosure) :
    0 ≤ s * P y y := by
  obtain ⟨h, hhD, hhD₂, hsub⟩ := exists_weakHarmonic hD hy
  have hL' : ∀ e ∈ D.topologicalClosure, L e ∈ D'.topologicalClosure :=
    D.topologicalClosure_minimal (t := D'.topologicalClosure.comap L.toLinearMap)
      (fun e he => hLD e he) (D'.isClosed_topologicalClosure.preimage L.continuous)
  have hPcl : ∀ e ∈ D.topologicalClosure, ∀ z ∈ D₂ᗮ, P e z = 0 ∧ P z e = 0 := fun e he z hz =>
    ⟨D.topologicalClosure_minimal (t := (P.flip z).toLinearMap.ker)
        (fun x hx => (hPD x hx z hz).1) (P.flip z).isClosed_ker he,
      D.topologicalClosure_minimal (t := (P z).toLinearMap.ker)
        (fun x hx => (hPD x hx z hz).2) (P z).isClosed_ker he⟩
  have hLh : L h = 0 := by
    have h₁ : L h ∈ D'.topologicalClosure := by
      simpa using sub_mem hLy (hL' _ hsub)
    have h₂ : L h ∈ D'.topologicalClosureᗮ := by
      rw [Submodule.orthogonal_closure]
      exact hL h hhD hhD₂
    exact inner_self_eq_zero.1 (h₂ _ h₁)
  have hJh : ∀ e ∈ D.topologicalClosure, ⟪J h, e⟫_ℝ = 0 := fun e he => by
    rw [real_inner_comm]
    have h₂ : J h ∈ D.topologicalClosureᗮ := by
      rw [Submodule.orthogonal_closure]
      exact hJ h hhD hhD₂
    exact h₂ e he
  have hinner : ⟪J h, h⟫_ℝ = ‖h‖ ^ 2 := by
    have h₁ : ⟪J h, h⟫_ℝ = ⟪J h, y⟫_ℝ := by
      rw [eq_comm, ← sub_eq_zero, ← inner_sub_right]
      exact hJh _ hsub
    have h₂ : ⟪h, y - h⟫_ℝ = 0 := by
      rw [real_inner_comm]
      have : h ∈ D.topologicalClosureᗮ := by rwa [Submodule.orthogonal_closure]
      exact this _ hsub
    rw [inner_sub_right, real_inner_self_eq_norm_sq, sub_eq_zero] at h₂
    rw [h₁]
    calc ⟪J h, y⟫_ℝ = ⟪J h, J y⟫_ℝ := by rw [hJy]
      _ = ⟪h, y⟫_ℝ := J.inner_map_map h y
      _ = ‖h‖ ^ 2 := h₂
  have hPy : P y y = P h h := by
    have h₁ := (hPcl _ hsub y hy).1
    have h₂ := (hPcl _ hsub h hhD₂).2
    rw [map_sub, sub_apply, sub_eq_zero] at h₁
    rw [map_sub, sub_eq_zero] at h₂
    rw [h₁, h₂]
  rw [hPy, hprim h hLh, hinner, ← mul_assoc]
  exact mul_nonneg (mul_self_nonneg s) (sq_nonneg _)

variable {E₀ E H₀ : Type*} [AddCommGroup E₀] [Module ℝ E₀] [AddCommGroup E] [Module ℝ E]
  [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀]

/-- A limit of vectors with codifferentials tending to zero is orthogonal to the exact vectors. -/
theorem mem_orthogonal_range_of_tendsto {d : E₀ →ₗ[ℝ] H} {ι₀ : E₀ →ₗ[ℝ] H₀} {ι : E →ₗ[ℝ] H}
    {δ : E →ₗ[ℝ] H₀} (hadj : ∀ a x, ⟪d a, ι x⟫_ℝ = ⟪ι₀ a, δ x⟫_ℝ) {x : ℕ → E} {h : H}
    (hx : Tendsto (fun n => ι (x n)) atTop (𝓝 h))
    (hδ : Tendsto (fun n => δ (x n)) atTop (𝓝 0)) :
    h ∈ (LinearMap.range d)ᗮ := by
  rintro _ ⟨a, rfl⟩
  refine tendsto_nhds_unique ((tendsto_const_nhds (x := d a)).inner hx) ?_
  simp only [hadj]
  simpa using (tendsto_const_nhds (x := ι₀ a)).inner hδ

variable {E₁ E' H₁ H₂ : Type*} [AddCommGroup E₁] [Module ℝ E₁] [AddCommGroup E'] [Module ℝ E']
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- Weak harmonicity passes through the Lefschetz map and the isometry: the codifferential of
`L x` is `L` of that of `x` plus the twisted differential of `x`, and the twisted differential and
codifferential are bounded by the untwisted ones. -/
theorem weakHarmonic_transfer {d₀ : E₀ →ₗ[ℝ] H} {ι₀ : E₀ →ₗ[ℝ] H₀} {d₁ : E₁ →ₗ[ℝ] H'}
    {ι₁ : E₁ →ₗ[ℝ] H₂} {ι : E →ₗ[ℝ] H} {ι' : E' →ₗ[ℝ] H'} {δ : E →ₗ[ℝ] H₀}
    {δ' : E' →ₗ[ℝ] H₂} {d : E →ₗ[ℝ] H₁} {JE : E →ₗ[ℝ] E} {LE : E →ₗ[ℝ] E'}
    {J : H →L[ℝ] H} {L : H →L[ℝ] H'} {L₀ : H₀ →L[ℝ] H₂} {J₁ : H₁ →L[ℝ] H₂}
    (hadj : ∀ a x, ⟪d₀ a, ι x⟫_ℝ = ⟪ι₀ a, δ x⟫_ℝ)
    (hadj' : ∀ a z, ⟪d₁ a, ι' z⟫_ℝ = ⟪ι₁ a, δ' z⟫_ℝ)
    (hιL : ∀ x, ι' (LE x) = L (ι x)) (hιJ : ∀ x, ι (JE x) = J (ι x))
    (hKID : ∀ x, δ' (LE x) = L₀ (δ x) + J₁ (d (JE x)))
    (hnorm : ∀ x, ‖d (JE x)‖ ^ 2 + ‖δ (JE x)‖ ^ 2 = ‖d x‖ ^ 2 + ‖δ x‖ ^ 2)
    {x : ℕ → E} {h : H} (hx : Tendsto (fun n => ι (x n)) atTop (𝓝 h))
    (hd : Tendsto (fun n => d (x n)) atTop (𝓝 0)) (hδ : Tendsto (fun n => δ (x n)) atTop (𝓝 0)) :
    L h ∈ (LinearMap.range d₁)ᗮ ∧ J h ∈ (LinearMap.range d₀)ᗮ := by
  have hsum : Tendsto (fun n => ‖d (x n)‖ + ‖δ (x n)‖) atTop (𝓝 0) := by
    simpa using hd.norm.add hδ.norm
  have hle : ∀ y, ‖d (JE y)‖ ≤ ‖d y‖ + ‖δ y‖ ∧ ‖δ (JE y)‖ ≤ ‖d y‖ + ‖δ y‖ := fun y => by
    have := hnorm y
    have := norm_nonneg (d y)
    have := norm_nonneg (δ y)
    constructor <;> nlinarith [norm_nonneg (d (JE y)), norm_nonneg (δ (JE y))]
  have hdJ : Tendsto (fun n => d (JE (x n))) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => (hle (x n)).1) hsum
  have hδJ : Tendsto (fun n => δ (JE (x n))) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => (hle (x n)).2) hsum
  refine ⟨mem_orthogonal_range_of_tendsto (x := fun n => LE (x n)) hadj' ?_ ?_,
    mem_orthogonal_range_of_tendsto (x := fun n => JE (x n)) hadj ?_ hδJ⟩
  · simp only [hιL]
    exact (L.continuous.tendsto h).comp hx
  · simp only [hKID]
    simpa using ((L₀.continuous.tendsto 0).comp hδ).add ((J₁.continuous.tendsto 0).comp hdJ)
  · simp only [hιJ]
    exact (J.continuous.tendsto h).comp hx

end HodgeRiemann
