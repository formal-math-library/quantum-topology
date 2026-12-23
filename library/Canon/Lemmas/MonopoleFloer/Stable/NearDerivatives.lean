/-
The derivatives of a family of tame perturbations at convergent pairs.
-/
import Canon.Lemmas.MonopoleFloer.Reducible.SimpleSpectrum
import Canon.Lemmas.MonopoleFloer.TameMultiple
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.SlabField
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.NearPair
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.LineNorm

/-!
# Derivatives of perturbations at convergent pairs

The derivatives of tame perturbations are bounded operators in square mean and depend continuously
on the pair.  In a family that depends linearly on a parameter in a Banach space the bounds are
uniform, so that small parameters change the derivatives little.

## Main results

* `FurtherProofs.MonopoleKnot.fieldNorm_fieldDerivative_le_of_gaugeField`: bounds for the
  derivatives are gauge invariant.
* `FurtherProofs.MonopoleKnot.TameFamily.eventually_fieldNorm_fieldDerivative_le`: the derivatives
  of small perturbations at convergent pairs are small.
* `FurtherProofs.MonopoleKnot.TameFamily.eventually_fieldNorm_fieldDerivative_sub_le`: the
  derivatives of perturbations that converge tend to that of the limit.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory MonopoleFloer Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}

/-- The derivative of a tame perturbation is bounded in square mean, uniformly near a pair. -/
theorem exists_forall_fieldDerivative_le (hq : IsTame he u q)
    {w : MonopoleFloer.Field Y} (hw : IsSmoothField w) :
    ∃ r > 0, ∃ C : ℝ, ∀ x, IsSmoothField x → fieldNorm e 2 (x - w) ≤ r → ∀ v, IsSmoothField v →
      fieldNorm e 0 (fieldDerivative q ![v] x) ≤ C * fieldNorm e 0 v := by
  obtain ⟨r, hr, C, hC⟩ := exists_le_of_extendsContinuously he hq.smooth
    (hq.derivative_sobolev 2 le_rfl 0 (Nat.zero_le _) 0) hw
  refine ⟨r, hr, C, fun x hx hxw v hv => ?_⟩
  have h1 := hC x hx hxw ![v] fun i => by
    fin_cases i
    exact hv
  rw [Fin.prod_univ_one] at h1
  exact h1.trans_eq (congrArg (C * ·) (pathNormNat_const 0 _))

/-- The derivative of a tame perturbation depends continuously on the pair, in square mean. -/
theorem exists_forall_fieldNorm_fieldDerivative_sub_le (hq : IsTame he u q)
    {w : MonopoleFloer.Field Y} (hw : IsSmoothField w) {η : ℝ} (hη : 0 < η) :
    ∃ r > 0, ∀ x, IsSmoothField x → fieldNorm e 2 (x - w) ≤ r → ∀ v, IsSmoothField v →
      fieldNorm e 0 (fieldDerivative q ![v] x - fieldDerivative q ![v] w) ≤
        η * fieldNorm e 0 v := by
  obtain ⟨r, hr, h⟩ := exists_near_of_extendsContinuously he
    (hq.derivative_sobolev 2 le_rfl 0 (Nat.zero_le _) 0) hw hη
  refine ⟨r, hr, fun x hx hxw v hv => ?_⟩
  have h1 := h x hx hxw ![v] fun i => by
    fin_cases i
    exact hv
  rw [Fin.prod_univ_one, pathNormNat_const] at h1
  exact h1.trans_eq (congrArg (η * ·) (pathNormNat_const 0 _))

/-- Bounds for the derivative of a tame perturbation in square mean are gauge invariant. -/
theorem fieldNorm_fieldDerivative_le_of_gaugeField (hq : IsTame he u q)
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) {g : Y → ℂ}
    (hg : g ∈ gaugeGroup Y) {x : MonopoleFloer.Field Y} (hx : IsSmoothField x) {c : ℝ}
    (h : ∀ v, IsSmoothField v →
      fieldNorm e 0 (fieldDerivative q ![v] (gaugeField he u g x)) ≤ c * fieldNorm e 0 v)
    {v : MonopoleFloer.Field Y} (hv : IsSmoothField v) :
    fieldNorm e 0 (fieldDerivative q ![v] x) ≤ c * fieldNorm e 0 v := by
  have hn := SeibergWitten.contMDiff_direction he u hu hu0
  have hs : IsSmoothMap q := hq.smooth
  have hv' := isSmoothField_turnField hn hg hv
  have h1 := hs.hasDerivAt_line hx hv
  have h2 := hs.hasDerivAt_line (isSmoothField_gaugeField hn hg hx) hv'
  have h3 (s : ℝ) : q (gaugeField he u g x + s • turnField he u g v) =
      turnField he u g (q (x + s • v)) := by
    rw [← gaugeField_add_smul]
    exact apply_gaugeField_of_isTame hq hu0 hn hg (isSmoothField_add_smul hx hv s)
  simp only [h3] at h2
  have h4 : fieldDerivative q ![turnField he u g v] (gaugeField he u g x) =
      turnField he u g (fieldDerivative q ![v] x) := by
    refine Prod.ext (funext fun y => (h2 y).1.unique (h1 y).1) (funext fun y => (h2 y).2.unique ?_)
    simp only [turnField, spinorSMul_eq_mul_gaugeQuaternion]
    exact (h1 y).2.mul_const _
  have h5 := h _ hv'
  rwa [h4, fieldNorm_zero_turnField hu0 hg, fieldNorm_zero_turnField hu0 hg] at h5

namespace TameFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  (Q : TameFamily he u E) {x : ℕ → MonopoleFloer.Field Y} {w : MonopoleFloer.Field Y}
  (hx : ∀ n, IsSmoothField (x n)) (hw : IsSmoothField w)
  (h : Tendsto (fun n => fieldNorm e 2 (x n - w)) atTop (𝓝 0))

include hx hw h

/-- The derivatives of the perturbations at convergent pairs are bounded by the parameter. -/
theorem exists_fieldNorm_fieldDerivative_le : ∃ C : ℝ, ∀ n ε v, IsSmoothField v →
    fieldNorm e 0 (fieldDerivative (Q.map ε) ![v] (x n)) ≤ C * ‖ε‖ * fieldNorm e 0 v := by
  have hD (ε : E) (n : ℕ) {v : MonopoleFloer.Field Y} (hv : IsSmoothField v) :=
    isSmoothField_fieldDerivative (Q.isTame ε).smooth (hx n) hv
  -- one parameter
  have h1 (ε : E) : ∃ C : ℝ, ∀ n v, IsSmoothField v →
      fieldNorm e 0 (fieldDerivative (Q.map ε) ![v] (x n)) ≤ C * fieldNorm e 0 v := by
    obtain ⟨r, hr, C, hC⟩ := exists_forall_fieldDerivative_le (Q.isTame ε) hw
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h.eventually_le_const hr)
    choose r' hr' C' hC' using fun n =>
      exists_forall_fieldDerivative_le (Q.isTame ε) (hx n)
    obtain ⟨M, hM⟩ := Finite.exists_le fun n : Fin N => C' n
    refine ⟨max C M, fun n v hv => ?_⟩
    rcases lt_or_ge n N with hn | hn
    · refine (hC' n (x n) (hx n) ?_ v hv).trans (mul_le_mul_of_nonneg_right
        ((hM ⟨n, hn⟩).trans (le_max_right _ _)) (Real.sqrt_nonneg _))
      rw [sub_self, fieldNorm_zero_field he]
      exact (hr' n).le
    · exact (hC (x n) (hx n) (hN n hn) v hv).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
  -- all parameters
  let ι := {i : ℕ × MonopoleFloer.Field Y // IsSmoothField i.2 ∧ 0 < fieldNorm e 0 i.2}
  let p : ι → Seminorm ℝ E := fun i =>
    .of (fun ε => fieldNorm e 0 (fieldDerivative (Q.map ε) ![i.1.2] (x i.1.1)) /
      fieldNorm e 0 i.1.2) (fun ε δ => by
        rw [← add_div, map_add]
        refine div_le_div_of_nonneg_right ?_ i.2.2.le
        have h2 := fieldDerivative_fun_add (Q.isTame ε).smooth (Q.isTame δ).smooth (hx i.1.1) i.2.1
        exact (congrArg _ h2).trans_le (fieldNorm_add_le he 0 (hD _ _ i.2.1) (hD _ _ i.2.1)))
      fun r ε => by
        rw [map_smul, MonopoleFloer.fieldDerivative_smul, fieldNorm_smul he 0 (hD _ _ i.2.1),
          Real.norm_eq_abs, mul_div_assoc]
  obtain ⟨C, hC⟩ := exists_forall_seminorm_le p (fun i => by
    obtain ⟨C, hC⟩ := exists_fieldNorm_fieldDerivative_family_le Q (hx i.1.1) i.2.1
    refine Seminorm.continuous_of_le (q := (C / fieldNorm e 0 i.1.2).toNNReal • normSeminorm ℝ E)
      (continuous_const.mul continuous_norm) fun ε => ?_
    refine (div_le_div_of_nonneg_right (hC ε) i.2.2.le).trans ?_
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (norm_nonneg ε)) fun ε =>
      (h1 ε).imp fun C hC i => (div_le_iff₀ i.2.2).2 (hC i.1.1 i.1.2 i.2.1)
  refine ⟨C, fun n ε v hv => ?_⟩
  rcases (show 0 ≤ fieldNorm e 0 v from Real.sqrt_nonneg _).eq_or_lt with h0 | h0
  · obtain ⟨C', hC'⟩ := h1 ε
    have h2 := hC' n v hv
    rwa [← h0, mul_zero] at h2 ⊢
  · exact (div_le_iff₀ h0).1 (hC ⟨(n, v), hv, h0⟩ ε)

variable {ε : ℕ → E} (hε : Tendsto ε atTop (𝓝 0)) {η : ℝ} (hη : 0 < η)

include hε hη

/-- **The derivatives of small perturbations** at convergent pairs are small, in square mean. -/
theorem eventually_fieldNorm_fieldDerivative_le : ∀ᶠ n in atTop, ∀ v, IsSmoothField v →
    fieldNorm e 0 (fieldDerivative (Q.map (ε n)) ![v] (x n)) ≤ η * fieldNorm e 0 v := by
  obtain ⟨C, hC⟩ := Q.exists_fieldNorm_fieldDerivative_le hx hw h
  have h1 := hε.norm.const_mul C
  rw [norm_zero, mul_zero] at h1
  exact (h1.eventually_le_const hη).mono fun n hn v hv =>
    (hC n (ε n) v hv).trans (mul_le_mul_of_nonneg_right hn (Real.sqrt_nonneg _))

/-- **The derivatives of perturbations that converge**, at convergent pairs, tend to that of the
limit, in square mean. -/
theorem eventually_fieldNorm_fieldDerivative_sub_le (hq : IsTame he u q) :
    ∀ᶠ n in atTop, ∀ v, IsSmoothField v → fieldNorm e 0
      (fieldDerivative (q + Q.map (ε n)) ![v] (x n) - fieldDerivative q ![v] w) ≤
        η * fieldNorm e 0 v := by
  obtain ⟨r, hr, h1⟩ := exists_forall_fieldNorm_fieldDerivative_sub_le hq hw (half_pos hη)
  filter_upwards [Q.eventually_fieldNorm_fieldDerivative_le hx hw h hε (half_pos hη),
    h.eventually_le_const hr] with n h2 h3 v hv
  have hs := (Q.isTame (ε n)).smooth
  have h4 : fieldDerivative (q + Q.map (ε n)) ![v] (x n) = _ :=
    fieldDerivative_fun_add hq.smooth hs (hx n) hv
  have h5 := isSmoothField_fieldDerivative hq.smooth (hx n) hv
  have h6 := isSmoothField_fieldDerivative hq.smooth hw hv
  rw [h4, add_sub_right_comm]
  refine (fieldNorm_add_le he 0 ⟨h5.1.sub h6.1, h5.2.sub h6.2⟩
    (isSmoothField_fieldDerivative hs (hx n) hv)).trans
      ((add_le_add (h1 _ (hx n) h3 v hv) (h2 v hv)).trans_eq (by ring))

end TameFamily

end FurtherProofs.MonopoleKnot
