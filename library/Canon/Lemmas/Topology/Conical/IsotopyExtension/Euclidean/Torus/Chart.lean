/-
Torus charts and ball compressions in the standard coordinates.
-/
import Canon.Lemmas.Analysis.PuncturedTorus.Immersion
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Euclidean.Compress
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Euclidean.Torus.Data

/-!
# Existence of the data of the torus trick

In every positive dimension the periodic immersion of the punctured space gives torus charts of
all sizes: the radius of the ball where the chart is the identity and the bound on its values are
proportional to the mesh of the lattice.  The radial compression gives the ball compressions.

## Main results

* `Topology.exists_isTorusChart`.
* `Topology.exists_isBallCompression`.
-/

open Filter Set Metric
open scoped Topology ContDiff

noncomputable section

namespace Topology

/-- In every positive dimension there are torus charts of all sizes, whose radius and bound are
proportional to the size. -/
theorem exists_isTorusChart (m : ℕ) :
    ∃ ρ₀ > (0 : ℝ), ∃ R₀ ≥ (0 : ℝ), ∀ c > (0 : ℝ),
      ∃ (q : (Fin (m + 1) → ℝ) → Fin (m + 1) → ℝ) (Γ : AddSubgroup (Fin (m + 1) → ℝ))
        (a : Fin (m + 1) → ℝ), IsTorusChart q Γ a (c * ρ₀) (c * R₀) := by
  obtain ⟨q₀, ρ, R, hρ, hρ2, hper, himm, hone⟩ := PuncturedTorus.exists_periodic_immersion m
  have hN : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) + 1 := by positivity
  refine ⟨ρ / (((m + 1 : ℕ) : ℝ) + 1), div_pos hρ hN, max R 0, le_max_right _ _, fun c hc => ?_⟩
  let L : (Fin (m + 1) → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
    (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
  let a : Fin (m + 1) → ℝ := fun _ => -(c / 2)
  let x : (Fin (m + 1) → ℝ) → EuclideanSpace ℝ (Fin (m + 1)) := fun v => L (c⁻¹ • (v - a))
  let out : EuclideanSpace ℝ (Fin (m + 1)) → Fin (m + 1) → ℝ := fun y => a + c • L.symm y
  let q : (Fin (m + 1) → ℝ) → Fin (m + 1) → ℝ := fun v => out (q₀ (x v))
  let f : (Fin (m + 1) → ℤ) →+ Fin (m + 1) → ℝ :=
    AddMonoidHom.mk' (fun k i => c * (k i : ℝ)) fun k l => funext fun i => by
      simp [mul_add]
  have hx : ∀ v i, x v i = v i / c + 1 / 2 := fun v i => by
    show c⁻¹ * (v i - -(c / 2)) = _
    field_simp
    ring
  -- a point off the lattice goes to a point off the punctures
  have hpunc : ∀ v ∈ punctured f.range (0 : ℝ), 0 < PuncturedTorus.puncDist (x v) := by
    intro v hv
    refine norm_pos_iff.2 (sub_ne_zero.2 fun h => ?_)
    have hmem : v ∈ f.range := ⟨fun i => ⌊x v i⌋, funext fun i => by
      have h1 := hx v i
      have h2 : x v i = (⌊x v i⌋ : ℝ) + 1 / 2 := by
        conv_lhs => rw [h]
        rfl
      show c * (⌊x v i⌋ : ℝ) = v i
      field_simp at h1
      rw [h2] at h1
      linarith⟩
    simpa using hv v hmem
  have hxim : ∀ v, PuncturedTorus.IsImmersiveAt x v := fun v =>
    PuncturedTorus.isImmersiveAt_of_leftInverse (l := fun y => a + c • L.symm y)
      (L.contDiff.comp ((contDiff_id.sub contDiff_const).const_smul c⁻¹))
      (((L.symm.differentiable _).const_smul c).const_add a)
      (Eventually.of_forall fun w => by simp [x, smul_inv_smul₀ hc.ne'])
  have houtim : ∀ y, PuncturedTorus.IsImmersiveAt out y := fun y =>
    PuncturedTorus.isImmersiveAt_of_leftInverse (l := x)
      (contDiff_const.add (L.symm.contDiff.const_smul c))
      ((L.differentiable _).comp _ ((differentiableAt_id.sub_const a).const_smul c⁻¹))
      (Eventually.of_forall fun w => by simp [x, out, inv_smul_smul₀ hc.ne'])
  have hqim : ∀ v ∈ punctured f.range (0 : ℝ), PuncturedTorus.IsImmersiveAt q v := fun v hv =>
    (houtim _).comp (g := fun v => q₀ (x v)) ((himm _ (hpunc v hv)).1.comp (hxim v))
  have hnorm : ∀ v, v ∈ ball a (c * (ρ / (((m + 1 : ℕ) : ℝ) + 1))) → ‖x v‖ < ρ := fun v hv => by
    rw [mem_ball, dist_eq_norm] at hv
    refine (BallCompression.norm_toLp_le _).trans_lt ?_
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hc.le, ← lt_div_iff₀' hN,
      inv_mul_lt_iff₀ hc]
    exact hv
  refine ⟨q, f.range, a,
    { pos := mul_pos hc (div_pos hρ hN)
      separated := ⟨c, hc, ?_⟩
      cocompact := ⟨c, fun v => ?_⟩
      contDiffOn := fun v hv => (hqim v hv).contDiffAt.contDiffWithinAt
      bijective_fderiv := fun v hv => ⟨(hqim v hv).2, LinearMap.surjective_of_injective
        (f := (fderiv ℝ q v).toLinearMap) (hqim v hv).2⟩
      periodic := ?_
      dist_le := fun v hv => ?_
      eq_self := fun v hv => ?_
      ball_subset := fun v hv => ?_ }⟩
  · rintro _ ⟨k, rfl⟩ hne
    obtain ⟨i, hi⟩ : ∃ i, k i ≠ 0 := by
      by_contra! h
      exact hne (funext fun i => by simp [f, h i])
    refine le_trans ?_ (norm_le_pi_norm (f k) i)
    show c ≤ ‖c * (k i : ℝ)‖
    rw [norm_mul, Real.norm_of_nonneg hc.le, Real.norm_eq_abs]
    exact le_mul_of_one_le_right hc.le (by exact_mod_cast Int.one_le_abs hi)
  · refine ⟨_, ⟨fun i => ⌊v i / c⌋, rfl⟩, (pi_norm_le_iff_of_nonneg hc.le).2 fun i => ?_⟩
    have h1 := (le_div_iff₀ hc).1 (Int.floor_le (v i / c))
    have h2 := (div_lt_iff₀ hc).1 (Int.lt_floor_add_one (v i / c))
    show |v i - c * (⌊v i / c⌋ : ℝ)| ≤ c
    rw [abs_le]
    constructor <;> linarith
  · rintro _ ⟨k, rfl⟩ v
    have h : x (v + f k) = x v + PuncturedTorus.intVec k := PiLp.ext fun i => by
      rw [PiLp.add_apply, hx, hx, PuncturedTorus.intVec_apply]
      show (v i + c * (k i : ℝ)) / c + 1 / 2 = _
      field_simp
      ring
    show out (q₀ _) = out (q₀ _)
    rw [h, hper]
  · show dist (a + c • L.symm (q₀ (x v))) a ≤ c * max R 0
    rw [dist_self_add_left, norm_smul, Real.norm_of_nonneg hc.le]
    refine mul_le_mul_of_nonneg_left ?_ hc.le
    exact (BallCompression.norm_le_norm_toLp _).trans
      ((himm _ (hpunc v hv)).2.trans (le_max_left R 0))
  · show a + c • L.symm (q₀ (x v)) = v
    rw [hone _ (mem_ball_zero_iff.2 (hnorm v hv))]
    simp [x, smul_inv_smul₀ hc.ne']
  · rintro _ ⟨k, rfl⟩
    refine dist_pos.2 fun h => ?_
    subst h
    have h := (PiLp.norm_apply_le (x (f k)) 0).trans_lt (hnorm _ hv)
    rw [Real.norm_eq_abs, hx] at h
    have e : f k 0 / c = (k 0 : ℝ) := by
      show c * (k 0 : ℝ) / c = _
      rw [mul_div_cancel_left₀ _ hc.ne']
    rw [e, abs_lt] at h
    have h1 : (-1 : ℤ) < k 0 := by
      have : (-1 : ℝ) < (k 0 : ℝ) := by linarith
      exact_mod_cast this
    have h2 : k 0 < 0 := by
      have : (k 0 : ℝ) < 0 := by linarith
      exact_mod_cast this
    omega

/-- The radial compression is a ball compression. -/
theorem exists_isBallCompression {n : ℕ} (a : Fin n → ℝ) {r R : ℝ} (hr : 0 < r)
    (hR : (n + 1) * r < R) : ∃ ψ, IsBallCompression ψ a r R := by
  obtain ⟨ψ, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := exists_ball_compression a hr hR
  exact ⟨ψ, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩

end Topology

end
