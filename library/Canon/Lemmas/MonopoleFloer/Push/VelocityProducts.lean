/-
The velocities of trajectories which converge have the same direction.
-/
import Canon.Lemmas.MonopoleFloer.Push.PathProducts
import Canon.Lemmas.MonopoleFloer.Push.TurnedPaths
import Canon.Lemmas.MonopoleFloer.Push.VelocityLimits

/-!
# Products of velocities

If trajectories near a hill converge to a trajectory of the datum without a hill, then their
velocities have positive products with the velocity of the limit, up to gauge transformations.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.Push.eventually_inner_velocity_pos`: the products.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter Manifold MeasureTheory MonopoleFloer

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

attribute [local instance] normedSections innerSections

variable {D : SliceDatum} {p : D.Slice} {σ : BlownUp D.Slice → ℂ} {k : ℝ → ℝ}

/-- **The velocities of converging trajectories** have the direction of the limit. -/
theorem Push.eventually_inner_velocity_pos (hk : D.IsHillFor 0 k) (P : D.Push p σ k)
    (hD : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation)
    {a b : D.BlownUpClass} {x y : ∀ n, (P.datum n).BlownUpClass} {γ : ℝ → BlownUp D.Slice}
    {γ' : ℕ → ℝ → BlownUp D.Slice} (hγ : IsTrajectory _ _ _ a b γ)
    (hγ' : ∀ᶠ n in atTop, IsTrajectory _ _ _ (x n) (y n) (γ' n)) {η : ℕ → D.Phase}
    (hη : ∀ m r, 0 < r → ∀ᶠ n in atTop, ∀ t,
      fieldNorm D.frame m (fun y _ => deriv (fun s => (η n).toFun s y) t, 0) < r ∧
      MonopoleFloer.IsNear D.frame m r (γ t) (turnPhase ((η n).toFun t) (γ' n t)))
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hχ0 : ∀ t, 0 ≤ χ t)
    (hv : ∃ t, 0 < χ t ∧ velocity γ t ≠ 0) :
    0 < ⟪D.pathLp fun t => χ t • velocity γ t, D.pathLp (velocity γ)⟫ ∧
    ∀ᶠ n in atTop, 0 < ⟪D.pathLp fun t => χ t • velocity γ t,
      turnLp (η n).gauge (D.pathLp (velocity (γ' n)))⟫ := by
  have he := D.isLocalFrameOn
  have hv0 : velocity γ ∈ decayingPaths D.Slice := by
    obtain ⟨c, hc, h₀⟩ := hγ.2.2.2.1
    obtain ⟨c', hc', h₁⟩ := hγ.2.2.2.2
    exact velocity_mem_decayingPaths D.contMDiff_field D.field_ne_zero D.isTame hγ
      (hD.1 _ hc.1) (hD.1 _ hc'.1) h₀ h₁
  have hs := hv0.1.2.1
  have hc {z w : ℝ → MonopoleFloer.Field D.Slice} (hz : IsSmoothFamily z) (hw : IsSmoothFamily w) :
      Continuous fun t => fieldInner D.frame (z t) (w t) :=
    continuous_iff_continuousAt.2 fun t => (hasDerivAt_fieldInner_path he hz hw t).continuousAt
  have hint {f : ℝ → ℝ} (hf : Continuous f) : Integrable fun t => χ t * f t :=
    (hχ.continuous.mul hf).integrable_of_hasCompactSupport hχc.mul_right
  have h1 {w : ExtendedPath D.Slice} (hw : w ∈ decayingPaths D.Slice) :
      ⟪D.pathLp fun t => χ t • velocity γ t, D.pathLp w⟫ =
        ∫ t, χ t * fieldInner D.frame (velocity γ t).2 (w t).2 := by
    rw [inner_pathLp (smul_mem_decayingPaths hχ hχc hv0.1.1 hs) hw fun t => smul_zero _]
    simp only [Prod.smul_snd, fieldInner_smul_left]
  have hpos : 0 < ∫ t, χ t * fieldInner D.frame (velocity γ t).2 (velocity γ t).2 := by
    obtain ⟨t, ht, hvt⟩ := hv
    exact (hχ.continuous.mul (hc hs hs)).integral_pos_of_hasCompactSupport_nonneg_nonzero
      hχc.mul_right (fun t => mul_nonneg (hχ0 t) (fieldInner_self_nonneg _ _)) (x := t)
      (mul_ne_zero ht.ne' fun h => hvt (Prod.ext rfl
        (eq_zero_of_fieldInner_self he (isSmoothField_slice hs t) h)))
  refine ⟨(h1 hv0).symm ▸ hpos, ?_⟩
  have h2 : Tendsto (fun r : ℝ => r ^ 2 * ∫ t, χ t) (𝓝[>] 0) (𝓝 0) :=
    (((continuous_id.pow 2).mul continuous_const).tendsto' 0 0 (by simp)).mono_left
      nhdsWithin_le_nhds
  obtain ⟨r, h2, hr⟩ := ((h2.eventually_lt_const hpos).and self_mem_nhdsWithin).exists
  filter_upwards [hγ', P.eventually_fieldNorm_velocity_lt hk hγ hγ' hη 0 hr] with n h3 h4
  have hw : velocity (γ' n) ∈ decayingPaths D.Slice := by
    obtain ⟨c, hc, h₀⟩ := h3.2.2.2.1
    obtain ⟨c', hc', h₁⟩ := h3.2.2.2.2
    exact velocity_mem_decayingPaths D.contMDiff_field D.field_ne_zero (P.isTame n) h3
      ((P.isAdmissiblePerturbation n).1 _ hc.1) ((P.isAdmissiblePerturbation n).1 _ hc'.1) h₀ h₁
  have hw' := (η n).turnedPath_mem_decayingPaths hw
  rw [(η n).turnLp_pathLp hw, h1 hw']
  -- the square of the difference bounds the change of the product
  have h5 (t : ℝ) : fieldInner D.frame (velocity γ t).2 (velocity γ t).2 - r ^ 2 ≤
      2 * fieldInner D.frame (velocity γ t).2 (turnField D.isLocalFrameOn D.field
        (fun y => Complex.exp ((η n).toFun t y * Complex.I)) (velocity (γ' n) t).2) := by
    set x := (velocity γ t).2
    set z := turnField D.isLocalFrameOn D.field (fun y => Complex.exp ((η n).toFun t y * Complex.I))
      (velocity (γ' n) t).2
    have hx : IsSmoothField x := isSmoothField_slice hs t
    have hz : IsSmoothField z := isSmoothField_slice hw'.1.2.1 t
    have hzx : IsSmoothField (z - x) := ⟨hz.1.sub hx.1, hz.2.sub hx.2⟩
    have hcomm (x z : MonopoleFloer.Field D.Slice) :
        fieldInner D.frame x z = fieldInner D.frame z x := by
      simp only [fieldInner, real_inner_comm, mul_comm]
    have h6 := fieldInner_sub_left he hz hx hzx
    rw [hcomm z, hcomm x, fieldInner_sub_left he hz hx hz, fieldInner_sub_left he hz hx hx,
      hcomm z x] at h6
    have h7 := fieldInner_le_half_add he hzx hzx
    have h8 : fieldNorm D.frame 0 (z - x) ^ 2 ≤ r ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) (h4 t).le 2
    have h9 := fieldInner_self_nonneg z D.frame
    linarith
  have h6 := integral_mono (hint ((hc hs hs).sub continuous_const))
    (hint ((hc hs hw'.1.2.1).const_mul 2)) fun t => mul_le_mul_of_nonneg_left (h5 t) (hχ0 t)
  simp only [Pi.sub_apply, mul_sub, mul_left_comm (χ _) 2, integral_const_mul] at h6
  rw [integral_sub (hint (hc hs hs)) (hint continuous_const), integral_mul_const,
    mul_comm (∫ t, χ t)] at h6
  linarith

end FurtherProofs.MonopoleKnot.SliceDatum
