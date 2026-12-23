/-
Translates of test functions on the line are smooth under distributions.
-/
import Canon.Models.FurtherNotions.TestFunctions.Complete
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Translates of test functions

The value of a distribution on the translates of a test function is a smooth function of the
translation, as long as the translates keep their supports in the open subset.
-/

open TopologicalSpace Set PrefactorizationAlgebra.CompactFunctions Filter
open scoped ContDiff Topology

noncomputable section

namespace FurtherNotions.TestFunctions

/-- The function `y ↦ f (y - x)`. -/
def shift (x : Line) : smooth →ₗ[ℝ] smooth where
  toFun f := ⟨fun y => (f : Line → ℝ) (y - x),
    (contDiff_coe f).comp (contDiff_id.sub contDiff_const)⟩
  map_add' f g := by ext y; simp
  map_smul' c f := by ext y; simp

theorem shift_slope (x : Line) (f : smooth) : shift x (slope f) = slope (shift x f) := by
  ext y
  change fderiv ℝ (f : Line → ℝ) (y - x) direction =
    fderiv ℝ (fun z => (f : Line → ℝ) (z - x)) y direction
  rw [fderiv_comp_sub]

theorem slope_pow_shift (x : Line) (f : smooth) (m : ℕ) :
    (slope ^ m) (shift x f) = shift x ((slope ^ m) f) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih, shift_slope]

theorem slope_pow_slope (f : smooth) (m : ℕ) : (slope ^ m) (slope f) = slope ((slope ^ m) f) :=
  LinearMap.congr_fun ((pow_succ slope m).symm.trans (pow_succ' slope m)) f

/-- The remainder of first order of a smooth function is quadratic. -/
theorem abs_sub_sub_le (f : smooth) {C : ℝ} (hC : ∀ y, |((slope ^ 2) f : Line → ℝ) y| ≤ C)
    (y v : Line) :
    |(f : Line → ℝ) (y + v) - (f : Line → ℝ) y - coordinate v * (slope f : Line → ℝ) y| ≤
      C * ‖coordinate‖ * ‖coordinate‖ * ‖v‖ ^ 2 := by
  have h2 : (slope ^ 2) f = slope (slope f) := by rw [pow_two, Module.End.mul_apply]
  rw [h2] at hC
  have h1 : ∀ z, |(slope f : Line → ℝ) z - (slope f : Line → ℝ) y| ≤
      C * ‖coordinate‖ * ‖z - y‖ := fun z => by
    rw [← Real.norm_eq_abs]
    refine convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun w _ => (hasFDerivAt_slope (slope f) w).hasFDerivWithinAt) (fun w _ => ?_) trivial trivial
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hC w) (norm_nonneg _)
  have h := (convex_closedBall y ‖v‖).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (C := C * ‖coordinate‖ * ‖v‖ * ‖coordinate‖) (φ := (slope f : Line → ℝ) y • coordinate)
    (x := y) (y := y + v)
    (fun w _ => (hasFDerivAt_slope f w).hasFDerivWithinAt) (fun w hw => ?_) (by simp) (by simp)
  · simp only [add_sub_cancel_left, smul_apply, smul_eq_mul, Real.norm_eq_abs] at h
    rw [mul_comm (coordinate v)]
    refine h.trans (le_of_eq ?_)
    ring
  · rw [← sub_smul, norm_smul]
    refine mul_le_mul_of_nonneg_right ((h1 w).trans (mul_le_mul_of_nonneg_left ?_ ?_))
      (norm_nonneg _)
    · rwa [Metric.mem_closedBall, dist_eq_norm] at hw
    · exact mul_nonneg ((abs_nonneg _).trans (hC 0)) (norm_nonneg _)

variable {U W : Opens Line} {L : smooth →ₗ[ℝ] ℝ}

/-- A distribution can be translated. -/
theorem comp_shift_mem_distributions (hL : L ∈ distributions W) {x : Line}
    (h : ∀ y ∈ U, y + x ∈ W) : L.comp (shift x) ∈ distributions U := fun B hB => by
  obtain ⟨⟨K, hK, hKU, hs⟩, hd⟩ := hB
  have hK' : IsCompact ((· + x) '' K) := hK.image (continuous_add_const x)
  have hb : IsBounded W (shift x '' B) := by
    refine ⟨⟨_, hK', ?_, ?_⟩, fun m => (hd m).imp fun C hC => ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact h y (hKU hy)
    · rintro _ ⟨f, hf, rfl⟩
      exact closure_minimal (fun y hy => ⟨y - x, hs f hf (subset_tsupport _ hy),
        sub_add_cancel y x⟩) hK'.isClosed
    · rintro _ ⟨f, hf, rfl⟩ y
      rw [slope_pow_shift]
      exact hC f hf (y - x)
  exact (hL _ hb).imp fun C hC f hf => hC _ ⟨f, hf, rfl⟩

/-- The derivative of a distribution on translates. -/
theorem hasFDerivAt_shift (hL : L ∈ distributions W) {f : smooth} (hf : IsSupportedIn U f)
    {D : Set Line} (hD : IsOpen D) (h : ∀ x ∈ D, ∀ y ∈ U, y + x ∈ W) {x : Line} (hx : x ∈ D) :
    HasFDerivAt (fun x => L (shift x f)) (L (shift x (-slope f)) • coordinate) x := by
  obtain ⟨δ, hδ, hδD⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hD.mem_nhds hx)
  choose C hC using fun m => exists_forall_abs_slope_pow_le hf (m + 2)
  let K : Set Line := (fun p : Line × Line => p.1 + p.2) ''
    (tsupport (f : Line → ℝ) ×ˢ Metric.closedBall x δ)
  have hK : IsCompact K := (hf.1.isCompact.prod (isCompact_closedBall x δ)).image continuous_add
  have hKW : K ⊆ W := by
    rintro _ ⟨⟨y, z⟩, ⟨hy, hz⟩, rfl⟩
    exact h z (hδD hz) y (hf.2 hy)
  have hs : ∀ g : smooth, tsupport (g : Line → ℝ) ⊆ tsupport (f : Line → ℝ) →
      ∀ z ∈ Metric.closedBall x δ, tsupport (shift z g : Line → ℝ) ⊆ K := fun g hg z hz =>
    closure_minimal (fun y hy => ⟨(y - z, z), ⟨hg (subset_tsupport _ hy), hz⟩, sub_add_cancel y z⟩)
      hK.isClosed
  obtain ⟨A, hA⟩ := hL {b | tsupport (b : Line → ℝ) ⊆ K ∧
      ∀ m y, |((slope ^ m) b : Line → ℝ) y| ≤ C m * ‖coordinate‖ * ‖coordinate‖}
    ⟨⟨K, hK, hKW, fun b hb => hb.1⟩, fun m => ⟨_, fun b hb => hb.2 m⟩⟩
  -- the remainder of first order is a small multiple of a member of this bounded set
  have key : ∀ v : Line, ‖v‖ ≤ δ → |L (shift (x + v) f) - L (shift x f) -
      (L (shift x (-slope f)) • coordinate) v| ≤ A * ‖v‖ ^ 2 := fun v hv => by
    rcases eq_or_ne v 0 with rfl | hv0
    · simp
    set r := shift (x + v) f - shift x f + coordinate v • shift x (slope f) with hr
    have hLr : L (shift (x + v) f) - L (shift x f) - (L (shift x (-slope f)) • coordinate) v =
        L r := by
      rw [hr, map_add, map_sub, map_smul, map_neg, map_neg, smul_apply, smul_eq_mul, smul_eq_mul]
      ring
    have hpos : 0 < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.2 hv0) 2
    have hb := hA ((‖v‖ ^ 2)⁻¹ • r) ⟨?_, fun m y => ?_⟩
    · rwa [map_smul, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hpos, inv_mul_le_iff₀ hpos,
        mul_comm, ← hLr] at hb
    · refine (tsupport_smul_subset_right (fun _ => (‖v‖ ^ 2)⁻¹) _).trans ?_
      refine (tsupport_add _ _).trans (union_subset ((tsupport_sub _ _).trans (union_subset ?_ ?_))
        ((tsupport_smul_subset_right (fun _ => coordinate v) _).trans ?_))
      · exact hs f subset_rfl _ (by simpa using hv)
      · exact hs f subset_rfl _ (Metric.mem_closedBall_self hδ.le)
      · exact hs _ (tsupport_slope_subset f) _ (Metric.mem_closedBall_self hδ.le)
    · rw [map_smul]
      change |(‖v‖ ^ 2)⁻¹ *
        ((PrefactorizationAlgebra.CompactFunctions.slope ^ m) r : Line → ℝ) y| ≤ _
      rw [abs_mul, abs_inv, abs_of_pos hpos, inv_mul_le_iff₀ hpos, mul_comm (‖v‖ ^ 2)]
      refine Eq.trans_le ?_ (abs_sub_sub_le ((slope ^ m) f) (C := C m) (fun z => ?_) (y - x) (-v)
        |>.trans_eq (by rw [norm_neg]))
      · have e : (PrefactorizationAlgebra.CompactFunctions.slope ^ m) r =
            shift (x + v) ((PrefactorizationAlgebra.CompactFunctions.slope ^ m) f) -
              shift x ((PrefactorizationAlgebra.CompactFunctions.slope ^ m) f) +
              coordinate v • shift x (PrefactorizationAlgebra.CompactFunctions.slope
                ((PrefactorizationAlgebra.CompactFunctions.slope ^ m) f)) := by
          rw [hr, map_add, map_sub, map_smul, slope_pow_shift, slope_pow_shift, slope_pow_shift,
            slope_pow_slope]
        rw [e, map_neg, neg_mul, sub_neg_eq_add, ← sub_eq_add_neg, sub_sub]
        rfl
      · rw [← Module.End.mul_apply, ← pow_add, add_comm 2 m]
        exact hC m z
  refine hasFDerivAt_iff_isLittleO_nhds_zero.2 (Asymptotics.IsBigO.trans_isLittleO
    (g := fun v : Line => ‖v‖ ^ 2) (Asymptotics.IsBigO.of_bound A ?_)
    (Asymptotics.isLittleO_norm_pow_id one_lt_two))
  filter_upwards [Metric.closedBall_mem_nhds (0 : Line) hδ] with v hv
  rw [norm_pow, norm_norm]
  exact key v (by simpa using hv)

/-- **A distribution is smooth on the translates of a test function.** -/
theorem contDiffOn_shift (hL : L ∈ distributions W) {f : smooth} (hf : IsSupportedIn U f)
    {D : Set Line} (hD : IsOpen D) (h : ∀ x ∈ D, ∀ y ∈ U, y + x ∈ W) :
    ContDiffOn ℝ ∞ (fun x => L (shift x f)) D := by
  have h0 := contDiffOn_of_hasFDerivAt hD (g := fun m x => (-1) ^ m *
    L (shift x ((PrefactorizationAlgebra.CompactFunctions.slope ^ m) f))) (fun m x hx => ?_) 0
  · simpa using h0
  · refine HasFDerivAt.congr_fderiv
      ((hasFDerivAt_shift hL (isSupportedIn_slope_pow hf m) hD h hx).const_mul _) ?_
    rw [pow_succ' PrefactorizationAlgebra.CompactFunctions.slope, Module.End.mul_apply, map_neg,
      map_neg, smul_smul, pow_succ, mul_neg, mul_neg_one, neg_mul]

end FurtherNotions.TestFunctions
