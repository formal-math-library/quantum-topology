/-
The velocity of flow lines between the monopoles of a contact form.
-/
import Canon.Lemmas.SeibergWitten.LargeField.ThickSolutions
import Canon.Lemmas.SeibergWitten.VortexSurface.LineDrop
import Canon.Lemmas.SeibergWitten.VortexSurface.LineSetting

/-!
# The velocity of flow lines

Solutions of the Seiberg-Witten equations with a large perturbation `r v` and bounded energy change
at most as fast as `r`, since their curvature is bounded by a multiple of `r`.

## Main results

* `SeibergWitten.VortexSurface.exists_norm_velocity_le`: solutions on the product with the line.
* `SeibergWitten.VortexSurface.IsFlatPath.exists_norm_deriv_le`: flow lines between the monopoles
  of a contact form.
-/

open EmbeddedContact Filter Manifold MonopoleFloer
open FurtherProofs.MonopoleKnot SeibergWitten.LargeField SeibergWitten.VortexLine Set
open scoped ContDiff Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

section Path

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v b : Y → Fin 3 → ℝ}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
  (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b)

include hdir hn hv hv1 hb in
/-- **The velocity of a solution** of bounded energy, at each point. -/
theorem exists_norm_velocity_le (E : ℝ) : ∃ κ, 0 < κ ∧ ∀ r, κ ≤ r → ∀ z B, IsPath he u v b r z →
    (∀ t y, ‖(z t).2 y‖ ≤ B ∧ gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) t y ≤ B) →
    (∀ s, ∫ t in s..(s + 1), ∫ y, (‖imQ fun k => deriv (fun s => (z s).1 y k) t‖ ^ 2 +
      r * ‖deriv (fun s => (z s).2 y) t‖ ^ 2) ∂frameVolume e ≤ E * r) → ∀ t y,
    ‖(z t).2 y‖ ≤ 2 ∧ (∀ k, |deriv (fun s => (z s).1 y k) t| ≤ κ * r) ∧
      ‖deriv (fun s => (z s).2 y) t‖ ≤ κ * √r := by
  obtain ⟨κ₁, hκ₁, h₁⟩ := exists_norm_sq_spinor_le (he := he) hdir hn hv hv1 hb
  obtain ⟨κ₂, hκ₂, h₂⟩ :=
    exists_abs_starCurvature_path_le_of_energy (he := he) hdir hn hv hv1 hb |E|
  obtain ⟨κ₃, hκ₃, h₃⟩ := exists_gradientNorm_sq_spinor_le (W := ℝ) (M := {0}) (he := fun _ => he)
    (u := fun _ => u) (isFrameFamily_const he) (fun _ => hdir) (fun _ => hn) isCompact_singleton
    (LargeField.isSmoothFunctionFamily_const hv) (fun _ => hv1)
    (LargeField.isSmoothFunctionFamily_const hb) hκ₂.le
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hb.continuous.continuousOn
  set κ := κ₁ + κ₂ + κ₃ + |M| + 5 with hκ
  refine ⟨κ ^ 2, by positivity, fun r hr z B hz hB hE t y => ?_⟩
  have hκ1 : 5 ≤ κ := by linarith [abs_nonneg M]
  have hκr : κ ≤ r := (le_self_pow₀ (by linarith) two_ne_zero).trans hr
  have hr0 : 0 < r := by linarith
  have hr1 : 1 ≤ r := by linarith
  have h4 := h₂ r (by linarith [abs_nonneg M]) z B hz (fun t y => (hB t y).1) fun s =>
    (integral_sum_deriv_sq_le he hr0.le hz.smooth (hE s)).trans (by
      rw [sq]
      exact mul_le_mul (le_abs_self E) (le_mul_of_one_le_left hr0.le hr1) hr0.le (abs_nonneg E))
  have h5 : ‖(z t).2 y‖ ^ 2 ≤ 2 := by
    refine (h₁ r hr0 z B hz (fun t y => (hB t y).1) t y).trans ?_
    have := (div_le_one hr0).2 (by linarith [abs_nonneg M] : κ₁ ≤ r)
    linarith
  have h6 := h₃ 0 rfl r (by linarith [abs_nonneg M]) z B hz (fun t y => (hB t y).1)
    (fun t y => (hB t y).2) h4 t y
  refine ⟨by nlinarith [norm_nonneg ((z t).2 y)], fun k => ?_, ?_⟩
  · have h7 := abs_deriv_add_starCurvature_le hn hv1 hr0.le (hz.isPathAt t y) k
    have h8 := abs_sub (deriv (fun s => (z s).1 y k) t +
      MonopoleFloer.starCurvature he u (z t).1 y k) (MonopoleFloer.starCurvature he u (z t).1 y k)
    rw [add_sub_cancel_right] at h8
    have h9 : ‖b y‖ ≤ |M| * r := ((hM y trivial).trans (le_abs_self M)).trans
      (le_mul_of_one_le_right (abs_nonneg M) hr1)
    have h10 := mul_le_mul_of_nonneg_left h5 hr0.le
    have h11 : κ * r ≤ κ ^ 2 * r := mul_le_mul_of_nonneg_right
      (le_self_pow₀ (by linarith) two_ne_zero) hr0.le
    have h12 := h4 t y k
    nlinarith
  · have h7 : ‖deriv (fun s => (z s).2 y) t‖ ^ 2 ≤
        gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) t y ^ 2 := by
      rw [gradientNorm, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
      refine le_of_eq_of_le ?_ (Finset.single_le_sum (fun i _ => sq_nonneg _)
        (Finset.mem_univ (none : Option (Fin 3))))
      simp [covariantPath, leftForm, rightForm, FurtherProofs.MonopoleKnot.pathDeriv]
    have h8 : gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) t y ^ 2 ≤ κ ^ 2 * r := by
      refine ((div_le_iff₀ hr0).1 h6).trans (mul_le_mul_of_nonneg_right ?_ hr0.le)
      have k1 := (div_le_one hr0).2 (by linarith [abs_nonneg M] : κ₃ ≤ r)
      have k2 : κ₃ ≤ κ := by linarith [abs_nonneg M]
      have k3 := sq_nonneg ‖alphaPath he u (fun y => v y) z t y‖
      nlinarith
    have h9 := Real.sqrt_le_sqrt (h7.trans h8)
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (sq_nonneg κ), Real.sqrt_sq (by linarith)] at h9
    exact h9.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ (by linarith) two_ne_zero)
      (Real.sqrt_nonneg r))

end Path

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {P : DataPath Y} {o : Manifold.Orientation (𝓡 3) Y}
  {α α' : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ} {v : Y → Fin 3 → ℝ}
  {Γ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)} {L L₁ c : ℝ} {ι : Type}
  {T : ι → LinearTube (P.frame 0)} {g : ℕ → ℂ → ℝ}
  {x : ℝ → GeneratorBelow α Γ L → MonopoleFloer.Field Y} {k : GeneratorBelow α Γ L → ℤ}

/-- **Flow lines between the monopoles** of a contact form change at most as fast as `r`. -/
theorem IsFlatPath.exists_norm_deriv_le (hα : Manifold3.IsContactForm o α)
    (hn : Manifold3.IsNondegenerateReeb α) (hP : IsFlatPath P o α α' v L₁ T)
    (hx : IsVortexFamily P α' v c T g x k) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r in atTop, ∀ (m p : GeneratorBelow α Γ L) (f : ℤ), 0 ≤ f →
      ∀ y : ℝ → MonopoleFloer.Field Y, IsLineBetween P r (x r m) (x r p) f y → ∀ t q,
        ‖(y t).2 q‖ ≤ C * √r ∧ ‖deriv (fun s => (y s).1 q) t‖ ≤ C * r ∧
          ‖deriv (fun s => (y s).2 q) t‖ ≤ C * r := by
  have := finite_generatorBelow (Γ := Γ) (L := L) hα hn
  borelize Y
  obtain ⟨D, hD⟩ := hP.exists_functional_le hα hn hx (Γ := Γ) (L := L)
  have hu0 := (P.datum 0).field_ne_zero
  have hdir := contMDiff_direction (P.isLocalFrameOn 0) (P.datum 0).field
    (P.datum 0).contMDiff_field hu0
  obtain ⟨κ, hκ, h1⟩ := exists_norm_velocity_le (he := P.isLocalFrameOn 0) (u := (P.datum 0).field)
    (b := 0) hdir (fun y => dotProduct_direction_self _ _ (hu0 y)) hP.isReebFrame.contMDiff
    hP.isReebFrame.dotProduct_self contMDiff_const (4 * D)
  refine ⟨κ + 2, by positivity, ?_⟩
  filter_upwards [hD, eventually_ge_atTop κ, eventually_gt_atTop 0,
    eventually_all.2 fun m => eventually_all.2 fun p => hx.eventually_isPath hP m p]
    with r h2 h3 hr h4 m p f hf y hy t q
  obtain ⟨h5, ⟨B, hB⟩, h6⟩ := h4 m p f y hy
  have h7 := h1 r h3 _ B h5 hB fun s => (h6 (D * r) (h2 p m f hf y hy) s).trans_eq
    (mul_assoc _ _ _).symm
  have hr' : √r ≠ 0 := (Real.sqrt_pos.2 hr).ne'
  have hys : IsSmoothFamily y := by
    obtain ⟨γ, -, h8, -⟩ := hy
    exact h8.smooth
  obtain ⟨h8, h9, h10⟩ := h7 t q
  have hr0 := Real.sqrt_pos.2 hr
  have hw (w : ℍ[ℝ]) : ‖w‖ = √r * ‖(√r)⁻¹ • w‖ := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hr0.le, mul_inv_cancel_left₀ hr']
  have h11 : ‖(y t).2 q‖ ≤ 2 * √r := by
    rw [hw, mul_comm]
    exact mul_le_mul_of_nonneg_right h8 hr0.le
  have h12 : ‖deriv (fun s => (y s).2 q) t‖ ≤ κ * r := by
    have k1 := (IsSmoothFunctionFamily.differentiableAt (u := fun s => (y s).2) hys.2 q
      t).hasDerivAt.const_smul (√r)⁻¹
    have k2 : deriv (fun s => (√r)⁻¹ • (y s).2 q) t = (√r)⁻¹ • deriv (fun s => (y s).2 q) t :=
      k1.deriv
    rw [hw, ← k2]
    refine (mul_le_mul_of_nonneg_left h10 hr0.le).trans_eq ?_
    rw [mul_left_comm, Real.mul_self_sqrt hr.le]
  have h13 : ‖deriv (fun s => (y s).1 q) t‖ ≤ κ * r := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
    have k1 := (IsSmoothFunctionFamily.differentiableAt (u := fun s => (y s).1) hys.1 q
      t).hasDerivAt
    rw [Real.norm_eq_abs, ← (hasDerivAt_pi.1 k1 k).deriv]
    exact h9 k
  exact ⟨h11.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg r)),
    h13.trans (mul_le_mul_of_nonneg_right (by linarith) hr.le),
    h12.trans (mul_le_mul_of_nonneg_right (by linarith) hr.le)⟩

end SeibergWitten.VortexSurface
