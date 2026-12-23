import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.CompactIsotopy
import Canon.Other.Proofs.Lemmas.TQFT.Surface.RadialCorrection
import Canon.Other.Proofs.Manifold.SphereOrientation
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Tapering maps that commute with dilations

An isotopy of the round sphere from the identity and a height function on the sphere give a map of
punctured space that commutes with positive dilations. It agrees outside any given ball with a
diffeomorphism of space that is the identity near the origin.

## Main definitions

* `Canon.sphereDir`: the direction of a non-zero vector.
* `Canon.dilationExtend`: the map commuting with dilations.

## Main results

* `Canon.exists_diffeomorph_taper`
-/

noncomputable section

open Set Function Filter Metric Module Real
open scoped Manifold ContDiff Topology

namespace Canon

variable {m : ℕ}

/-- The direction of a non-zero vector, a point of the unit sphere. -/
def sphereDir (y : EuclideanSpace ℝ (Fin (m + 1))) : UnitSphere m :=
  if h : y = 0 then ⟨EuclideanSpace.single 0 1, by simp⟩
  else ⟨‖y‖⁻¹ • y, by simp [norm_smul, h]⟩

/-- The direction in coordinates. -/
theorem coe_sphereDir {y : EuclideanSpace ℝ (Fin (m + 1))} (h : y ≠ 0) :
    (sphereDir y : EuclideanSpace ℝ (Fin (m + 1))) = ‖y‖⁻¹ • y := by
  simp [sphereDir, h]

/-- A vector is its length times its direction. -/
theorem norm_smul_sphereDir (y : EuclideanSpace ℝ (Fin (m + 1))) :
    ‖y‖ • (sphereDir y : EuclideanSpace ℝ (Fin (m + 1))) = y := by
  rcases eq_or_ne y 0 with rfl | h
  · simp
  · rw [coe_sphereDir h, smul_inv_smul₀ (norm_ne_zero_iff.2 h)]

/-- The direction of a positive multiple of a point of the sphere. -/
theorem sphereDir_smul {a : ℝ} (ha : 0 < a) (u : UnitSphere m) :
    sphereDir (a • (u : EuclideanSpace ℝ (Fin (m + 1)))) = u := by
  refine Subtype.ext ?_
  rw [coe_sphereDir (smul_ne_zero ha.ne' (ne_zero_of_mem_unit_sphere u)), norm_smul,
    norm_eq_of_mem_sphere, mul_one, norm_of_nonneg ha.le, inv_smul_smul₀ ha.ne']

/-- Positive multiples have the same direction. -/
theorem sphereDir_smul_of_pos {a : ℝ} (ha : 0 < a) {y : EuclideanSpace ℝ (Fin (m + 1))}
    (hy : y ≠ 0) : sphereDir (a • y) = sphereDir y := by
  conv_lhs => rw [← norm_smul_sphereDir y, smul_smul]
  exact sphereDir_smul (mul_pos ha (norm_pos_iff.2 hy)) _

/-- The direction is smooth off the origin. -/
theorem contMDiffAt_sphereDir {y : EuclideanSpace ℝ (Fin (m + 1))} (hy : y ≠ 0) :
    ContMDiffAt (𝓡 (m + 1)) (𝓡 m) ∞ (sphereDir (m := m)) y := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1) := ⟨finrank_euclideanSpace_fin⟩
  let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (m + 1))) := ⟨{0}ᶜ, isOpen_compl_singleton⟩
  have hU : ContMDiff (𝓡 (m + 1)) (𝓡 (m + 1)) ∞
      fun z : U => ‖(z : EuclideanSpace ℝ (Fin (m + 1)))‖⁻¹ •
          (z : EuclideanSpace ℝ (Fin (m + 1))) :=
    fun z => contMDiffAt_subtype_iff.2 (((contDiffAt_norm ℝ z.2).inv (norm_ne_zero_iff.2 z.2)).smul
      contDiffAt_id).contMDiffAt
  have h : ContMDiff (𝓡 (m + 1)) (𝓡 m) ∞ fun z : U =>
      sphereDir (z : EuclideanSpace ℝ (Fin (m + 1))) :=
    (hU.codRestrict_sphere fun z => by
      simp [norm_smul, show (z : EuclideanSpace ℝ (Fin (m + 1))) ≠ 0 from z.2]).congr
      fun z => Subtype.ext (coe_sphereDir z.2)
  exact contMDiffAt_subtype_iff.1 (h ⟨y, hy⟩)

/-- The map of space that carries a point in direction `u` to the direction `g u`, its length
multiplied by `exp (f u)`. -/
def dilationExtend (g : UnitSphere m → UnitSphere m) (f : UnitSphere m → ℝ)
    (y : EuclideanSpace ℝ (Fin (m + 1))) : EuclideanSpace ℝ (Fin (m + 1)) :=
  (exp (f (sphereDir y)) * ‖y‖) • (g (sphereDir y) : EuclideanSpace ℝ (Fin (m + 1)))

/-- The extension commutes with positive dilations. -/
theorem dilationExtend_smul (g : UnitSphere m → UnitSphere m) (f : UnitSphere m → ℝ) {a : ℝ}
    (ha : 0 < a) (y : EuclideanSpace ℝ (Fin (m + 1))) :
    dilationExtend g f (a • y) = a • dilationExtend g f y := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp [dilationExtend]
  rw [dilationExtend, dilationExtend, sphereDir_smul_of_pos ha hy, norm_smul,
    norm_of_nonneg ha.le, smul_smul]
  congr 1
  ring

section Shift

variable {f : UnitSphere m → ℝ} {ρ : ℝ → ℝ}

/-- The exponent by which the radial shift multiplies the length. -/
private def shiftExp (ρ : ℝ → ℝ) (f : UnitSphere m → ℝ) (y : EuclideanSpace ℝ (Fin (m + 1))) :
    ℝ :=
  ρ (log ‖y‖) * f (sphereDir y)

/-- Radial shifts by a tapered height function, small against the taper, are diffeomorphisms. -/
private theorem exists_diffeomorph_shift (hf : ContMDiff (𝓡 m) 𝓘(ℝ) ∞ f) (hρ : ContDiff ℝ ∞ ρ)
    {a b : ℝ} (h0 : ∀ s ≤ a, ρ s = 0) (h1 : ∀ s, b ≤ s → ρ s = 1)
    (hslope : ∀ s u, 0 < 1 + deriv ρ s * f u) :
    ∃ D : EuclideanSpace ℝ (Fin (m + 1)) ≃ₘ⟮𝓡 (m + 1), 𝓡 (m + 1)⟯ EuclideanSpace ℝ (Fin (m + 1)),
      D =ᶠ[𝓝 0] id ∧ ∀ y, D y = exp (shiftExp ρ f y) • y := by
  set u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := shiftExp ρ f with hu
  have hzero : ∀ y, ‖y‖ < exp a → y ≠ 0 → u y = 0 := fun y hy hy0 => by
    rw [hu, shiftExp, h0 _ ((log_lt_iff_lt_exp (norm_pos_iff.2 hy0)).2 hy).le, zero_mul]
  set D := fun y => exp (u y) • y with hD
  have hnear : D =ᶠ[𝓝 0] id := by
    filter_upwards [ball_mem_nhds (0 : EuclideanSpace ℝ (Fin (m + 1))) (exp_pos a)] with y hy
    rcases eq_or_ne y 0 with rfl | hy0
    · simp [hD]
    · simp [hD, hzero y (mem_ball_zero_iff.1 hy) hy0]
  have hus : ∀ y, y ≠ 0 → ContDiffAt ℝ ∞ u y := fun y hy => by
    have h2 : ContDiffAt ℝ ∞ (fun z : EuclideanSpace ℝ (Fin (m + 1)) => f (sphereDir z)) y :=
      contMDiffAt_iff_contDiffAt.1 (hf.contMDiffAt.comp y (contMDiffAt_sphereDir hy))
    exact (hρ.contDiffAt.comp y ((contDiffAt_norm ℝ hy).log (norm_ne_zero_iff.2 hy))).mul h2
  have hDs : ContDiff ℝ ∞ D := contDiff_iff_contDiffAt.2 fun y => by
    rcases eq_or_ne y 0 with rfl | hy
    · exact contDiffAt_id.congr_of_eventuallyEq hnear
    · exact (hus y hy).exp.smul contDiffAt_id
  -- the length along a ray
  set ψ : UnitSphere m → ℝ → ℝ := fun v s => s + ρ s * f v
  have hψd : ∀ v s, HasDerivAt (ψ v) (1 + deriv ρ s * f v) s := fun v s =>
    (hasDerivAt_id s).add (((hρ.differentiable (by simp)) s).hasDerivAt.mul_const _)
  have hray : ∀ (v : UnitSphere m) (s : ℝ),
      D (exp s • (v : EuclideanSpace ℝ (Fin (m + 1)))) =
        exp (ψ v s) • (v : EuclideanSpace ℝ (Fin (m + 1))) := fun v s => by
    simp only [hD, hu, shiftExp, sphereDir_smul (exp_pos s), norm_smul, norm_eq_of_mem_sphere,
      mul_one, norm_of_nonneg (exp_pos s).le, log_exp, smul_smul, ← exp_add, ψ, add_comm]
  have hψm : ∀ v, StrictMono (ψ v) := fun v =>
    strictMono_of_deriv_pos fun s => (hψd v s).deriv.symm ▸ hslope s v
  have hψs : ∀ v, Surjective (ψ v) := fun v => by
    refine (continuous_iff_continuousAt.2 fun s => (hψd v s).continuousAt).surjective ?_ ?_
    · refine (tendsto_atTop_add_const_right _ (f v) tendsto_id).congr' ?_
      filter_upwards [eventually_ge_atTop b] with s hs
      simp [ψ, h1 s hs]
    · refine tendsto_id.congr' ?_
      filter_upwards [eventually_le_atBot a] with s hs
      simp [ψ, h0 s hs]
  have hrep : ∀ y : EuclideanSpace ℝ (Fin (m + 1)), y ≠ 0 →
      y = exp (log ‖y‖) • (sphereDir y : EuclideanSpace ℝ (Fin (m + 1))) := fun y hy => by
    rw [exp_log (norm_pos_iff.2 hy), norm_smul_sphereDir]
  have hbij : Bijective D := by
    refine ⟨fun y z e => ?_, fun y => ?_⟩
    · have hne : ∀ x, D x = 0 ↔ x = 0 := fun x => by simp [hD, exp_ne_zero]
      rcases eq_or_ne y 0 with rfl | hy
      · exact ((hne z).1 (e ▸ (hne 0).2 rfl)).symm
      have hz : z ≠ 0 := fun h => hy ((hne y).1 (e.trans ((hne z).2 h)))
      have hdir : sphereDir y = sphereDir z := by
        have := congrArg sphereDir e
        simpa only [hD, sphereDir_smul_of_pos (exp_pos _) hy,
          sphereDir_smul_of_pos (exp_pos _) hz] using this
      rw [hrep y hy, hrep z hz, hray, hray, hdir] at e
      have := congrArg norm e
      simp only [norm_smul, norm_eq_of_mem_sphere, mul_one, norm_of_nonneg (exp_pos _).le,
        exp_eq_exp] at this
      rw [hrep y hy, hrep z hz, hdir, (hψm _).injective this]
    · rcases eq_or_ne y 0 with rfl | hy
      · exact ⟨0, by simp [hD]⟩
      · obtain ⟨s, hs⟩ := hψs (sphereDir y) (log ‖y‖)
        exact ⟨exp s • (sphereDir y : EuclideanSpace ℝ (Fin (m + 1))), by
          rw [hray, hs, ← hrep y hy]⟩
  have hinj : ∀ y, Injective (fderiv ℝ D y) := fun y => by
    rcases eq_or_ne y 0 with rfl | hy
    · rw [hnear.fderiv_eq, fderiv_id]
      exact injective_id
    have hd : HasFDerivAt D (exp (u y) • ContinuousLinearMap.id ℝ _ +
        ((exp (u y) • fderiv ℝ u y).smulRight y)) y :=
      ((hus y hy).differentiableAt (by simp)).hasFDerivAt.exp.smul (hasFDerivAt_id y)
    have hrad : fderiv ℝ u y y = deriv ρ (log ‖y‖) * f (sphereDir y) := by
      have hc : HasDerivAt (fun t : ℝ => exp t • y) y 0 := by
        simpa using (hasDerivAt_exp 0).smul_const y
      have h₁ : HasDerivAt (fun t => u (exp t • y)) (fderiv ℝ u y y) 0 := by
        have hu' : HasFDerivAt u (fderiv ℝ u y) (exp (0 : ℝ) • y) := by
          simpa using ((hus y hy).differentiableAt (by simp)).hasFDerivAt
        exact hu'.comp_hasDerivAt (0 : ℝ) hc
      have h₂ : HasDerivAt (fun t => u (exp t • y)) (deriv ρ (log ‖y‖) * f (sphereDir y)) 0 := by
        have e : (fun t => u (exp t • y)) = fun t => ρ (t + log ‖y‖) * f (sphereDir y) := by
          funext t
          simp only [hu, shiftExp, sphereDir_smul_of_pos (exp_pos t) hy, norm_smul,
            norm_of_nonneg (exp_pos t).le, log_mul (exp_ne_zero t) (norm_ne_zero_iff.2 hy), log_exp]
        rw [e]
        have h3 : HasDerivAt (fun t : ℝ => ρ (t + log ‖y‖)) (deriv ρ (log ‖y‖)) 0 := by
          refine HasDerivAt.comp_add_const 0 (log ‖y‖) ?_
          simpa using ((hρ.differentiable (by simp)) (log ‖y‖)).hasDerivAt
        exact h3.mul_const _
      exact h₁.unique h₂
    rw [hd.fderiv]
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul, mul_smul,
      ← smul_add, smul_eq_zero, exp_ne_zero, false_or] at hv
    have hv' : v = -fderiv ℝ u y v • y := by rw [neg_smul, eq_neg_iff_add_eq_zero]; exact hv
    have := congrArg (fderiv ℝ u y) hv'
    rw [map_smul, hrad, smul_eq_mul, neg_mul] at this
    have h0 : fderiv ℝ u y v = 0 := by
      rcases mul_eq_zero.1 (show fderiv ℝ u y v * (1 + deriv ρ (log ‖y‖) * f (sphereDir y)) = 0 by
        linarith) with h | h
      · exact h
      · exact absurd h (hslope _ _).ne'
    rw [hv', h0, neg_zero, zero_smul]
  have hloc : IsLocalDiffeomorph (𝓡 (m + 1)) (𝓡 (m + 1)) ∞ D := fun y =>
    isLocalDiffeomorphAt_of_bijective_mfderiv isOpen_univ hDs.contMDiff.contMDiffOn (mem_univ y)
      (by
        rw [mfderiv_eq_fderiv]
        exact ⟨hinj y, (LinearMap.injective_iff_surjective
          (f := (fderiv ℝ D y).toLinearMap)).1 (hinj y)⟩)
  exact ⟨hloc.diffeomorphOfBijective hbij, hnear, fun y => rfl⟩

end Shift

/-- A family of maps of the sphere, run along the round spheres. -/
private def turn (ρ : ℝ → ℝ) (F : ℝ → UnitSphere m → UnitSphere m)
    (y : EuclideanSpace ℝ (Fin (m + 1))) : EuclideanSpace ℝ (Fin (m + 1)) :=
  ‖y‖ • (F (ρ (log ‖y‖)) (sphereDir y) : EuclideanSpace ℝ (Fin (m + 1)))

/-- Running inverse families along the spheres gives inverse maps. -/
private theorem turn_turn (ρ : ℝ → ℝ) {F F' : ℝ → UnitSphere m → UnitSphere m}
    (h : ∀ t v, F' t (F t v) = v) (y : EuclideanSpace ℝ (Fin (m + 1))) :
    turn ρ F' (turn ρ F y) = y := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp [turn]
  simp only [turn, norm_smul, norm_norm, norm_eq_of_mem_sphere, mul_one,
    sphereDir_smul (norm_pos_iff.2 hy), h, norm_smul_sphereDir]

/-- A smooth family starting at the identity gives a smooth map, the identity near the origin. -/
private theorem contDiff_turn {F : ℝ → UnitSphere m → UnitSphere m}
    (hF : ContMDiff (𝓘(ℝ).prod (𝓡 m)) (𝓡 m) ∞ fun p : ℝ × UnitSphere m => F p.1 p.2)
    (hF0 : ∀ v, F 0 v = v) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) {a : ℝ}
    (hρ0 : ∀ s ≤ a, ρ s = 0) : turn ρ F =ᶠ[𝓝 0] id ∧ ContDiff ℝ ∞ (turn ρ F) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hnear : turn ρ F =ᶠ[𝓝 0] id := by
    filter_upwards [ball_mem_nhds (0 : EuclideanSpace ℝ (Fin (m + 1))) (exp_pos a)] with y hy
    rcases eq_or_ne y 0 with rfl | hy0
    · simp [turn]
    · rw [turn, hρ0 _ ((log_lt_iff_lt_exp (norm_pos_iff.2 hy0)).2 (mem_ball_zero_iff.1 hy)).le,
        hF0, norm_smul_sphereDir]
      rfl
  refine ⟨hnear, contDiff_iff_contDiffAt.2 fun y => ?_⟩
  rcases eq_or_ne y 0 with rfl | hy
  · exact contDiffAt_id.congr_of_eventuallyEq hnear
  · have hn : ContDiffAt ℝ ∞ (fun z : EuclideanSpace ℝ (Fin (m + 1)) => ‖z‖) y :=
      contDiffAt_norm ℝ hy
    have hp : ContMDiffAt (𝓡 (m + 1)) (𝓘(ℝ).prod (𝓡 m)) ∞
        (fun z : EuclideanSpace ℝ (Fin (m + 1)) => (ρ (log ‖z‖), sphereDir z)) y :=
      ((hρ.contDiffAt.comp y (hn.log (norm_ne_zero_iff.2 hy))).contMDiffAt).prodMk
        (contMDiffAt_sphereDir hy)
    have h : ContMDiffAt (𝓡 (m + 1)) (𝓡 m) ∞
        (fun z : EuclideanSpace ℝ (Fin (m + 1)) => F (ρ (log ‖z‖)) (sphereDir z)) y :=
      ContMDiffAt.comp (g := fun p : ℝ × UnitSphere m => F p.1 p.2) y hF.contMDiffAt hp
    have h' : ContMDiffAt (𝓡 (m + 1)) (𝓡 (m + 1)) ∞
        (fun z : EuclideanSpace ℝ (Fin (m + 1)) =>
          (F (ρ (log ‖z‖)) (sphereDir z) : EuclideanSpace ℝ (Fin (m + 1)))) y :=
      ContMDiffAt.comp (g := fun v : UnitSphere m => (v : EuclideanSpace ℝ (Fin (m + 1)))) y
        contMDiff_coe_sphere.contMDiffAt h
    exact hn.smul (contMDiffAt_iff_contDiffAt.1 h')

/-- An isotopy from the identity, run along the round spheres, is a diffeomorphism of space. -/
private theorem exists_diffeomorph_turn {Φ : ℝ → UnitSphere m ≃ₘ⟮𝓡 m, 𝓡 m⟯ UnitSphere m}
    (hΦ : ContMDiff (𝓘(ℝ).prod (𝓡 m)) (𝓡 m) ∞ fun p : ℝ × UnitSphere m => Φ p.1 p.2)
    (hΦ' : ContMDiff (𝓘(ℝ).prod (𝓡 m)) (𝓡 m) ∞ fun p : ℝ × UnitSphere m => (Φ p.1).symm p.2)
    (h0 : ∀ v, Φ 0 v = v) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) {a : ℝ} (hρ0 : ∀ s ≤ a, ρ s = 0) :
    ∃ R : EuclideanSpace ℝ (Fin (m + 1)) ≃ₘ⟮𝓡 (m + 1), 𝓡 (m + 1)⟯ EuclideanSpace ℝ (Fin (m + 1)),
      R =ᶠ[𝓝 0] id ∧ ∀ y, R y =
        ‖y‖ • (Φ (ρ (log ‖y‖)) (sphereDir y) : EuclideanSpace ℝ (Fin (m + 1))) := by
  obtain ⟨ha, ha'⟩ := contDiff_turn (F := fun t v => Φ t v) hΦ h0 hρ hρ0
  obtain ⟨-, hb'⟩ := contDiff_turn (F := fun t v => (Φ t).symm v) hΦ' (fun v => by
    conv_lhs => rw [← h0 v]
    exact (Φ 0).symm_apply_apply v) hρ hρ0
  exact ⟨{ toFun := turn ρ fun t v => Φ t v
           invFun := turn ρ fun t v => (Φ t).symm v
           left_inv := turn_turn ρ fun t v => (Φ t).symm_apply_apply v
           right_inv := turn_turn ρ fun t v => (Φ t).apply_symm_apply v
           contMDiff_toFun := ha'.contMDiff
           contMDiff_invFun := hb'.contMDiff }, ha, fun _ => rfl⟩

/-- A map commuting with dilations given by an isotopy of the sphere and a height agrees outside
any ball with a diffeomorphism of space that is the identity near the origin. -/
theorem exists_diffeomorph_taper {g : UnitSphere m → UnitSphere m}
    (hg : IsCompactlyIsotopicToId (𝓡 m) g) {f : UnitSphere m → ℝ}
    (hf : ContMDiff (𝓡 m) 𝓘(ℝ) ∞ f) {δ : ℝ} (hδ : 0 < δ) :
    ∃ G : EuclideanSpace ℝ (Fin (m + 1)) ≃ₘ⟮𝓡 (m + 1), 𝓡 (m + 1)⟯ EuclideanSpace ℝ (Fin (m + 1)),
      G =ᶠ[𝓝 0] id ∧ ∀ y, δ ≤ ‖y‖ → G y = dilationExtend g f y := by
  obtain ⟨Φ, hΦ, hΦ', h0, rfl, -⟩ := hg
  obtain ⟨C, hC, hCd⟩ := exists_bound_deriv_smoothTransition
  have hfg : ContMDiff (𝓡 m) 𝓘(ℝ) ∞ fun v => f ((Φ 1).symm v) := hf.comp (Φ 1).symm.contMDiff
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hfg.continuous.continuousOn
  set L := C * |B| + 1
  have hL : 0 < L := by positivity
  set ρ : ℝ → ℝ := fun s => smoothTransition ((s - log δ) / L + 1) with hρ
  have hρs : ContDiff ℝ ∞ ρ :=
    smoothTransition.contDiff.comp
        (((contDiff_id.sub contDiff_const).div_const L).add contDiff_const)
  have hρ0 : ∀ s ≤ log δ - L, ρ s = 0 := fun s hs => smoothTransition.zero_of_nonpos (by
    rw [div_add_one hL.ne']
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hL.le)
  have hρ1 : ∀ s, log δ ≤ s → ρ s = 1 := fun s hs => smoothTransition.one_of_one_le (by
    have : 0 ≤ (s - log δ) / L := div_nonneg (by linarith) hL.le
    linarith)
  have hslope : ∀ s v, 0 < 1 + deriv ρ s * f ((Φ 1).symm v) := fun s v => by
    have e : deriv ρ s = deriv smoothTransition ((s - log δ) / L + 1) * (1 / L) := by
      have h : HasDerivAt (fun t : ℝ => (t - log δ) / L + 1) (1 / L) s := by
        simpa using (((hasDerivAt_id s).sub_const (log δ)).div_const L).add_const 1
      exact (((smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt.comp s
        h).deriv
    have h1 : |deriv ρ s * f ((Φ 1).symm v)| ≤ C * |B| / L := by
      rw [e, abs_mul, abs_mul, abs_of_pos (one_div_pos.2 hL), div_eq_mul_one_div (C * |B|),
        mul_right_comm C]
      exact mul_le_mul (mul_le_mul_of_nonneg_right (hCd _) (by positivity))
        ((hB v (mem_univ v)).trans (le_abs_self B)) (abs_nonneg _) (by positivity)
    have h2 : C * |B| / L < 1 := by rw [div_lt_one hL]; exact lt_add_one _
    linarith [neg_abs_le (deriv ρ s * f ((Φ 1).symm v))]
  obtain ⟨D, hD0, hD⟩ := exists_diffeomorph_shift hfg hρs hρ0 hρ1 hslope
  obtain ⟨R, ha, hR⟩ := exists_diffeomorph_turn hΦ hΦ' h0 hρs hρ0
  refine ⟨R.trans D, ?_, fun y hy => ?_⟩
  · have ht : Tendsto R (𝓝 0) (𝓝 0) := by
      have := R.continuous.tendsto 0
      rwa [show R 0 = 0 by simp [hR]] at this
    filter_upwards [ha, ht.eventually hD0] with x hx hx'
    change D (R x) = x
    rw [hx']
    exact hx
  · have hy0 : y ≠ 0 := fun h => by rw [h, norm_zero] at hy; linarith
    have hρy : ρ (log ‖y‖) = 1 := hρ1 _ (log_le_log hδ hy)
    change D (R y) = _
    rw [hD, hR, hρy, shiftExp, sphereDir_smul (norm_pos_iff.2 hy0), norm_smul, norm_norm,
      norm_eq_of_mem_sphere, mul_one, hρy, one_mul, smul_smul, dilationExtend]
    congr 3
    exact congrArg f ((Φ 1).symm_apply_apply _)

/-- The extension of the inverse data is inverse to the extension. -/
theorem dilationExtend_dilationExtend {g g' : UnitSphere m → UnitSphere m}
    {f f' : UnitSphere m → ℝ} (hg : ∀ u, g' (g u) = u) (hf : ∀ u, f' (g u) = -f u)
    (y : EuclideanSpace ℝ (Fin (m + 1))) : dilationExtend g' f' (dilationExtend g f y) = y := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp [dilationExtend]
  have hn : 0 < exp (f (sphereDir y)) * ‖y‖ := mul_pos (exp_pos _) (norm_pos_iff.2 hy)
  rw [dilationExtend, dilationExtend, sphereDir_smul hn, norm_smul, norm_of_nonneg hn.le,
    norm_eq_of_mem_sphere, mul_one, hg, hf, exp_neg, inv_mul_cancel_left₀ (exp_ne_zero _),
    norm_smul_sphereDir]

/-- The extension does not vanish off the origin. -/
theorem dilationExtend_ne_zero (g : UnitSphere m → UnitSphere m) (f : UnitSphere m → ℝ)
    {y : EuclideanSpace ℝ (Fin (m + 1))} (hy : y ≠ 0) : dilationExtend g f y ≠ 0 :=
  smul_ne_zero (mul_pos (exp_pos _) (norm_pos_iff.2 hy)).ne' (ne_zero_of_mem_unit_sphere _)

/-- The extension of smooth data is smooth off the origin. -/
theorem contDiffAt_dilationExtend {g : UnitSphere m → UnitSphere m} {f : UnitSphere m → ℝ}
    (hg : ContMDiff (𝓡 m) (𝓡 m) ∞ g) (hf : ContMDiff (𝓡 m) 𝓘(ℝ) ∞ f)
    {y : EuclideanSpace ℝ (Fin (m + 1))} (hy : y ≠ 0) :
    ContDiffAt ℝ ∞ (dilationExtend g f) y := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1) := ⟨finrank_euclideanSpace_fin⟩
  have h1 : ContDiffAt ℝ ∞ (fun z => f (sphereDir z)) y :=
    contMDiffAt_iff_contDiffAt.1 (hf.contMDiffAt.comp y (contMDiffAt_sphereDir hy))
  have h2 : ContDiffAt ℝ ∞
      (fun z => (g (sphereDir z) : EuclideanSpace ℝ (Fin (m + 1)))) y :=
    contMDiffAt_iff_contDiffAt.1 (((contMDiff_coe_sphere (m := ∞)
      (E := EuclideanSpace ℝ (Fin (m + 1))) (n := m)).comp hg).contMDiffAt.comp y
        (contMDiffAt_sphereDir hy))
  exact (h1.exp.mul (contDiffAt_norm ℝ hy)).smul h2

end Canon

end
