/-
Boosts and stretchings of the unit sphere.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Boosts and stretchings of the unit sphere

For a unit vector `v` and numbers with `b ^ 2 - a ^ 2 = 1`, `0 < b`, the boost
`y ↦ (y + (a + (b - 1) ⟪v, y⟫) v) / (b + a ⟪v, y⟫)` carries the unit sphere into itself; with
`a = sinh t`, `b = cosh t` it is a flow that pulls the sphere towards `v`.  For an orthonormal
pair `u₁`, `u₂` the normalised stretching by `exp t` of the plane of the pair is a flow of the
sphere that pulls towards the circle in this plane.

## Main definitions

* `Manifold.sphereBoost`, `Manifold.spherePull`, `Manifold.sphereStretch`.
-/

open Metric
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  {v u₁ u₂ : E} {a b a' b' : ℝ}

/-- The boost with the parameters `a`, `b` along `v`. -/
def boostVec (v : E) (a b : ℝ) (y : E) : E :=
  (b + a * ⟪v, y⟫)⁻¹ • (y + (a + (b - 1) * ⟪v, y⟫) • v)

/-- The inner product of a unit vector with a point of the sphere is between `-1` and `1`. -/
theorem inner_sphere_mem (hv : ‖v‖ = 1) (y : sphere (0 : E) 1) :
    -1 ≤ ⟪v, (y : E)⟫ ∧ ⟪v, (y : E)⟫ ≤ 1 := by
  have h := abs_real_inner_le_norm v (y : E)
  rw [hv, mem_sphere_zero_iff_norm.1 y.2, mul_one] at h
  exact abs_le.1 h

/-- The denominator of a boost is positive on the sphere. -/
theorem boost_denom_pos (hv : ‖v‖ = 1) (hab : b ^ 2 - a ^ 2 = 1) (hb : 0 < b)
    (y : sphere (0 : E) 1) : 0 < b + a * ⟪v, (y : E)⟫ := by
  obtain ⟨h1, h2⟩ := inner_sphere_mem hv y
  have ha : |a| < b := abs_lt_of_sq_lt_sq (by nlinarith) hb.le
  obtain ⟨h3, h4⟩ := abs_lt.1 ha
  rcases le_total 0 a with h | h <;> nlinarith

/-- A boost keeps the unit sphere. -/
theorem norm_boostVec (hv : ‖v‖ = 1) (hab : b ^ 2 - a ^ 2 = 1) (hb : 0 < b)
    (y : sphere (0 : E) 1) : ‖boostVec v a b y‖ = 1 := by
  have hD := boost_denom_pos hv hab hb y
  rw [boostVec, norm_smul, norm_inv, Real.norm_of_nonneg hD.le, inv_mul_eq_one₀ hD.ne']
  refine (sq_eq_sq₀ hD.le (norm_nonneg _)).1 (Eq.symm ?_)
  rw [norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hv,
    mem_sphere_zero_iff_norm.1 y.2, real_inner_comm v (y : E)]
  linear_combination (⟪v, (y : E)⟫ ^ 2 - 1) * hab

/-- The boost of the unit sphere with the parameters `a`, `b` along `v`. -/
def sphereBoost (hv : ‖v‖ = 1) (hab : b ^ 2 - a ^ 2 = 1) (hb : 0 < b) (y : sphere (0 : E) 1) :
    sphere (0 : E) 1 :=
  ⟨boostVec v a b y, mem_sphere_zero_iff_norm.2 (norm_boostVec hv hab hb y)⟩

variable (hv : ‖v‖ = 1) (hab : b ^ 2 - a ^ 2 = 1) (hb : 0 < b)

/-- The component along `v` of a boosted point. -/
theorem inner_sphereBoost (y : sphere (0 : E) 1) :
    ⟪v, (sphereBoost hv hab hb y : E)⟫ =
      (a + b * ⟪v, (y : E)⟫) / (b + a * ⟪v, (y : E)⟫) := by
  show ⟪v, boostVec v a b y⟫ = _
  rw [boostVec, inner_smul_right, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq,
    hv]
  ring

/-- The component of a boosted point along a vector at right angles to `v`. -/
theorem inner_sphereBoost_of_orthogonal {u : E} (hu : ⟪u, v⟫ = 0) (y : sphere (0 : E) 1) :
    ⟪u, (sphereBoost hv hab hb y : E)⟫ = ⟪u, (y : E)⟫ / (b + a * ⟪v, (y : E)⟫) := by
  show ⟪u, boostVec v a b y⟫ = _
  rw [boostVec, inner_smul_right, inner_add_right, inner_smul_right, hu]
  ring

/-- Boosts along one vector compose as their matrices. -/
theorem sphereBoost_comp (hab' : b' ^ 2 - a' ^ 2 = 1) (hb' : 0 < b')
    (hc : (b * b' + a * a') ^ 2 - (a * b' + a' * b) ^ 2 = 1) (hc0 : 0 < b * b' + a * a')
    (y : sphere (0 : E) 1) :
    sphereBoost hv hab hb (sphereBoost hv hab' hb' y) = sphereBoost hv hc hc0 y := by
  refine Subtype.ext ?_
  have hD := (boost_denom_pos hv hab' hb' y).ne'
  have hD2 := (boost_denom_pos hv hab hb (sphereBoost hv hab' hb' y)).ne'
  have hi := inner_sphereBoost hv hab' hb' y
  have hD3 := (boost_denom_pos hv hc hc0 y).ne'
  rw [hi] at hD2
  show boostVec v a b (sphereBoost hv hab' hb' y : E) = boostVec v _ _ (y : E)
  rw [boostVec, hi]
  show _ • (boostVec v a' b' y + _ • v) = _
  simp only [boostVec, smul_add, smul_smul, add_assoc, ← add_smul]
  congr 1
  · congr 1
    field_simp
    ring
  · congr 1
    field_simp
    ring

/-- A boost of a smooth family of parameters is smooth. -/
theorem contMDiff_sphereBoost [Fact (Module.finrank ℝ E = n + 1)] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {a b : F → ℝ} (ha : ContDiff ℝ ∞ a)
    (hb' : ContDiff ℝ ∞ b) (hab : ∀ p, b p ^ 2 - a p ^ 2 = 1) (hb : ∀ p, 0 < b p) :
    ContMDiff (𝓘(ℝ, F).prod (𝓡 n)) (𝓡 n) ∞
      fun q : F × sphere (0 : E) 1 => sphereBoost hv (hab q.1) (hb q.1) q.2 := by
  have h : ContMDiff (𝓘(ℝ, F).prod (𝓡 n)) 𝓘(ℝ, E) ∞
      fun q : F × sphere (0 : E) 1 => boostVec v (a q.1) (b q.1) q.2 := by
    intro q
    have h1 : ContMDiffAt (𝓘(ℝ, F).prod (𝓡 n)) 𝓘(ℝ, F × E) ∞
        (fun q : F × sphere (0 : E) 1 => (q.1, (q.2 : E))) q :=
      contMDiffAt_fst.prodMk_space (contMDiff_coe_sphere.contMDiffAt.comp q contMDiffAt_snd)
    have h2 : ContDiffAt ℝ ∞ (fun r : F × E => boostVec v (a r.1) (b r.1) r.2)
        (q.1, (q.2 : E)) := by
      have hin : ContDiffAt ℝ ∞ (fun r : F × E => ⟪v, r.2⟫) (q.1, (q.2 : E)) :=
        contDiffAt_const.inner ℝ contDiffAt_snd
      exact (((hb'.contDiffAt.comp _ contDiffAt_fst).add
        ((ha.contDiffAt.comp _ contDiffAt_fst).mul hin)).inv
          (boost_denom_pos hv (hab q.1) (hb q.1) q.2).ne').smul
        (contDiffAt_snd.add ((((ha.contDiffAt.comp _ contDiffAt_fst)).add
          (((hb'.contDiffAt.comp _ contDiffAt_fst).sub contDiffAt_const).mul hin)).smul
            contDiffAt_const))
    exact ContMDiffAt.comp q h2.contMDiffAt h1
  exact ContMDiff.codRestrict_sphere h _

/-- A boost is a smooth map of the sphere. -/
theorem contMDiff_sphereBoost_apply [Fact (Module.finrank ℝ E = n + 1)] :
    ContMDiff (𝓡 n) (𝓡 n) ∞ (sphereBoost hv hab hb) :=
  (contMDiff_sphereBoost (F := ℝ) hv (a := fun _ => a) (b := fun _ => b) contDiff_const
    contDiff_const (fun _ => hab) fun _ => hb).comp
      ((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_id)

/-- Opposite boosts are inverse to each other. -/
theorem sphereBoost_sphereBoost_of_neg (hab' : b ^ 2 - a' ^ 2 = 1) (ha : a' = -a)
    (y : sphere (0 : E) 1) : sphereBoost hv hab hb (sphereBoost hv hab' hb y) = y := by
  subst ha
  have h1 : b * b + a * -a = 1 := by linear_combination hab
  have h0 : a * b + -a * b = 0 := by ring
  rw [sphereBoost_comp hv hab hb hab' hb (by rw [h1, h0]; norm_num) (by rw [h1]; norm_num)]
  refine Subtype.ext ?_
  show boostVec v _ _ (y : E) = _
  rw [boostVec, h1, h0]
  simp

/-- The flow of the sphere that pulls towards `v`. -/
def spherePull (hv : ‖v‖ = 1) (t : ℝ) : sphere (0 : E) 1 → sphere (0 : E) 1 :=
  sphereBoost hv (Real.cosh_sq_sub_sinh_sq t) (Real.cosh_pos t)

/-- The pull at time `0` is the identity. -/
theorem spherePull_zero (y : sphere (0 : E) 1) : spherePull hv 0 y = y :=
  Subtype.ext (by simp [spherePull, sphereBoost, boostVec])

/-- The pulls form a flow. -/
theorem spherePull_add (s t : ℝ) (y : sphere (0 : E) 1) :
    spherePull hv (s + t) y = spherePull hv s (spherePull hv t y) := by
  rw [spherePull, spherePull, spherePull, sphereBoost_comp hv _ _ _ _ (by
      rw [← Real.cosh_add, mul_comm (Real.sinh t), ← Real.sinh_add]
      exact Real.cosh_sq_sub_sinh_sq _)
    (by rw [← Real.cosh_add]; exact Real.cosh_pos _)]
  congr 1
  · rw [Real.sinh_add]; ring
  · rw [Real.cosh_add]

/-- The flow of the pull is smooth. -/
theorem contMDiff_spherePull [Fact (Module.finrank ℝ E = n + 1)] :
    ContMDiff (𝓘(ℝ).prod (𝓡 n)) (𝓡 n) ∞
      fun q : ℝ × sphere (0 : E) 1 => spherePull hv q.1 q.2 :=
  contMDiff_sphereBoost hv Real.contDiff_sinh Real.contDiff_cosh Real.cosh_sq_sub_sinh_sq
    Real.cosh_pos

/-- The square of the component in the plane of two vectors. -/
def planeSq (u₁ u₂ y : E) : ℝ := ⟪u₁, y⟫ ^ 2 + ⟪u₂, y⟫ ^ 2

/-- The stretching by `exp t` of the plane of two vectors, normalised. -/
def stretchVec (u₁ u₂ : E) (t : ℝ) (y : E) : E :=
  (√(1 + (Real.exp t ^ 2 - 1) * planeSq u₁ u₂ y))⁻¹ •
    (y + ((Real.exp t - 1) * ⟪u₁, y⟫) • u₁ + ((Real.exp t - 1) * ⟪u₂, y⟫) • u₂)

variable (h₁ : ‖u₁‖ = 1) (h₂ : ‖u₂‖ = 1) (h₁₂ : ⟪u₁, u₂⟫ = 0)

include h₁ h₂ h₁₂

/-- The component of a point of the sphere in an orthonormal plane is at most `1`. -/
theorem planeSq_le_one (y : sphere (0 : E) 1) : planeSq u₁ u₂ (y : E) ≤ 1 := by
  have h := sq_nonneg ‖(y : E) - (⟪u₁, (y : E)⟫ • u₁ + ⟪u₂, (y : E)⟫ • u₂)‖
  have e : ⟪(y : E), ⟪u₁, (y : E)⟫ • u₁ + ⟪u₂, (y : E)⟫ • u₂⟫ =
      ⟪u₁, (y : E)⟫ ^ 2 + ⟪u₂, (y : E)⟫ ^ 2 := by
    rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_comm u₁ (y : E),
      real_inner_comm u₂ (y : E)]
    ring
  simp only [norm_sub_sq_real, e, norm_add_sq_real, inner_smul_left, inner_smul_right, norm_smul,
    mul_pow, Real.norm_eq_abs, sq_abs, h₁, h₂, h₁₂, mem_sphere_zero_iff_norm.1 y.2,
    conj_trivial] at h
  unfold planeSq
  nlinarith

/-- The components of a point of the sphere along a unit vector and in an orthonormal plane at
right angles to it have squares with sum at most `1`. -/
theorem sq_inner_add_planeSq_le_one {u : E} (hu : ‖u‖ = 1) (hu₁ : ⟪u₁, u⟫ = 0)
    (hu₂ : ⟪u₂, u⟫ = 0) (y : sphere (0 : E) 1) :
    ⟪u, (y : E)⟫ ^ 2 + planeSq u₁ u₂ (y : E) ≤ 1 := by
  have h := sq_nonneg
    ‖(y : E) - (⟪u, (y : E)⟫ • u + ⟪u₁, (y : E)⟫ • u₁ + ⟪u₂, (y : E)⟫ • u₂)‖
  have e : ⟪(y : E), ⟪u, (y : E)⟫ • u + ⟪u₁, (y : E)⟫ • u₁ + ⟪u₂, (y : E)⟫ • u₂⟫ =
      ⟪u, (y : E)⟫ ^ 2 + ⟪u₁, (y : E)⟫ ^ 2 + ⟪u₂, (y : E)⟫ ^ 2 := by
    simp only [inner_add_right, inner_smul_right, real_inner_comm u (y : E),
      real_inner_comm u₁ (y : E), real_inner_comm u₂ (y : E)]
    ring
  have hu₁' : ⟪u, u₁⟫ = 0 := by rw [real_inner_comm]; exact hu₁
  have hu₂' : ⟪u, u₂⟫ = 0 := by rw [real_inner_comm]; exact hu₂
  simp only [norm_sub_sq_real, e, norm_add_sq_real, inner_add_left, inner_smul_left,
    inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, h₁, h₂, h₁₂, hu, hu₁', hu₂',
    mem_sphere_zero_iff_norm.1 y.2, conj_trivial] at h
  unfold planeSq
  nlinarith

/-- The number under the root in a stretching is positive on the sphere. -/
theorem stretch_radicand_pos (t : ℝ) (y : sphere (0 : E) 1) :
    0 < 1 + (Real.exp t ^ 2 - 1) * planeSq u₁ u₂ (y : E) := by
  have h := planeSq_le_one h₁ h₂ h₁₂ y
  have h0 : 0 ≤ planeSq u₁ u₂ (y : E) := by unfold planeSq; positivity
  have := Real.exp_pos t
  rcases le_total 1 (Real.exp t) with h' | h'
  · have : 0 ≤ Real.exp t ^ 2 - 1 := by nlinarith
    nlinarith [mul_nonneg this h0]
  · have : 0 ≤ 1 - Real.exp t ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h this, mul_pos ‹0 < Real.exp t› ‹0 < Real.exp t›]

/-- A stretching keeps the unit sphere. -/
theorem norm_stretchVec (t : ℝ) (y : sphere (0 : E) 1) : ‖stretchVec u₁ u₂ t y‖ = 1 := by
  have hN := stretch_radicand_pos h₁ h₂ h₁₂ t y
  rw [stretchVec, norm_smul, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    inv_mul_eq_one₀ (Real.sqrt_pos.2 hN).ne']
  refine (sq_eq_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _)).1 ?_
  rw [Real.sq_sqrt hN.le]
  simp only [norm_add_sq_real, inner_add_left, inner_smul_left, inner_smul_right, norm_smul,
    mul_pow, Real.norm_eq_abs, sq_abs, h₁, h₂, h₁₂, mem_sphere_zero_iff_norm.1 y.2,
    real_inner_comm _ (y : E), conj_trivial, planeSq]
  ring

/-- The flow of the sphere that stretches the plane of an orthonormal pair. -/
def sphereStretch (h₁ : ‖u₁‖ = 1) (h₂ : ‖u₂‖ = 1) (h₁₂ : ⟪u₁, u₂⟫ = 0) (t : ℝ)
    (y : sphere (0 : E) 1) : sphere (0 : E) 1 :=
  ⟨stretchVec u₁ u₂ t y, mem_sphere_zero_iff_norm.2 (norm_stretchVec h₁ h₂ h₁₂ t y)⟩

/-- The components of a stretched point. -/
theorem inner_sphereStretch (t : ℝ) (y : sphere (0 : E) 1) :
    (∀ u, ⟪u, u₁⟫ = 0 → ⟪u, u₂⟫ = 0 → ⟪u, (sphereStretch h₁ h₂ h₁₂ t y : E)⟫ =
      ⟪u, (y : E)⟫ / √(1 + (Real.exp t ^ 2 - 1) * planeSq u₁ u₂ (y : E))) ∧
    ⟪u₁, (sphereStretch h₁ h₂ h₁₂ t y : E)⟫ = Real.exp t * ⟪u₁, (y : E)⟫ /
      √(1 + (Real.exp t ^ 2 - 1) * planeSq u₁ u₂ (y : E)) ∧
    ⟪u₂, (sphereStretch h₁ h₂ h₁₂ t y : E)⟫ = Real.exp t * ⟪u₂, (y : E)⟫ /
      √(1 + (Real.exp t ^ 2 - 1) * planeSq u₁ u₂ (y : E)) := by
  refine ⟨fun u hu hu' => ?_, ?_, ?_⟩ <;>
    simp only [sphereStretch, stretchVec, inner_smul_right, inner_add_right,
      real_inner_self_eq_norm_sq, real_inner_comm u₁ u₂, *] <;> ring

/-- The square of the component in the plane of a stretched point. -/
theorem planeSq_sphereStretch (t : ℝ) (y : sphere (0 : E) 1) :
    planeSq u₁ u₂ (sphereStretch h₁ h₂ h₁₂ t y : E) = Real.exp t ^ 2 * planeSq u₁ u₂ (y : E) /
      (1 + (Real.exp t ^ 2 - 1) * planeSq u₁ u₂ (y : E)) := by
  obtain ⟨-, e1, e2⟩ := inner_sphereStretch h₁ h₂ h₁₂ t y
  rw [planeSq, e1, e2, div_pow, div_pow,
    Real.sq_sqrt (stretch_radicand_pos h₁ h₂ h₁₂ t y).le, planeSq]
  ring

/-- The stretching at time `0` is the identity. -/
theorem sphereStretch_zero (y : sphere (0 : E) 1) : sphereStretch h₁ h₂ h₁₂ 0 y = y :=
  Subtype.ext (by simp [sphereStretch, stretchVec])

/-- The stretchings form a flow. -/
theorem sphereStretch_add (s t : ℝ) (y : sphere (0 : E) 1) :
    sphereStretch h₁ h₂ h₁₂ (s + t) y =
      sphereStretch h₁ h₂ h₁₂ s (sphereStretch h₁ h₂ h₁₂ t y) := by
  refine Subtype.ext ?_
  have hN := stretch_radicand_pos h₁ h₂ h₁₂ t y
  have hN' := stretch_radicand_pos h₁ h₂ h₁₂ s (sphereStretch h₁ h₂ h₁₂ t y)
  obtain ⟨-, e1, e2⟩ := inner_sphereStretch h₁ h₂ h₁₂ t y
  have e3 := planeSq_sphereStretch h₁ h₂ h₁₂ t y
  set r := √(1 + (Real.exp t ^ 2 - 1) * planeSq u₁ u₂ (y : E)) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hN
  have hR : √(1 + (Real.exp (s + t) ^ 2 - 1) * planeSq u₁ u₂ (y : E)) =
      √(1 + (Real.exp s ^ 2 - 1) *
        planeSq u₁ u₂ (sphereStretch h₁ h₂ h₁₂ t y : E)) * r := by
    rw [hr, ← Real.sqrt_mul hN'.le]
    congr 1
    rw [e3, Real.exp_add, add_mul 1 _ (1 + _), mul_assoc, div_mul_cancel₀ _ hN.ne']
    ring
  show stretchVec u₁ u₂ (s + t) (y : E) = stretchVec u₁ u₂ s (sphereStretch h₁ h₂ h₁₂ t y : E)
  rw [stretchVec, stretchVec, e1, e2, hR]
  show _ = _ • (stretchVec u₁ u₂ t y + _ • u₁ + _ • u₂)
  rw [stretchVec, ← hr, Real.exp_add]
  match_scalars <;> field_simp <;> ring

/-- The flow of the stretching is smooth. -/
theorem contMDiff_sphereStretch [Fact (Module.finrank ℝ E = n + 1)] :
    ContMDiff (𝓘(ℝ).prod (𝓡 n)) (𝓡 n) ∞
      fun q : ℝ × sphere (0 : E) 1 => sphereStretch h₁ h₂ h₁₂ q.1 q.2 := by
  have h : ContMDiff (𝓘(ℝ).prod (𝓡 n)) 𝓘(ℝ, E) ∞
      fun q : ℝ × sphere (0 : E) 1 => stretchVec u₁ u₂ q.1 q.2 := by
    intro q
    have h1 : ContMDiffAt (𝓘(ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ × E) ∞
        (fun q : ℝ × sphere (0 : E) 1 => (q.1, (q.2 : E))) q :=
      contMDiffAt_fst.prodMk_space (contMDiff_coe_sphere.contMDiffAt.comp q contMDiffAt_snd)
    have h2 : ContDiffAt ℝ ∞ (fun r : ℝ × E => stretchVec u₁ u₂ r.1 r.2) (q.1, (q.2 : E)) := by
      have hin : ∀ u : E, ContDiffAt ℝ ∞ (fun r : ℝ × E => ⟪u, r.2⟫) (q.1, (q.2 : E)) :=
        fun u => contDiffAt_const.inner ℝ contDiffAt_snd
      have he : ContDiffAt ℝ ∞ (fun r : ℝ × E => Real.exp r.1) (q.1, (q.2 : E)) :=
        contDiffAt_fst.exp
      have hN := stretch_radicand_pos h₁ h₂ h₁₂ q.1 q.2
      exact (((contDiffAt_const.add (((he.pow 2).sub contDiffAt_const).mul
          (((hin u₁).pow 2).add ((hin u₂).pow 2)))).sqrt hN.ne').inv
            (Real.sqrt_pos.2 hN).ne').smul
        ((contDiffAt_snd.add (((he.sub contDiffAt_const).mul (hin u₁)).smul contDiffAt_const)).add
          (((he.sub contDiffAt_const).mul (hin u₂)).smul contDiffAt_const))
    exact ContMDiffAt.comp q h2.contMDiffAt h1
  exact ContMDiff.codRestrict_sphere h _

end Manifold

end
