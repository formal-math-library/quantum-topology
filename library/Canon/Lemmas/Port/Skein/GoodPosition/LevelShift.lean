import Canon.Lemmas.Port.Notions.Skein.FramedLink
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Canon.Lemmas.Port.Skein.Homotopy.SupportedIsotopy
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Shifts of levels and the diffeomorphisms of bands they give

A shift of levels is a diffeomorphism of the real line with positive derivative that is the
identity outside an interval. Such shifts of the levels of disjoint bands extend by the identity to
a diffeomorphism of the surface, as the closed strips are closed.
-/

noncomputable section

open Set Filter Bundle Function
open scoped Manifold ContDiff Topology

namespace Port.Skein

/-- A smooth self-map of the line with positive derivative that fixes the complement of an
interval. -/
structure LevelShift where
  /-- The map. -/
  toFun : ℝ → ℝ
  /-- The lower bound of the moved levels. -/
  lower : ℝ
  /-- The upper bound of the moved levels. -/
  upper : ℝ
  contDiff : ContDiff ℝ ∞ toFun
  deriv_pos : ∀ x, 0 < deriv toFun x
  eq_self : ∀ x ∉ Icc lower upper, toFun x = x

namespace LevelShift

variable (σ : LevelShift)

/-- A shift increases. -/
lemma strictMono : StrictMono σ.toFun := strictMono_of_deriv_pos σ.deriv_pos

/-- A shift is onto. -/
lemma surjective : Surjective σ.toFun := by
  refine σ.contDiff.continuous.surjective ?_ ?_
  · refine tendsto_id.congr' ?_
    filter_upwards [eventually_gt_atTop σ.upper] with x hx
    exact (σ.eq_self x fun h => hx.not_ge h.2).symm
  · refine tendsto_id.congr' ?_
    filter_upwards [eventually_lt_atBot σ.lower] with x hx
    exact (σ.eq_self x fun h => hx.not_ge h.1).symm

/-- The inverse map of a shift. -/
def inverse : ℝ → ℝ := (Equiv.ofBijective σ.toFun ⟨σ.strictMono.injective, σ.surjective⟩).symm

/-- The shift part way from `σ` to `τ`. -/
def interpolate (τ : LevelShift) (l : ℝ) (hl : l ∈ Icc (0 : ℝ) 1) : LevelShift where
  toFun x := (1 - l) * σ.toFun x + l * τ.toFun x
  lower := min σ.lower τ.lower
  upper := max σ.upper τ.upper
  contDiff := (contDiff_const.mul σ.contDiff).add (contDiff_const.mul τ.contDiff)
  deriv_pos x := by
    have h : HasDerivAt (fun x => (1 - l) * σ.toFun x + l * τ.toFun x)
        ((1 - l) * deriv σ.toFun x + l * deriv τ.toFun x) x :=
      (((σ.contDiff.differentiable (by simp)) x).hasDerivAt.const_mul _).add
        (((τ.contDiff.differentiable (by simp)) x).hasDerivAt.const_mul _)
    rw [h.deriv]
    rcases eq_or_lt_of_le hl.1 with h0 | h0
    · rw [← h0]
      simpa using σ.deriv_pos x
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [hl.2]) (σ.deriv_pos x).le)
        (mul_pos h0 (τ.deriv_pos x))
  eq_self x hx := by
    rw [σ.eq_self x fun h => hx ⟨(min_le_left _ _).trans h.1, h.2.trans (le_max_left _ _)⟩,
      τ.eq_self x fun h => hx ⟨(min_le_right _ _).trans h.1, h.2.trans (le_max_right _ _)⟩]
    ring

/-- The shift that moves nothing. -/
protected def refl : LevelShift where
  toFun := id
  lower := 0
  upper := 0
  contDiff := contDiff_id
  deriv_pos _ := by simp
  eq_self _ _ := rfl

/-- A shift translates a given interval of levels, moving only levels whose distance from its
centre is at most proportional to the translation and the width, up to any positive slack. -/
lemma exists_forall_exists_translate : ∃ C : ℝ, 0 ≤ C ∧ ∀ a c η W : ℝ, 0 < η → 0 ≤ W →
    ∃ σ : LevelShift, (∀ x ∈ Icc (a - W) (a + W), σ.toFun x = x + (c - a)) ∧
      σ.lower = a - 2 * (2 * (C * |c - a|) + η + W) ∧
      σ.upper = a + 2 * (2 * (C * |c - a|) + η + W) := by
  set θ : ℝ → ℝ := Real.smoothTransition
  have hθ : ContDiff ℝ ∞ θ := Real.smoothTransition.contDiff
  have hθd : ∀ x, HasDerivAt θ (deriv θ x) x := fun x =>
    ((hθ.differentiable (by simp)) x).hasDerivAt
  obtain ⟨C, hC⟩ := (show HasCompactSupport (deriv θ) from
    HasCompactSupport.intro (isCompact_Icc (a := (0 : ℝ)) (b := 1)) fun x hx => by
      rcases lt_or_gt_of_ne (show x ≠ 0 from fun h => hx (by simp [h])) with h | h
      · have : θ =ᶠ[𝓝 x] fun _ => 0 := by
          filter_upwards [Iio_mem_nhds h] with y hy
          exact Real.smoothTransition.zero_of_nonpos hy.le
        rw [this.deriv_eq, deriv_const]
      · have h1 : 1 < x := lt_of_not_ge fun h1 => hx ⟨h.le, h1⟩
        have : θ =ᶠ[𝓝 x] fun _ => 1 := by
          filter_upwards [Ioi_mem_nhds h1] with y hy
          exact Real.smoothTransition.one_of_one_le hy.le
        rw [this.deriv_eq, deriv_const]).exists_bound_of_continuous
    (contDiff_infty_iff_deriv.1 hθ).2.continuous
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  refine ⟨C, hC0, fun a c η W hη hW => ?_⟩
  set d := c - a
  set R := 2 * (C * |d|) + η + W
  have hR : 0 < R := by positivity
  set u : ℝ → ℝ := fun x => (x - a) / R + 2
  set v : ℝ → ℝ := fun x => (a - x) / R + 2
  set ψ : ℝ → ℝ := fun x => θ (u x) * θ (v x)
  have hψ : ∀ x, HasDerivAt ψ (deriv θ (u x) * R⁻¹ * θ (v x) +
      θ (u x) * (deriv θ (v x) * -R⁻¹)) x := fun x => by
    refine ((hθd _).comp x ?_).mul ((hθd _).comp x ?_)
    · simpa [u, div_eq_mul_inv] using (((hasDerivAt_id x).sub_const a).div_const R).add_const (2:ℝ)
    · simpa [v, div_eq_mul_inv, neg_div] using
        (((hasDerivAt_id x).const_sub a).div_const R).add_const (2 : ℝ)
  refine ⟨⟨fun x => x + d * ψ x, a - 2 * R, a + 2 * R, ?_, fun x => ?_, fun x hx => ?_⟩, ?_,
    rfl, rfl⟩
  · exact contDiff_id.add (contDiff_const.mul ((hθ.comp (by fun_prop)).mul (hθ.comp (by fun_prop))))
  · rw [((hasDerivAt_id' x).fun_add ((hψ x).const_mul d)).deriv]
    have hb : ∀ y z, |deriv θ y * R⁻¹ * θ z| ≤ C * R⁻¹ := fun y z => by
      rw [abs_mul, abs_mul, abs_of_pos (inv_pos.2 hR),
        abs_of_nonneg (Real.smoothTransition.nonneg z)]
      exact mul_le_of_le_one_right (by positivity) (Real.smoothTransition.le_one z) |>.trans
        (mul_le_mul_of_nonneg_right (hC y) (by positivity))
    have h := abs_sub (deriv θ (u x) * R⁻¹ * θ (v x)) (deriv θ (v x) * R⁻¹ * θ (u x))
    have h₁ := hb (u x) (v x)
    have h₂ := hb (v x) (u x)
    have hlt : |d| * (2 * (C * R⁻¹)) < 1 := by
      rw [show |d| * (2 * (C * R⁻¹)) = 2 * (C * |d|) / R by ring, div_lt_one hR]
      simp only [R]
      linarith
    have := neg_abs_le (d * (deriv θ (u x) * R⁻¹ * θ (v x) +
      θ (u x) * (deriv θ (v x) * -R⁻¹)))
    have hle : |d * (deriv θ (u x) * R⁻¹ * θ (v x) + θ (u x) * (deriv θ (v x) * -R⁻¹))| ≤
        |d| * (2 * (C * R⁻¹)) := by
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg d)
      rw [show θ (u x) * (deriv θ (v x) * -R⁻¹) = -(deriv θ (v x) * R⁻¹ * θ (u x)) by ring,
        ← sub_eq_add_neg]
      linarith
    linarith
  · have : θ (u x) * θ (v x) = 0 := by
      rw [mem_Icc, not_and_or, not_le, not_le] at hx
      rcases hx with h | h
      · rw [show θ (u x) = 0 from Real.smoothTransition.zero_of_nonpos (by
          show (x - a) / R + 2 ≤ 0
          rw [div_add' _ _ _ hR.ne', div_nonpos_iff]
          exact .inr ⟨by linarith, hR.le⟩), zero_mul]
      · rw [show θ (v x) = 0 from Real.smoothTransition.zero_of_nonpos (by
          show (a - x) / R + 2 ≤ 0
          rw [div_add' _ _ _ hR.ne', div_nonpos_iff]
          exact .inr ⟨by linarith, hR.le⟩), mul_zero]
    simp [ψ, this]
  · intro x hx
    have hWR : W ≤ R := by
      have : 0 ≤ C * |d| := by positivity
      simp only [R]
      linarith
    have hu : 1 ≤ u x := by
      show 1 ≤ (x - a) / R + 2
      rw [div_add' _ _ _ hR.ne', le_div_iff₀ hR]
      linarith [hx.1]
    have hv : 1 ≤ v x := by
      show 1 ≤ (a - x) / R + 2
      rw [div_add' _ _ _ hR.ne', le_div_iff₀ hR]
      linarith [hx.2]
    simp [ψ, θ, Real.smoothTransition.one_of_one_le hu, Real.smoothTransition.one_of_one_le hv, d]

/-- A shift that translates a given interval of levels. -/
lemma exists_translate (a c : ℝ) {W : ℝ} (hW : 0 ≤ W) :
    ∃ σ : LevelShift, ∀ x ∈ Icc (a - W) (a + W), σ.toFun x = x + (c - a) :=
  let ⟨_, _, h⟩ := exists_forall_exists_translate
  let ⟨σ, hσ, _⟩ := h a c 1 W one_pos hW
  ⟨σ, hσ⟩

/-- A shift taking any given level to any other. -/
lemma exists_shift (a c : ℝ) : ∃ σ : LevelShift, σ.toFun a = c :=
  let ⟨σ, hσ⟩ := exists_translate a c le_rfl
  ⟨σ, by simpa using hσ a (by simp)⟩

end LevelShift

end Port.Skein
