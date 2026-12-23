/-
Round shells and radial maps of the plane about a point.
-/
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Round shells and radial maps

## Main definitions

* `Manifold.shellMap w h`: the shell about `w`, `(z, t) ↦ w + h t • z`.
* `Manifold.radialAbout w h`: the radial map about `w` with new distance `h`.

## Main results

* `Manifold.isLocalDiffeomorph_shellMap`.
* `Manifold.exists_radiusBlend`: a radius which is a given one near zero and the identity far out.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Real

noncomputable section

namespace Manifold

variable {w ζ : ℂ} {h k : ℝ → ℝ}

/-- The shell about `w` whose radius at height `t` is `h t`. -/
def shellMap (w : ℂ) (h : ℝ → ℝ) (q : Circle × ℝ) : ℂ :=
  w + ((h q.2 : ℝ) : ℂ) * q.1

/-- The map which moves the point at distance `r` from `w` on its ray to distance `h r`. -/
def radialAbout (w : ℂ) (h : ℝ → ℝ) (ζ : ℂ) : ℂ :=
  w + (h ‖ζ - w‖ / ‖ζ - w‖ : ℝ) * (ζ - w)

/-- The distance of the shell. -/
theorem norm_shellMap_sub {q : Circle × ℝ} (hq : 0 ≤ h q.2) : ‖shellMap w h q - w‖ = h q.2 := by
  rw [shellMap, add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one,
    Complex.norm_of_nonneg hq]

/-- A shell of injective positive radius is injective. -/
theorem injective_shellMap (hi : Injective h) (hp : ∀ t, 0 < h t) : Injective (shellMap w h) :=
  fun q q' e => by
    have h1 : h q.2 = h q'.2 := by
      rw [← norm_shellMap_sub (hp q.2).le, ← norm_shellMap_sub (hp q'.2).le, e]
    rw [shellMap, shellMap, h1] at e
    exact Prod.ext (Subtype.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (hp q'.2).ne')
      (add_left_cancel e))) (hi h1)

/-- The smoothness of a shell. -/
theorem contMDiff_shellMap (hh : ContDiff ℝ ∞ h) :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞ (shellMap w h) := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  have h1 : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℂ) ∞
      fun q : Circle × ℝ => (q.2, (q.1 : ℂ)) :=
    contMDiff_snd.prodMk_space (contMDiff_coe_sphere.comp contMDiff_fst)
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℂ => w + ((h p.1 : ℝ) : ℂ) * p.2 :=
    contDiff_const.add ((Complex.ofRealCLM.contDiff.comp (hh.comp contDiff_fst)).mul contDiff_snd)
  exact h2.contMDiff.comp h1

/-- A shell whose radius is positive and regular is a local diffeomorphism. -/
theorem isLocalDiffeomorph_shellMap (hh : ContDiff ℝ ∞ h) (hp : ∀ t, 0 < h t)
    (hd : ∀ t, deriv h t ≠ 0) :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞ (shellMap w h) := by
  rintro ⟨z, t⟩
  refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y => contMDiff_shellMap hh y) ?_
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
  set cov : ℝ × ℝ → Circle × ℝ := fun p => (Circle.exp p.1, p.2) with hcov
  have hcovs : ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ cov :=
    (contMDiff_circleExp.comp contDiff_fst.contMDiff).prodMk contDiff_snd.contMDiff
  have hcomp : shellMap w h ∘ cov = fun p => w + polar 1 (h p.2, p.1) := funext fun p => by
    simp [shellMap, hcov, polar, Circle.coe_exp]
  have hlin : HasFDerivAt (fun p : ℝ × ℝ => (h p.2, p.1))
      ((deriv h t • ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ))
      (θ, t) :=
    (((hh.differentiable (by simp) t).hasDerivAt).comp_hasFDerivAt (θ, t) hasFDerivAt_snd).prodMk
      hasFDerivAt_fst
  have hd' : HasFDerivAt (fun p : ℝ × ℝ => w + polar 1 (h p.2, p.1))
      ((polarFDeriv 1 (h t, θ)).comp
        ((deriv h t • ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)))
      (θ, t) := by
    have hp1 := hasFDerivAt_polar 1 (h t, θ)
    exact (HasFDerivAt.comp (θ, t) hp1 hlin).const_add w
  have hsurj : Surjective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (shellMap w h ∘ cov) (θ, t)) := by
    rw [hcomp, mfderiv_eq_fderiv, hd'.fderiv]
    exact (bijective_polarFDeriv (p := (h t, θ)) one_ne_zero (hp t).ne').2.comp fun p =>
      ⟨(p.2, p.1 / deriv h t), Prod.ext (by simp [mul_div_cancel₀ _ (hd t)]) rfl⟩
  rw [mfderiv_comp (θ, t) ((contMDiff_shellMap hh).mdifferentiableAt (by simp))
    (hcovs.mdifferentiableAt (by simp))] at hsurj
  have hs' : Surjective (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) (shellMap w h) (Circle.exp θ, t)) :=
    fun y =>
      let ⟨x, hx⟩ := hsurj y
      ⟨_, hx⟩
  set D : EuclideanSpace ℝ (Fin 1) × ℝ →L[ℝ] ℂ :=
    mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) (shellMap w h) (Circle.exp θ, t)
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := D.toLinearMap) (by simp [Complex.finrank_real_complex])).2 hs', hs'⟩

/-- The new distance. -/
theorem norm_radialAbout_sub (hζ : ζ ≠ w) (h0 : 0 ≤ h ‖ζ - w‖) :
    ‖radialAbout w h ζ - w‖ = h ‖ζ - w‖ := by
  rw [radialAbout, add_sub_cancel_left, norm_mul,
    Complex.norm_of_nonneg (div_nonneg h0 (norm_nonneg _)),
    div_mul_cancel₀ _ (norm_ne_zero_iff.2 (sub_ne_zero.2 hζ))]

/-- Radial maps compose by their radii. -/
theorem radialAbout_radialAbout (hζ : ζ ≠ w) (h0 : 0 < h ‖ζ - w‖)
    (hk : k (h ‖ζ - w‖) = ‖ζ - w‖) : radialAbout w k (radialAbout w h ζ) = ζ := by
  rw [radialAbout, norm_radialAbout_sub hζ h0.le, hk, radialAbout, add_sub_cancel_left]
  have hn : ‖ζ - w‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hζ)
  rw [← mul_assoc, ← Complex.ofReal_mul,
    show ‖ζ - w‖ / h ‖ζ - w‖ * (h ‖ζ - w‖ / ‖ζ - w‖) = 1 by field_simp, Complex.ofReal_one,
    one_mul, add_sub_cancel]

/-- Where the radius is the distance, the radial map fixes the point. -/
theorem radialAbout_of_eq (hζ : ζ ≠ w) (hh : h ‖ζ - w‖ = ‖ζ - w‖) : radialAbout w h ζ = ζ := by
  rw [radialAbout, hh, div_self (norm_ne_zero_iff.2 (sub_ne_zero.2 hζ)), Complex.ofReal_one,
    one_mul, add_sub_cancel]

/-- Where the radius is smooth, so is the radial map away from the centre. -/
theorem contMDiffAt_radialAbout (hζ : ζ ≠ w) (hh : ContDiffAt ℝ ∞ h ‖ζ - w‖) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (radialAbout w h) ζ := by
  have hn : ContDiffAt ℝ ∞ (fun y : ℂ => ‖y - w‖) ζ :=
    (contDiffAt_norm ℝ (sub_ne_zero.2 hζ)).comp ζ (contDiffAt_id.sub contDiffAt_const)
  refine ContDiffAt.contMDiffAt (contDiffAt_const.add ?_)
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp ζ
    ((hh.comp ζ hn).div hn (norm_ne_zero_iff.2 (sub_ne_zero.2 hζ)))).mul
      (contDiffAt_id.sub contDiffAt_const)

/-- **A radius blended to the identity.**  A regular radius `h` with `h 0 = r₀` and values below
`r₀ + δ` agrees up to `r₀ + δ` with a radius which is the identity beyond `r₀ + 2 δ` and carries
the positive reals diffeomorphically to those beyond `r₀`. -/
theorem exists_radiusBlend (hh : ContDiff ℝ ∞ h) (hd : ∀ t, 0 < deriv h t) {r₀ δ : ℝ}
    (hr : 0 ≤ r₀) (hδ : 0 < δ) (h0 : h 0 = r₀) (hb : ∀ t, h t < r₀ + δ) :
    ∃ u v : ℝ → ℝ, ContDiff ℝ ∞ u ∧ (∀ r ≤ r₀ + δ, u r = h r) ∧
      (∀ r, r₀ + 2 * δ ≤ r → u r = r) ∧ (∀ r, 0 < r → r₀ < u r ∧ v (u r) = r) ∧
      ∀ y, r₀ < y → 0 < v y ∧ u (v y) = y ∧ ContDiffAt ℝ ∞ v y := by
  set χ : ℝ → ℝ := fun r => smoothTransition ((r - (r₀ + δ)) / δ)
  have hχs : ContDiff ℝ ∞ χ :=
    smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const δ)
  have hχm : Monotone χ := fun x y hxy =>
    smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) hδ.le)
  have hχ0 : ∀ r ≤ r₀ + δ, χ r = 0 := fun r hr' =>
    smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)
  have hχ1 : ∀ r, r₀ + 2 * δ ≤ r → χ r = 1 := fun r hr' =>
    smoothTransition.one_of_one_le (by rw [le_div_iff₀ hδ]; linarith)
  set u : ℝ → ℝ := fun r => (1 - χ r) * h r + χ r * r with hu
  have hus : ContDiff ℝ ∞ u := ((contDiff_const.sub hχs).mul hh).add (hχs.mul contDiff_id)
  have hu1 : ∀ r ≤ r₀ + δ, u r = h r := fun r hr' => by simp [hu, hχ0 r hr']
  have hu2 : ∀ r, r₀ + 2 * δ ≤ r → u r = r := fun r hr' => by simp [hu, hχ1 r hr']
  have hud : ∀ r, 0 < deriv u r := fun r => by
    have hχd : HasDerivAt χ (deriv χ r) r := (hχs.differentiable (by simp) r).hasDerivAt
    have hd' : HasDerivAt u
        (-deriv χ r * h r + (1 - χ r) * deriv h r + (deriv χ r * r + χ r * 1)) r :=
      ((hχd.const_sub 1).mul (hh.differentiable (by simp) r).hasDerivAt).add
        (hχd.mul (hasDerivAt_id r))
    rw [hd'.deriv]
    have h1 : 0 ≤ χ r ∧ χ r ≤ 1 := ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
    have h3 : 0 ≤ deriv χ r * (r - h r) := by
      rcases le_or_gt r (r₀ + δ) with hle | hlt
      · have : deriv χ r = 0 := IsLocalMin.deriv_eq_zero
          (Eventually.of_forall fun x => (hχ0 r hle).trans_le (smoothTransition.nonneg _))
        rw [this, zero_mul]
      · exact mul_nonneg hχm.deriv_nonneg (by linarith [hb r])
    rcases h1.1.eq_or_lt with h0' | h0'
    · rw [← h0']
      nlinarith [hd r]
    · nlinarith [mul_nonneg (sub_nonneg.2 h1.2) (hd r).le]
  have hum : StrictMono u := strictMono_of_deriv_pos hud
  have hu0 : u 0 = r₀ := by rw [hu1 0 (by linarith), h0]
  have honto : ∀ y, r₀ < y → ∃ r, 0 < r ∧ u r = y := fun y hy => by
    obtain ⟨r, hr', rfl⟩ := intermediate_value_Icc (a := 0) (b := max y (r₀ + 2 * δ))
      (le_max_of_le_right (by linarith)) hus.continuous.continuousOn
      (show y ∈ Icc _ _ from
        ⟨hu0 ▸ hy.le, by rw [hu2 _ (le_max_right _ _)]; exact le_max_left _ _⟩)
    exact ⟨r, hr'.1.lt_of_ne fun e => by rw [← e, hu0] at hy; exact lt_irrefl _ hy, rfl⟩
  refine ⟨u, invFunOn u (Ioi 0), hus, hu1, hu2,
    fun r hr' => ⟨hu0 ▸ hum hr', hum.injective.injOn.leftInvOn_invFunOn hr'⟩, fun y hy => ?_⟩
  obtain ⟨r, hr', rfl⟩ := honto y hy
  rw [hum.injective.injOn.leftInvOn_invFunOn (show r ∈ Ioi (0 : ℝ) from hr')]
  refine ⟨hr', rfl, contMDiffAt_iff_contDiffAt.1
    (isLocalDiffeomorphAt_invFunOn isOpen_Ioi hum.injective.injOn hr'
      (isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
        (Eventually.of_forall fun x => hus.contMDiff x) ?_)).contMDiffAt⟩
  rw [mfderiv_eq_fderiv, ← toSpanSingleton_deriv]
  show Bijective fun x : ℝ => x * deriv u r
  exact ⟨fun x x' e => mul_right_cancel₀ (hud r).ne' e,
    fun y => ⟨y / deriv u r, div_mul_cancel₀ y (hud r).ne'⟩⟩

end Manifold

end
