import Canon.Lemmas.PlanarDomain.Profile
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-!
# Polar collars of round circles in the complex plane

For a centre `a : ℂ` and a radius `r > 0`, the map `(t, w) ↦ a + r κ(t) w` is a diffeomorphism of
the cylinder `ℝ × Circle` onto the open annulus `r / 2 < ‖z - a‖ < 3 r / 2`; the circle `t = 0`
goes to the circle of radius `r`, and `t ≥ 0` to the outer half of the annulus.  This file defines
the map, its inverse, and proves that both are smooth.
-/

open Set Metric
open scoped ContDiff Manifold

namespace PlanarDomain

/-- The direction `z / ‖z‖` of a complex number as a point of the unit circle; by convention the
direction of `0` is `1`. -/
noncomputable def dir (z : ℂ) : Circle :=
  if h : z = 0 then 1 else
    ⟨z / (‖z‖ : ℂ), mem_sphere_zero_iff_norm.2 (by
      rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 h)])⟩

/-- The direction of a non-zero complex number, as a complex number. -/
theorem coe_dir {z : ℂ} (hz : z ≠ 0) : (dir z : ℂ) = z / (‖z‖ : ℂ) := by
  simp [dir, hz]

/-- The map `w ↦ w / ‖w‖` is smooth away from the origin. -/
theorem contDiffAt_div_norm {z : ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (fun w : ℂ => w / ((‖w‖ : ℝ) : ℂ)) z := by
  have h1 : ContDiffAt ℝ ∞ (fun w : ℂ => ((‖w‖ : ℝ) : ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z (contDiffAt_norm ℝ hz)
  have h2 : ContDiffAt ℝ ∞ (fun w : ℂ => (((‖w‖ : ℝ) : ℂ))⁻¹) z :=
    h1.inv (by exact_mod_cast norm_ne_zero_iff.2 hz)
  simp only [div_eq_mul_inv]
  exact contDiffAt_id.mul h2

/-- The direction map is smooth away from the origin, as a map into the circle. -/
theorem contMDiffAt_dir {z : ℂ} (hz : z ≠ 0) : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 1) ∞ dir z := by
  have hfact := finrank_real_complex_fact'
  let U : TopologicalSpace.Opens ℂ := ⟨{w | w ≠ 0}, isOpen_ne⟩
  have hg : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun w : U => (w : ℂ) / ((‖(w : ℂ)‖ : ℝ) : ℂ)) := by
    intro w
    refine (contMDiffAt_subtype_iff (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ)) (U := U)
      (f := fun w : ℂ => w / ((‖w‖ : ℝ) : ℂ)) (x := w)).2 ?_
    exact (contDiffAt_div_norm w.2).contMDiffAt
  have hmem : ∀ w : U, (w : ℂ) / ((‖(w : ℂ)‖ : ℝ) : ℂ) ∈ sphere (0 : ℂ) 1 := by
    intro w
    have hw : (w : ℂ) ≠ 0 := w.2
    rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, norm_norm,
      div_self (norm_ne_zero_iff.2 hw)]
  have h : ContMDiff 𝓘(ℝ, ℂ) (𝓡 1) ∞ (Set.codRestrict _ _ hmem) :=
    ContMDiff.codRestrict_sphere (n := 1) hg hmem
  have heq : (fun w : U => dir (w : ℂ)) = Set.codRestrict _ _ hmem := by
    funext w
    have hw : (w : ℂ) ≠ 0 := w.2
    apply Circle.ext
    rw [coe_dir hw]
    rfl
  have h2 : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 1) ∞ (fun w : U => dir (w : ℂ)) ⟨z, hz⟩ := by
    rw [heq]
    exact h _
  exact (contMDiffAt_subtype_iff (I := 𝓘(ℝ, ℂ)) (I' := 𝓡 1) (U := U) (f := dir)
    (x := ⟨z, hz⟩)).1 h2

/-- The direction of a positive multiple of a point of the circle is that point. -/
theorem dir_mul_coe {c : ℝ} (hc : 0 < c) (w : Circle) : dir ((c : ℂ) * (w : ℂ)) = w := by
  have hne : (c : ℂ) * (w : ℂ) ≠ 0 := mul_ne_zero (by exact_mod_cast hc.ne') w.coe_ne_zero
  apply Circle.ext
  rw [coe_dir hne, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_of_nonneg hc.le]
  have : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  field_simp

/-- A non-zero complex number is its norm times its direction. -/
theorem norm_mul_dir {z : ℂ} (hz : z ≠ 0) : ((‖z‖ : ℝ) : ℂ) * (dir z : ℂ) = z := by
  rw [coe_dir hz]
  have : ((‖z‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hz
  field_simp

/-- The two-sided polar collar of the circle of centre `a` and radius `r`:
`(t, w) ↦ a + r κ(t) w`. -/
noncomputable def polar (a : ℂ) (r : ℝ) (p : ℝ × Circle) : ℂ :=
  a + ((r * kappa p.1 : ℝ) : ℂ) * (p.2 : ℂ)

/-- The inverse of the polar collar, `z ↦ (κ⁻¹(‖z - a‖ / r), (z - a)/‖z - a‖)`. -/
noncomputable def polarInv (a : ℂ) (r : ℝ) (z : ℂ) : ℝ × Circle :=
  (kappaInv (‖z - a‖ / r), dir (z - a))

/-- The polar collar measured from its centre. -/
theorem polar_sub (a : ℂ) (r : ℝ) (p : ℝ × Circle) :
    polar a r p - a = ((r * kappa p.1 : ℝ) : ℂ) * (p.2 : ℂ) := by
  simp [polar]

/-- The distance of a point of the polar collar to the centre. -/
theorem norm_polar_sub (a : ℂ) {r : ℝ} (hr : 0 < r) (p : ℝ × Circle) :
    ‖polar a r p - a‖ = r * kappa p.1 := by
  rw [polar_sub, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
    Real.norm_of_nonneg (mul_pos hr (kappa_pos _)).le]

/-- The inverse polar map undoes the polar collar. -/
theorem polarInv_polar (a : ℂ) {r : ℝ} (hr : 0 < r) (p : ℝ × Circle) :
    polarInv a r (polar a r p) = p := by
  refine Prod.ext ?_ ?_
  · simp only [polarInv]
    rw [norm_polar_sub a hr, mul_div_cancel_left₀ _ hr.ne', kappaInv_kappa]
  · simp only [polarInv]
    rw [polar_sub, dir_mul_coe (mul_pos hr (kappa_pos _))]

/-- The polar collar is injective. -/
theorem polar_injective (a : ℂ) {r : ℝ} (hr : 0 < r) : Function.Injective (polar a r) :=
  Function.LeftInverse.injective (polarInv_polar a hr)

/-- The polar collar undoes the inverse polar map on the open annulus. -/
theorem polar_polarInv (a : ℂ) {r : ℝ} (hr : 0 < r) {z : ℂ} (h₁ : r / 2 < ‖z - a‖)
    (h₂ : ‖z - a‖ < 3 * r / 2) : polar a r (polarInv a r z) = z := by
  have hz : z - a ≠ 0 := by
    rw [← norm_pos_iff]; linarith
  have hk : kappa (kappaInv (‖z - a‖ / r)) = ‖z - a‖ / r := by
    apply kappa_kappaInv
    · rw [lt_div_iff₀ hr]; linarith
    · rw [div_lt_iff₀ hr]; linarith
  simp only [polar, polarInv]
  rw [hk, mul_div_cancel₀ _ hr.ne', norm_mul_dir hz]
  ring

/-- The polar formula is smooth on `ℝ × ℂ`. -/
theorem contMDiff_polarAux (a : ℂ) (r : ℝ) : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
      (fun q : ℝ × ℂ => a + ((r * kappa q.1 : ℝ) : ℂ) * q.2) := by
  rw [contMDiff_iff]
  refine ⟨?_, fun x y => ContDiff.contDiffOn ?_⟩
  · have : Continuous kappa := contDiff_kappa.continuous (n := 0)
    fun_prop
  · have h1 : ContDiff ℝ ∞ (fun q : ℝ × ℂ => ((r * kappa q.1 : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (contDiff_kappa.comp contDiff_fst))
    exact contDiff_const.add (h1.mul contDiff_snd)

/-- The inclusion of the circle into the plane is smooth. -/
theorem contMDiff_coe_circle : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun w : Circle => (w : ℂ)) := by
  have hfact := finrank_real_complex_fact'
  exact contMDiff_coe_sphere

/-- The inclusion of the cylinder `ℝ × Circle` into `ℝ × ℂ` is smooth. -/
theorem contMDiff_prod_coe_circle : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ∞
      (fun p : ℝ × Circle => (p.1, (p.2 : ℂ))) :=
  contMDiff_fst.prodMk (contMDiff_coe_circle.comp contMDiff_snd)

/-- The polar collar is smooth. -/
theorem contMDiff_polar (a : ℂ) (r : ℝ) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ (polar a r) := by
  have h := (contMDiff_polarAux a r).comp contMDiff_prod_coe_circle
  have e : polar a r = (fun q : ℝ × ℂ => a + ((r * kappa q.1 : ℝ) : ℂ) * q.2) ∘
      (fun p : ℝ × Circle => (p.1, (p.2 : ℂ))) := rfl
  rw [e]
  exact h

/-- The polar collar is continuous. -/
theorem continuous_polar (a : ℂ) (r : ℝ) : Continuous (polar a r) :=
  (contMDiff_polar a r).continuous

/-- The inverse polar map is smooth on the open annulus. -/
theorem contMDiffAt_polarInv (a : ℂ) {r : ℝ} (hr : 0 < r) {z : ℂ} (h₁ : r / 2 < ‖z - a‖)
    (h₂ : ‖z - a‖ < 3 * r / 2) :
    ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 1)) ∞ (polarInv a r) z := by
  have hz : z - a ≠ 0 := by
    rw [← norm_pos_iff]; linarith
  refine ContMDiffAt.prodMk ?_ ?_
  · have hmem : ‖z - a‖ / r ∈ Ioo (1 / 2 : ℝ) (3 / 2) := by
      constructor
      · rw [lt_div_iff₀ hr]; linarith
      · rw [div_lt_iff₀ hr]; linarith
    have hk : ContDiffAt ℝ ∞ kappaInv (‖z - a‖ / r) :=
      (contDiffOn_kappaInv _ hmem).contDiffAt (isOpen_Ioo.mem_nhds hmem)
    have hn : ContDiffAt ℝ ∞ (fun w : ℂ => ‖w - a‖ / r) z :=
      ((contDiffAt_norm ℝ hz).comp z (contDiffAt_id.sub contDiffAt_const)).div_const r
    have hcomp : ContDiffAt ℝ ∞ (fun w : ℂ => kappaInv (‖w - a‖ / r)) z :=
      ContDiffAt.comp (g := kappaInv) (f := fun w : ℂ => ‖w - a‖ / r) z hk hn
    exact hcomp.contMDiffAt
  · have h : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun w : ℂ => w - a) z :=
      (contDiffAt_id.sub contDiffAt_const).contMDiffAt
    exact (contMDiffAt_dir hz).comp z h

/-- The inverse polar map is continuous at the points of the open annulus. -/
theorem continuousAt_polarInv (a : ℂ) {r : ℝ} (hr : 0 < r) {z : ℂ} (h₁ : r / 2 < ‖z - a‖)
    (h₂ : ‖z - a‖ < 3 * r / 2) : ContinuousAt (polarInv a r) z :=
  (contMDiffAt_polarInv a hr h₁ h₂).continuousAt

end PlanarDomain
