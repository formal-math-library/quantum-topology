/-
Coordinates of the 3-sphere away from an unknotted axis and their transport into a tube of a knot.
-/
import Canon.Lemmas.Knot.Solvable.CapTube
import Canon.Lemmas.Knot.TubePreserves
import Canon.Lemmas.Knot.TubeTopology
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# The complement of an unknotted axis carried into a tube

The axis is the great circle `z = 0` of the 3-sphere in `ℂ²`.  Its complement is an open solid
torus with the coordinates `t`, the angle of `z`, and `v = w / (r |z|)`.  A tube `T` of a knot `J`
turns these coordinates into a map of the complement of the axis onto the range of `T`: infection
of a knot along the axis by `J` is the image under this map.

## Main results

* `TopologicalFour.InfiniteRank.Infection.infect`: the map.
* `TopologicalFour.InfiniteRank.Infection.infect_axisChart`: its value in the coordinates.
* `TopologicalFour.InfiniteRank.Infection.injOn_infect`,
  `TopologicalFour.InfiniteRank.Infection.contMDiffAt_infect`,
  `TopologicalFour.InfiniteRank.Infection.mfderiv_infect_injective`: it is a smooth embedding.
-/

open Set Metric Function Filter Topology Knot Knot.SphereTube
open scoped Manifold ContDiff

noncomputable section

namespace TopologicalFour.InfiniteRank.Infection

open CappedTube (Sphere₃ coord_ext norm_sq_zCoord_add)

variable {r : ℝ}

/-- The coordinates of the complement of the axis: the standard tube of the great circle through
`(1, 0)`, its disc coordinate scaled by `r`. -/
def axisChart (r : ℝ) (p : ℝ × ℂ) : Sphere₃ := tubeMap 0 (p.1, r • p.2)

/-- The untwisted tube map does not change the disc coordinate. -/
theorem twist_zero (p : ℝ × ℂ) : twist 0 p = p.2 := by simp [twist]

/-- The first complex coordinate of a point given by its coordinates. -/
theorem zCoord_axisChart (r : ℝ) (p : ℝ × ℂ) : zCoord (axisChart r p).1 =
    ((rho (p.1, r • p.2))⁻¹ : ℝ) * Complex.exp (p.1 * Complex.I) :=
  zCoord_tubeFun 0 _

/-- The second complex coordinate of a point given by its coordinates. -/
theorem wCoord_axisChart (r : ℝ) (p : ℝ × ℂ) :
    wCoord (axisChart r p).1 = (rho (p.1, r • p.2))⁻¹ • (r • p.2) := by
  have h := wCoord_tubeFun 0 (p.1, r • p.2)
  rw [twist_zero] at h
  exact h.trans (Complex.real_smul).symm

/-- The modulus of the first complex coordinate of a point given by its coordinates. -/
theorem norm_zCoord_axisChart (r : ℝ) (p : ℝ × ℂ) :
    ‖zCoord (axisChart r p).1‖ = (rho (p.1, r • p.2))⁻¹ :=
  norm_zCoord_tubeFun 0 _

/-- The coordinates give points off the axis. -/
theorem zCoord_axisChart_ne_zero (r : ℝ) (p : ℝ × ℂ) : zCoord (axisChart r p).1 ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_zCoord_axisChart]
  exact (inv_pos.2 (rho_pos _)).ne'

/-- In the coordinates the modulus of `w` against that of `z` is the scaled disc coordinate. -/
theorem norm_wCoord_axisChart (hr : 0 < r) (p : ℝ × ℂ) :
    ‖wCoord (axisChart r p).1‖ = r * ‖p.2‖ * ‖zCoord (axisChart r p).1‖ := by
  rw [wCoord_axisChart, norm_zCoord_axisChart, norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos hr, abs_of_pos (inv_pos.2 (rho_pos _))]
  ring

/-- A point off the axis whose angle is `t` lies at the parameter `t` in the coordinates. -/
theorem axisChart_eq_of_angle (hr : r ≠ 0) {x : Sphere₃} (hx : zCoord x.1 ≠ 0) {t : ℝ}
    (ht : (‖zCoord x.1‖ : ℂ) * Complex.exp (t * Complex.I) = zCoord x.1) :
    axisChart r (t, r⁻¹ • ‖zCoord x.1‖⁻¹ • wCoord x.1) = x := by
  have hn : 0 < ‖zCoord x.1‖ := norm_pos_iff.2 hx
  have hrho : rho (t, r • r⁻¹ • ‖zCoord x.1‖⁻¹ • wCoord x.1) = ‖zCoord x.1‖⁻¹ := by
    rw [rho, smul_inv_smul₀ hr, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hn)]
    field_simp
    linarith [norm_sq_zCoord_add x]
  refine coord_ext ?_ ?_
  · rw [zCoord_axisChart]
    simp only [hrho, inv_inv]
    exact ht
  · rw [wCoord_axisChart]
    simp only [hrho, inv_inv]
    rw [smul_inv_smul₀ hr, smul_inv_smul₀ hn.ne']

/-- Every point off the axis has coordinates. -/
theorem axisChart_arg (hr : r ≠ 0) {x : Sphere₃} (hx : zCoord x.1 ≠ 0) :
    axisChart r (Complex.arg (zCoord x.1), r⁻¹ • ‖zCoord x.1‖⁻¹ • wCoord x.1) = x :=
  axisChart_eq_of_angle hr hx (Complex.norm_mul_exp_arg_mul_I _)

variable {J : Link (𝓡 3) Sphere₃ 1}

/-- The complement of the axis carried onto the range of a tube of `J`. -/
def infect (T : Tube J) (r : ℝ) (x : Sphere₃) : Sphere₃ :=
  T 0 (Complex.arg (zCoord x.1), r⁻¹ • ‖zCoord x.1‖⁻¹ • wCoord x.1)

/-- In the coordinates the map is the tube. -/
theorem infect_axisChart (T : Tube J) (hr : r ≠ 0) (p : ℝ × ℂ) :
    infect T r (axisChart r p) = T 0 p := by
  have h := tubeMap_injective 0 (axisChart_arg hr (zCoord_axisChart_ne_zero r p))
  obtain ⟨h2, m, hm⟩ := h
  refine (T.apply_eq_iff.2 ⟨rfl, ?_, m, hm⟩).trans rfl
  exact smul_right_injective ℂ hr h2

/-- The map is injective off the axis. -/
theorem injOn_infect (T : Tube J) (hr : r ≠ 0) :
    InjOn (infect T r) {x | zCoord x.1 ≠ 0} := by
  intro x hx y hy h
  obtain ⟨-, h2, m, hm⟩ := T.injective h
  rw [← axisChart_arg hr hx, ← axisChart_arg hr hy, h2]
  refine Subtype.ext ?_
  show tubeFun 0 _ = tubeFun 0 _
  have hp : Function.Periodic (fun t => tubeFun 0 (t, r • r⁻¹ • ‖zCoord y.1‖⁻¹ • wCoord y.1))
      (2 * Real.pi) := fun t => tubeFun_add_two_pi 0 t _
  rw [show Complex.arg (zCoord x.1) = Complex.arg (zCoord y.1) + m * (2 * Real.pi) by linarith]
  exact hp.int_mul m _

/-- The first complex coordinate is smooth. -/
theorem contDiff_zCoord : ContDiff ℝ ∞ zCoord := by
  have : zCoord = fun y => ((y 0 : ℝ) : ℂ) + ((y 1 : ℝ) : ℂ) * Complex.I := by
    funext y; apply Complex.ext <;> simp [zCoord]
  rw [this]
  exact (Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) 0).contDiff).add
    ((Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff).mul
      contDiff_const)

/-- The second complex coordinate is smooth. -/
theorem contDiff_wCoord : ContDiff ℝ ∞ wCoord := by
  have : wCoord = fun y => ((y 2 : ℝ) : ℂ) + ((y 3 : ℝ) : ℂ) * Complex.I := by
    funext y; apply Complex.ext <;> simp [wCoord]
  rw [this]
  exact (Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) 2).contDiff).add
    ((Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff).mul
      contDiff_const)

/-- Near a point off the axis the coordinates are smooth functions on `ℝ⁴`. -/
theorem exists_localCoordinates (hr : r ≠ 0) {x₀ : Sphere₃} (h : zCoord x₀.1 ≠ 0) :
    ∃ q : EuclideanSpace ℝ (Fin 4) → ℝ × ℂ, ContDiffAt ℝ ∞ q x₀.1 ∧
      ∀ᶠ x in 𝓝 x₀, axisChart r (q x.1) = x := by
  set a := Complex.arg (zCoord x₀.1) with ha
  set c : ℂ := Complex.exp ((-a : ℝ) * Complex.I) with hc
  have hc0 : c * Complex.exp (a * Complex.I) = 1 := by
    rw [hc, ← Complex.exp_add]; push_cast; ring_nf; simp
  have hcn : ‖c‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  let q : EuclideanSpace ℝ (Fin 4) → ℝ × ℂ := fun y =>
    (Real.arcsin ((zCoord y * c).im / ‖zCoord y‖) + a, r⁻¹ • ‖zCoord y‖⁻¹ • wCoord y)
  have hx0 : zCoord x₀.1 * c = ‖zCoord x₀.1‖ := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (zCoord x₀.1)]
    rw [← ha, mul_assoc, mul_comm _ c, hc0, mul_one]
  refine ⟨q, ?_, ?_⟩
  · have hz : ContDiffAt ℝ ∞ zCoord x₀.1 := contDiff_zCoord.contDiffAt
    have hn : ContDiffAt ℝ ∞ (fun y => ‖zCoord y‖) x₀.1 := hz.norm ℝ h
    have hn0 : ‖zCoord x₀.1‖ ≠ 0 := norm_ne_zero_iff.2 h
    have him : ContDiffAt ℝ ∞ (fun y => (zCoord y * c).im / ‖zCoord y‖) x₀.1 :=
      (Complex.imCLM.contDiff.contDiffAt.comp _ (hz.mul contDiffAt_const)).div hn hn0
    have h0 : (zCoord x₀.1 * c).im / ‖zCoord x₀.1‖ = 0 := by rw [hx0]; simp
    refine ((((Real.contDiffAt_arcsin (by rw [h0]; norm_num) (by rw [h0]; norm_num)).comp _
      him).add contDiffAt_const).prodMk ?_)
    exact ((hn.inv hn0).smul contDiff_wCoord.contDiffAt).const_smul r⁻¹
  · have ho : IsOpen {x : Sphere₃ | 0 < (zCoord x.1 * c).re} :=
      isOpen_lt continuous_const (Complex.continuous_re.comp
        ((contDiff_zCoord.continuous.comp continuous_subtype_val).mul continuous_const))
    have hmem : x₀ ∈ {x : Sphere₃ | 0 < (zCoord x.1 * c).re} := by
      show 0 < (zCoord x₀.1 * c).re
      rw [hx0, Complex.ofReal_re]
      exact norm_pos_iff.2 h
    filter_upwards [ho.mem_nhds hmem] with x hx
    have hx' : zCoord x.1 ≠ 0 := fun e => by simp [e] at hx
    refine axisChart_eq_of_angle hr hx' ?_
    have hn : ‖zCoord x.1 * c‖ = ‖zCoord x.1‖ := by rw [norm_mul, hcn, mul_one]
    have e := Complex.norm_mul_exp_arg_mul_I (zCoord x.1 * c)
    rw [Complex.arg_of_re_nonneg hx.le, hn] at e
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, ← mul_assoc, e, mul_assoc, hc0, mul_one]

/-- The map is smooth off the axis. -/
theorem contMDiffAt_infect (T : Tube J) (hr : r ≠ 0) {x₀ : Sphere₃} (h : zCoord x₀.1 ≠ 0) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ (infect T r) x₀ := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨q, hq, hev⟩ := exists_localCoordinates hr h
  have hT : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (T 0) := T.contMDiff_self 0
  have hcomp : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (fun x : Sphere₃ => T 0 (q x.1)) x₀ :=
    (hT _).comp x₀ (hq.contMDiffAt.comp x₀ (contMDiff_coe_sphere _))
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [hev] with x hx
  exact (congrArg (infect T r) hx.symm).trans (infect_axisChart T hr _)

/-- The coordinates are smooth. -/
theorem contMDiff_axisChart (r : ℝ) : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (axisChart r) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  exact ((contDiff_tubeFun 0).comp
    (contDiff_fst.prodMk (contDiff_snd.const_smul r))).contMDiff.codRestrict_sphere
      fun p => tubeFun_mem_sphere 0 _

/-- The differential of the map is injective off the axis. -/
theorem mfderiv_infect_injective (T : Tube J) (hr : r ≠ 0) {x : Sphere₃} (h : zCoord x.1 ≠ 0) :
    Injective (mfderiv (𝓡 3) (𝓡 3) (infect T r) x) := by
  obtain ⟨p, rfl⟩ : ∃ p, axisChart r p = x := ⟨_, axisChart_arg hr h⟩
  have hc : mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) p =
      (mfderiv (𝓡 3) (𝓡 3) (infect T r) (axisChart r p)).comp
        (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (axisChart r) p) := by
    rw [show (T 0 : ℝ × ℂ → Sphere₃) = infect T r ∘ axisChart r from
      funext fun q => (infect_axisChart T hr q).symm]
    exact mfderiv_comp p ((contMDiffAt_infect T hr h).mdifferentiableAt (by simp))
      ((contMDiff_axisChart r).mdifferentiable (by simp) p)
  let A : (ℝ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (axisChart r) p
  let B : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv (𝓡 3) (𝓡 3) (infect T r) (axisChart r p)
  have hinj : Injective fun a => B (A a) := by
    have h1 : Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) p) := T.mfderiv_self_injective 0 p
    rw [hc] at h1
    exact h1
  have hA : Injective A := fun u v e => hinj (congrArg B e)
  have hfin : Module.finrank ℝ (ℝ × ℂ) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    simp [Complex.finrank_real_complex]
  have hAs : Surjective A := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (A : (ℝ × ℂ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))) hfin).1 hA
  intro u v huv
  obtain ⟨a, rfl⟩ := hAs u
  obtain ⟨b, rfl⟩ := hAs v
  exact congrArg A (hinj huv)

end TopologicalFour.InfiniteRank.Infection
