import Canon.Other.Proofs.Knot.Sphere.Basic
import Canon.Other.Proofs.Lemmas.Knot.StandardTube
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.SeifertFibration
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The exterior of the round circle as a product

Off the unit circle of the horizontal plane and off the vertical axis space is the product of the
circle and the punctured open disc: the circle of a point `w` of the disc is the meridian circle
of the unit circle through the images of `w`, in the half-plane in the direction of `w`. In the
sphere this is the product structure of the exterior of the first coordinate circle.

## Main definitions

* `Canon.exteriorChart`: the chart.

## Main results

* `Canon.firstCoord_exteriorChart`, `Canon.secondCoord_exteriorChart`: the chart in the sphere;
* `Canon.injOn_exteriorChart`;
* `Canon.exists_inverse_exteriorChart`: the inverse is smooth on the image.
-/

noncomputable section

open Set Complex
open scoped ContDiff Manifold Topology

attribute [local instance] finrank_real_complex_fact'

namespace Canon

/-- The height `√(1 - ‖w‖²)` of the point `w` of the disc. -/
def fibreHeight (w : ℂ) : ℝ := √(1 - ‖w‖ ^ 2)

/-- The product chart of the exterior of the unit circle: the point of the meridian circle over
`w` in the direction `z`. -/
def exteriorChart (p : Circle × ℂ) : EuclideanSpace ℝ (Fin 3) :=
  (1 - fibreHeight p.2 * (p.1 : ℂ).re)⁻¹ •
    !₂[p.2.re, p.2.im, -(fibreHeight p.2 * (p.1 : ℂ).im)]

/-- The domain of the chart: the circle times the punctured open disc. -/
def chartDomain : Set (Circle × ℂ) := {p | p.2 ≠ 0 ∧ ‖p.2‖ < 1}

theorem isOpen_chartDomain : IsOpen chartDomain :=
  (isOpen_ne.preimage continuous_snd).inter (isOpen_lt continuous_snd.norm continuous_const)

variable {p : Circle × ℂ}

theorem fibreHeight_nonneg (w : ℂ) : 0 ≤ fibreHeight w := Real.sqrt_nonneg _

theorem sq_fibreHeight {w : ℂ} (hw : ‖w‖ < 1) : fibreHeight w ^ 2 = 1 - ‖w‖ ^ 2 :=
  Real.sq_sqrt (by nlinarith [norm_nonneg w])

theorem fibreHeight_pos {w : ℂ} (hw : ‖w‖ < 1) : 0 < fibreHeight w :=
  Real.sqrt_pos.2 (by nlinarith [norm_nonneg w])

theorem fibreHeight_lt_one {w : ℂ} (h₀ : w ≠ 0) (hw : ‖w‖ < 1) : fibreHeight w < 1 := by
  have := norm_pos_iff.2 h₀
  nlinarith [sq_fibreHeight hw, fibreHeight_nonneg w]

theorem one_sub_fibreHeight_mul_pos (hp : p ∈ chartDomain) :
    0 < 1 - fibreHeight p.2 * (p.1 : ℂ).re := by
  have h1 := fibreHeight_lt_one hp.1 hp.2
  have h2 : (p.1 : ℂ).re ≤ 1 := (re_le_norm _).trans (Circle.norm_coe _).le
  nlinarith [fibreHeight_nonneg p.2]

theorem sqLength_exteriorChart (hp : p ∈ chartDomain) :
    sqLength (exteriorChart p) + 1 = 2 / (1 - fibreHeight p.2 * (p.1 : ℂ).re) := by
  have hd := one_sub_fibreHeight_mul_pos hp
  have hs := sq_fibreHeight hp.2
  have hz := sq_re_add_sq_im p.1
  have hn : ‖p.2‖ ^ 2 = p.2.re ^ 2 + p.2.im ^ 2 := by rw [Complex.sq_norm, normSq_apply]; ring
  simp only [sqLength, exteriorChart, PiLp.smul_apply, smul_eq_mul,
    Matrix.cons_val]
  field_simp
  linear_combination (fibreHeight p.2) ^ 2 * hz + hs - hn

/-- In the sphere the first coordinate is the point of the disc. -/
theorem firstCoord_exteriorChart (hp : p ∈ chartDomain) :
    SphereThree.firstCoord (toSphereThree (exteriorChart p)) = p.2 := by
  have hd := (one_sub_fibreHeight_mul_pos hp).ne'
  apply Complex.ext <;>
    simp only [SphereThree.firstCoord, toSphereThree, SphereThree.mk',
      sqLength_exteriorChart hp, Matrix.cons_val] <;>
    simp only [exteriorChart, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val] <;> field_simp

/-- In the sphere the second coordinate is the direction turned by a quarter, at the height of
the point of the disc. -/
theorem secondCoord_exteriorChart (hp : p ∈ chartDomain) :
    SphereThree.secondCoord (toSphereThree (exteriorChart p)) =
      (fibreHeight p.2 : ℂ) * (I * p.1) := by
  have hd := (one_sub_fibreHeight_mul_pos hp).ne'
  have hl := sqLength_exteriorChart hp
  apply Complex.ext <;>
    simp only [SphereThree.secondCoord, toSphereThree, SphereThree.mk', hl,
      Matrix.cons_val, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]
  · simp only [exteriorChart, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val]
    field_simp
    ring
  · rw [show sqLength (exteriorChart p) =
      2 / (1 - fibreHeight p.2 * (p.1 : ℂ).re) - 1 by linarith]
    field_simp
    ring

theorem injOn_exteriorChart : InjOn exteriorChart chartDomain := by
  intro p hp q hq h
  have h' := congrArg toSphereThree h
  have hw : p.2 = q.2 := by
    simpa [firstCoord_exteriorChart hp, firstCoord_exteriorChart hq] using
      congrArg SphereThree.firstCoord h'
  refine Prod.ext (Circle.ext ?_) hw
  have hs := congrArg SphereThree.secondCoord h'
  rw [secondCoord_exteriorChart hp, secondCoord_exteriorChart hq, ← hw] at hs
  exact mul_left_cancel₀ I_ne_zero
    (mul_left_cancel₀ (ofReal_ne_zero.2 (fibreHeight_pos hp.2).ne') hs)

/-- The chart is smooth on its domain. -/
theorem contMDiffOn_exteriorChart :
    ContMDiffOn ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ exteriorChart
      chartDomain := by
  intro p hp
  have hz : ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ (fun q : Circle × ℂ => (q.1 : ℂ)) p :=
    ((contMDiff_coe_sphere (n := 1)).comp contMDiff_fst).contMDiffAt
  have hG : ContDiffAt ℝ ∞ (fun v : ℂ × ℂ => (1 - fibreHeight v.2 * v.1.re)⁻¹ •
      !₂[v.2.re, v.2.im, -(fibreHeight v.2 * v.1.im)]) ((p.1 : ℂ), p.2) := by
    have hn : ContDiffAt ℝ ∞ (fun v : ℂ × ℂ => ‖v.2‖ ^ 2) ((p.1 : ℂ), p.2) :=
      contDiffAt_snd.norm_sq ℝ
    have hh : ContDiffAt ℝ ∞ (fun v : ℂ × ℂ => fibreHeight v.2) ((p.1 : ℂ), p.2) :=
      (contDiffAt_const.sub hn).sqrt (by have := hp.2; nlinarith [norm_nonneg p.2])
    refine ((contDiffAt_const.sub (hh.mul
      (reCLM.contDiff.contDiffAt.comp _ contDiffAt_fst))).inv
        (one_sub_fibreHeight_mul_pos hp).ne').smul (contDiffAt_piLp' 2 fun i => ?_)
    fin_cases i <;> simp
    · exact reCLM.contDiff.contDiffAt.comp _ contDiffAt_snd
    · exact imCLM.contDiff.contDiffAt.comp _ contDiffAt_snd
    · exact (hh.mul (imCLM.contDiff.contDiffAt.comp _ contDiffAt_fst)).neg
  exact (hG.contMDiffAt.comp p (hz.prodMk_space contMDiffAt_snd)).contMDiffWithinAt

/-- On the image of the chart a smooth map of `ℝ³` to `ℂ × ℂ` gives the direction and the point of
the disc back. -/
theorem exists_inverse_exteriorChart :
    ∃ g : EuclideanSpace ℝ (Fin 3) → ℂ × ℂ, ∀ p ∈ chartDomain,
      ContDiffAt ℝ ∞ g (exteriorChart p) ∧ g (exteriorChart p) = ((p.1 : ℂ), p.2) := by
  let D : EuclideanSpace ℝ (Fin 3) → ℝ := fun x => x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + 1
  have hD : ∀ x, 0 < D x := fun x => by positivity
  let F : EuclideanSpace ℝ (Fin 3) → ℂ := fun x =>
    equivRealProdCLM.symm (2 * x 0 / D x, 2 * x 1 / D x)
  let S : EuclideanSpace ℝ (Fin 3) → ℂ := fun x =>
    equivRealProdCLM.symm (2 * x 2 / D x, (D x - 2) / D x)
  refine ⟨fun x => (-I * S x * (((1 - ‖F x‖ ^ 2) : ℝ).sqrt⁻¹ : ℝ), F x), fun p hp => ?_⟩
  have hF : ∀ x, F x = SphereThree.firstCoord (toSphereThree x) := fun x => by
    apply Complex.ext <;>
      simp [F, D, SphereThree.firstCoord, toSphereThree, SphereThree.mk',
        sqLength]
  have hS : ∀ x, S x = SphereThree.secondCoord (toSphereThree x) := fun x => by
    apply Complex.ext <;>
      simp [S, D, SphereThree.secondCoord, toSphereThree, SphereThree.mk',
        sqLength]
    ring
  have hF' : F (exteriorChart p) = p.2 := by rw [hF, firstCoord_exteriorChart hp]
  have hDc : ContDiff ℝ ∞ D := by fun_prop
  have hco : ∀ a b : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiff ℝ ∞ a → ContDiff ℝ ∞ b →
      ContDiff ℝ ∞ fun x => equivRealProdCLM.symm (a x / D x, b x / D x) := fun a b ha hb =>
    equivRealProdCLM.symm.contDiff.comp ((ha.div hDc fun x => (hD x).ne').prodMk
      (hb.div hDc fun x => (hD x).ne'))
  have hFc : ContDiff ℝ ∞ F := hco _ _ (by fun_prop) (by fun_prop)
  have hSc : ContDiff ℝ ∞ S := hco _ _ (by fun_prop) (hDc.sub contDiff_const)
  have hpos : 0 < 1 - ‖F (exteriorChart p)‖ ^ 2 := by
    rw [hF']; nlinarith [norm_nonneg p.2, hp.2]
  refine ⟨(((contDiffAt_const.mul hSc.contDiffAt).mul (ofRealCLM.contDiff.contDiffAt.comp _
    (((contDiffAt_const.sub (hFc.contDiffAt.norm_sq ℝ)).sqrt hpos.ne').inv
      (Real.sqrt_pos.2 hpos).ne'))).prodMk hFc.contDiffAt), Prod.ext ?_ hF'⟩
  show -I * S (exteriorChart p) * _ = (p.1 : ℂ)
  rw [hF', hS, secondCoord_exteriorChart hp]
  have hne : (fibreHeight p.2 : ℂ) ≠ 0 := ofReal_ne_zero.2 (fibreHeight_pos hp.2).ne'
  rw [ofReal_inv, show √(1 - ‖p.2‖ ^ 2) = fibreHeight p.2 from rfl]
  field_simp
  linear_combination (-1 : ℂ) * I_sq

end Canon

end
