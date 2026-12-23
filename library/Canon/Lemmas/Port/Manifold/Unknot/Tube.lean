import Canon.Lemmas.Port.Manifold.Orientation.Family
import Canon.Lemmas.Port.Manifold.Orientation.Local
import Canon.Lemmas.Port.Notions.Manifold.LensSpace.Orientation
import Canon.Lemmas.Port.Notions.Manifold.StandardOrientation
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# A tube about the unit circle of space

An explicit diffeomorphism of `S¹ × ℂ` with the complement of the third axis of `ℝ³`, which sends
`S¹ × {0}` to the unit circle of the plane and preserves orientation.
-/

noncomputable section

namespace Port.UnknotTube

open Topology Module Set
open scoped Manifold ContDiff

/-- The space of the example. -/
abbrev V : Type := EuclideanSpace ℝ (Fin 3)

/-- The horizontal part of a point, as a complex number. -/
def horiz (p : V) : ℂ := ⟨p 0, p 1⟩

/-- The point with given horizontal part and height. -/
def point (z : ℂ) (h : ℝ) : V := !₂[z.re, z.im, h]

@[simp] theorem horiz_point (z : ℂ) (h : ℝ) : horiz (point z h) = z := by
  apply Complex.ext <;> simp [horiz, point]

@[simp] theorem point_two (z : ℂ) (h : ℝ) : point z h 2 = h := by simp [point]

@[simp] theorem point_horiz (p : V) : point (horiz p) (p 2) = p := by
  ext i; fin_cases i <;> simp [horiz, point]

theorem norm_sq (p : V) : ‖p‖ ^ 2 = ‖horiz p‖ ^ 2 + p 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply]
  simp [horiz, sq]

theorem contDiff_mk {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f g : X → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun x => (⟨f x, g x⟩ : ℂ) := by
  have h := Complex.equivRealProdCLM.symm.contDiff.comp (hf.prodMk hg)
  exact h

theorem contDiff_coord (i : Fin 3) : ContDiff ℝ ∞ fun p : V => p i :=
  (EuclideanSpace.proj i : V →L[ℝ] ℝ).contDiff

theorem contDiff_horiz : ContDiff ℝ ∞ horiz := contDiff_mk (contDiff_coord 0) (contDiff_coord 1)

theorem contDiff_point : ContDiff ℝ ∞ fun q : ℂ × ℝ => point q.1 q.2 := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · simp only [point, Fin.zero_eta, Matrix.cons_val_zero]
    exact Complex.reCLM.contDiff.comp contDiff_fst
  · simp only [point, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact Complex.imCLM.contDiff.comp contDiff_fst
  · simpa [point] using contDiff_snd

/-- The denominator in the formula for the tube. -/
def den (w : ℂ) : ℝ := Real.sqrt (1 + ‖w‖ ^ 2) - w.im

theorem den_pos (w : ℂ) : 0 < den w := by
  have h : |w.im| < Real.sqrt (1 + ‖w‖ ^ 2) := by
    rw [Real.lt_sqrt (abs_nonneg _)]
    nlinarith [Complex.abs_im_le_norm w, abs_nonneg w.im]
  have := le_abs_self w.im
  unfold den
  linarith

theorem contDiff_den : ContDiff ℝ ∞ den :=
  ((contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun w => by positivity).sub
    Complex.imCLM.contDiff

/-- The tube before restriction to the circle. -/
def tubeMap (q : ℂ × ℂ) : V := (den q.2)⁻¹ • point q.1 q.2.re

/-- The tube about the unit circle. -/
def tube (p : Circle × ℂ) : V := tubeMap ((p.1 : ℂ), p.2)

theorem contDiff_tubeMap : ContDiff ℝ ∞ tubeMap :=
  ((contDiff_den.comp contDiff_snd).inv fun q => (den_pos q.2).ne').smul
    (contDiff_point.comp (contDiff_fst.prodMk (Complex.reCLM.contDiff.comp contDiff_snd)))

theorem contMDiff_tube : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ tube := by
  have : Fact (finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  have hcoe : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun c : Circle ↦ (c : ℂ)) :=
    contMDiff_coe_sphere (n := 1)
  exact contDiff_tubeMap.contMDiff.comp ((hcoe.comp contMDiff_fst).prodMk_space contMDiff_snd)

theorem horiz_smul (c : ℝ) (p : V) : horiz (c • p) = (c : ℂ) * horiz p := by
  apply Complex.ext <;> simp [horiz]

theorem horiz_tube (p : Circle × ℂ) : horiz (tube p) = ((den p.2)⁻¹ : ℝ) * (p.1 : ℂ) := by
  simp [tube, tubeMap, horiz_smul]

theorem norm_horiz_tube (p : Circle × ℂ) : ‖horiz (tube p)‖ = (den p.2)⁻¹ := by
  rw [horiz_tube, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (inv_pos.2 (den_pos _)).le]

theorem tube_two (p : Circle × ℂ) : tube p 2 = (den p.2)⁻¹ * p.2.re := by
  simp [tube, tubeMap]

/-- The coordinates of the disc factor, up to a positive factor. -/
def disc (p : V) : ℂ := ⟨2 * p 2, ‖p‖ ^ 2 - 1⟩

theorem disc_tube (p : Circle × ℂ) : disc (tube p) = ((2 / den p.2 : ℝ) : ℂ) * p.2 := by
  obtain ⟨z, w⟩ := p
  have hD := den_pos w
  have hsq : (den w + w.im) ^ 2 = 1 + w.re ^ 2 + w.im ^ 2 := by
    rw [den, sub_add_cancel, Real.sq_sqrt (by positivity), ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    ring
  apply Complex.ext
  · simp only [disc, tube_two, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero]
    ring
  · simp only [disc, norm_sq, norm_horiz_tube, tube_two, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    field_simp
    nlinarith

/-- A coordinate, as a linear form. -/
def coord (i : Fin 3) : V →L[ℝ] ℝ := EuclideanSpace.proj i

@[simp] theorem coord_apply (i : Fin 3) (v : V) : coord i v = v i := rfl

/-- The unit circle of the horizontal plane. -/
def knot : Set V := {p | p 2 = 0 ∧ ‖p‖ = 1}

/-- The complement of the third axis. -/
def offAxis : TopologicalSpace.Opens V :=
  ⟨{p | horiz p ≠ 0}, isOpen_ne.preimage contDiff_horiz.continuous⟩

theorem tube_mem_offAxis (p : Circle × ℂ) : tube p ∈ offAxis := by
  show horiz (tube p) ≠ 0
  rw [← norm_ne_zero_iff, norm_horiz_tube]
  exact (inv_pos.2 (den_pos _)).ne'

/-- The angle of a point off the axis. -/
def angle (p : offAxis) : Circle :=
  ⟨‖horiz p.1‖⁻¹ • horiz p.1, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm p.2)⟩

theorem contMDiff_angle : ContMDiff (𝓡 3) (𝓡 1) ∞ angle := by
  have : Fact (finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  refine ContMDiff.codRestrict_sphere (n := 1) (fun p => ?_) fun p => (angle p).2
  refine (contMDiffAt_subtype_iff (f := fun x : V => ‖horiz x‖⁻¹ • horiz x) (U := offAxis)).2 ?_
  exact ((((contDiffAt_norm ℝ p.2).comp _ contDiff_horiz.contDiffAt).inv
    (norm_ne_zero_iff.2 p.2)).smul contDiff_horiz.contDiffAt).contMDiffAt

open scoped Classical in
/-- The inverse of the tube. -/
def tubeInv (p : V) : Circle × ℂ :=
  (if h : p ∈ offAxis then angle ⟨p, h⟩ else 1, (2 * ‖horiz p‖)⁻¹ • disc p)

theorem contDiff_disc : ContDiff ℝ ∞ disc :=
  contDiff_mk (contDiff_const.mul (contDiff_coord 2)) ((contDiff_norm_sq ℝ).sub contDiff_const)

theorem contMDiffAt_tubeInv {p : V} (hp : p ∈ offAxis) :
    ContMDiffAt (𝓡 3) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ tubeInv p := by
  refine ContMDiffAt.prodMk ?_ ?_
  · refine (contMDiffAt_subtype_iff (U := offAxis) (x := ⟨p, hp⟩)).1 ?_
    refine (contMDiff_angle _).congr_of_eventuallyEq (.of_forall fun q => ?_)
    simp [q.2]
  · exact (((contDiffAt_const.mul ((contDiffAt_norm ℝ hp).comp _ contDiff_horiz.contDiffAt)).inv
      (mul_ne_zero two_ne_zero (norm_ne_zero_iff.2 hp))).smul
        contDiff_disc.contDiffAt).contMDiffAt

theorem tubeInv_tube (p : Circle × ℂ) : tubeInv (tube p) = p := by
  have hD := den_pos p.2
  refine Prod.ext ?_ ?_
  · simp only [tubeInv, dif_pos (tube_mem_offAxis p)]
    refine Circle.ext ?_
    show ‖horiz (tube p)‖⁻¹ • horiz (tube p) = p.1
    rw [norm_horiz_tube, horiz_tube, inv_inv, Complex.real_smul, ← mul_assoc,
      ← Complex.ofReal_mul, mul_inv_cancel₀ hD.ne', Complex.ofReal_one, one_mul]
  · simp only [tubeInv, norm_horiz_tube, disc_tube, Complex.real_smul, ← mul_assoc,
      ← Complex.ofReal_mul]
    rw [show (2 * (den p.2)⁻¹)⁻¹ * (2 / den p.2) = 1 by field_simp]
    simp

theorem tube_tubeInv {p : V} (hp : p ∈ offAxis) : tube (tubeInv p) = p := by
  have hρ : 0 < ‖horiz p‖ := norm_pos_iff.2 hp
  have hρ' : ‖(⟨p 0, p 1⟩ : ℂ)‖ ≠ 0 := hρ.ne'
  set w := (2 * ‖horiz p‖)⁻¹ • disc p with hw
  have hre : w.re = p 2 / ‖horiz p‖ := by
    simp [hw, disc, Complex.real_smul]
    field_simp
  have him : w.im = (‖p‖ ^ 2 - 1) / (2 * ‖horiz p‖) := by
    simp [hw, disc, Complex.real_smul]
    field_simp
  have hden : den w = ‖horiz p‖⁻¹ := by
    have e : 1 + ‖w‖ ^ 2 = (‖horiz p‖⁻¹ + w.im) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him, norm_sq]
      field_simp
      ring
    have hnn : 0 ≤ ‖horiz p‖⁻¹ + w.im := by
      rw [him, show ‖horiz p‖⁻¹ + (‖p‖ ^ 2 - 1) / (2 * ‖horiz p‖) =
        (1 + ‖p‖ ^ 2) / (2 * ‖horiz p‖) by field_simp; ring]
      positivity
    rw [den, e, Real.sqrt_sq hnn]
    ring
  show tubeMap (((tubeInv p).1 : ℂ), w) = p
  simp only [tubeMap, hden, inv_inv, hre, tubeInv, dif_pos hp]
  conv_rhs => rw [← point_horiz p]
  ext i
  fin_cases i <;> simp [point, angle, horiz] <;> field_simp [hρ']

theorem isOpenEmbedding_tube : IsOpenEmbedding tube := by
  refine .of_continuous_injective_isOpenMap contMDiff_tube.continuous
    (Function.LeftInverse.injective tubeInv_tube) ?_
  intro U hU
  have : tube '' U = (offAxis : Set V) ∩ tubeInv ⁻¹' U := by
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨tube_mem_offAxis p, by simpa [tubeInv_tube] using hp⟩
    · exact fun ⟨hq, hq'⟩ => ⟨_, hq', tube_tubeInv hq⟩
  rw [this]
  exact ContinuousOn.isOpen_inter_preimage
    (fun q hq => (contMDiffAt_tubeInv hq).continuousAt.continuousWithinAt) offAxis.isOpen hU

theorem isLocalDiffeomorph_tube : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ tube :=
  fun p => ⟨{
    toFun := tube
    invFun := tubeInv
    source := univ
    target := offAxis
    map_source' := fun q _ => tube_mem_offAxis q
    map_target' := fun _ _ => mem_univ _
    left_inv' := fun q _ => tubeInv_tube q
    right_inv' := fun _ hq => tube_tubeInv hq
    open_source := isOpen_univ
    open_target := offAxis.isOpen
    contMDiffOn_toFun := contMDiff_tube.contMDiffOn
    contMDiffOn_invFun := fun _ hq => (contMDiffAt_tubeInv hq).contMDiffWithinAt },
    mem_univ p, fun _ _ => rfl⟩

/-- The tube in the coordinates of the solid torus. -/
def lift (v : V) : V := tubeMap (Complex.exp ((v 0 : ℂ) * Complex.I), ⟨v 1, v 2⟩)

/-- The identification of `ℝ³` with `ℝ × ℂ`. -/
def splitEquiv : V ≃L[ℝ] ℝ × ℂ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => (v 0, ⟨v 1, v 2⟩)
      invFun := fun q => !₂[q.1, q.2.re, q.2.im]
      map_add' := fun v w => Prod.ext (by simp) (Complex.ext (by simp) (by simp))
      map_smul' := fun c v => Prod.ext (by simp) (Complex.ext (by simp) (by simp))
      left_inv := fun v => by ext i; fin_cases i <;> simp
      right_inv := fun q => by ext <;> simp }

/-- The cyclic permutation of the coordinates. -/
def cycle : V →L[ℝ] V :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => !₂[v 2, v 0, v 1]
      map_add' := fun v w => by ext i; fin_cases i <;> simp
      map_smul' := fun c v => by ext i; fin_cases i <;> simp }

end Port.UnknotTube
