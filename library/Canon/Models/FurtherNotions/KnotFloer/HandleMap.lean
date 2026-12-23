/-
Model: the map of `S² × S¹` to the three-sphere along a one-handle.
-/
import Canon.Lemmas.Manifold.LeftInverse
import Canon.Lemmas.Manifold.Orientation.SphereFrame
import Canon.Lemmas.Manifold.Orientation.SphereProdBall
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Models.FurtherNotions.KnotFloer.HandleUnknot
import Canon.Manifold.Surgery
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# A one-handle on the three-sphere

Surgery on the two poles of the three-sphere gives `S² × S¹`: a point of the three-sphere with
latitude `α` and direction `v` becomes the point `(v, exp (2 i α))`.

## Main definitions

* `FurtherNotions.KnotFloer.HandleUnknot.unroll`: the map back to the three-sphere.
* `FurtherNotions.KnotFloer.HandleUnknot.feet`: half spheres about the poles, the feet of the handle.
* `FurtherNotions.KnotFloer.HandleUnknot.belt`: its belt sphere.

## Main results

* `FurtherNotions.KnotFloer.HandleUnknot.preservesAt_unroll`: the map preserves the orientations.
* `FurtherNotions.KnotFloer.HandleUnknot.isBeltSphere`: the belt belongs to the feet.
-/

open scoped Manifold ContDiff Topology
open Set Metric HeegaardFloer Manifold3.SphereCircle
open HeegaardFloer.SphereCircleModel (Space)
open Schoenflies (sphereRetraction)

noncomputable section

namespace FurtherNotions.KnotFloer.HandleUnknot

attribute [local instance] SphereCircleModel.fact_finrank SphereCircleModel.chartedSpace
  SphereCircleModel.isManifold

/-- Three-space. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Four-space. -/
abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The three-sphere. -/
abbrev S3 : Type := sphere (0 : E4) 1

/-- A vector of three-space and a last coordinate. -/
def join (v : E3) (r : ℝ) : E4 := !₂[v 0, v 1, v 2, r]

/-- Its length. -/
theorem norm_join_sq (v : E3) (r : ℝ) : ‖join v r‖ ^ 2 = ‖v‖ ^ 2 + r ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four,
    Fin.sum_univ_three]
  simp [join]

/-- It scales with both. -/
theorem smul_join (a : ℝ) (v : E3) (r : ℝ) : a • join v r = join (a • v) (a * r) := by
  ext i
  fin_cases i <;> simp [join]

/-- It is zero only when both are. -/
theorem join_ne_zero {v : E3} {r : ℝ} (h : v ≠ 0 ∨ r ≠ 0) : join v r ≠ 0 := fun h0 => by
  have h1 := norm_join_sq v r
  rw [h0, norm_zero] at h1
  have h2 : ‖v‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖v‖, sq_nonneg r]
  have h3 : r ^ 2 = 0 := by nlinarith [sq_nonneg ‖v‖, sq_nonneg r]
  rcases h with h | h
  · exact h (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2))
  · exact h (pow_eq_zero_iff two_ne_zero |>.1 h3)

/-- The map of `S² × S¹` to the three-sphere that takes the angle on the circle for a latitude. -/
def unroll (p : Space) : S3 :=
  sphereRetraction 3 (join ((1 + (p.2 : ℂ).re) • (p.1 : E3)) (p.2 : ℂ).im)

/-- Its value at twice an angle: the angle is the latitude. -/
theorem unroll_exp (v : sphere (0 : E3) 1) {α : ℝ} (h1 : -(Real.pi / 2) < α)
    (h2 : α < Real.pi / 2) :
    (unroll (v, Circle.exp (2 * α)) : E4) = join (Real.cos α • (v : E3)) (Real.sin α) := by
  have hc : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨h1, h2⟩
  have hv : ‖(v : E3)‖ = 1 := mem_sphere_zero_iff_norm.1 v.2
  have hn : ‖join (Real.cos α • (v : E3)) (Real.sin α)‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_join_sq, norm_smul, hv, mul_one,
      Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq, one_pow]
  have he : join ((1 + ((Circle.exp (2 * α) : Circle) : ℂ).re) • (v : E3))
      ((Circle.exp (2 * α) : Circle) : ℂ).im =
        (2 * Real.cos α) • join (Real.cos α • (v : E3)) (Real.sin α) := by
    rw [smul_join, smul_smul, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Real.cos_two_mul, Real.sin_two_mul]
    congr 1
    · congr 1
      ring
    · ring
  have hne : join (Real.cos α • (v : E3)) (Real.sin α) ≠ 0 := norm_ne_zero_iff.1 (by rw [hn]; simp)
  unfold unroll
  rw [he, Schoenflies.sphereRetraction_smul (by linarith), Schoenflies.coe_sphereRetraction hne, hn,
    inv_one, one_smul]

/-- The belt sphere of the handle: the sphere over `-1`. -/
def belt : Set Space := {p | p.2 = cayley 0}

/-- The two poles of the three-sphere. -/
def poles : Set S3 := {q | (q : E4) 3 ^ 2 = 1}

/-- The first three coordinates. -/
def drop (q : E4) : E3 := !₂[q 0, q 1, q 2]

/-- The inverse of the map off the poles. -/
def reroll (q : S3) : Space :=
  (sphereRetraction 2 (drop q), Circle.exp (2 * Real.arcsin ((q : E4) 3)))

/-- A vector is given by its first three coordinates and the last one. -/
theorem join_drop (q : E4) : join (drop q) (q 3) = q := by
  ext i
  fin_cases i <;> rfl

/-- The first three coordinates of a vector with a last one. -/
theorem drop_join (v : E3) (r : ℝ) : drop (join v r) = v := by
  ext i
  fin_cases i <;> rfl

/-- The first three coordinates of a point of the sphere. -/
theorem norm_drop_sq (q : S3) : ‖drop q‖ ^ 2 = 1 - (q : E4) 3 ^ 2 := by
  have h := norm_join_sq (drop q) ((q : E4) 3)
  rw [join_drop, mem_sphere_zero_iff_norm.1 q.2] at h
  linarith

/-- Off the belt a point of the circle is the square of one in the right half plane. -/
theorem exists_exp_eq {c : Circle} (hc : c ≠ cayley 0) :
    ∃ α, -(Real.pi / 2) < α ∧ α < Real.pi / 2 ∧ Circle.exp (2 * α) = c := by
  have h : Complex.arg (c : ℂ) ≠ Real.pi := fun h => by
    refine hc ?_
    rw [← Circle.exp_arg c, h]
    refine Circle.ext ?_
    rw [Circle.coe_exp, Complex.exp_pi_mul_I, coe_cayley]
    simp
  refine ⟨Complex.arg (c : ℂ) / 2, ?_, ?_, ?_⟩
  · linarith [Complex.neg_pi_lt_arg (c : ℂ)]
  · linarith [lt_of_le_of_ne (Complex.arg_le_pi (c : ℂ)) h]
  · rw [mul_div_cancel₀ _ two_ne_zero, Circle.exp_arg]

/-- Twice an angle between the two right angles is not the angle of the belt. -/
theorem exp_notMem {α : ℝ} (h1 : -(Real.pi / 2) < α) (h2 : α < Real.pi / 2) :
    Circle.exp (2 * α) ≠ cayley 0 := fun h => by
  have h' := congrArg (fun u : Circle => (u : ℂ).re) h
  simp only [re_cayley, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_two_mul] at h'
  have := Real.cos_pos_of_mem_Ioo ⟨h1, h2⟩
  norm_num at h'
  exact this.ne' h'

/-- The inverse undoes the map off the belt. -/
theorem reroll_unroll {p : Space} (hp : p ∉ belt) : reroll (unroll p) = p ∧ unroll p ∉ poles := by
  obtain ⟨v, c⟩ := p
  obtain ⟨α, h1, h2, rfl⟩ := exists_exp_eq hp
  have hc : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨h1, h2⟩
  have h := unroll_exp v h1 h2
  have h3 : (unroll (v, Circle.exp (2 * α)) : E4) 3 = Real.sin α := by rw [h]; rfl
  refine ⟨Prod.ext ?_ ?_, fun hm => ?_⟩
  · show sphereRetraction 2 (drop _) = v
    rw [h, drop_join, Schoenflies.sphereRetraction_smul hc, Schoenflies.sphereRetraction_coe]
  · show Circle.exp (2 * Real.arcsin _) = _
    rw [h3, Real.arcsin_sin h1.le h2.le]
  · have hm' : (unroll (v, Circle.exp (2 * α)) : E4) 3 ^ 2 = 1 := hm
    rw [h3] at hm'
    nlinarith [Real.sin_sq_add_cos_sq α]

/-- The map undoes the inverse off the poles. -/
theorem unroll_reroll {q : S3} (hq : q ∉ poles) : unroll (reroll q) = q ∧ reroll q ∉ belt := by
  have hn := norm_drop_sq q
  have hlt : (q : E4) 3 ^ 2 < 1 := lt_of_le_of_ne (by nlinarith [sq_nonneg ‖drop q‖]) hq
  obtain ⟨hl, hu⟩ := abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 hlt)
  have h1 : -(Real.pi / 2) < Real.arcsin ((q : E4) 3) := Real.neg_pi_div_two_lt_arcsin.2 hl
  have h2 : Real.arcsin ((q : E4) 3) < Real.pi / 2 := Real.arcsin_lt_pi_div_two.2 hu
  have hd : drop (q : E4) ≠ 0 := fun h => by
    rw [h, norm_zero] at hn
    linarith
  refine ⟨Subtype.ext ?_, exp_notMem h1 h2⟩
  show (unroll (sphereRetraction 2 (drop q), Circle.exp (2 * Real.arcsin ((q : E4) 3))) : E4) = q
  have hcos : Real.cos (Real.arcsin ((q : E4) 3)) = ‖drop (q : E4)‖ := by
    rw [Real.cos_arcsin, ← hn, Real.sqrt_sq (norm_nonneg _)]
  rw [unroll_exp _ h1 h2, hcos, Schoenflies.coe_sphereRetraction hd, smul_smul,
    mul_inv_cancel₀ (norm_ne_zero_iff.2 hd), one_smul, Real.sin_arcsin hl.le hu.le, join_drop]

/-- The vector depends smoothly on its parts. -/
theorem contDiff_join {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → E3} {g : E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ fun x => join (f x) (g x) := by
  refine contDiff_piLp _ |>.2 fun i => ?_
  fin_cases i
  · exact (contDiff_piLp _).1 hf 0
  · exact (contDiff_piLp _).1 hf 1
  · exact (contDiff_piLp _).1 hf 2
  · exact hg

/-- The vector behind the map is smooth. -/
theorem contMDiff_unrollVector : ContMDiff (𝓡 3) 𝓘(ℝ, E4) ∞
    fun p : Space => join ((1 + (p.2 : ℂ).re) • (p.1 : E3)) (p.2 : ℂ).im := by
  have h : ContDiff ℝ ∞ fun q : E3 × ℂ => join ((1 + q.2.re) • q.1) q.2.im :=
    contDiff_join ((contDiff_const.add (Complex.reCLM.contDiff.comp contDiff_snd)).smul
      contDiff_fst) (Complex.imCLM.contDiff.comp contDiff_snd)
  exact h.contMDiff.comp (SphereCircleModel.contMDiff_coe_fst.prodMk_space
    SphereCircleModel.contMDiff_coe_snd)

/-- It is not zero off the belt. -/
theorem unrollVector_ne_zero {p : Space} (hp : p ∉ belt) :
    join ((1 + (p.2 : ℂ).re) • (p.1 : E3)) (p.2 : ℂ).im ≠ 0 := by
  refine join_ne_zero (Or.inl (smul_ne_zero (fun h => hp (Circle.ext ?_)) fun h => ?_))
  · have h1 : (p.2 : ℂ).re = -1 := by linarith
    have h2 := Circle.normSq_coe p.2
    rw [Complex.normSq_apply, h1] at h2
    have h3 : (p.2 : ℂ).im = 0 := by
      have : (p.2 : ℂ).im * (p.2 : ℂ).im = 0 := by linarith
      exact mul_self_eq_zero.1 this
    refine Complex.ext ?_ ?_
    · rw [h1, re_cayley]
      norm_num
    · rw [h3, im_cayley]
      norm_num
  · have := mem_sphere_zero_iff_norm.1 p.1.2
    rw [h, norm_zero] at this
    exact zero_ne_one this

/-- The map is smooth off the belt. -/
theorem contMDiffAt_unroll {p : Space} (hp : p ∉ belt) : ContMDiffAt (𝓡 3) (𝓡 3) ∞ unroll p :=
  (Manifold.contMDiffAt_sphereRetraction (unrollVector_ne_zero hp)).comp p
    (contMDiff_unrollVector p)

/-- The first three coordinates are smooth. -/
theorem contDiff_drop : ContDiff ℝ ∞ drop := by
  refine contDiff_piLp _ |>.2 fun i => ?_
  fin_cases i <;> exact (EuclideanSpace.proj (𝕜 := ℝ) (_ : Fin 4)).contDiff

/-- The inverse is smooth off the poles. -/
theorem contMDiffAt_reroll {q : S3} (hq : q ∉ poles) : ContMDiffAt (𝓡 3) (𝓡 3) ∞ reroll q := by
  have hι : ContMDiff (𝓡 3) 𝓘(ℝ, E4) ∞ fun q : S3 => (q : E4) :=
    have := Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4))
    contMDiff_coe_sphere (n := 3)
  have hn := norm_drop_sq q
  have hlt : (q : E4) 3 ^ 2 < 1 := lt_of_le_of_ne (by nlinarith [sq_nonneg ‖drop q‖]) hq
  obtain ⟨hl, hu⟩ := abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 hlt)
  have hd : drop (q : E4) ≠ 0 := fun h => by
    rw [h, norm_zero] at hn
    linarith
  refine (SphereCircleModel.contMDiff_ofProd _).comp q (ContMDiffAt.prodMk ?_ ?_)
  · exact (Manifold.contMDiffAt_sphereRetraction hd).comp q (contDiff_drop.contMDiff.comp hι q)
  · refine (contMDiff_circleExp _).comp q ?_
    have h : ContDiffAt ℝ ∞ (fun r : ℝ => 2 * Real.arcsin r) ((q : E4) 3) :=
      contDiffAt_const.mul (Real.contDiffAt_arcsin hl.ne' hu.ne)
    exact ContMDiffAt.comp (g := fun r : ℝ => 2 * Real.arcsin r) (f := fun q : S3 => (q : E4) 3) q
      h.contMDiffAt ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff.contMDiff.comp hι q)

/-- The belt is closed. -/
theorem isClosed_belt : IsClosed belt := isClosed_eq continuous_snd continuous_const

/-- The poles form a closed set. -/
theorem isClosed_poles : IsClosed poles := isClosed_eq
  (((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous.comp continuous_subtype_val).pow 2)
  continuous_const

/-- The map off the belt as a diffeomorphism onto the sphere without its poles. -/
def unrollDiffeomorph : PartialDiffeomorph (𝓡 3) (𝓡 3) Space S3 ∞ where
  toFun := unroll
  invFun := reroll
  source := beltᶜ
  target := polesᶜ
  map_source' _ hp := (reroll_unroll hp).2
  map_target' _ hq := (unroll_reroll hq).2
  left_inv' _ hp := (reroll_unroll hp).1
  right_inv' _ hq := (unroll_reroll hq).1
  open_source := isClosed_belt.isOpen_compl
  open_target := isClosed_poles.isOpen_compl
  contMDiffOn_toFun _ hp := (contMDiffAt_unroll hp).contMDiffWithinAt
  contMDiffOn_invFun _ hq := (contMDiffAt_reroll hq).contMDiffWithinAt

/-- The map is a local diffeomorphism off the belt. -/
theorem isLocalDiffeomorphAt_unroll {p : Space} (hp : p ∉ belt) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ unroll p :=
  ⟨unrollDiffeomorph, hp, eqOn_refl _ _⟩

/-- It reaches all points but the poles. -/
theorem image_unroll : unroll '' beltᶜ = polesᶜ :=
  unrollDiffeomorph.toPartialEquiv.image_source_eq_target

/-- It is injective off the belt. -/
theorem injOn_unroll : InjOn unroll beltᶜ := unrollDiffeomorph.toPartialEquiv.injOn

/-- The point of the product at which the orientations are compared. -/
def base : Space := (⟨EuclideanSpace.single 0 1, by simp⟩, 1)

open SphereCircleModel (moved flow frame)

/-- The velocity of the flow of the frame. -/
theorem hasDerivAt_moved (j : Fin 3) : HasDerivAt (fun s => moved j (base, s))
    ((1 / 2 : ℝ) • EuclideanSpace.single j (1 : ℝ)) 0 := by
  have := (((Real.hasDerivAt_sin 0).div_const 2).smul_const
    (EuclideanSpace.single j (1 : ℝ))).const_add (base.1 : E3)
  simpa [moved] using this

/-- The flow starts at the point. -/
theorem moved_zero (j : Fin 3) : moved j (base, 0) = EuclideanSpace.single 0 1 := by
  simp [moved, base]

/-- The velocity of its length. -/
theorem hasDerivAt_norm_moved (j : Fin 3) : HasDerivAt (fun s => ‖moved j (base, s)‖)
    (if j = 0 then 1 / 2 else 0) 0 := by
  have h := (hasDerivAt_moved j).norm_sq.sqrt (by simp [moved_zero])
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  · rw [moved_zero]
    fin_cases j <;> simp [inner_smul_right, EuclideanSpace.inner_single_left]
  · exact (Real.sqrt_sq (norm_nonneg _)).symm

/-- The map along the flow. -/
theorem unroll_flow (j : Fin 3) (s : ℝ) : (unroll (flow j (base, s)) : E4) =
    join (Real.cos (Real.log ‖moved j (base, s)‖ / 2) • ‖moved j (base, s)‖⁻¹ • moved j (base, s))
      (Real.sin (Real.log ‖moved j (base, s)‖ / 2)) := by
  have hm := SphereCircleModel.norm_moved_mem j (base, s)
  have hpos : 0 < ‖moved j (base, s)‖ := by linarith [hm.1]
  have h1 := Real.log_le_sub_one_of_pos hpos
  have h2 := Real.one_sub_inv_le_log_of_pos hpos
  have h3 : ‖moved j (base, s)‖⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hpos two_pos]
    linarith [hm.1]
  have hπ := Real.pi_gt_three
  have h := unroll_exp (flow j (base, s)).1 (α := Real.log ‖moved j (base, s)‖ / 2)
    (by linarith) (by linarith [hm.2])
  rw [mul_div_cancel₀ _ two_ne_zero] at h
  have e : flow j (base, s) = ((flow j (base, s)).1, Circle.exp (Real.log ‖moved j (base, s)‖)) :=
    Prod.ext rfl (one_mul _)
  rw [e]
  exact h

/-- The velocity of a vector with a last coordinate. -/
theorem hasDerivAt_join {f : ℝ → E3} {g : ℝ → ℝ} {f' : E3} {g' s : ℝ} (hf : HasDerivAt f f' s)
    (hg : HasDerivAt g g' s) : HasDerivAt (fun s => join (f s) (g s)) (join f' g') s := by
  refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.hasFDerivAt.comp_hasDerivAt s
    (f := fun s => ![f s 0, f s 1, f s 2, g s]) (hasDerivAt_pi.2 fun i => ?_)
  have h : ∀ i, HasDerivAt (fun s => f s i) (f' i) s := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt s hf
  fin_cases i
  exacts [h 0, h 1, h 2, hg]

/-- The velocity of the map along the flow. -/
theorem hasDerivAt_unroll_flow (j : Fin 3) : HasDerivAt (fun s => (unroll (flow j (base, s)) : E4))
    (![EuclideanSpace.single 3 (1 / 4), EuclideanSpace.single 1 (1 / 2),
      EuclideanSpace.single 2 (1 / 2)] j) 0 := by
  have hr := hasDerivAt_norm_moved j
  have h1 : ‖moved j (base, 0)‖ = 1 := by simp [moved_zero]
  have hl : HasDerivAt (fun s => Real.log ‖moved j (base, s)‖ / 2)
      ((if j = 0 then 1 / 2 else 0) / 2) 0 := by
    simpa [h1] using (hr.log (by simp [h1])).div_const 2
  have h := hasDerivAt_join (hl.cos.smul ((hr.inv (by simp [h1])).smul (hasDerivAt_moved j))) hl.sin
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall (unroll_flow j))
  ext i
  fin_cases j <;> fin_cases i <;> (simp [join, moved_zero]; try norm_num)

/-- A map differentiates along the frame as along its flow. -/
theorem mfderiv_frame {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Space → F}
    {p : Space} {j : Fin 3} {v : F} (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, F) f p)
    (h : HasDerivAt (fun s => f (flow j (p, s))) v 0) :
    (mfderiv (𝓡 3) 𝓘(ℝ, F) f p (frame j p) : F) = v := by
  have hγ : HasMFDerivAt 𝓘(ℝ) ((𝓡 3).prod 𝓘(ℝ)) (fun s : ℝ => (p, s)) (0 : ℝ)
      ((0 : ℝ →L[ℝ] E3).prod (ContinuousLinearMap.id ℝ ℝ)) :=
    (hasMFDerivAt_const p (0 : ℝ)).prodMk (hasMFDerivAt_id (0 : ℝ))
  have hfl := ((SphereCircleModel.contMDiff_flow j (p, (0 : ℝ))).mdifferentiableAt
    (by simp)).hasMFDerivAt.comp (0 : ℝ) hγ
  have hf' : HasMFDerivAt (𝓡 3) 𝓘(ℝ, F) f (flow j (p, 0)) (mfderiv (𝓡 3) 𝓘(ℝ, F) f p) := by
    rw [SphereCircleModel.flow_zero]
    exact hf.hasMFDerivAt
  have hc := hasMFDerivAt_unique (hf'.comp (0 : ℝ) hfl) h.hasFDerivAt.hasMFDerivAt
  exact (congrArg (fun A => A (1 : ℝ)) hc).trans (one_smul ℝ v)

/-- The point lies off the belt. -/
theorem base_notMem : base ∉ belt := fun h => by
  have h' := congrArg (fun u : Circle => (u : ℂ).re) h
  simp only [base, re_cayley, Circle.coe_one] at h'
  norm_num at h'

/-- Its image. -/
theorem coe_unroll_base : (unroll base : E4) = EuclideanSpace.single 0 1 := by
  have h := unroll_flow 0 0
  rw [SphereCircleModel.flow_zero] at h
  rw [h]
  ext i
  fin_cases i <;> simp [join, moved_zero]

/-- The map preserves the orientations at the point. -/
theorem preservesAt_base : SphereCircleModel.orientation.PreservesAt (Manifold.sphereOrientation 3)
    unroll base := by
  have hd : MDifferentiableAt (𝓡 3) (𝓡 3) unroll base :=
    (contMDiffAt_unroll base_notMem).mdifferentiableAt (by simp)
  have hι : ContMDiff (𝓡 3) 𝓘(ℝ, E4) ∞ fun q : S3 => (q : E4) :=
    have := Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4))
    contMDiff_coe_sphere (n := 3)
  let b : Module.Basis (Fin (Module.finrank ℝ E3)) ℝ (TangentSpace (𝓡 3) base) :=
    (SphereCircleModel.isLocalFrameOn_frame.toBasisAt (mem_univ base)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)
  have hb (j : Fin 3) : b (Fin.cast finrank_euclideanSpace_fin.symm j) = frame j base := by
    rw [Module.Basis.reindex_apply, IsLocalFrameOn.toBasisAt_coe]
    rfl
  rw [Manifold.Orientation.preservesAt_sphere_iff_det_pos (n := 3) finrank_euclideanSpace_fin hd b
    rfl]
  have h : ∀ j : Fin 3, (mfderiv (𝓡 3) 𝓘(ℝ, E4) (fun p => (unroll p : E4)) base
      (b (Fin.cast finrank_euclideanSpace_fin.symm j)) : E4) =
      ![EuclideanSpace.single 3 (1 / 4), EuclideanSpace.single 1 (1 / 2),
        EuclideanSpace.single 2 (1 / 2)] j := fun j => by
    rw [hb]
    exact mfderiv_frame (((hι _).mdifferentiableAt (by simp)).comp _ hd) (hasDerivAt_unroll_flow j)
  refine lt_of_lt_of_eq ?_ (congrArg (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
    (congrArg₂ (fun x (v : Fin 3 → E4) => (Fin.cons x v : Fin 4 → E4)) coe_unroll_base
      (funext h))).symm
  rw [Module.Basis.det_apply, Matrix.det_succ_row_zero]
  simp [Matrix.det_fin_three, Fin.sum_univ_succ, Module.Basis.toMatrix_apply, Fin.succAbove]

/-- The complement of the belt is connected. -/
theorem isPreconnected_compl_belt : IsPreconnected beltᶜ := by
  have hS : IsPreconnected (univ : Set (sphere (0 : E3) 1)) := by
    have h := isPreconnected_sphere (E := E3) (by rw [← Module.finrank_eq_rank']; norm_num) 0 1
    exact (preconnectedSpace_iff_univ).1 (isPreconnected_iff_preconnectedSpace.1 h)
  have h := (hS.prod (isPreconnected_Ioo (a := -(Real.pi / 2)) (b := Real.pi / 2))).image
    (fun q : sphere (0 : E3) 1 × ℝ => ((q.1, Circle.exp (2 * q.2)) : Space)) (by fun_prop)
  convert h using 1
  ext p
  constructor
  · intro hp
    obtain ⟨α, h1, h2, h3⟩ := exists_exp_eq hp
    exact ⟨(p.1, α), ⟨mem_univ _, h1, h2⟩, Prod.ext rfl h3⟩
  · rintro ⟨q, ⟨-, h1, h2⟩, rfl⟩
    exact exp_notMem h1 h2

/-- **The map preserves the orientations** off the belt. -/
theorem preservesAt_unroll {p : Space} (hp : p ∉ belt) :
    SphereCircleModel.orientation.PreservesAt (Manifold.sphereOrientation 3) unroll p :=
  preservesAt_base.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
    isPreconnected_compl_belt (fun _ h => isLocalDiffeomorphAt_unroll h) base_notMem hp

/-- The rotation of the three axes. -/
def turn : E3 ≃ₗᵢ[ℝ] E3 := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finRotate 3).symm

/-- Its value. -/
theorem turn_apply (w : E3) : turn w = !₂[w 1, w 2, w 0] := by
  ext i
  fin_cases i <;> rfl

/-- The coordinates of the half sphere of a pole by central projection. -/
def ball (r : ℝ) (w : E3) : S3 := sphereRetraction 3 (join ((1 / 2 : ℝ) • turn w) r)

/-- Their value. -/
theorem coe_ball {r : ℝ} (hr : r = 1 ∨ r = -1) (w : E3) :
    (ball r w : E4) = ‖join ((1 / 2 : ℝ) • turn w) r‖⁻¹ • join ((1 / 2 : ℝ) • turn w) r :=
  Schoenflies.coe_sphereRetraction
    (join_ne_zero (Or.inr (by rcases hr with rfl | rfl <;> norm_num)))

/-- They form a diffeomorphism of three-space onto the half sphere of the pole. -/
def ballDiffeomorph {r : ℝ} (hr : r = 1 ∨ r = -1) : PartialDiffeomorph (𝓡 3) (𝓡 3) E3 S3 ∞ where
  toFun := ball r
  invFun q := (2 * r * ((q : E4) 3)⁻¹) • turn.symm (drop q)
  source := univ
  target := {q | 0 < r * (q : E4) 3}
  map_source' w _ := by
    have hr2 : r * r = 1 := by rcases hr with rfl | rfl <;> norm_num
    have hN : 0 < ‖join ((1 / 2 : ℝ) • turn w) r‖ := norm_pos_iff.2
      (join_ne_zero (Or.inr fun h => by
      simp [h] at hr2))
    show 0 < r * (ball r w : E4) 3
    rw [coe_ball hr]
    show 0 < r * (‖join ((1 / 2 : ℝ) • turn w) r‖⁻¹ * r)
    rw [mul_left_comm, hr2, mul_one]
    exact inv_pos.2 hN
  map_target' _ _ := mem_univ _
  left_inv' w _ := by
    have hr2 : r * r = 1 := by rcases hr with rfl | rfl <;> norm_num
    have hr0 : r ≠ 0 := fun h => by simp [h] at hr2
    have hN : ‖join ((1 / 2 : ℝ) • turn w) r‖ ≠ 0 := norm_ne_zero_iff.2 (join_ne_zero (Or.inr hr0))
    show (2 * r * ((ball r w : E4) 3)⁻¹) • turn.symm (drop (ball r w)) = w
    rw [coe_ball hr, smul_join, drop_join]
    show (2 * r * (‖join ((1 / 2 : ℝ) • turn w) r‖⁻¹ * r)⁻¹) • _ = w
    rw [map_smul, map_smul, turn.symm_apply_apply, smul_smul, smul_smul]
    convert one_smul ℝ w
    field_simp
  right_inv' q hq := by
    have hq' : 0 < r * (q : E4) 3 := hq
    have hr2 : r * r = 1 := by rcases hr with rfl | rfl <;> norm_num
    have hq0 : (q : E4) 3 ≠ 0 := fun h => by simp [h] at hq'
    have h : join ((1 / 2 : ℝ) • turn ((2 * r * ((q : E4) 3)⁻¹) • turn.symm (drop q))) r =
        (r * ((q : E4) 3)⁻¹) • (q : E4) := by
      refine Eq.trans ?_ (congrArg (fun x : E4 => (r * ((q : E4) 3)⁻¹) • x) (join_drop (q : E4)))
      show _ = (r * ((q : E4) 3)⁻¹) • join (drop q) ((q : E4) 3)
      rw [smul_join, map_smul, turn.apply_symm_apply, smul_smul]
      congr 1
      · congr 1
        ring
      · field_simp
    show sphereRetraction 3 _ = q
    rw [h, Schoenflies.sphereRetraction_smul, Schoenflies.sphereRetraction_coe]
    have h1 : r * ((q : E4) 3)⁻¹ = (r * (q : E4) 3) * (((q : E4) 3)⁻¹) ^ 2 := by field_simp
    rw [h1]
    positivity
  open_source := isOpen_univ
  open_target := isOpen_lt continuous_const (continuous_const.mul
    ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous.comp continuous_subtype_val))
  contMDiffOn_toFun w _ := by
    have hr0 : r ≠ 0 := by rcases hr with rfl | rfl <;> norm_num
    exact ((Manifold.contMDiffAt_sphereRetraction (join_ne_zero (Or.inr hr0))).comp w
      (contDiff_join (turn.contDiff.const_smul _) contDiff_const).contMDiff.contMDiffAt
        ).contMDiffWithinAt
  contMDiffOn_invFun q hq := by
    have hq' : 0 < r * (q : E4) 3 := hq
    have hq0 : (q : E4) 3 ≠ 0 := fun h => by simp [h] at hq'
    have hι : ContMDiff (𝓡 3) 𝓘(ℝ, E4) ∞ fun q : S3 => (q : E4) :=
      have := Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4))
      contMDiff_coe_sphere (n := 3)
    have h : ContDiffAt ℝ ∞ (fun q : E4 => (2 * r * (q 3)⁻¹) • turn.symm (drop q)) q :=
      (contDiffAt_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff.contDiffAt.inv
        hq0)).smul (turn.symm.contDiff.comp contDiff_drop).contDiffAt
    exact (h.contMDiffAt.comp q (hι q)).contMDiffWithinAt

/-- The velocity of the coordinates at the pole. -/
theorem hasDerivAt_ball {r : ℝ} (hr : r = 1 ∨ r = -1) (j : Fin 3) :
    HasDerivAt (fun s : ℝ => (ball r (s • EuclideanSpace.single j (1 : ℝ)) : E4))
      (join ((1 / 2 : ℝ) • turn (EuclideanSpace.single j 1)) 0) 0 := by
  have hr2 : r ^ 2 = 1 := by rcases hr with rfl | rfl <;> norm_num
  have hn : HasDerivAt (fun s : ℝ => √(s ^ 2 / 4 + 1)) 0 0 := by
    have h : HasDerivAt (fun s : ℝ => s ^ 2 / 4 + 1) 0 0 := by
      simpa using ((hasDerivAt_pow 2 (0 : ℝ)).div_const 4).add_const 1
    simpa using h.sqrt (by norm_num)
  have hv : HasDerivAt (fun s : ℝ => (1 / 2 : ℝ) • turn (s • EuclideanSpace.single j (1 : ℝ)))
      ((1 / 2 : ℝ) • turn (EuclideanSpace.single j (1 : ℝ))) 0 := by
    simp only [map_smul]
    exact (((hasDerivAt_id (0 : ℝ)).smul_const (turn (EuclideanSpace.single j (1 : ℝ)))).const_smul
      (1 / 2 : ℝ)).congr_deriv (by rw [one_smul])
  have h := (hn.inv (by norm_num)).smul (hasDerivAt_join hv (hasDerivAt_const 0 r))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  · simp
  · have hs : ‖join ((1 / 2 : ℝ) • turn (s • EuclideanSpace.single j (1 : ℝ))) r‖ =
      √(s ^ 2 / 4 + 1) := by
      rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq (by positivity) (norm_nonneg _), ← sq, norm_join_sq,
        hr2, norm_smul, turn.norm_map, norm_smul, PiLp.norm_single, mul_pow, mul_pow]
      norm_num
      ring
    simp only [coe_ball hr, hs]
    rfl

/-- They preserve the orientation at the pole exactly at the upper pole. -/
theorem preservesAt_ball_iff {r : ℝ} (hr : r = 1 ∨ r = -1) :
    (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.sphereOrientation 3) (ball r) 0 ↔
      r = -1 := by
  have hd : MDifferentiableAt (𝓡 3) (𝓡 3) (ball r) 0 :=
    (IsLocalDiffeomorphAt.contMDiffAt ⟨ballDiffeomorph hr, mem_univ _, eqOn_refl _ _⟩ :
      ContMDiffAt (𝓡 3) (𝓡 3) ∞ (ball r) 0).mdifferentiableAt (by simp)
  have hι : ContMDiff (𝓡 3) 𝓘(ℝ, E4) ∞ fun q : S3 => (q : E4) :=
    have := Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4))
    contMDiff_coe_sphere (n := 3)
  have hd' : DifferentiableAt ℝ (fun w => (ball r w : E4)) 0 :=
    (((hι _).mdifferentiableAt (by simp)).comp _ hd).differentiableAt
  rw [Manifold.preservesAt_euclidean_sphereOrientation_iff 3 hd]
  have h : ∀ j : Fin 3, fderiv ℝ (fun w => (ball r w : E4)) 0 (EuclideanSpace.single j 1) =
      ![EuclideanSpace.single 2 (1 / 2), EuclideanSpace.single 0 (1 / 2),
        EuclideanSpace.single 1 (1 / 2)] j := fun j => by
    have hl : HasDerivAt (fun s : ℝ => s • EuclideanSpace.single j (1 : ℝ))
        (EuclideanSpace.single j (1 : ℝ)) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j (1 : ℝ))
    have h0 : (0 : E3) = (0 : ℝ) • EuclideanSpace.single j (1 : ℝ) := (zero_smul _ _).symm
    have h1 : HasFDerivAt (fun w => (ball r w : E4)) (fderiv ℝ (fun w => (ball r w : E4)) 0)
        ((0 : ℝ) • EuclideanSpace.single j (1 : ℝ)) := h0 ▸ hd'.hasFDerivAt
    have h2 : HasDerivAt ((fun w => (ball r w : E4)) ∘ fun s : ℝ => s • EuclideanSpace.single j
        (1 : ℝ)) _ 0 := h1.comp_hasDerivAt 0 hl
    refine (h2.unique (hasDerivAt_ball hr j :)).trans ?_
    rw [turn_apply]
    ext i
    fin_cases j <;> fin_cases i <;> simp [join]
  have hx : (ball r 0 : E4) = EuclideanSpace.single 3 r := by
    have hn : ‖join ((1 / 2 : ℝ) • turn 0) r‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_join_sq]
      rcases hr with rfl | rfl <;> simp
    rw [coe_ball hr, hn]
    ext i
    fin_cases i <;> simp [join]
  have hdet : (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
      (Fin.cons (ball r 0 : E4) fun j : Fin 3 => fderiv ℝ (fun w => (ball r w : E4)) 0
        (EuclideanSpace.single j 1)) = -r / 8 := by
    rw [hx, funext h, Module.Basis.det_apply, Matrix.det_succ_row_zero]
    simp [Matrix.det_fin_three, Fin.sum_univ_succ, Module.Basis.toMatrix_apply, Fin.succAbove]
    ring
  rw [hdet]
  rcases hr with rfl | rfl <;> norm_num

/-- The sphere of dimension zero. -/
abbrev S0 : Type := sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1

/-- They are local diffeomorphisms. -/
theorem isLocalDiffeomorph_ball {r : ℝ} (hr : r = 1 ∨ r = -1) (w : E3) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (ball r) w :=
  ⟨ballDiffeomorph hr, mem_univ _, eqOn_refl _ _⟩

/-- At the upper pole they preserve the orientation everywhere. -/
theorem preservesAt_ball (w : E3) :
    (Manifold.Orientation.euclidean 3).PreservesAt (-Manifold.sphereOrientation 3) (ball 1) w ∧
      (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.sphereOrientation 3)
        (ball (-1)) w := by
  constructor
  · rcases Manifold.Orientation.forall_preservesAt_or_forall_neg (Manifold.Orientation.euclidean 3)
      (Manifold.sphereOrientation 3) (n := ∞) (by simp) (isPreconnected_univ (α := E3))
      fun x _ => isLocalDiffeomorph_ball (Or.inl rfl) x with h | h
    · have := (preservesAt_ball_iff (Or.inl rfl)).1 (h 0 (mem_univ _))
      norm_num at this
    · exact h w (mem_univ _)
  · exact ((preservesAt_ball_iff (Or.inr rfl)).2 rfl).of_isPreconnected_of_isLocalDiffeomorphAt
      (n := ∞) (by simp) isPreconnected_univ (fun x _ => isLocalDiffeomorph_ball (Or.inr rfl) x)
      (mem_univ _) (mem_univ _)

/-- The coordinates about both poles. -/
def twoBalls (p : S0 × E3) : S3 := ball ((p.1 : EuclideanSpace ℝ (Fin 1)) 0) p.2

/-- They are smooth. -/
theorem contMDiff_twoBalls : ContMDiff ((𝓡 0).prod (𝓡 3)) (𝓡 3) ∞ twoBalls := fun p => by
  have hι : ContMDiff (𝓡 0) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) ∞
      fun q : S0 => (q : EuclideanSpace ℝ (Fin 1)) :=
    have := Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 0 + 1))
    contMDiff_coe_sphere (n := 0)
  have hr : ((p.1 : EuclideanSpace ℝ (Fin 1)) 0) ≠ 0 := by
    rcases Manifold.coe_sphere_zero_apply_eq_one_or p.1 with h | h <;> rw [h] <;> norm_num
  have h : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 1) × E3 => join ((1 / 2 : ℝ) • turn q.2)
    (q.1 0) :=
    contDiff_join ((turn.contDiff.comp contDiff_snd).const_smul _)
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.comp contDiff_fst)
  exact (Manifold.contMDiffAt_sphereRetraction (join_ne_zero (Or.inr hr))).comp p
    (h.contMDiff.comp ((hι.comp contMDiff_fst).prodMk_space contMDiff_snd) p)

/-- The sphere of dimension zero has two points. -/
theorem eq_one_or (u : S0) : (u : EuclideanSpace ℝ (Fin 1)) 0 = 1 ∨
    (u : EuclideanSpace ℝ (Fin 1)) 0 = -1 := Manifold.coe_sphere_zero_apply_eq_one_or u

/-- A point of it is known by its coordinate. -/
theorem sphere_zero_ext {u v : S0} (h : (u : EuclideanSpace ℝ (Fin 1)) 0 =
    (v : EuclideanSpace ℝ (Fin 1)) 0) : u = v := by
  refine Subtype.ext (PiLp.ext fun i => ?_)
  rw [Fin.fin_one_eq_zero i]
  exact h

/-- Two points of it on one side are equal. -/
theorem eq_of_mul_pos {u v : S0} (h : 0 < (u : EuclideanSpace ℝ (Fin 1)) 0 *
    (v : EuclideanSpace ℝ (Fin 1)) 0) : u = v := by
  refine sphere_zero_ext ?_
  rcases eq_one_or u with hu | hu <;> rcases eq_one_or v with hv | hv <;> rw [hu, hv] at h ⊢ <;>
    norm_num at h

/-- The half sphere lies on the side of its pole. -/
theorem ball_apply_three {r : ℝ} (hr : r = 1 ∨ r = -1) (w : E3) : 0 < r * (ball r w : E4) 3 :=
  (ballDiffeomorph hr).map_source (mem_univ w)

/-- They are injective. -/
theorem twoBalls_injective : Function.Injective twoBalls := by
  rintro ⟨u, w⟩ ⟨u', w'⟩ h
  have h' : ball ((u : EuclideanSpace ℝ (Fin 1)) 0) w = ball ((u' : EuclideanSpace ℝ (Fin 1)) 0)
    w' := h
  have h1 := ball_apply_three (eq_one_or u) w
  have h2 := ball_apply_three (eq_one_or u') w'
  have hu : u = u' := by
    rw [← h'] at h2
    refine eq_of_mul_pos (pos_of_mul_pos_left ?_ (sq_nonneg
      ((ball ((u : EuclideanSpace ℝ (Fin 1)) 0) w : E4) 3)))
    have := mul_pos h1 h2
    linarith
  subst hu
  exact Prod.ext rfl ((ballDiffeomorph (eq_one_or u)).toPartialEquiv.injOn (mem_univ _) (mem_univ _)
    h')

/-- Near a point they are the coordinates about one pole. -/
theorem eventuallyEq_twoBalls (p : S0 × E3) : twoBalls =ᶠ[𝓝 p]
    ball ((p.1 : EuclideanSpace ℝ (Fin 1)) 0) ∘ Prod.snd := by
  have hc : Continuous fun q : S0 × E3 => (p.1 : EuclideanSpace ℝ (Fin 1)) 0 *
      (q.1 : EuclideanSpace ℝ (Fin 1)) 0 := continuous_const.mul
    ((EuclideanSpace.proj (0 : Fin 1) (𝕜 := ℝ)).continuous.comp
      (continuous_subtype_val.comp continuous_fst))
  have hp : 0 < (p.1 : EuclideanSpace ℝ (Fin 1)) 0 * (p.1 : EuclideanSpace ℝ (Fin 1)) 0 := by
    rcases eq_one_or p.1 with h | h <;> rw [h] <;> norm_num
  filter_upwards [(isOpen_lt continuous_const hc).mem_nhds hp] with q hq
  show ball _ _ = ball _ _
  rw [← eq_of_mul_pos hq]

/-- They preserve the orientation of the framed sphere. -/
theorem preservesAt_twoBalls (p : S0 × E3) :
    ((Manifold.sphereOrientation 0).prod (Manifold.Orientation.euclidean 3)).PreservesAt
      (-Manifold.sphereOrientation 3) twoBalls p := by
  refine Manifold.Orientation.PreservesAt.congr_of_eventuallyEq ?_ (eventuallyEq_twoBalls p).symm
  have hd {r : ℝ} (hr : r = 1 ∨ r = -1) : MDifferentiableAt (𝓡 3) (𝓡 3) (ball r) p.2 :=
    (isLocalDiffeomorph_ball hr p.2).mdifferentiableAt (by simp)
  rcases eq_one_or p.1 with h | h
  · rw [h]
    exact (preservesAt_ball p.2).1.comp (Manifold.Orientation.preservesAt_snd_of_unique
      (Manifold.sphereOrientation 0) (Manifold.Orientation.euclidean 3) p
        (Manifold.sphereOrientation_zero_toFun_of_pos p.1 (by rw [h]; norm_num)))
      (hd (Or.inl rfl)) mdifferentiableAt_snd
  · rw [h]
    have h' := Manifold.Orientation.preservesAt_snd_of_unique (-Manifold.sphereOrientation 0)
      (Manifold.Orientation.euclidean 3) p
        (Manifold.neg_sphereOrientation_zero_toFun_of_neg p.1 (by rw [h]; norm_num))
    rw [Manifold.Orientation.neg_prod] at h'
    exact (preservesAt_ball p.2).2.neg_neg.comp h'.of_neg_left (hd (Or.inr rfl))
      mdifferentiableAt_snd

/-- **The feet of the handle**: the half spheres about the poles as a framed sphere of dimension
zero. -/
def feet : Manifold.FramedSphere.Embedding (Manifold.sphereOrientation 3) 0 3 where
  toFun p := twoBalls (p.1, p.2)
  injective' p q h := by
    have h' := Prod.ext_iff.1 (twoBalls_injective h)
    exact Prod.ext h'.1 (Subtype.ext h'.2)
  exists_extension' := ⟨twoBalls, contMDiff_twoBalls, fun _ => rfl, fun p => preservesAt_twoBalls _⟩

/-- The centre of the coordinates is the pole. -/
theorem coe_ball_zero {r : ℝ} (hr : r = 1 ∨ r = -1) : (ball r 0 : E4) = join 0 r := by
  have hn : ‖join ((1 / 2 : ℝ) • turn 0) r‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_join_sq]
    rcases hr with rfl | rfl <;> simp
  rw [coe_ball hr, hn, inv_one, one_smul, map_zero, smul_zero]

/-- The core of the feet is the pair of poles. -/
theorem core_feet : feet.core = poles := by
  ext q
  constructor
  · rintro ⟨u, rfl⟩
    show (ball ((u : EuclideanSpace ℝ (Fin 1)) 0) 0 : E4) 3 ^ 2 = 1
    rw [coe_ball_zero (eq_one_or u)]
    show ((u : EuclideanSpace ℝ (Fin 1)) 0) ^ 2 = 1
    rcases eq_one_or u with h | h <;> rw [h] <;> norm_num
  · intro hq
    have hq' : (q : E4) 3 ^ 2 = 1 := hq
    have hr : (q : E4) 3 = 1 ∨ (q : E4) 3 = -1 := sq_eq_one_iff.1 hq'
    refine ⟨⟨EuclideanSpace.single 0 ((q : E4) 3), ?_⟩, Subtype.ext ?_⟩
    · rw [mem_sphere_zero_iff_norm, PiLp.norm_single]
      rcases hr with h | h <;> rw [h] <;> norm_num
    · have hd : drop (q : E4) = 0 := by
        have := norm_drop_sq q
        rw [hq', sub_self] at this
        exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
      show (ball ((EuclideanSpace.single 0 ((q : E4) 3) : EuclideanSpace ℝ (Fin 1)) 0) 0 : E4) = q
      rw [PiLp.single_apply, if_pos rfl, coe_ball_zero hr, ← hd, join_drop]

/-- The handle, as coordinates about the belt. -/
def handle (p : EuclideanSpace ℝ (Fin (0 + 1)) × sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1) :
    Space :=
  (Manifold.sphereEquiv turn p.2, cayley (p.1 0 / 2))

/-- The map carries the handle to the feet. -/
theorem unroll_handle (u : S0) (v : sphere (0 : E3) 1) {θ : ℝ} (hθ : 0 < θ) :
    unroll (handle (θ • (u : EuclideanSpace ℝ (Fin (0 + 1))), v)) = twoBalls (u, θ • (v : E3)) := by
  obtain ⟨r, hr⟩ : ∃ r, r = (u : EuclideanSpace ℝ (Fin 1)) 0 := ⟨_, rfl⟩
  have hr' := eq_one_or u
  rw [← hr] at hr'
  have hr2 : r ^ 2 = 1 := by rcases hr' with rfl | rfl <;> norm_num
  show sphereRetraction 3 (join ((1 + (cayley (θ * (u : EuclideanSpace ℝ (Fin 1)) 0 / 2) : ℂ).re) •
    turn v) (cayley (θ * (u : EuclideanSpace ℝ (Fin 1)) 0 / 2) : ℂ).im) =
      sphereRetraction 3 (join ((1 / 2 : ℝ) • turn (θ • (v : E3)))
        ((u : EuclideanSpace ℝ (Fin 1)) 0))
  rw [← hr, re_cayley, im_cayley, map_smul, smul_smul]
  have hpos : 0 < θ / ((θ * r / 2) ^ 2 + 1) := by positivity
  rw [← Schoenflies.sphereRetraction_smul hpos (join ((1 / 2 * θ) • turn v) r), smul_join,
    smul_smul]
  have hne : (θ * r / 2) ^ 2 + 1 ≠ 0 := by positivity
  congr 3
  · field_simp
    linear_combination (2 * θ ^ 2) * hr2
  · field_simp

/-- The inverse of the handle. -/
def unhandle (p : Space) :
    EuclideanSpace ℝ (Fin (0 + 1)) × sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1 :=
  (EuclideanSpace.single 0 (2 * ((p.2 : ℂ).im / (1 - (p.2 : ℂ).re))),
    Manifold.sphereEquiv turn.symm p.1)

/-- It undoes the handle. -/
theorem unhandle_handle (p) : unhandle (handle p) = p := by
  refine Prod.ext (PiLp.ext fun i => ?_) ((Manifold.sphereEquiv turn).symm_apply_apply p.2)
  rw [Fin.fin_one_eq_zero i]
  show (EuclideanSpace.single 0 (2 * ((cayley (p.1 0 / 2) : ℂ).im /
    (1 - (cayley (p.1 0 / 2) : ℂ).re))) : EuclideanSpace ℝ (Fin 1)) 0 = _
  rw [PiLp.single_apply, if_pos rfl, re_cayley, im_cayley]
  have hne : (p.1 0 / 2) ^ 2 + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- The handle is smooth. -/
theorem contMDiff_handle : ContMDiff ((𝓡 (0 + 1)).prod (𝓡 2)) (𝓡 3) ∞ handle := by
  have := Manifold.fact_finrank_euclideanSpace_succ 2
  refine SphereCircleModel.contMDiff_ofProd.comp (ContMDiff.prodMk ?_ ?_)
  · exact ((Manifold.contMDiff_sphereEquiv turn).of_le le_top).comp contMDiff_snd
  · exact (contMDiff_cayley.comp (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.div_const
      2).contMDiff)).comp contMDiff_fst

/-- Its inverse is smooth off the sphere over `1`. -/
theorem contMDiffAt_unhandle {p : Space} (hp : (p.2 : ℂ).re ≠ 1) :
    ContMDiffAt (𝓡 3) ((𝓡 (0 + 1)).prod (𝓡 2)) ∞ unhandle p := by
  have := Manifold.fact_finrank_euclideanSpace_succ 2
  have h : ContDiffAt ℝ ∞ (fun c : ℂ => (EuclideanSpace.single 0 (2 * (c.im / (1 - c.re))) :
      EuclideanSpace ℝ (Fin (0 + 1)))) p.2 := by
    refine contDiffAt_piLp _ |>.2 fun i => ?_
    rw [Fin.fin_one_eq_zero i]
    simp only [PiLp.single_apply, if_true]
    exact contDiffAt_const.mul ((Complex.imCLM.contDiff.contDiffAt).div
      (contDiffAt_const.sub Complex.reCLM.contDiff.contDiffAt) (sub_ne_zero.2 hp.symm))
  refine ContMDiffAt.prodMk (ContMDiffAt.comp (f := fun p : Space => (p.2 : ℂ))
    (g := fun c : ℂ => (EuclideanSpace.single 0 (2 * (c.im / (1 - c.re))) :
      EuclideanSpace ℝ (Fin (0 + 1)))) p h.contMDiffAt (SphereCircleModel.contMDiff_coe_snd p)) ?_
  exact (((Manifold.contMDiff_sphereEquiv turn.symm).of_le le_top).comp
    (contMDiff_fst.comp SphereCircleModel.contMDiff_toProd)) p

/-- **The belt is the belt sphere of the handle** on these feet. -/
theorem isBeltSphere : feet.IsBeltSphere unroll belt := by
  refine ⟨handle, fun p _ q _ h => ?_, contMDiff_handle.contMDiffOn, fun q _ => ?_, ?_, ?_⟩
  · rw [← unhandle_handle p, h, unhandle_handle]
  · refine Manifold.bijective_mfderiv_of_leftInverse (g := unhandle)
      ((contMDiff_handle q).mdifferentiableAt (by simp))
      ((contMDiffAt_unhandle fun h => ?_).mdifferentiableAt (by simp))
      (Filter.Eventually.of_forall unhandle_handle) (by simp)
    have h' : (cayley (q.1 0 / 2) : ℂ).re = 1 := h
    rw [re_cayley, div_eq_one_iff_eq (by positivity)] at h'
    linarith
  · ext p
    constructor
    · intro hp
      refine ⟨(0, Manifold.sphereEquiv turn.symm p.1), ⟨rfl, mem_univ _⟩, Prod.ext ?_ ?_⟩
      · exact (Manifold.sphereEquiv turn).apply_symm_apply p.1
      · show cayley ((0 : EuclideanSpace ℝ (Fin 1)) 0 / 2) = _
        rw [PiLp.zero_apply, zero_div]
        exact hp.symm
    · rintro ⟨⟨x, v⟩, ⟨hx, -⟩, rfl⟩
      obtain rfl : x = 0 := hx
      show cayley ((0 : EuclideanSpace ℝ (Fin 1)) 0 / 2) = _
      rw [PiLp.zero_apply, zero_div]
  · rintro u v w θ hθ hw
    rw [unroll_handle u v hθ.1, ← hw]
    rfl

end FurtherNotions.KnotFloer.HandleUnknot
