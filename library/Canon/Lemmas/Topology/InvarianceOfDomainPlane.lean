/-
Invariance of domain in dimension two, through the fundamental group of the circle.
-/
import Canon.Lemmas.Surface.Circle
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Invariance of domain in the plane

An injective continuous map from an open subset of the plane to the plane is open.  The proof
uses only the covering `Circle.exp : ℝ → Circle`:

* a continuous odd map of the circle to itself is not null-homotopic;
* for `f` continuous and injective on a closed disc with centre `c`, the loop
  `z ↦ f (c + r z) - f c` on the circle avoids `0` and is homotopic, through loops avoiding `0`,
  to an odd loop, so its direction is not null-homotopic;
* if a point `w` close to `f c` were missing from the image of the disc, the direction of
  `z ↦ f (c + r z) - w` would be null-homotopic and homotopic to the previous one.

## Main statements

* `Circle.not_nullhomotopic_of_odd`
* `Complex.mem_interior_image_closedBall_of_injOn`
* `Complex.isOpen_image_of_continuousOn_of_injOn`
* `isOpen_image_of_continuousOn_of_injOn_of_finrank_eq_two`
-/

open Topology Metric Set

namespace Circle

/-- A null-homotopic map into the circle lifts through the covering `Circle.exp`. -/
theorem exists_lift_of_nullhomotopic {X : Type*} [TopologicalSpace X] (g : C(X, Circle))
    (h : g.Nullhomotopic) : ∃ θ : C(X, ℝ), ∀ x, Circle.exp (θ x) = g x := by
  obtain ⟨c, ⟨H⟩⟩ := h
  obtain ⟨t₀, ht₀⟩ := Circle.exp_surjective c
  let G : ContinuousMap.Homotopy (ContinuousMap.const X c) g := H.symm
  let K : C(unitInterval × X, Circle) := G.toContinuousMap
  have K0 : ∀ a, K (0, a) = Circle.exp ((ContinuousMap.const X t₀) a) := by
    intro a
    simp [K, ht₀]
  let L := Circle.isCoveringMap_exp.liftHomotopy K (ContinuousMap.const X t₀) K0
  refine ⟨⟨fun z => L (1, z), by fun_prop⟩, fun z => ?_⟩
  have h := congr_fun (Circle.isCoveringMap_exp.liftHomotopy_lifts K
    (ContinuousMap.const X t₀) K0) (1, z)
  have h1 : K (1, z) = g z := by simp [K]
  exact h.trans h1

/-- The circle is connected. -/
theorem connectedSpace : ConnectedSpace Circle :=
  Circle.exp_surjective.connectedSpace Circle.exp.continuous

/-- A continuous odd map of the circle to itself is not null-homotopic (the Borsuk-Ulam theorem
in dimension one). -/
theorem not_nullhomotopic_of_odd (g : C(Circle, Circle)) (hodd : ∀ z, g (-z) = -g z) :
    ¬ g.Nullhomotopic := by
  intro h
  obtain ⟨θ, hθ⟩ := exists_lift_of_nullhomotopic g h
  have := connectedSpace
  -- `z ↦ θ (-z)` and `z ↦ θ z + (θ (-1) - θ 1)` lift the same map and agree at `1`
  have key : ∀ z : Circle, θ (-z) = θ z + (θ (-1) - θ 1) := by
    intro z
    have h := Circle.isCoveringMap_exp.eq_of_comp_eq
      (g₁ := fun z : Circle => θ (-z)) (g₂ := fun z : Circle => θ z + (θ (-1) - θ 1))
      (by fun_prop) (by fun_prop)
      (by
        funext z
        have h1 : Circle.exp (θ (-1) - θ 1) = -1 := by
          rw [sub_eq_add_neg, Circle.exp_add, Circle.exp_neg, hθ, hθ, hodd]
          simp
        simp only [Function.comp_apply, Circle.exp_add, hθ, h1, hodd]
        simp) 1
      (by simp)
    exact congr_fun h z
  have h1 := key 1
  have h2 := key (-1)
  rw [neg_neg] at h2
  have h3 : θ (-1) = θ 1 := by linarith
  have h4 : g (-1) = g 1 := by rw [← hθ, ← hθ, h3]
  rw [hodd] at h4
  exact Circle.neg_ne_self _ h4

variable {X : Type*} [TopologicalSpace X]

/-- The direction `h x / ‖h x‖` of a non-vanishing complex-valued map, as a map to the circle. -/
noncomputable def unitDirection (h : C(X, ℂ)) (hne : ∀ x, h x ≠ 0) : C(X, Circle) where
  toFun x := ⟨h x / ‖h x‖, by simp [Submonoid.unitSphere, hne x]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact (map_continuous h).div (Complex.continuous_ofReal.comp (map_continuous h).norm)
      (fun x => by simpa using hne x)

/-- The direction of `h` at `x` is `h x / ‖h x‖`. -/
theorem coe_unitDirection (h : C(X, ℂ)) (hne : ∀ x, h x ≠ 0) (x : X) :
    (unitDirection h hne x : ℂ) = h x / ‖h x‖ := rfl

/-- A homotopy through non-vanishing maps gives a homotopy between the directions of its two
ends. -/
theorem unitDirection_homotopic (H : C(unitInterval × X, ℂ)) (hne : ∀ p, H p ≠ 0)
    (h₀ h₁ : C(X, ℂ)) (hne₀ : ∀ x, h₀ x ≠ 0) (hne₁ : ∀ x, h₁ x ≠ 0)
    (H0 : ∀ x, H (0, x) = h₀ x) (H1 : ∀ x, H (1, x) = h₁ x) :
    (unitDirection h₀ hne₀).Homotopic (unitDirection h₁ hne₁) :=
  ⟨{ toContinuousMap := unitDirection H hne
     map_zero_left := fun x => by
       apply Circle.ext
       simp [coe_unitDirection, H0]
     map_one_left := fun x => by
       apply Circle.ext
       simp [coe_unitDirection, H1] }⟩

end Circle

namespace Complex

/-- Let `f` be continuous and injective on the closed disc of centre `c` and radius `r > 0`, and
let `m` be a lower bound of `‖f z - f c‖` on the boundary circle.  Then the image of the disc
contains the open disc of centre `f c` and radius `m`. -/
theorem ball_subset_image_closedBall_of_injOn {f : ℂ → ℂ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hf : ContinuousOn f (closedBall c r)) (hinj : InjOn f (closedBall c r)) {m : ℝ}
    (hm : ∀ z ∈ sphere c r, m ≤ ‖f z - f c‖) : ball (f c) m ⊆ f '' closedBall c r := by
  intro w hw
  by_contra hw'
  rw [mem_ball, dist_eq_norm] at hw
  have hP : ∀ u : ℂ, ‖u‖ ≤ 1 → c + r * u ∈ closedBall c r := by
    intro u hu
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le hu
  have hS : ∀ z : Circle, c + r * (z : ℂ) ∈ sphere c r := by
    intro z
    rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hr.le, Circle.norm_coe, mul_one]
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  -- continuity of `f` along a continuous family of points of the unit disc
  have hcomp : ∀ (u : unitInterval × Circle → ℂ), Continuous u → (∀ y, ‖u y‖ ≤ 1) →
      Continuous fun y => f (c + r * u y) := by
    intro u hu hu1
    exact hf.comp_continuous (by fun_prop) (fun y => hP _ (hu1 y))
  have hcoe0 : Continuous fun z : Circle => (z : ℂ) := continuous_subtype_val
  have hcoe : Continuous fun p : unitInterval × Circle => (p.2 : ℂ) := hcoe0.comp continuous_snd
  have hI : Continuous fun p : unitInterval × Circle => ((p.1 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)
  have h1t : ∀ t : unitInterval, (1 + ((t : ℝ) : ℂ)) ≠ 0 := by
    intro t
    have : (0 : ℝ) < 1 + (t : ℝ) := by linarith [t.2.1]
    exact_mod_cast this.ne'
  have hn1t : ∀ t : unitInterval, ‖(1 + ((t : ℝ) : ℂ))‖ = 1 + (t : ℝ) := by
    intro t
    have : (0 : ℝ) ≤ 1 + (t : ℝ) := by linarith [t.2.1]
    rw [show (1 + ((t : ℝ) : ℂ)) = ((1 + (t : ℝ) : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_of_nonneg this]
  -- the loop `a z = f (c + r z) - f c` and its lower bound
  have ha : ∀ z : Circle, m ≤ ‖f (c + r * (z : ℂ)) - f c‖ := fun z => hm _ (hS z)
  have hmpos : 0 < m := lt_of_le_of_lt (norm_nonneg _) hw
  -- homotopy A: from `a` to an odd loop
  have hu1 : ∀ p : unitInterval × Circle, ‖(p.2 : ℂ) / (1 + ((p.1 : ℝ) : ℂ))‖ ≤ 1 := by
    intro p
    rw [norm_div, Circle.norm_coe, hn1t, div_le_one (by linarith [p.1.2.1])]
    linarith [p.1.2.1]
  have hu2 : ∀ p : unitInterval × Circle,
      ‖-((p.1 : ℝ) : ℂ) * (p.2 : ℂ) / (1 + ((p.1 : ℝ) : ℂ))‖ ≤ 1 := by
    intro p
    rw [norm_div, norm_mul, norm_neg, Circle.norm_coe, hn1t, mul_one, Complex.norm_real,
      Real.norm_of_nonneg p.1.2.1, div_le_one (by linarith [p.1.2.1])]
    linarith [p.1.2.1]
  have hc1 : Continuous fun p : unitInterval × Circle =>
      f (c + r * ((p.2 : ℂ) / (1 + ((p.1 : ℝ) : ℂ)))) :=
    hcomp _ (hcoe.div (continuous_const.add hI) fun p => h1t p.1) hu1
  have hc2 : Continuous fun p : unitInterval × Circle =>
      f (c + r * (-((p.1 : ℝ) : ℂ) * (p.2 : ℂ) / (1 + ((p.1 : ℝ) : ℂ)))) :=
    hcomp _ (((hI.neg).mul hcoe).div (continuous_const.add hI) fun p => h1t p.1) hu2
  let HA : C(unitInterval × Circle, ℂ) :=
    ⟨fun p => f (c + r * ((p.2 : ℂ) / (1 + ((p.1 : ℝ) : ℂ)))) -
        f (c + r * (-((p.1 : ℝ) : ℂ) * (p.2 : ℂ) / (1 + ((p.1 : ℝ) : ℂ)))), hc1.sub hc2⟩
  have HAne : ∀ p, HA p ≠ 0 := by
    intro p
    change f (c + r * ((p.2 : ℂ) / (1 + ((p.1 : ℝ) : ℂ)))) -
        f (c + r * (-((p.1 : ℝ) : ℂ) * (p.2 : ℂ) / (1 + ((p.1 : ℝ) : ℂ)))) ≠ 0
    rw [sub_ne_zero]
    intro h
    have h' := hinj (hP _ (hu1 p)) (hP _ (hu2 p)) h
    have h2 : (p.2 : ℂ) / (1 + ((p.1 : ℝ) : ℂ)) =
        -((p.1 : ℝ) : ℂ) * (p.2 : ℂ) / (1 + ((p.1 : ℝ) : ℂ)) :=
      mul_left_cancel₀ hrc (add_left_cancel h')
    rw [div_left_inj' (h1t p.1)] at h2
    have h3 : (p.2 : ℂ) * (1 + ((p.1 : ℝ) : ℂ)) = 0 := by linear_combination h2
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact Circle.coe_ne_zero _ h4
    · exact h1t _ h4
  -- the loops `a z = f (c + r z) - f c`, `b z = f (c + r z) - w` and the odd loop `o`
  have hcS : Continuous fun z : Circle => f (c + r * (z : ℂ)) :=
    hf.comp_continuous (by fun_prop) (fun z => sphere_subset_closedBall (hS z))
  let a : C(Circle, ℂ) := ⟨fun z => f (c + r * (z : ℂ)) - f c, hcS.sub continuous_const⟩
  have ane : ∀ z, a z ≠ 0 := fun z => norm_pos_iff.1 (hmpos.trans_le (ha z))
  let b : C(Circle, ℂ) := ⟨fun z => f (c + r * (z : ℂ)) - w, hcS.sub continuous_const⟩
  have bne : ∀ z, b z ≠ 0 := fun z h =>
    hw' ⟨_, sphere_subset_closedBall (hS z), sub_eq_zero.1 h⟩
  let o : C(Circle, ℂ) := HA.comp ⟨fun z => ((1 : unitInterval), z), by fun_prop⟩
  have one : ∀ z, o z ≠ 0 := fun z => HAne _
  have hoddo : ∀ z : Circle, o (-z) = -o z := by
    intro z
    change f (c + r * (((-z : Circle) : ℂ) / (1 + (((1 : unitInterval) : ℝ) : ℂ)))) -
        f (c + r * (-(((1 : unitInterval) : ℝ) : ℂ) * ((-z : Circle) : ℂ) /
          (1 + (((1 : unitInterval) : ℝ) : ℂ)))) =
      -(f (c + r * ((z : ℂ) / (1 + (((1 : unitInterval) : ℝ) : ℂ)))) -
        f (c + r * (-(((1 : unitInterval) : ℝ) : ℂ) * (z : ℂ) /
          (1 + (((1 : unitInterval) : ℝ) : ℂ)))))
    rw [Circle.coe_neg, neg_sub]
    simp
  have hodd : ∀ z : Circle, Circle.unitDirection o one (-z) = -Circle.unitDirection o one z := by
    intro z
    apply Circle.ext
    rw [Circle.coe_neg, Circle.coe_unitDirection, Circle.coe_unitDirection, hoddo, norm_neg,
      neg_div]
  -- homotopy A
  have hA : (Circle.unitDirection a ane).Homotopic (Circle.unitDirection o one) := by
    refine Circle.unitDirection_homotopic HA HAne a o ane one (fun z => ?_) (fun z => rfl)
    change f (c + r * ((z : ℂ) / (1 + (((0 : unitInterval) : ℝ) : ℂ)))) -
        f (c + r * (-(((0 : unitInterval) : ℝ) : ℂ) * (z : ℂ) /
          (1 + (((0 : unitInterval) : ℝ) : ℂ)))) = f (c + r * (z : ℂ)) - f c
    simp
  -- homotopy B: `b` extends over the disc, because `w` is not a value of `f`
  have hu3 : ∀ p : unitInterval × Circle, ‖((p.1 : ℝ) : ℂ) * (p.2 : ℂ)‖ ≤ 1 := by
    intro p
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg p.1.2.1]
    exact p.1.2.2
  let HB : C(unitInterval × Circle, ℂ) :=
    ⟨fun p => f (c + r * (((p.1 : ℝ) : ℂ) * (p.2 : ℂ))) - w,
      (hcomp _ (hI.mul hcoe) hu3).sub continuous_const⟩
  have HBne : ∀ p, HB p ≠ 0 := fun p h => hw' ⟨_, hP _ (hu3 p), sub_eq_zero.1 h⟩
  let k : C(Circle, ℂ) := ContinuousMap.const Circle (f c - w)
  have kne : ∀ z, k z ≠ 0 := by
    intro z h
    exact hw' ⟨c, mem_closedBall_self hr.le, sub_eq_zero.1 h⟩
  have hB : (Circle.unitDirection k kne).Homotopic (Circle.unitDirection b bne) := by
    refine Circle.unitDirection_homotopic HB HBne k b kne bne (fun z => ?_) (fun z => ?_)
    · change f (c + r * ((((0 : unitInterval) : ℝ) : ℂ) * (z : ℂ))) - w = f c - w
      simp
    · change f (c + r * ((((1 : unitInterval) : ℝ) : ℂ) * (z : ℂ))) - w = f (c + r * (z : ℂ)) - w
      simp
  -- homotopy C: moving `f c` to `w` along a segment that the loop does not meet
  let HC : C(unitInterval × Circle, ℂ) :=
    ⟨fun p => f (c + r * (p.2 : ℂ)) - ((1 - ((p.1 : ℝ) : ℂ)) * f c + ((p.1 : ℝ) : ℂ) * w),
      (hcS.comp continuous_snd).sub (((continuous_const.sub hI).mul continuous_const).add
        (hI.mul continuous_const))⟩
  have HCne : ∀ p, HC p ≠ 0 := by
    intro p h
    have h1 : f (c + r * (p.2 : ℂ)) - f c = ((p.1 : ℝ) : ℂ) * (w - f c) := by
      have h2 : f (c + r * (p.2 : ℂ)) - ((1 - ((p.1 : ℝ) : ℂ)) * f c + ((p.1 : ℝ) : ℂ) * w) = 0 :=
        h
      linear_combination h2
    have h3 := ha p.2
    rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg p.1.2.1] at h3
    have h4 : (p.1 : ℝ) * ‖w - f c‖ ≤ 1 * ‖w - f c‖ :=
      mul_le_mul_of_nonneg_right p.1.2.2 (norm_nonneg _)
    linarith
  have hC : (Circle.unitDirection a ane).Homotopic (Circle.unitDirection b bne) := by
    refine Circle.unitDirection_homotopic HC HCne a b ane bne (fun z => ?_) (fun z => ?_)
    · change f (c + r * (z : ℂ)) - ((1 - (((0 : unitInterval) : ℝ) : ℂ)) * f c +
        (((0 : unitInterval) : ℝ) : ℂ) * w) = f (c + r * (z : ℂ)) - f c
      simp
    · change f (c + r * (z : ℂ)) - ((1 - (((1 : unitInterval) : ℝ) : ℂ)) * f c +
        (((1 : unitInterval) : ℝ) : ℂ) * w) = f (c + r * (z : ℂ)) - w
      simp
  -- conclusion: the odd loop would be null-homotopic
  refine Circle.not_nullhomotopic_of_odd (Circle.unitDirection o one) hodd
    ⟨Circle.unitDirection k kne 1, ?_⟩
  have hk : Circle.unitDirection k kne =
      ContinuousMap.const Circle (Circle.unitDirection k kne 1) := by
    ext z
    rfl
  rw [← hk]
  exact hA.symm.trans (hC.trans hB.symm)

/-- A map of the plane that is continuous and injective on a closed disc sends the centre of the
disc to an interior point of the image of the disc. -/
theorem mem_interior_image_closedBall_of_injOn {f : ℂ → ℂ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hf : ContinuousOn f (closedBall c r)) (hinj : InjOn f (closedBall c r)) :
    f c ∈ interior (f '' closedBall c r) := by
  have hne : (sphere c r).Nonempty := NormedSpace.sphere_nonempty.2 hr.le
  obtain ⟨z₀, hz₀, hmin⟩ := (isCompact_sphere c r).exists_isMinOn hne
    (f := fun z => ‖f z - f c‖)
    (ContinuousOn.norm ((hf.mono sphere_subset_closedBall).sub continuousOn_const))
  have hpos : 0 < ‖f z₀ - f c‖ := by
    rw [norm_pos_iff, sub_ne_zero]
    intro h
    have h1 := hinj (sphere_subset_closedBall hz₀) (mem_closedBall_self hr.le) h
    rw [h1, mem_sphere, dist_self] at hz₀
    exact hr.ne hz₀
  exact mem_interior.2 ⟨ball (f c) ‖f z₀ - f c‖,
    ball_subset_image_closedBall_of_injOn hr hf hinj (fun z hz => hmin hz), isOpen_ball,
    mem_ball_self hpos⟩

/-- **Invariance of domain in the plane.**  A map of the plane that is continuous and injective
on an open set maps this set onto an open set. -/
theorem isOpen_image_of_continuousOn_of_injOn {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : ContinuousOn f U) (hinj : InjOn f U) : IsOpen (f '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨c, hc, rfl⟩
  obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hc)
  exact Filter.mem_of_superset (mem_interior_iff_mem_nhds.1
    (mem_interior_image_closedBall_of_injOn hr (hf.mono hrU) (hinj.mono hrU))) (image_mono hrU)

end Complex

section FinrankTwo

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Invariance of domain in dimension two.**  A map between real normed spaces of dimension
two that is continuous and injective on an open set maps this set onto an open set. -/
theorem isOpen_image_of_continuousOn_of_injOn_of_finrank_eq_two
    (hE : Module.finrank ℝ E = 2) (hF : Module.finrank ℝ F = 2) {U : Set E} (hU : IsOpen U)
    {f : E → F} (hf : ContinuousOn f U) (hinj : InjOn f U) : IsOpen (f '' U) := by
  have : Module.Finite ℝ E := Module.finite_of_finrank_pos (by omega)
  have : Module.Finite ℝ F := Module.finite_of_finrank_pos (by omega)
  let φ : E ≃L[ℝ] ℂ :=
    ContinuousLinearEquiv.ofFinrankEq (hE.trans Complex.finrank_real_complex.symm)
  let ψ : F ≃L[ℝ] ℂ :=
    ContinuousLinearEquiv.ofFinrankEq (hF.trans Complex.finrank_real_complex.symm)
  have hV : IsOpen (φ '' U) := φ.toHomeomorph.isOpenMap _ hU
  have hg : ContinuousOn (fun z => ψ (f (φ.symm z))) (φ '' U) := by
    refine ψ.continuous.comp_continuousOn (hf.comp φ.symm.continuous.continuousOn ?_)
    rintro _ ⟨x, hx, rfl⟩
    simpa using hx
  have hginj : InjOn (fun z => ψ (f (φ.symm z))) (φ '' U) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h
    have h1 : f x = f y := by simpa using h
    rw [hinj hx hy h1]
  have himg : (fun z => ψ (f (φ.symm z))) '' (φ '' U) = ψ '' (f '' U) := by
    ext z
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨f x, ⟨x, hx, rfl⟩, by simp⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨φ x, ⟨x, hx, rfl⟩, by simp⟩
  have hopen := Complex.isOpen_image_of_continuousOn_of_injOn hV hg hginj
  rw [himg] at hopen
  exact (ψ.toHomeomorph.isOpen_image).1 hopen

end FinrankTwo
