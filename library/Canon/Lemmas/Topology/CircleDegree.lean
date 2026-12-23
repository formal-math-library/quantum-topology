/-
The degree of a continuous self-map of the circle.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# The degree of a self-map of the circle

A continuous map `f : Circle → Circle` is covered, through the exponential `Circle.exp : ℝ → Circle`,
by a continuous map `F : ℝ → ℝ`, unique up to adding a multiple of `2π`.  Such a lift satisfies
`F (t + 2π) = F t + d * 2π` for a fixed integer `d`, the *degree* of `f`: the number of times
`f` winds the circle around itself.

## Main definitions and results

* `Circle.degree f`: the degree of `f : C(Circle, Circle)`.
* `Circle.degree_eq_of_lift`: the degree read off from any lift.
* `Circle.degree_const`, `Circle.degree_id`, `Circle.degree_zpow_mul_zpow`, `Circle.degree_comp`:
  the degree of a constant map is `0`, of the identity `1`, the degree is additive under pointwise
  products and multiplicative under composition.
* `Circle.degree_eq_of_homotopic`: homotopic maps have the same degree.
* `Circle.degree_eq_zero_iff_nullhomotopic`: the maps of degree `0` are the null-homotopic ones.
* `Circle.degree_homeomorph`: a homeomorphism of the circle has degree `1` or `-1`.
-/

open Topology unitInterval

namespace Circle

/-- Every continuous self-map of the circle is covered by a continuous self-map of the real
line. -/
theorem exists_lift (f : C(Circle, Circle)) :
    ∃ F : C(ℝ, ℝ), ∀ t, Circle.exp (F t) = f (Circle.exp t) := by
  obtain ⟨e₀, he₀⟩ := Circle.exp_surjective (f (Circle.exp 0))
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (f.comp Circle.exp) (0 : ℝ) e₀ he₀
  exact ⟨F, fun t => congrFun hF t⟩

/-- Two continuous real functions on a preconnected space that have the same exponential and
agree at one point are equal. -/
theorem eq_of_exp_eq {A : Type*} [TopologicalSpace A] [PreconnectedSpace A] {F G : A → ℝ}
    (hF : Continuous F) (hG : Continuous G) (h : ∀ a, Circle.exp (F a) = Circle.exp (G a))
    (a : A) (ha : F a = G a) : F = G :=
  Circle.isCoveringMap_exp.eq_of_comp_eq hF hG (funext h) a ha

/-- Two continuous real functions on a preconnected space with the same exponential differ by a
constant integer multiple of `2π`. -/
theorem exists_int_of_exp_eq {A : Type*} [TopologicalSpace A] [PreconnectedSpace A] [Nonempty A]
    {F G : A → ℝ} (hF : Continuous F) (hG : Continuous G)
    (h : ∀ a, Circle.exp (F a) = Circle.exp (G a)) :
    ∃ m : ℤ, ∀ a, F a = G a + m * (2 * Real.pi) := by
  obtain ⟨a₀⟩ := ‹Nonempty A›
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (h a₀)
  refine ⟨m, fun a => ?_⟩
  have := eq_of_exp_eq (F := F) (G := fun a => G a + m * (2 * Real.pi)) hF (by fun_prop)
    (fun a => by rw [h a, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]) a₀ hm
  exact congrFun this a

/-- A lift `F` of a self-map of the circle satisfies `F (t + 2π) = F t + d * 2π` for an integer
`d` that does not depend on `t`. -/
theorem exists_int_of_lift {f : C(Circle, Circle)} {F : ℝ → ℝ} (hF : Continuous F)
    (h : ∀ t, Circle.exp (F t) = f (Circle.exp t)) :
    ∃ d : ℤ, ∀ t, F (t + 2 * Real.pi) = F t + d * (2 * Real.pi) :=
  exists_int_of_exp_eq (F := fun t => F (t + 2 * Real.pi)) (G := F) (by fun_prop) hF
    fun t => by rw [h, h, Circle.exp_add, Circle.exp_two_pi, mul_one]

/-- The integer `d` with `F (t + 2π) = F t + d * 2π` is the same for all lifts `F` of a given
self-map of the circle. -/
theorem exists_degree (f : C(Circle, Circle)) :
    ∃ d : ℤ, ∀ F : ℝ → ℝ, Continuous F → (∀ t, Circle.exp (F t) = f (Circle.exp t)) →
      ∀ t, F (t + 2 * Real.pi) = F t + d * (2 * Real.pi) := by
  obtain ⟨F₀, hF₀⟩ := exists_lift f
  obtain ⟨d, hd⟩ := exists_int_of_lift F₀.continuous hF₀
  refine ⟨d, fun F hF h t => ?_⟩
  obtain ⟨m, hm⟩ := exists_int_of_exp_eq (F := F) (G := F₀) hF F₀.continuous
    fun t => by rw [h, hF₀]
  rw [hm, hm, hd]
  ring

/-- The degree of a continuous self-map `f` of the circle: the integer `d` such that every lift
`F : ℝ → ℝ` of `f` through `Circle.exp` satisfies `F (t + 2π) = F t + d * 2π`. -/
noncomputable def degree (f : C(Circle, Circle)) : ℤ := (exists_degree f).choose

/-- Every lift `F` of `f` satisfies `F (t + 2π) = F t + degree f * 2π`. -/
theorem lift_add_two_pi {f : C(Circle, Circle)} {F : ℝ → ℝ} (hF : Continuous F)
    (h : ∀ t, Circle.exp (F t) = f (Circle.exp t)) (t : ℝ) :
    F (t + 2 * Real.pi) = F t + degree f * (2 * Real.pi) :=
  (exists_degree f).choose_spec F hF h t

/-- The degree of `f` can be read off from any lift `F` at any point. -/
theorem degree_eq_of_lift {f : C(Circle, Circle)} {F : ℝ → ℝ} (hF : Continuous F)
    (h : ∀ t, Circle.exp (F t) = f (Circle.exp t)) {d : ℤ} {t : ℝ}
    (hd : F (t + 2 * Real.pi) = F t + d * (2 * Real.pi)) : degree f = d := by
  have h1 := lift_add_two_pi hF h t
  rw [hd] at h1
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have h2 : (d : ℝ) = degree f := by
    have : (d : ℝ) * (2 * Real.pi) = degree f * (2 * Real.pi) := by linarith
    exact mul_right_cancel₀ hpi this
  exact_mod_cast h2.symm

/-- A lift `F` of `f` satisfies `F (t + k * 2π) = F t + k * degree f * 2π` for every integer
`k`. -/
theorem lift_add_int_mul {f : C(Circle, Circle)} {F : ℝ → ℝ} (hF : Continuous F)
    (h : ∀ t, Circle.exp (F t) = f (Circle.exp t)) (t : ℝ) (k : ℤ) :
    F (t + k * (2 * Real.pi)) = F t + k * degree f * (2 * Real.pi) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have h1 := lift_add_two_pi hF h (t + n * (2 * Real.pi))
    push_cast at ih ⊢
    rw [show t + ((n : ℝ) + 1) * (2 * Real.pi) = t + n * (2 * Real.pi) + 2 * Real.pi by ring,
      h1, ih]
    ring
  | pred n ih =>
    have h1 := lift_add_two_pi hF h (t + (-(n : ℝ) - 1) * (2 * Real.pi))
    rw [show t + (-(n : ℝ) - 1) * (2 * Real.pi) + 2 * Real.pi = t + (-(n : ℝ)) * (2 * Real.pi)
      by ring] at h1
    push_cast at ih ⊢
    rw [ih] at h1
    linarith

/-- A constant map has degree `0`. -/
theorem degree_const (c : Circle) : degree (ContinuousMap.const Circle c) = 0 := by
  obtain ⟨e, he⟩ := Circle.exp_surjective c
  refine degree_eq_of_lift (F := fun _ => e) continuous_const (fun t => by simp [he]) (t := 0) ?_
  simp

/-- The identity map has degree `1`. -/
theorem degree_id : degree (ContinuousMap.id Circle) = 1 := by
  refine degree_eq_of_lift (F := fun t => t) continuous_id (fun t => by simp) (t := 0) ?_
  simp

/-- Degrees add under pointwise products and are multiplied by the exponent under powers: the map
`z ↦ f z ^ a * g z ^ b` has degree `a * degree f + b * degree g`. -/
theorem degree_zpow_mul_zpow (f g : C(Circle, Circle)) (a b : ℤ) :
    degree ⟨fun z => f z ^ a * g z ^ b,
      ((continuous_zpow a).comp f.continuous).mul ((continuous_zpow b).comp g.continuous)⟩ =
      a * degree f + b * degree g := by
  obtain ⟨F, hF⟩ := exists_lift f
  obtain ⟨G, hG⟩ := exists_lift g
  refine degree_eq_of_lift (F := fun t => a * F t + b * G t) (by fun_prop) (fun t => ?_)
    (t := 0) ?_
  · simp only [ContinuousMap.coe_mk]
    rw [Circle.exp_add, Circle.exp_intCast_mul, Circle.exp_intCast_mul, hF, hG]
  · rw [lift_add_two_pi F.continuous hF, lift_add_two_pi G.continuous hG]
    push_cast
    ring

/-- The power map `z ↦ z ^ n` has degree `n`. -/
theorem degree_zpow (n : ℤ) : degree ⟨fun z : Circle => z ^ n, continuous_zpow n⟩ = n := by
  refine degree_eq_of_lift (F := fun t => n * t) (by fun_prop) (fun t => ?_) (t := 0) ?_
  · simp only [ContinuousMap.coe_mk]
    rw [Circle.exp_intCast_mul]
  · ring

/-- The degree is multiplicative under composition. -/
theorem degree_comp (f g : C(Circle, Circle)) : degree (f.comp g) = degree f * degree g := by
  obtain ⟨F, hF⟩ := exists_lift f
  obtain ⟨G, hG⟩ := exists_lift g
  refine degree_eq_of_lift (F := fun t => F (G t)) (by fun_prop) (fun t => ?_) (t := 0) ?_
  · simp only [ContinuousMap.comp_apply]
    rw [hF, hG]
  · rw [lift_add_two_pi G.continuous hG, lift_add_int_mul F.continuous hF]
    push_cast
    ring

/-- Homotopic self-maps of the circle have the same degree. -/
theorem degree_eq_of_homotopic {f g : C(Circle, Circle)} (h : f.Homotopic g) :
    degree f = degree g := by
  obtain ⟨H⟩ := h
  obtain ⟨F, hF⟩ := exists_lift f
  -- lift the homotopy, pulled back to `I × ℝ`, starting from the lift `F` of `f`
  let K : C(I × ℝ, Circle) := ⟨fun p => H (p.1, Circle.exp p.2), by fun_prop⟩
  have K0 : ∀ t, K (0, t) = Circle.exp (F t) := fun t => by simp [K, hF]
  let L := Circle.isCoveringMap_exp.liftHomotopy K F K0
  have hL : ∀ p, Circle.exp (L p) = K p :=
    fun p => congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts K F K0) p
  have hL0 : ∀ t, L (0, t) = F t := Circle.isCoveringMap_exp.liftHomotopy_zero K F K0
  -- the displacement over one period is constant on the connected space `I × ℝ`
  obtain ⟨m, hm⟩ := exists_int_of_exp_eq (A := I × ℝ)
    (F := fun p => L (p.1, p.2 + 2 * Real.pi)) (G := fun p => L p) (by fun_prop) (by fun_prop)
    fun p => by
      rw [hL, hL]
      simp [K]
  have h0 : degree f = m := by
    refine degree_eq_of_lift F.continuous hF (t := 0) ?_
    have := hm (0, 0)
    simpa [hL0] using this
  have h1 : degree g = m := by
    refine degree_eq_of_lift (F := fun t => L (1, t)) (by fun_prop) (fun t => ?_) (t := 0) ?_
    · rw [hL]
      simp [K]
    · exact hm (1, 0)
  rw [h0, h1]

/-- A self-map of the circle of degree `0` factors through the real line. -/
theorem exists_eq_exp_comp_of_degree_eq_zero {f : C(Circle, Circle)} (h : degree f = 0) :
    ∃ φ : C(Circle, ℝ), ∀ z, f z = Circle.exp (φ z) := by
  obtain ⟨F, hF⟩ := exists_lift f
  have hper : ∀ t, F (t + 2 * Real.pi) = F t := fun t => by
    rw [lift_add_two_pi F.continuous hF, h]
    simp
  have hfac : Function.FactorsThrough F Circle.exp := by
    intro a b hab
    obtain ⟨m, rfl⟩ := Circle.exp_eq_exp.1 hab
    rw [lift_add_int_mul F.continuous hF, h]
    simp
  have hq : IsQuotientMap (Circle.exp : ℝ → Circle) :=
    Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap.isQuotientMap
      Circle.exp.continuous Circle.exp_surjective
  refine ⟨hq.lift F hfac, fun z => ?_⟩
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  have h1 : (hq.lift F hfac) (Circle.exp t) = F t :=
    congrArg (fun k : C(ℝ, ℝ) => k t) (hq.lift_comp F hfac)
  rw [h1, hF]

/-- A self-map of the circle has degree `0` exactly when it is null-homotopic. -/
theorem degree_eq_zero_iff_nullhomotopic {f : C(Circle, Circle)} :
    degree f = 0 ↔ f.Nullhomotopic := by
  constructor
  · intro h
    obtain ⟨φ, hφ⟩ := exists_eq_exp_comp_of_degree_eq_zero h
    have e : f = Circle.exp.comp φ := by
      ext z
      simp [hφ]
    rw [e]
    have hφ0 : φ.Nullhomotopic := by
      have := (id_nullhomotopic ℝ).comp_left φ
      simpa using this
    exact hφ0.comp_right _
  · rintro ⟨c, hc⟩
    rw [degree_eq_of_homotopic hc, degree_const]

/-- A homeomorphism of the circle has degree `1` or `-1`. -/
theorem degree_homeomorph (s : Circle ≃ₜ Circle) :
    degree (s : C(Circle, Circle)) = 1 ∨ degree (s : C(Circle, Circle)) = -1 := by
  have h : degree (s : C(Circle, Circle)) * degree (s.symm : C(Circle, Circle)) = 1 := by
    rw [← degree_comp]
    have e : (s : C(Circle, Circle)).comp (s.symm : C(Circle, Circle)) =
        ContinuousMap.id Circle := by
      ext z
      simp
    rw [e, degree_id]
  exact Int.eq_one_or_neg_one_of_mul_eq_one h

end Circle
