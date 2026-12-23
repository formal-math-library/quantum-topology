import Canon.Lemmas.Port.Topology.LoopWinding
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.Homotopy.Lifting

/-!
# Nowhere zero functions on a solid torus around the horizontal circle

The solid torus has an elliptical cross-section with half axes `η` and `1 + η`. A nowhere zero
function on it, or on it without its core, is classified by its windings along the longitude and
the meridian; so it has a logarithm when these vanish, and it extends from the boundary over the
core when the meridional one vanishes.
-/

noncomputable section

open Set Filter Complex
open scoped Topology Real

namespace Port.WallTube

/-- The first two coordinates as a complex number. -/
def axisCoord (x : EuclideanSpace ℝ (Fin 3)) : ℂ := ⟨x 0, x 1⟩

/-- The position in the cross-section, scaled to the unit disc. -/
def meridianCoord (η : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ⟨(‖axisCoord x‖ - 1) / η, x 2 / (1 + η)⟩

/-- The point at longitude `θ` and position `w` in the scaled cross-section. -/
def tubePoint (η θ : ℝ) (w : ℂ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(1 + η * w.re) * Real.cos θ, (1 + η * w.re) * Real.sin θ, (1 + η) * w.im]

/-- The solid torus. -/
def solid (η : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) := {x | ‖meridianCoord η x‖ ≤ 1}

variable {η : ℝ} (hη : η ∈ Ioc (0 : ℝ) (1 / 2))

include hη

lemma radius_pos {w : ℂ} (hw : ‖w‖ ≤ 1) : 0 < 1 + η * w.re := by
  have := abs_le.1 ((abs_re_le_norm w).trans hw)
  nlinarith [hη.1, hη.2]

omit hη in
/-- A nowhere zero function on a simply connected space has a logarithm. -/
lemma exists_log {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] (x₀ : X) {f : X → ℂ} (hf : Continuous f) (h0 : ∀ x, f x ≠ 0) :
    ∃ F : X → ℂ, Continuous F ∧ ∀ x, exp (F x) = f x := by
  obtain ⟨F, ⟨-, hF⟩, -⟩ := isCoveringMap_exp.existsUnique_continuousMap_lifts
    (⟨fun x => ⟨f x, h0 x⟩, hf.subtype_mk _⟩ : C(X, _)) x₀ (log (f x₀))
    (Subtype.ext (exp_log (h0 x₀)))
  exact ⟨F, F.continuous, fun x => congrArg Subtype.val (congrFun hF x)⟩

omit hη in
/-- Two logarithms of one function on a preconnected space differ by a constant. -/
lemma sub_eq_of_exp_eq {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] {F G : X → ℂ}
    (hF : Continuous F) (hG : Continuous G) (h : ∀ x, exp (F x) = exp (G x)) (x y : X) :
    F x - G x = F y - G y := by
  have he := congrFun (isCoveringMap_exp.eq_of_comp_eq (g₁ := F)
    (g₂ := fun z => G z + (F y - G y)) hF (hG.add continuous_const)
    (funext fun z => Subtype.ext (by
      show exp (F z) = exp (G z + (F y - G y))
      rw [exp_add, exp_sub, h y, div_self (exp_ne_zero _), mul_one, h z])) y (by simp)) x
  linear_combination he

omit hη in
/-- A logarithm that is periodic up to multiples of `2πi` turns by the same amount everywhere. -/
lemma exists_period {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] [Nonempty X] {F : X → ℂ}
    (hF : Continuous F) {T : X → X} (hT : Continuous T) (h : ∀ x, exp (F (T x)) = exp (F x)) :
    ∃ n : ℤ, ∀ x, F (T x) = F x + n * (2 * π * I) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 (h x₀)
  refine ⟨n, fun x => ?_⟩
  have he := sub_eq_of_exp_eq (hF.comp hT) hF h x x₀
  simp only [Function.comp] at he
  linear_combination he + hn

/-- The radius as a function of a free parameter. -/
def depth (σ : ℝ) : ℝ := Real.exp (-max σ 0)

/-- The point of the punctured solid torus with longitude `θ`, depth `σ` and meridian angle `φ`. -/
def puncturedPoint (η : ℝ) (p : ℝ × ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  tubePoint η p.1 ((depth p.2.1 : ℂ) * exp ((p.2.2 : ℂ) * I))

/-- The lifted logarithm of a nowhere zero function on the punctured solid torus, with its two
periods. -/
structure IsCoverLog (η : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℂ) (H : ℝ × ℝ × ℝ → ℂ) (b a : ℤ) :
    Prop where
  continuous : Continuous H
  exp_eq : ∀ p, exp (H p) = f (puncturedPoint η p)
  add_longitude : ∀ θ σ φ, H (θ + 2 * π, σ, φ) = H (θ, σ, φ) + b * (2 * π * I)
  add_meridian : ∀ θ σ φ, H (θ, σ, φ + 2 * π) = H (θ, σ, φ) + a * (2 * π * I)

namespace IsCoverLog

variable {f : EuclideanSpace ℝ (Fin 3) → ℂ} {H : ℝ × ℝ × ℝ → ℂ} {b a : ℤ}
  (hH : IsCoverLog η f H b a)

include hH

omit hη in
lemma add_int (θ σ φ : ℝ) (p q : ℤ) :
    H (θ + p * (2 * π), σ, φ + q * (2 * π)) =
      H (θ, σ, φ) + ((p * b + q * a : ℤ) : ℂ) * (2 * π * I) := by
  have h1 : Function.Periodic
      (fun θ => H (θ, σ, φ + q * (2 * π)) - (θ / (2 * π) : ℝ) * ((b : ℂ) * (2 * π * I)))
      (2 * π) := fun θ => by
    simp only [hH.add_longitude, add_div, div_self (by positivity : (2 * π : ℝ) ≠ 0)]
    push_cast
    ring
  have h2 : Function.Periodic
      (fun φ => H (θ, σ, φ) - (φ / (2 * π) : ℝ) * ((a : ℂ) * (2 * π * I))) (2 * π) := fun φ => by
    simp only [hH.add_meridian, add_div, div_self (by positivity : (2 * π : ℝ) ≠ 0)]
    push_cast
    ring
  have e1 := h1.int_mul p θ
  have e2 := h2.int_mul q φ
  simp only [add_div, mul_div_assoc, div_self (by positivity : (2 * π : ℝ) ≠ 0), mul_one] at e1 e2
  push_cast at e1 e2 ⊢
  linear_combination e1 + e2

omit hη in
lemma meridian (θ σ φ : ℝ) :
    HasLogShift (fun t => f (puncturedPoint η (θ, σ, φ + 2 * π * t))) a :=
  ⟨fun t => H (θ, σ, φ + 2 * π * t), hH.continuous.comp (by fun_prop), fun t => hH.exp_eq _,
    fun t => by
      show H (θ, σ, φ + 2 * π * (t + 1)) = _
      rw [show φ + 2 * π * (t + 1) = φ + 2 * π * t + 2 * π by ring, hH.add_meridian]⟩

omit hη in
lemma longitude (σ φ : ℝ) : HasLogShift (fun t => f (puncturedPoint η (2 * π * t, σ, φ))) b :=
  ⟨fun t => H (2 * π * t, σ, φ), hH.continuous.comp (by fun_prop), fun t => hH.exp_eq _,
    fun t => by
      show H (2 * π * (t + 1), σ, φ) = _
      rw [mul_add, mul_one, hH.add_longitude]⟩

end IsCoverLog

/-- The radial projection to the boundary of the solid torus. -/
def project (η : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  tubePoint η (arg (axisCoord x))
    (meridianCoord η x / ((‖meridianCoord η x‖ : ℝ) : ℂ))

end Port.WallTube
