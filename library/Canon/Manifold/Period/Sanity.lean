/-
Tests for the periods of closed one-forms and for Poincaré duality with first homology.
-/
import Canon.Manifold.Period
import Canon.Lemmas.CWComplex.CircleReal
import Canon.Lemmas.Manifold.CirclePeriod
import Canon.Lemmas.Manifold.DifferentialForm.Linear
import Canon.Lemmas.Manifold.Integral.CircleAngle
import Canon.Lemmas.Manifold.PeriodExact
import Canon.Lemmas.Manifold.TorusDuality
import Canon.Manifold.Integral.Sanity
import Canon.Lemmas.Manifold.PeriodDual

/-!
# Tests for `Canon.Manifold.Period`

* The class of a circle-valued map (`AlgebraicTopology.IsWindingHom`): the standard
  identification of `ℝ / ℤ` with the unit circle of `ℂ` has a class, it is unique, it takes the
  value `k` on the projection of a path from `a` to `a + k`, and it is not zero; constant maps
  have class zero, as have all maps `exp (2 π i h)` with `h` a continuous real function,
  conjugate maps the negative class, and maps that leave the unit circle have no class; the
  class is natural under continuous maps; the class of a product is the sum of the classes; on
  a path connected, locally path connected space a map of class zero is `exp (2 π i g)` with
  `g` a continuous real function, and two maps of the same class differ by such a factor; the
  inclusion of the unit circle `Circle` into `ℂ` has a class, of value `1` on the loop that
  runs once counterclockwise.
* Closed one-forms with integral periods (`Manifold.HasPeriods`): the zero form, and the
  normalisation of the angular form: for `t ↦ exp (2 π i t)` on the line it is `dt`; on the unit
  circle the angular form of the inclusion is `dθ / 2π`, it has integral periods, of value `1` on
  the loop that runs once counterclockwise, and the integral over the circle of any closed
  one-form with integral periods is its period on that loop; the exact form `d (Im x)` is the
  angular form of `exp (2 π i Im x)` and has periods zero; periods add, so that `dθ / π` has
  integral `2` over the circle; on a path connected, locally path connected manifold two such
  forms with the same periods differ by the differential of a smooth function.
* Poincaré duality (`Manifold.IsPeriodDual`): multiples, reversal of the orientation, and the
  zero form; nothing is dual on a manifold that is not compact or has a boundary, nor is a form
  whose degree is not the dimension minus one; on the unit circle the constant function `a` is
  dual to `a` times the class of the loop that runs once counterclockwise, to no other multiple
  of it, the function `1` is not dual to a multiple of the zero class, the function `Re x`,
  which is not closed, is not dual to any multiple of any class, and neither is the one-form
  `dθ / 2π`.
* Forms of positive degree dual to curves, with their signs.  On the flat two-torus with its
  standard orientation the closed one-form `dq₀` is dual to minus the class of the second
  coordinate circle, and not to plus that class: the classes dual to `r` times it are those on
  which every integral class `α` takes `r` times the value `-α (second circle)`.  On the flat
  three-torus the two-form `dq₀ ∧ dq₁` is dual to plus the class of the third coordinate
  circle, and not to the zero class.
* The sign of the forms against the sign of the periods: on the unit circle a one-form with
  value `1 / 2π` on the velocity of the counterclockwise rotation has integral periods, of value
  `1` on the loop that runs once counterclockwise.
* Values and a failure for `Manifold.HasPeriods`: on the line `dt` has periods zero; the opposite
  of a form with periods `α` has periods `-α`; on the unit circle the period of `dθ / 2π` on the
  loop that runs once counterclockwise is `1` whatever homomorphism gives its periods, that of
  `-dθ / 2π` is `-1`, and `dθ / 4π`, whose integral is `1 / 2`, has integral periods for no
  homomorphism.
-/

namespace AlgebraicTopology.IsWindingHom

open CategoryTheory

universe u

section General

variable {X : Type u} [TopologicalSpace X] {F : X → ℂ}
  {α : (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) →+ ℤ}

/-- Property: the complex conjugate map winds in the opposite direction, so its class is the
negative. -/
theorem conj (h : IsWindingHom F α) : IsWindingHom (fun x => starRingEnd ℂ (F x)) (-α) := by
  refine ⟨Complex.continuous_conj.comp h.1, fun x => ?_, fun σ θ hσ hθ => ?_⟩
  · rw [RCLike.norm_conj]
    exact h.2.1 x
  · have h1 : ∀ s, F (σ s) = Complex.exp (2 * Real.pi * (-θ) s * Complex.I) := by
      intro s
      have h2 := congrArg (starRingEnd ℂ) (hθ s)
      rw [Complex.conj_conj, ← Complex.exp_conj] at h2
      rw [h2]
      congr 1
      simp [Complex.conj_ofReal, map_ofNat]
    have h3 := h.2.2 σ (-θ) hσ h1
    have h4 : (-α) (cycleClass ℤ (singularChainComplexB ℤ X) 1
        (singularChainComplexB.ofSimplex ℤ 1 σ)) =
        -(α (cycleClass ℤ (singularChainComplexB ℤ X) 1
          (singularChainComplexB.ofSimplex ℤ 1 σ))) := rfl
    rw [h4, Int.cast_neg, h3]
    simp only [ContinuousMap.neg_apply]
    ring

/-- Property: the class is natural. For a continuous map `f : Y → X` the class of `F ∘ f` is the
class of `F` composed with the map that `f` induces on first homology. -/
theorem comp {Y : Type u} [TopologicalSpace Y] (h : IsWindingHom F α) (f : C(Y, X)) :
    IsWindingHom (fun y => F (f y))
      (α.comp (HomologicalComplex.homologyMap (singularChainMap ℤ f) 1).hom.toAddMonoidHom) := by
  refine ⟨h.1.comp f.continuous, fun y => h.2.1 (f y), fun σ θ hσ hθ => ?_⟩
  have hc : IsCycle ℤ (singularChainComplexB ℤ Y) 1 (singularChainComplexB.ofSimplex ℤ 1 σ) := by
    rw [isCycle_succ_iff, singularChainComplexB.d_ofSimplex, Fin.sum_univ_two]
    have h0 : σ.comp (stdFace 0) = σ.comp (stdFace 1) := by
      ext x
      rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, stdFace_zero_apply,
        stdFace_zero_apply]
      exact hσ.symm
    rw [h0]
    simp
  show ((α ((HomologicalComplex.homologyMap (singularChainMap ℤ f) 1).hom
      (cycleClass ℤ (singularChainComplexB ℤ Y) 1
        (singularChainComplexB.ofSimplex ℤ 1 σ))) : ℤ) : ℝ) = _
  rw [homologyMap_cycleClass ℤ _ 1 _ hc, singularChainComplexB.map_ofSimplex]
  exact h.2.2 (f.comp σ) θ (congrArg f hσ) hθ

/-- A continuous real function on the standard one-simplex whose values are integers takes the
same value at the two vertices. -/
theorem eq_of_forall_exists_int (θ : C(stdSimplex ℝ (Fin 2), ℝ))
    (h : ∀ s, ∃ n : ℤ, θ s = n) :
    θ (stdSimplex.vertex 1) = θ (stdSimplex.vertex 0) := by
  have : PreconnectedSpace (stdSimplex ℝ (Fin 2)) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_stdSimplex ℝ (Fin 2)).isPreconnected
  obtain ⟨n0, h0⟩ := h (stdSimplex.vertex 0)
  obtain ⟨n1, h1⟩ := h (stdSimplex.vertex 1)
  rw [h0, h1]
  by_contra hne
  have key : ∀ a b : stdSimplex ℝ (Fin 2), ∀ m k : ℤ, θ a = m → θ b = k → m < k → False := by
    intro a b m k ha hb hlt
    have hmem : ((m : ℝ) + 1 / 2) ∈ Set.Icc (θ a) (θ b) := by
      rw [ha, hb]
      have : (m : ℝ) + 1 ≤ k := by exact_mod_cast hlt
      constructor <;> linarith
    obtain ⟨s, hs⟩ := intermediate_value_univ a b θ.continuous hmem
    obtain ⟨j, hj⟩ := h s
    rw [hj] at hs
    have h2 : (2 * j : ℝ) = 2 * m + 1 := by linarith
    have h3 : 2 * j = 2 * m + 1 := by exact_mod_cast h2
    omega
  rcases lt_or_gt_of_ne (fun h' : n1 = n0 => hne (by rw [h'])) with hlt | hlt
  · exact key _ _ n1 n0 h1 h0 hlt
  · exact key _ _ n0 n1 h0 h1 hlt

/-- Value: a constant map has class zero. -/
theorem const_one :
    IsWindingHom (fun _ : X => (1 : ℂ))
      (0 : (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) →+ ℤ) := by
  refine ⟨continuous_const, fun x => norm_one, fun σ θ _ hθ => ?_⟩
  have h1 : ∀ s, ∃ n : ℤ, θ s = n := by
    intro s
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 (hθ s).symm
    refine ⟨n, ?_⟩
    have h2 : (2 * Real.pi * Complex.I) * (θ s : ℂ) = (2 * Real.pi * Complex.I) * (n : ℂ) := by
      linear_combination hn
    have h3 := mul_left_cancel₀ Complex.two_pi_I_ne_zero h2
    exact_mod_cast h3
  rw [eq_of_forall_exists_int θ h1, sub_self]
  exact Int.cast_zero

/-- Property: a map `exp (2 π i h)`, for a continuous real function `h`, has class zero. -/
theorem exp_real {h : X → ℝ} (hh : Continuous h) :
    IsWindingHom (fun x => Complex.exp (2 * Real.pi * h x * Complex.I))
      (0 : (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) →+ ℤ) := by
  refine ⟨?_, fun x => ?_, fun σ θ hσ hθ => ?_⟩
  · exact Complex.continuous_exp.comp ((continuous_const.mul
      (Complex.continuous_ofReal.comp hh)).mul continuous_const)
  · show ‖Complex.exp (2 * Real.pi * h x * Complex.I)‖ = 1
    have h1 : (2 * Real.pi * h x * Complex.I : ℂ) = ((2 * Real.pi * h x : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [h1, Complex.norm_exp_ofReal_mul_I]
  · have h1 : ∀ s, ∃ n : ℤ, (θ - (⟨h, hh⟩ : C(X, ℝ)).comp σ) s = n := by
      intro s
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (hθ s)
      refine ⟨-n, ?_⟩
      have h2 : (2 * Real.pi * Complex.I) * ((θ s - h (σ s) : ℝ) : ℂ) =
          (2 * Real.pi * Complex.I) * ((-n : ℤ) : ℂ) := by
        push_cast
        linear_combination -hn
      have h3 := mul_left_cancel₀ Complex.two_pi_I_ne_zero h2
      exact_mod_cast h3
    have h2 := eq_of_forall_exists_int _ h1
    have h3 : θ (stdSimplex.vertex 1) - h (σ (stdSimplex.vertex 1)) =
        θ (stdSimplex.vertex 0) - h (σ (stdSimplex.vertex 0)) := h2
    rw [hσ] at h3
    have h4 : θ (stdSimplex.vertex 1) - θ (stdSimplex.vertex 0) = 0 := by linarith
    rw [h4]
    exact Int.cast_zero

/-- Something that fails: a map whose values are not of modulus one has no class. -/
theorem not_of_norm_ne_one (x : X) (hx : ‖F x‖ ≠ 1) : ¬ IsWindingHom F α :=
  fun h => hx (h.2.1 x)

/-- Property: the class of the product of two maps is the sum of their classes. -/
theorem mul {F' : X → ℂ}
    {α' : (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) →+ ℤ}
    (h : IsWindingHom F α) (h' : IsWindingHom F' α') :
    IsWindingHom (fun x => F x * F' x) (α + α') :=
  isWindingHom_mul h h'

/-- Property (the converse of `exp_real`): on a path connected, locally path connected space a
map of class zero is `exp (2 π i g)` for a continuous real function `g`. -/
theorem exists_real_lift [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    (h : IsWindingHom F
      (0 : (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) →+ ℤ)) :
    ∃ g : C(X, ℝ), ∀ x, F x = Complex.exp (2 * Real.pi * g x * Complex.I) :=
  exists_real_lift_of_isWindingHom_zero h

/-- Property: on a path connected, locally path connected space two maps of the same class
differ by a factor `exp (2 π i g)` for a continuous real function `g`. -/
theorem exists_real_lift_of_eq [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    {F' : X → ℂ} (h : IsWindingHom F α) (h' : IsWindingHom F' α) :
    ∃ g : C(X, ℝ), ∀ x, F x = F' x * Complex.exp (2 * Real.pi * g x * Complex.I) :=
  exists_real_lift_of_isWindingHom_eq h h'

end General

section Circle

/-- Value: for the standard identification `x ↦ exp (2 π i x)` of the circle `ℝ / ℤ` with the
unit circle of `ℂ`, the class takes on the loop that is the projection of a path `θ` in the line
from `a` to `a + k`, `k` an integer, the value `k`. -/
theorem apply_toCircle_comp
    {α : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)) →+ ℤ}
    (h : IsWindingHom (fun x : UnitAddCircle => (x.toCircle : ℂ)) α)
    (θ : C(stdSimplex ℝ (Fin 2), ℝ)) (k : ℤ)
    (hk : θ (stdSimplex.vertex 1) = θ (stdSimplex.vertex 0) + k) :
    α (cycleClass ℤ (singularChainComplexB ℤ UnitAddCircle) 1
      (singularChainComplexB.ofSimplex ℤ 1
        ((⟨fun x : ℝ => (x : UnitAddCircle), AddCircle.continuous_mk' 1⟩ :
          C(ℝ, UnitAddCircle)).comp θ))) = k := by
  have h5 := h.2.2 ((⟨fun x : ℝ => (x : UnitAddCircle), AddCircle.continuous_mk' 1⟩ :
      C(ℝ, UnitAddCircle)).comp θ) θ ?_ ?_
  · rw [hk, add_sub_cancel_left] at h5
    exact_mod_cast h5
  · show ((θ (stdSimplex.vertex 0) : ℝ) : UnitAddCircle) = ((θ (stdSimplex.vertex 1) : ℝ) :
      UnitAddCircle)
    rw [hk, AddCircle.coe_add]
    have h1 : ((k : ℝ) : UnitAddCircle) = 0 :=
      (AddCircle.coe_eq_zero_iff 1).2 ⟨k, by rw [zsmul_eq_mul, mul_one]⟩
    rw [h1, add_zero]
  · intro s
    show ((AddCircle.toCircle ((θ s : ℝ) : UnitAddCircle) : Circle) : ℂ) =
      Complex.exp (2 * Real.pi * ((θ s : ℝ) : ℂ) * Complex.I)
    rw [AddCircle.toCircle_apply_mk, Circle.coe_exp]
    congr 1
    push_cast
    ring

/-- Real example with its value: the standard identification `x ↦ exp (2 π i x)` of the circle
`ℝ / ℤ` with the unit circle of `ℂ` has a class, and this class takes the value `1` on the loop
`t ↦ t`, `0 ≤ t ≤ 1`, which runs once around the circle in the positive direction (the singular
simplex sending a point of the standard simplex to its coordinate at the vertex `1`). -/
theorem exists_toCircle_apply_eq_one :
    ∃ α : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)) →+ ℤ,
      IsWindingHom (fun x : UnitAddCircle => (x.toCircle : ℂ)) α ∧
        α (cycleClass ℤ (singularChainComplexB ℤ UnitAddCircle) 1
          (singularChainComplexB.ofSimplex ℤ 1
            ((⟨fun x : ℝ => (x : UnitAddCircle), AddCircle.continuous_mk' 1⟩ :
              C(ℝ, UnitAddCircle)).comp
            (⟨fun s : stdSimplex ℝ (Fin 2) => (s : Fin 2 → ℝ) 1,
              (continuous_apply 1).comp continuous_subtype_val⟩ :
              C(stdSimplex ℝ (Fin 2), ℝ))))) = 1 := by
  let α : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)) →+ ℤ :=
    (UnitAddCircle.homologyOneEquivOfRing ℤ).toLinearMap.toAddMonoidHom
  have hα : IsWindingHom (fun x : UnitAddCircle => (x.toCircle : ℂ)) α := by
    refine ⟨continuous_subtype_val.comp AddCircle.continuous_toCircle,
      fun x => Circle.norm_coe _, fun σ θ hσ hθ => ?_⟩
    have h1 : σ = UnitAddCircle.coeMap.comp θ := by
      ext s
      apply AddCircle.injective_toCircle one_ne_zero
      apply Circle.ext
      refine (hθ s).trans ?_
      show _ = ((AddCircle.toCircle ((θ s : ℝ) : UnitAddCircle) : Circle) : ℂ)
      rw [AddCircle.toCircle_apply_mk, Circle.coe_exp]
      congr 1
      push_cast
      ring
    have h2 : ((θ (stdSimplex.vertex 1) - θ (stdSimplex.vertex 0) : ℝ) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_sub, sub_eq_zero]
      have h3 := hσ
      rw [h1] at h3
      exact h3.symm
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff 1).1 h2
    have h3 : θ (stdSimplex.vertex 1) = θ (stdSimplex.vertex 0) + k := by
      rw [zsmul_eq_mul, mul_one] at hk
      linarith
    have h4 := UnitAddCircle.homologyOneEquivOfRing_cycleClass ℤ θ k h3
    rw [h1]
    show ((UnitAddCircle.homologyOneEquivOfRing ℤ (cycleClass ℤ
      (singularChainComplexB ℤ UnitAddCircle) 1 (singularChainComplexB.ofSimplex ℤ 1
        (UnitAddCircle.coeMap.comp θ))) : ℤ) : ℝ) = _
    rw [h4, h3]
    simp
  refine ⟨α, hα, ?_⟩
  have h6 : ((stdSimplex.vertex (S := ℝ) (1 : Fin 2) : stdSimplex ℝ (Fin 2)) : Fin 2 → ℝ) 1 =
      1 := by
    simp [stdSimplex.vertex]
  have h7 : ((stdSimplex.vertex (S := ℝ) (0 : Fin 2) : stdSimplex ℝ (Fin 2)) : Fin 2 → ℝ) 1 =
      0 := by
    simp [stdSimplex.vertex]
  have h8 := apply_toCircle_comp hα (⟨fun s : stdSimplex ℝ (Fin 2) => (s : Fin 2 → ℝ) 1,
      (continuous_apply 1).comp continuous_subtype_val⟩ : C(stdSimplex ℝ (Fin 2), ℝ)) 1
    (by
      show ((stdSimplex.vertex (S := ℝ) (1 : Fin 2) : stdSimplex ℝ (Fin 2)) : Fin 2 → ℝ) 1 =
        ((stdSimplex.vertex (S := ℝ) (0 : Fin 2) : stdSimplex ℝ (Fin 2)) : Fin 2 → ℝ) 1 +
          ((1 : ℤ) : ℝ)
      rw [h6, h7]
      norm_num)
  exact h8

/-- Something that fails: the zero homomorphism is not the class of the standard identification
of `ℝ / ℤ` with the unit circle. -/
theorem not_toCircle_zero :
    ¬ IsWindingHom (fun x : UnitAddCircle => (x.toCircle : ℂ))
      (0 : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)) →+ ℤ) := by
  intro h
  have h1 := apply_toCircle_comp h UnitAddCircle.edgeSimplex 1 (by
    rw [UnitAddCircle.edgeSimplex_vertex_one, UnitAddCircle.edgeSimplex_vertex_zero]
    norm_num)
  exact zero_ne_one h1

/-- Property: the class of the standard identification of `ℝ / ℤ` with the unit circle is
unique. -/
theorem eq_of_toCircle
    {α β : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)) →+ ℤ}
    (hα : IsWindingHom (fun x : UnitAddCircle => (x.toCircle : ℂ)) α)
    (hβ : IsWindingHom (fun x : UnitAddCircle => (x.toCircle : ℂ)) β) : α = β := by
  have key : ∀ γ : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)) →+ ℤ,
      IsWindingHom (fun x : UnitAddCircle => (x.toCircle : ℂ)) γ →
      ∀ x, γ x = UnitAddCircle.homologyOneEquivOfRing ℤ x := by
    intro γ hγ x
    have h0 : UnitAddCircle.edgeSimplex (stdSimplex.vertex 1) =
        UnitAddCircle.edgeSimplex (stdSimplex.vertex 0) + ((1 : ℤ) : ℝ) := by
      rw [UnitAddCircle.edgeSimplex_vertex_one, UnitAddCircle.edgeSimplex_vertex_zero]
      norm_num
    have h1 := apply_toCircle_comp hγ UnitAddCircle.edgeSimplex 1 h0
    have h2 := UnitAddCircle.homologyOneEquivOfRing_cycleClass ℤ UnitAddCircle.edgeSimplex 1 h0
    have h3 : x = (UnitAddCircle.homologyOneEquivOfRing ℤ x) •
        cycleClass ℤ (singularChainComplexB ℤ UnitAddCircle) 1
          (singularChainComplexB.ofSimplex ℤ 1
            (UnitAddCircle.coeMap.comp UnitAddCircle.edgeSimplex)) := by
      apply (UnitAddCircle.homologyOneEquivOfRing ℤ).injective
      rw [map_zsmul, h2]
      simp
    have h4 : γ x = (UnitAddCircle.homologyOneEquivOfRing ℤ x) •
        γ (cycleClass ℤ (singularChainComplexB ℤ UnitAddCircle) 1
          (singularChainComplexB.ofSimplex ℤ 1
            (UnitAddCircle.coeMap.comp UnitAddCircle.edgeSimplex))) := by
      conv_lhs => rw [h3]
      exact map_zsmul γ _ _
    rw [h4]
    have h5 : γ (cycleClass ℤ (singularChainComplexB ℤ UnitAddCircle) 1
        (singularChainComplexB.ofSimplex ℤ 1
          (UnitAddCircle.coeMap.comp UnitAddCircle.edgeSimplex))) = 1 := h1
    rw [h5]
    simp
  ext x
  rw [key α hα x, key β hβ x]

end Circle

section UnitCircle

/-- Real example with its value: the inclusion of the unit circle `Circle` into `ℂ` has a class,
and this class takes the value `1` on the loop `t ↦ exp (2 π i t)`, `0 ≤ t ≤ 1`
(`Manifold.circleLoop`), which runs once counterclockwise around the circle. -/
theorem exists_circle_coe_apply_eq_one :
    ∃ α : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Circle)) →+ ℤ,
      IsWindingHom (fun x : Circle => (x : ℂ)) α ∧
        α (cycleClass ℤ (singularChainComplexB ℤ Circle) 1
          (singularChainComplexB.ofSimplex ℤ 1 Manifold.circleLoop)) = 1 := by
  obtain ⟨α, hα, h1⟩ := Manifold.exists_windingHom_circle_coe
  exact ⟨α, ⟨continuous_subtype_val, fun x => Circle.norm_coe x, hα⟩, h1⟩

end UnitCircle

end AlgebraicTopology.IsWindingHom

namespace Manifold

open CategoryTheory
open scoped Manifold ContDiff

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [IsManifold I ∞ M] in
/-- Value: the zero form has periods zero. -/
theorem HasPeriods.zero :
    HasPeriods I (0 : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) 0 := by
  refine ⟨fun _ => 1, contMDiff_const, AlgebraicTopology.IsWindingHom.const_one, ?_⟩
  funext x
  unfold angularForm
  rw [mfderiv_const]
  have h1 : (ContinuousLinearMap.mul ℝ ℂ ((starRingEnd ℂ) 1)).comp (0 : E →L[ℝ] ℂ) = 0 :=
    ContinuousLinearMap.comp_zero _
  have h2 : Complex.imCLM.comp (0 : E →L[ℝ] ℂ) = 0 := ContinuousLinearMap.comp_zero _
  show (0 : E [⋀^Fin 1]→L[ℝ] ℝ) = ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1)
    ((2 * Real.pi)⁻¹ • (Complex.imCLM ∘L
      ((ContinuousLinearMap.mul ℝ ℂ ((starRingEnd ℂ) 1)) ∘L (0 : E →L[ℝ] ℂ))))
  rw [h1, h2, smul_zero]
  ext v
  rfl

/-- Value (normalisation of the angular form): for `F t = exp (2 π i t)` on the line, the form
`(1 / 2π) Im (conj F dF)` is `dt`. -/
theorem angularForm_exp (x : ℝ) :
    angularForm 𝓘(ℝ, ℝ) (fun t : ℝ => Complex.exp (2 * Real.pi * t * Complex.I)) x =
      ContinuousAlternatingMap.ofSubsingleton ℝ ℝ ℝ (0 : Fin 1) (ContinuousLinearMap.id ℝ ℝ) := by
  have h1 : HasDerivAt (fun t : ℝ => (2 * Real.pi * t * Complex.I : ℂ))
      (2 * Real.pi * Complex.I) x := by
    have h0 := (((hasDerivAt_id x).ofReal_comp).const_mul (2 * Real.pi : ℂ)).mul_const Complex.I
    simpa using h0
  have h2 := h1.cexp
  have h3 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun t : ℝ => Complex.exp (2 * Real.pi * t * Complex.I)) x =
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (Complex.exp (2 * Real.pi * x * Complex.I) * (2 * Real.pi * Complex.I)) := by
    rw [mfderiv_eq_fderiv]
    exact h2.hasFDerivAt.fderiv
  unfold angularForm
  rw [h3]
  refine ContinuousAlternatingMap.ext fun v => ?_
  have h4 : (starRingEnd ℂ) (Complex.exp (2 * Real.pi * x * Complex.I)) *
      Complex.exp (2 * Real.pi * x * Complex.I) = 1 := by
    rw [← Complex.exp_conj, ← Complex.exp_add]
    have : (starRingEnd ℂ) (2 * Real.pi * x * Complex.I) + 2 * Real.pi * x * Complex.I = 0 := by
      simp [Complex.conj_ofReal, map_ofNat]
    rw [this, Complex.exp_zero]
  show (2 * Real.pi)⁻¹ * ((starRingEnd ℂ) (Complex.exp (2 * Real.pi * x * Complex.I)) *
    ((v 0 : ℝ) • (Complex.exp (2 * Real.pi * x * Complex.I) * (2 * Real.pi * Complex.I)))).im = v 0
  have h5 : (starRingEnd ℂ) (Complex.exp (2 * Real.pi * x * Complex.I)) *
      ((v 0 : ℝ) • (Complex.exp (2 * Real.pi * x * Complex.I) * (2 * Real.pi * Complex.I))) =
      ((v 0 * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
    rw [Complex.real_smul]
    push_cast
    linear_combination ((v 0 : ℂ) * (2 * Real.pi * Complex.I)) * h4
  rw [h5, Complex.im_ofReal_mul, Complex.I_im, mul_one]
  field_simp

/-- Value (a contractible manifold): on the real line the form `dt`, the angular form of
`t ↦ exp (2 π i t)`, is a closed one-form with integral periods, and all its periods are zero. -/
theorem hasPeriods_line :
    HasPeriods 𝓘(ℝ, ℝ)
      (fun _ : ℝ => ContinuousAlternatingMap.ofSubsingleton ℝ ℝ ℝ (0 : Fin 1)
        (ContinuousLinearMap.id ℝ ℝ)) 0 := by
  refine ⟨fun t : ℝ => Complex.exp (2 * Real.pi * t * Complex.I), ?_,
    AlgebraicTopology.IsWindingHom.exp_real (h := fun t : ℝ => t) continuous_id, ?_⟩
  · have h1 : ContDiff ℝ ∞ (fun t : ℝ => Complex.exp (2 * Real.pi * (t : ℂ) * Complex.I)) :=
      Complex.contDiff_exp.comp ((contDiff_const.mul Complex.ofRealCLM.contDiff).mul
        contDiff_const)
    exact h1.contMDiff
  · funext x
    exact (angularForm_exp x).symm

omit [IsManifold I ∞ M] in
/-- Property (periods add): the sum of two closed one-forms with integral periods has integral
periods, the sums of the periods. -/
theorem HasPeriods.add {η₁ η₂ : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ}
    {α₁ α₂ : (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) →+ ℤ}
    (h₁ : HasPeriods I η₁ α₁) (h₂ : HasPeriods I η₂ α₂) :
    HasPeriods I (fun x => η₁ x + η₂ x) (α₁ + α₂) :=
  hasPeriods_add I h₁ h₂

omit [IsManifold I ∞ M] in
/-- Property (the opposite form): if `η` has integral periods `α`, then `-η` has integral periods
`-α`: the conjugate of a circle-valued primitive of `η` is one of `-η`. -/
theorem HasPeriods.neg {η : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ}
    {α : (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) →+ ℤ}
    (h : HasPeriods I η α) : HasPeriods I (fun x => -η x) (-α) := by
  obtain ⟨F, hF, hα, rfl⟩ := h
  have hc : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z : ℂ => starRingEnd ℂ z) :=
    (Complex.conjCLE.contDiff).contMDiff
  refine ⟨fun x => starRingEnd ℂ (F x), hc.comp hF, hα.conj, ?_⟩
  funext x
  have hd : MDifferentiableAt I 𝓘(ℝ, ℂ) F x := (hF x).mdifferentiableAt (by simp)
  have h1 : mfderiv I 𝓘(ℝ, ℂ) (fun y => starRingEnd ℂ (F y)) x =
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (mfderiv I 𝓘(ℝ, ℂ) F x) := by
    have h2 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ => starRingEnd ℂ z) (F x)
        (Complex.conjCLE : ℂ →L[ℝ] ℂ) :=
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.hasMFDerivAt
    exact (h2.comp x hd.hasMFDerivAt).mfderiv
  refine ContinuousAlternatingMap.ext fun v => ?_
  unfold angularForm
  rw [h1]
  show -((2 * Real.pi)⁻¹ * (starRingEnd ℂ (F x) *
      (show E →L[ℝ] ℂ from mfderiv I 𝓘(ℝ, ℂ) F x) (v 0)).im) =
    (2 * Real.pi)⁻¹ * (starRingEnd ℂ (starRingEnd ℂ (F x)) *
      starRingEnd ℂ ((show E →L[ℝ] ℂ from mfderiv I 𝓘(ℝ, ℂ) F x) (v 0))).im
  rw [← map_mul, Complex.conj_im]
  ring

/-- Property (the periods determine the form up to exact forms): on a path connected, locally
path connected manifold two closed one-forms with the same integral periods differ by the
differential of a smooth real function. -/
theorem HasPeriods.exists_extDeriv_eq_sub [PathConnectedSpace M] [LocallyPathConnectedSpace M]
    {η₁ η₂ : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ}
    {α : (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) →+ ℤ}
    (h₁ : HasPeriods I η₁ α) (h₂ : HasPeriods I η₂ α) :
    ∃ g : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ g ∧ (fun x => η₁ x - η₂ x) = extDeriv I
      (fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I y) (Fin 0) (g y)) :=
  exists_extDeriv_eq_sub_of_hasPeriods I h₁ h₂

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [T2Space M]
  [SigmaCompactSpace M]

/-- Property: a real multiple of the form is dual to the same multiple of the class. -/
theorem IsPeriodDual.smul (o : Orientation I M) {k : ℕ}
    {β : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ} {r : ℝ}
    {c : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)}
    (h : IsPeriodDual I o β r c) (a : ℝ) : IsPeriodDual I o (a • β) (a * r) c := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun F α hF hF1 hα => ?_⟩
  rw [wedgeOne_smul_right]
  have h1 := integral_smul I o a (wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) (angularForm I F) β)
  have h2 : (a • wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) (angularForm I F) β) =
      fun x => a • wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) (angularForm I F) β x := rfl
  rw [h2, h1, h.2.2.2 F α hF hF1 hα, smul_eq_mul, mul_assoc]

/-- Property: reversing the orientation of the manifold changes the sign of the dual class. -/
theorem IsPeriodDual.neg_orientation (o : Orientation I M) {k : ℕ}
    {β : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ} {r : ℝ}
    {c : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)}
    (h : IsPeriodDual I o β r c) : IsPeriodDual I (-o) β (-r) c := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun F α hF hF1 hα => ?_⟩
  rw [integral_neg_orientation, h.2.2.2 F α hF hF1 hα, neg_mul]

/-- Value: on a compact manifold without boundary of dimension `k + 1` the zero form of degree
`k` is dual to the zero class, with any factor. -/
theorem IsPeriodDual.zero [CompactSpace M] [BoundarylessManifold I M] (o : Orientation I M)
    (k : ℕ)
    (hk : k + 1 = Module.finrank ℝ E) (r : ℝ) :
    IsPeriodDual I o (0 : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) r 0 := by
  refine ⟨inferInstance, inferInstance, hk, fun F α _ _ _ => ?_⟩
  have h1 := wedgeOne_smul_right (I := I) (ContinuousLinearMap.mul ℝ ℝ) (angularForm I F) (0 : ℝ)
    (0 : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ)
  rw [zero_smul, zero_smul] at h1
  rw [h1]
  have h2 := integral_zero I o (F := ℝ) (M := M) (k + 1)
  rw [map_zero, Int.cast_zero, mul_zero]
  exact h2

/-- Something that fails: on a manifold which is not compact no form is dual to a class. -/
theorem not_isPeriodDual_of_not_compactSpace (o : Orientation I M) {k : ℕ}
    (β : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) (r : ℝ)
    (c : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))
    (hM : ¬ CompactSpace M) : ¬ IsPeriodDual I o β r c :=
  fun h => hM h.1

/-- Something that fails: a form whose degree is not the dimension of the manifold minus one is
not dual to a class, whatever the factor. -/
theorem not_isPeriodDual_of_degree_ne (o : Orientation I M) {k : ℕ}
    (β : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) (r : ℝ)
    (c : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))
    (hk : k + 1 ≠ Module.finrank ℝ E) : ¬ IsPeriodDual I o β r c :=
  fun h => hk h.2.2.1

/-- Something that fails: on a manifold with boundary no form is dual to a class; there the
pairing with a class of `H₁(M)` is not Poincaré duality. -/
theorem not_isPeriodDual_of_not_boundarylessManifold (o : Orientation I M) {k : ℕ}
    (β : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) (r : ℝ)
    (c : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))
    (hM : ¬ BoundarylessManifold I M) : ¬ IsPeriodDual I o β r c :=
  fun h => hM h.2.1

section Circle

open AlgebraicTopology
open scoped Real

/-- Value (normalisation on the circle): the angular form of the inclusion of the unit circle
into `ℂ` takes the value `1 / 2π` on the velocity of the counterclockwise rotation at unit speed:
it is `dθ / 2π`. -/
theorem angularForm_circle_coe (x : Circle) :
    angularForm (𝓡 1) (fun z : Circle => (z : ℂ)) x (fun _ => Surface.circleTangent x) =
      (2 * π)⁻¹ := by
  have h1 : angularForm (𝓡 1) (fun z : Circle => (z : ℂ)) x
      (fun _ => Surface.circleTangent x) =
      (2 * π)⁻¹ * (starRingEnd ℂ (x : ℂ) * circleDeriv (fun z : Circle => (z : ℂ)) x).im := rfl
  have h2 : starRingEnd ℂ (x : ℂ) * (Complex.I * (x : ℂ)) = Complex.I := by
    have h3 : starRingEnd ℂ (x : ℂ) * (x : ℂ) = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]
      simp
    linear_combination Complex.I * h3
  rw [h1, circleDeriv_coe, h2, Complex.I_im, mul_one]

/-- Real example with its value: on the unit circle the form `dθ / 2π`, the angular form of the
inclusion into `ℂ`, is a closed one-form with integral periods, and its period on the loop
`t ↦ exp (2 π i t)`, `0 ≤ t ≤ 1`, which runs once counterclockwise around the circle, is `1`. -/
theorem exists_hasPeriods_circle :
    ∃ α : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Circle)) →+ ℤ,
      HasPeriods (𝓡 1) (angularForm (𝓡 1) (fun z : Circle => (z : ℂ))) α ∧
        α (cycleClass ℤ (singularChainComplexB ℤ Circle) 1
          (singularChainComplexB.ofSimplex ℤ 1 circleLoop)) = 1 := by
  obtain ⟨α, hα, h1⟩ := IsWindingHom.exists_circle_coe_apply_eq_one
  exact ⟨α, ⟨_, contMDiff_circle_coe, hα, rfl⟩, h1⟩

/-- Value (the sign of the form against the sign of the periods): on the unit circle a one-form
taking the value `1 / 2π` on the velocity of the counterclockwise rotation at unit speed, the
form `dθ / 2π`, is a closed one-form with integral periods, and its period on the loop that runs
once counterclockwise around the circle is `1`, not `-1`. -/
theorem exists_hasPeriods_circle_of_apply_circleTangent
    {η : (x : Circle) → TangentSpace (𝓡 1) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hη : ∀ x, η x (fun _ => Surface.circleTangent x) = (2 * π)⁻¹) :
    ∃ α : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Circle)) →+ ℤ,
      HasPeriods (𝓡 1) η α ∧
        α (cycleClass ℤ (singularChainComplexB ℤ Circle) 1
          (singularChainComplexB.ofSimplex ℤ 1 circleLoop)) = 1 := by
  have h : η = angularForm (𝓡 1) (fun z : Circle => (z : ℂ)) := by
    funext x
    rw [eq_smul_circleAngleForm x (η x),
      eq_smul_circleAngleForm x (angularForm (𝓡 1) (fun z : Circle => (z : ℂ)) x), hη,
      angularForm_circle_coe]
  rw [h]
  exact exists_hasPeriods_circle

/-- Property (periods are integrals): on the unit circle with its counterclockwise orientation,
the integral of a closed one-form with integral periods `α` is the value of `α` on the class of
the loop that runs once counterclockwise around the circle. -/
theorem HasPeriods.integral_circle {η : (x : Circle) → TangentSpace (𝓡 1) x [⋀^Fin 1]→L[ℝ] ℝ}
    {α : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Circle)) →+ ℤ}
    (h : HasPeriods (𝓡 1) η α) :
    integral (𝓡 1) Surface.circleOrientation η =
      α (cycleClass ℤ (singularChainComplexB ℤ Circle) 1
        (singularChainComplexB.ofSimplex ℤ 1 circleLoop)) := by
  obtain ⟨F, hF, hα, rfl⟩ := h
  obtain ⟨θ, hθ, hint⟩ := exists_angle_integral_circle (hF.of_le (by simp)) hα.2.1 1
    (angularForm (𝓡 1) F) (fun x => by rw [one_mul]; rfl)
  rw [hint, one_mul]
  exact (hα.2.2 circleLoop θ circleLoop_vertex hθ).symm

/-- Value (periods add): on the unit circle the form `dθ / π`, the sum of two copies of the
form `dθ / 2π`, has integral `2` for the counterclockwise orientation. -/
theorem integral_circle_angularForm_add_self :
    integral (𝓡 1) Surface.circleOrientation
      (fun x => angularForm (𝓡 1) (fun z : Circle => (z : ℂ)) x +
        angularForm (𝓡 1) (fun z : Circle => (z : ℂ)) x) = 2 := by
  obtain ⟨α, hα, h1⟩ := exists_hasPeriods_circle
  rw [(HasPeriods.add (𝓡 1) hα hα).integral_circle]
  have h2 : (α + α) (cycleClass ℤ (singularChainComplexB ℤ Circle) 1
      (singularChainComplexB.ofSimplex ℤ 1 circleLoop)) =
      α (cycleClass ℤ (singularChainComplexB ℤ Circle) 1
        (singularChainComplexB.ofSimplex ℤ 1 circleLoop)) +
      α (cycleClass ℤ (singularChainComplexB ℤ Circle) 1
        (singularChainComplexB.ofSimplex ℤ 1 circleLoop)) := rfl
  rw [h2, h1]
  norm_num

/-- Value (an exact form): on the unit circle, for `F = exp (2 π i h)` with `h` the imaginary
part, the form `(1 / 2π) Im (conj F dF)` is `dh`: on the velocity of the rotation at `x` it
takes the value `Re x`. -/
theorem angularForm_circle_exp_im (x : Circle) :
    angularForm (𝓡 1) (fun z : Circle => Complex.exp (2 * π * (z : ℂ).im * Complex.I)) x
      (fun _ => Surface.circleTangent x) = (x : ℂ).re := by
  have hF : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) 1
      (fun z : Circle => Complex.exp (2 * π * (z : ℂ).im * Complex.I)) := by
    have h1 : ContDiff ℝ 1 (fun w : ℂ => Complex.exp (2 * π * (w.im : ℂ) * Complex.I)) :=
      Complex.contDiff_exp.comp ((contDiff_const.mul
        (Complex.ofRealCLM.contDiff.comp Complex.imCLM.contDiff)).mul contDiff_const)
    exact h1.contMDiff.comp contMDiff_circle_coe
  have h1 : angularForm (𝓡 1) (fun z : Circle => Complex.exp (2 * π * (z : ℂ).im * Complex.I)) x
      (fun _ => Surface.circleTangent x) =
      (2 * π)⁻¹ * (starRingEnd ℂ (Complex.exp (2 * π * (x : ℂ).im * Complex.I)) *
        circleDeriv (fun z : Circle => Complex.exp (2 * π * (z : ℂ).im * Complex.I)) x).im := rfl
  rw [h1]
  obtain ⟨t, rfl⟩ := Circle.exp_surjective x
  rw [← deriv_comp_circleExp hF t]
  have h2 : (fun s : ℝ => Complex.exp (2 * π * ((Circle.exp s : Circle) : ℂ).im * Complex.I)) =
      fun s : ℝ => Complex.exp (2 * π * (Real.sin s : ℂ) * Complex.I) := by
    funext s
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  have h3 : HasDerivAt (fun s : ℝ => Complex.exp (2 * π * (Real.sin s : ℂ) * Complex.I))
      (Complex.exp (2 * π * (Real.sin t : ℂ) * Complex.I) *
        (2 * π * (Real.cos t : ℂ) * Complex.I)) t :=
    ((((Real.hasDerivAt_sin t).ofReal_comp).const_mul (2 * π : ℂ)).mul_const Complex.I).cexp
  rw [h2, h3.deriv, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_re]
  have h4 : ∀ y c : ℝ, (starRingEnd ℂ (Complex.exp (2 * π * (y : ℂ) * Complex.I)) *
      (Complex.exp (2 * π * (y : ℂ) * Complex.I) * (2 * π * (c : ℂ) * Complex.I))).im =
      2 * π * c := by
    intro y c
    have h5 : starRingEnd ℂ (Complex.exp (2 * π * (y : ℂ) * Complex.I)) *
        Complex.exp (2 * π * (y : ℂ) * Complex.I) = 1 := by
      rw [← Complex.exp_conj, ← Complex.exp_add]
      have : (starRingEnd ℂ) (2 * π * (y : ℂ) * Complex.I) + 2 * π * (y : ℂ) * Complex.I = 0 := by
        simp [Complex.conj_ofReal, map_ofNat]
      rw [this, Complex.exp_zero]
    rw [← mul_assoc, h5, one_mul]
    simp
  rw [h4]
  have hpi := Real.pi_pos
  field_simp

/-- Real example (an exact form): on the unit circle the form `d (Im x) = Re x dθ`, the angular
form of `exp (2 π i Im x)`, is not zero and has all its periods zero. -/
theorem hasPeriods_circle_exp_im :
    HasPeriods (𝓡 1)
      (angularForm (𝓡 1) (fun z : Circle => Complex.exp (2 * π * (z : ℂ).im * Complex.I))) 0 := by
  refine ⟨_, ?_, IsWindingHom.exp_real (h := fun z : Circle => (z : ℂ).im)
    (Complex.continuous_im.comp continuous_subtype_val), rfl⟩
  have h1 : ContDiff ℝ ∞ (fun w : ℂ => Complex.exp (2 * π * (w.im : ℂ) * Complex.I)) :=
    Complex.contDiff_exp.comp ((contDiff_const.mul
      (Complex.ofRealCLM.contDiff.comp Complex.imCLM.contDiff)).mul contDiff_const)
  exact h1.contMDiff.comp contMDiff_circle_coe

/-- Real example: on the unit circle with its counterclockwise orientation, the constant function
`a`, a closed form of degree zero, is Poincaré dual to `a` times the class of the loop that runs
once counterclockwise around the circle, the fundamental class. -/
theorem isPeriodDual_circle_const (a : ℝ) :
    IsPeriodDual (𝓡 1) Surface.circleOrientation
      (fun x : Circle => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 1) x)
        (Fin 0) a) a
      (cycleClass ℤ (singularChainComplexB ℤ Circle) 1
        (singularChainComplexB.ofSimplex ℤ 1 circleLoop)) := by
  refine ⟨inferInstance, inferInstance, finrank_euclideanSpace_fin.symm, fun F α hF _ hα => ?_⟩
  obtain ⟨θ, hθ, hint⟩ := exists_angle_integral_circle (hF.of_le (by simp)) hα.2.1 a
    (wedgeOne (𝓡 1) (ContinuousLinearMap.mul ℝ ℝ) (angularForm (𝓡 1) F)
      (fun x : Circle => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 1) x)
        (Fin 0) a))
    (fun x => by
      rw [wedgeOne_mul_constOfIsEmpty_apply (𝓡 1) (angularForm (𝓡 1) F) (fun _ => a)]
      rfl)
  rw [hint, hα.2.2 circleLoop θ circleLoop_vertex hθ]

/-- Value, and something that fails: on the unit circle the constant function `a` is Poincaré
dual to `r` times the class of the loop that runs once counterclockwise only for `r = a`. -/
theorem isPeriodDual_circle_const_iff (a r : ℝ) :
    IsPeriodDual (𝓡 1) Surface.circleOrientation
      (fun x : Circle => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 1) x)
        (Fin 0) a) r
      (cycleClass ℤ (singularChainComplexB ℤ Circle) 1
        (singularChainComplexB.ofSimplex ℤ 1 circleLoop)) ↔ r = a := by
  constructor
  · intro h
    obtain ⟨α, hα, h1⟩ := exists_hasPeriods_circle
    have h2 := h.integral_eq hα
    have h3 := (isPeriodDual_circle_const a).integral_eq hα
    rw [h2, h1] at h3
    simpa using h3
  · rintro rfl
    exact isPeriodDual_circle_const r

/-- Something that fails: on the unit circle the constant function `1` is not Poincaré dual to
a multiple of the zero class. -/
theorem not_isPeriodDual_circle_one_zero (r : ℝ) :
    ¬ IsPeriodDual (𝓡 1) Surface.circleOrientation
      (fun x : Circle => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 1) x)
        (Fin 0) (1 : ℝ)) r 0 := by
  intro h
  obtain ⟨α, hα, h1⟩ := exists_hasPeriods_circle
  have h2 := h.integral_eq hα
  have h3 := (isPeriodDual_circle_const 1).integral_eq hα
  rw [h2, h1, map_zero] at h3
  simp at h3

/-- Something that fails (a form that is not closed): on the unit circle the function `Re x`,
which is not locally constant, is not Poincaré dual to any multiple of any class: its pairing
with the exact form `d (Im x)`, all of whose periods vanish, is `π`. -/
theorem not_isPeriodDual_circle_re (r : ℝ)
    (c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Circle)) :
    ¬ IsPeriodDual (𝓡 1) Surface.circleOrientation
      (fun x : Circle => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 1) x)
        (Fin 0) (x : ℂ).re) r c := by
  intro h
  have h2 := h.integral_eq hasPeriods_circle_exp_im
  have h3 := integral_circle (fun x : Circle => (x : ℂ).re * (x : ℂ).re)
    ((Complex.continuous_re.comp continuous_subtype_val).mul
      (Complex.continuous_re.comp continuous_subtype_val))
    (wedgeOne (𝓡 1) (ContinuousLinearMap.mul ℝ ℝ)
      (angularForm (𝓡 1) (fun z : Circle => Complex.exp (2 * π * (z : ℂ).im * Complex.I)))
      (fun x : Circle => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 1) x)
        (Fin 0) (x : ℂ).re))
    (fun x => by
      rw [wedgeOne_mul_constOfIsEmpty_apply (𝓡 1) _ (fun x : Circle => (x : ℂ).re),
        angularForm_circle_exp_im])
  rw [h3] at h2
  have h4 : ∫ t in (-π)..π, ((Circle.exp t : Circle) : ℂ).re * ((Circle.exp t : Circle) : ℂ).re =
      π := by
    have h5 : ∀ t : ℝ, ((Circle.exp t : Circle) : ℂ).re * ((Circle.exp t : Circle) : ℂ).re =
        Real.cos t ^ 2 := by
      intro t
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, sq]
    simp_rw [h5]
    rw [integral_cos_sq]
    simp
  rw [h4] at h2
  simp at h2

/-- Something that fails (the degree): on the unit circle the one-form `dθ / 2π` is not Poincaré
dual to a multiple of a class; only functions, the forms of degree zero, can be. -/
theorem not_isPeriodDual_circle_angularForm (r : ℝ)
    (c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Circle)) :
    ¬ IsPeriodDual (𝓡 1) Surface.circleOrientation
      (angularForm (𝓡 1) (fun z : Circle => (z : ℂ))) r c :=
  not_isPeriodDual_of_degree_ne (𝓡 1) _ _ r c (by rw [finrank_euclideanSpace_fin]; norm_num)

/-- Value (the period of `dθ / 2π`): on the unit circle, whatever homomorphism `α` gives the
periods of `dθ / 2π`, its value on the class of the loop that runs once counterclockwise around
the circle is `1`. -/
theorem HasPeriods.circle_coe_apply
    {α : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Circle)) →+ ℤ}
    (h : HasPeriods (𝓡 1) (angularForm (𝓡 1) (fun z : Circle => (z : ℂ))) α) :
    α (cycleClass ℤ (singularChainComplexB ℤ Circle) 1
      (singularChainComplexB.ofSimplex ℤ 1 circleLoop)) = 1 := by
  obtain ⟨α₀, hα₀, h1⟩ := exists_hasPeriods_circle
  have h2 := h.integral_circle
  rw [hα₀.integral_circle, h1] at h2
  exact_mod_cast h2.symm

/-- Value (the clockwise form): on the unit circle, whatever homomorphism `α` gives the periods
of `-dθ / 2π`, its value on the class of the loop that runs once counterclockwise around the
circle is `-1`. -/
theorem HasPeriods.circle_neg_coe_apply
    {α : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Circle)) →+ ℤ}
    (h : HasPeriods (𝓡 1)
      (fun x : Circle => -angularForm (𝓡 1) (fun z : Circle => (z : ℂ)) x) α) :
    α (cycleClass ℤ (singularChainComplexB ℤ Circle) 1
      (singularChainComplexB.ofSimplex ℤ 1 circleLoop)) = -1 := by
  have h1 := h.neg (𝓡 1)
  have h2 : (fun x : Circle => - -angularForm (𝓡 1) (fun z : Circle => (z : ℂ)) x) =
      angularForm (𝓡 1) (fun z : Circle => (z : ℂ)) := by
    funext x
    exact neg_neg _
  rw [h2] at h1
  have h3 : -α (cycleClass ℤ (singularChainComplexB ℤ Circle) 1
      (singularChainComplexB.ofSimplex ℤ 1 circleLoop)) = 1 := h1.circle_coe_apply
  omega

/-- Something that fails (a period that is not an integer): on the unit circle the form
`dθ / 4π`, half of `dθ / 2π`, is closed, but its integral over the circle is `1 / 2`: it has
integral periods for no homomorphism `α`. -/
theorem not_hasPeriods_circle_half
    (α : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Circle)) →+ ℤ) :
    ¬ HasPeriods (𝓡 1)
      (fun x : Circle => (2⁻¹ : ℝ) • angularForm (𝓡 1) (fun z : Circle => (z : ℂ)) x) α := by
  intro h
  obtain ⟨α₀, hα₀, h1⟩ := exists_hasPeriods_circle
  have h2 := h.integral_circle
  rw [integral_smul, hα₀.integral_circle, h1] at h2
  have h3 : (2 : ℝ) * (α (cycleClass ℤ (singularChainComplexB ℤ Circle) 1
      (singularChainComplexB.ofSimplex ℤ 1 circleLoop)) : ℝ) = 1 := by
    rw [← h2]
    simp
  have h4 : (2 : ℤ) * α (cycleClass ℤ (singularChainComplexB ℤ Circle) 1
      (singularChainComplexB.ofSimplex ℤ 1 circleLoop)) = 1 := by
    exact_mod_cast h3
  omega

end Circle

section Torus

open AlgebraicTopology Manifold.FlatTorus
open scoped Real

/-- Property (the classes dual to a one-form on a surface): on the flat two-torus with its
standard orientation, a homology class `c` is Poincaré dual to `r` times the class of the closed
one-form `dq₀`, the pull-back of the angular form of the first circle factor, exactly when every
integral class `α` of `H¹` satisfies `r * α c = -α (second coordinate circle)`: the integral of
`η ∧ dq₀` is minus the period of `η` on the circle `t ↦ (0, t)`, because `dq₁ ∧ dq₀` is minus
the area form. -/
theorem isPeriodDual_torus_angularForm_iff (r : ℝ)
    (c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 2))) :
    IsPeriodDual (𝓡 2) (FlatTorus.orientation 2)
        (angularForm (𝓡 2) (torusPhase (Pi.single 0 1 : Fin 2 → ℤ))) r c ↔
      ∀ (η : (x : FlatTorus 2) → TangentSpace (𝓡 2) x [⋀^Fin 1]→L[ℝ] ℝ)
        (α : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 2))) →+ ℤ),
        HasPeriods (𝓡 2) η α →
          r * α c = -(α (cycleClass ℤ (singularChainComplexB ℤ (FlatTorus 2)) 1
            (singularChainComplexB.ofSimplex ℤ 1 (coordSimplex 1 0))) : ℝ) := by
  have key : ∀ (η : (x : FlatTorus 2) → TangentSpace (𝓡 2) x [⋀^Fin 1]→L[ℝ] ℝ)
      (α : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 2))) →+ ℤ),
      HasPeriods (𝓡 2) η α →
      integral (𝓡 2) (FlatTorus.orientation 2)
        (wedgeOne (𝓡 2) (ContinuousLinearMap.mul ℝ ℝ) η
          (angularForm (𝓡 2) (torusPhase (Pi.single 0 1 : Fin 2 → ℤ)))) =
      -(α (cycleClass ℤ (singularChainComplexB ℤ (FlatTorus 2)) 1
        (singularChainComplexB.ofSimplex ℤ 1 (coordSimplex 1 0))) : ℝ) := by
    rintro η α ⟨F, hF, hα, rfl⟩
    exact integral_wedgeOne_angularForm_torusPhase_two
      (((contMDiff_iff_contDiff_comp_proj F).1 hF).of_le (by simp)) hα
  constructor
  · intro h η α hηα
    have h2 := h.integral_eq hηα
    rw [key η α hηα] at h2
    exact h2.symm
  · intro h
    refine isPeriodDual_of_forall_hasPeriods finrank_euclideanSpace_fin.symm fun η α hηα => ?_
    rw [key η α hηα, h η α hηα]

/-- Real example of positive degree, with its sign: on the flat two-torus with its standard
orientation, the closed one-form `dq₀` is Poincaré dual to minus the class of the second
coordinate circle `t ↦ (0, t)`. -/
theorem isPeriodDual_torus_angularForm :
    IsPeriodDual (𝓡 2) (FlatTorus.orientation 2)
      (angularForm (𝓡 2) (torusPhase (Pi.single 0 1 : Fin 2 → ℤ))) (-1)
      (cycleClass ℤ (singularChainComplexB ℤ (FlatTorus 2)) 1
        (singularChainComplexB.ofSimplex ℤ 1 (coordSimplex 1 0))) :=
  (isPeriodDual_torus_angularForm_iff (-1) _).2 fun _ _ _ => by ring

/-- Something that fails (the sign): on the flat two-torus the closed one-form `dq₀` is not
Poincaré dual to plus the class of the second coordinate circle.  The form `dq₁` has period one
on that circle, and the integral of `dq₁ ∧ dq₀` is `-1`. -/
theorem not_isPeriodDual_torus_angularForm_one :
    ¬ IsPeriodDual (𝓡 2) (FlatTorus.orientation 2)
      (angularForm (𝓡 2) (torusPhase (Pi.single 0 1 : Fin 2 → ℤ))) 1
      (cycleClass ℤ (singularChainComplexB ℤ (FlatTorus 2)) 1
        (singularChainComplexB.ofSimplex ℤ 1 (coordSimplex 1 0))) := by
  intro h
  obtain ⟨α, hα, h1⟩ := exists_hasPeriods_angularForm_torusPhase_single (1 : Fin 2)
  have h2 := (isPeriodDual_torus_angularForm_iff 1 _).1 h _ α hα
  rw [h1] at h2
  norm_num at h2

/-- Real example in degree two: on the flat three-torus with its standard orientation, the
closed two-form `dq₀ ∧ dq₁` is Poincaré dual to the class of the third coordinate circle
`t ↦ (0, 0, t)`, with the plus sign; and it is not dual to the zero class. -/
theorem isPeriodDual_torus_wedgeOne_angularForm :
    IsPeriodDual (𝓡 3) (FlatTorus.orientation 3)
        (wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ)
          (angularForm (𝓡 3) (torusPhase (Pi.single 0 1 : Fin 3 → ℤ)))
          (angularForm (𝓡 3) (torusPhase (Pi.single 1 1 : Fin 3 → ℤ)))) 1
        (cycleClass ℤ (singularChainComplexB ℤ (FlatTorus 3)) 1
          (singularChainComplexB.ofSimplex ℤ 1 (coordSimplex 2 0))) ∧
      ¬ IsPeriodDual (𝓡 3) (FlatTorus.orientation 3)
        (wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ)
          (angularForm (𝓡 3) (torusPhase (Pi.single 0 1 : Fin 3 → ℤ)))
          (angularForm (𝓡 3) (torusPhase (Pi.single 1 1 : Fin 3 → ℤ)))) 1 0 := by
  have key : ∀ (η : (x : FlatTorus 3) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
      (α : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 3))) →+ ℤ),
      HasPeriods (𝓡 3) η α →
      integral (𝓡 3) (FlatTorus.orientation 3)
        (wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) η
          (wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ)
            (angularForm (𝓡 3) (torusPhase (Pi.single 0 1 : Fin 3 → ℤ)))
            (angularForm (𝓡 3) (torusPhase (Pi.single 1 1 : Fin 3 → ℤ))))) =
      (α (cycleClass ℤ (singularChainComplexB ℤ (FlatTorus 3)) 1
        (singularChainComplexB.ofSimplex ℤ 1 (coordSimplex 2 0))) : ℝ) := by
    rintro η α ⟨F, hF, hα, rfl⟩
    exact integral_wedgeOne_angularForm_torusPhase_three
      (((contMDiff_iff_contDiff_comp_proj F).1 hF).of_le (by simp)) hα
  refine ⟨isPeriodDual_of_forall_hasPeriods finrank_euclideanSpace_fin.symm fun η α hηα => ?_,
    fun h => ?_⟩
  · rw [key η α hηα, one_mul]
  · obtain ⟨α, hα, h1⟩ := exists_hasPeriods_angularForm_torusPhase_single (2 : Fin 3)
    have h2 := h.integral_eq hα
    rw [key _ α hα, h1, map_zero] at h2
    norm_num at h2

end Torus

end Manifold
