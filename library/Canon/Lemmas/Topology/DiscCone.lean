/-
A null-homotopic loop extends over the closed unit disc.
-/
import Canon.Lemmas.Surface.Circle
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Extending null-homotopic loops over the disc

The closed unit disc `Metric.closedBall (0 : ℂ) 1` is the cone on its boundary circle: the map
`(t, u) ↦ (1 - t) u` from `[0,1] × Circle` onto the disc is a quotient map that collapses
`{1} × Circle` to the centre.  Hence a homotopy from a loop `γ` to a constant loop descends to a
continuous map of the disc that restricts to `γ` on the boundary circle.

## Main statements

* `Circle.ofNormOne`: a complex number of norm one as a point of the circle.
* `Circle.isQuotientMap_coneMap`: the cone map is a quotient map.
* `Circle.exists_extension_closedBall_of_nullhomotopic`: a null-homotopic loop extends over the
  disc.
* `Circle.nullhomotopic_iff_exists_extension_closedBall`: a loop is null-homotopic exactly when
  it extends over the disc.
* `Manifold3.IsProperDiscRel B D`: `D` is an embedded disc that meets the subset `B` exactly in
  its boundary circle.
* `Manifold3.UnitBall.equatorMap`, `Manifold3.UnitBall.hemisphereMap`: the equatorial disc and
  the upper hemisphere of the closed unit ball of `ℝ³` as embedded discs, with their images and
  norms; the two agree on the unit circle.
-/

open Topology unitInterval

namespace Circle

/-- The point of the circle given by a complex number of norm one. -/
def ofNormOne (z : ℂ) (hz : ‖z‖ = 1) : Circle := ⟨z, mem_sphere_zero_iff_norm.2 hz⟩

theorem coe_ofNormOne (z : ℂ) (hz : ‖z‖ = 1) : (ofNormOne z hz : ℂ) = z := rfl

/-- A point of norm one of the closed unit disc is the image of a point of the circle under the
boundary inclusion. -/
theorem toClosedBall_ofNormOne (z : Metric.closedBall (0 : ℂ) 1) (hz : ‖(z : ℂ)‖ = 1) :
    toClosedBall (ofNormOne z hz) = z := rfl

/-- The cone map `(t, u) ↦ (1 - t) u` from `[0,1] × Circle` to the closed unit disc. -/
noncomputable def coneMap : C(I × Circle, Metric.closedBall (0 : ℂ) 1) where
  toFun p := ⟨((1 - (p.1 : ℝ) : ℝ) : ℂ) * (p.2 : ℂ), by
    rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_le]
    constructor <;> linarith [p.1.2.1, p.1.2.2]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    fun_prop

theorem coneMap_coe (p : I × Circle) :
    (coneMap p : ℂ) = ((1 - (p.1 : ℝ) : ℝ) : ℂ) * (p.2 : ℂ) := rfl

theorem norm_coneMap (p : I × Circle) : ‖(coneMap p : ℂ)‖ = 1 - (p.1 : ℝ) := by
  rw [coneMap_coe, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg]
  linarith [p.1.2.2]

/-- The cone map restricted to `{0} × Circle` is the boundary inclusion. -/
theorem coneMap_zero (u : Circle) : coneMap (0, u) = toClosedBall u := by
  apply Subtype.ext
  rw [coneMap_coe]
  simp [toClosedBall]

/-- The cone map is surjective. -/
theorem surjective_coneMap : Function.Surjective coneMap := by
  intro z
  have hz : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
  by_cases h0 : (z : ℂ) = 0
  · refine ⟨(1, 1), Subtype.ext ?_⟩
    rw [coneMap_coe, h0]
    simp
  · have hpos : 0 < ‖(z : ℂ)‖ := norm_pos_iff.2 h0
    refine ⟨(⟨1 - ‖(z : ℂ)‖, by constructor <;> linarith⟩,
      ⟨(z : ℂ) / ‖(z : ℂ)‖, by
        rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_zero_iff_norm,
          norm_div, Complex.norm_real, norm_norm, div_self hpos.ne']⟩), Subtype.ext ?_⟩
    rw [coneMap_coe]
    have hne : ((‖(z : ℂ)‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    change ((1 - (1 - ‖(z : ℂ)‖) : ℝ) : ℂ) * ((z : ℂ) / ‖(z : ℂ)‖) = z
    rw [sub_sub_cancel]
    field_simp

/-- The cone map is a quotient map. -/
theorem isQuotientMap_coneMap : IsQuotientMap coneMap :=
  (coneMap.continuous.isClosedMap).isQuotientMap coneMap.continuous surjective_coneMap

/-- Two points with the same image under the cone map are equal or both lie over the centre. -/
theorem eq_or_of_coneMap_eq {p q : I × Circle} (h : coneMap p = coneMap q) :
    p = q ∨ (p.1 = 1 ∧ q.1 = 1) := by
  have hn : (1 : ℝ) - p.1 = 1 - q.1 := by rw [← norm_coneMap, ← norm_coneMap, h]
  have h1 : (p.1 : ℝ) = q.1 := by linarith
  have h1' : p.1 = q.1 := Subtype.ext h1
  by_cases hp : (p.1 : ℝ) = 1
  · right
    exact ⟨Subtype.ext hp, Subtype.ext (h1 ▸ hp)⟩
  · left
    have hc : (coneMap p : ℂ) = coneMap q := by rw [h]
    rw [coneMap_coe, coneMap_coe, h1] at hc
    have hne : ((1 - (q.1 : ℝ) : ℝ) : ℂ) ≠ 0 := by
      have : (1 : ℝ) - q.1 ≠ 0 := by
        rw [← h1]
        intro h0
        exact hp (by linarith)
      exact_mod_cast this
    have h2 : (p.2 : ℂ) = q.2 := mul_left_cancel₀ hne hc
    exact Prod.ext h1' (Circle.ext h2)

/-- A null-homotopic loop extends to a continuous map of the closed unit disc. -/
theorem exists_extension_closedBall_of_nullhomotopic {X : Type*} [TopologicalSpace X]
    {γ : C(Circle, X)} (h : γ.Nullhomotopic) :
    ∃ g : C(Metric.closedBall (0 : ℂ) 1, X), ∀ u : Circle, g (toClosedBall u) = γ u := by
  obtain ⟨c, ⟨H⟩⟩ := h
  -- the homotopy is constant on the fibres of the cone map
  have hfib : ∀ p q : I × Circle, coneMap p = coneMap q → H p = H q := by
    intro p q hpq
    rcases eq_or_of_coneMap_eq hpq with rfl | ⟨hp, hq⟩
    · rfl
    · have e1 : H p = c := by
        have := H.apply_one p.2
        rw [← hp] at this
        simpa using this
      have e2 : H q = c := by
        have := H.apply_one q.2
        rw [← hq] at this
        simpa using this
      rw [e1, e2]
  let g : Metric.closedBall (0 : ℂ) 1 → X := fun z => H (Function.surjInv surjective_coneMap z)
  have hg : ∀ p, g (coneMap p) = H p := fun p =>
    hfib _ _ (Function.surjInv_eq surjective_coneMap (coneMap p))
  have hcont : Continuous g := by
    rw [isQuotientMap_coneMap.continuous_iff]
    have : g ∘ coneMap = H := funext hg
    rw [this]
    exact H.continuous
  refine ⟨⟨g, hcont⟩, fun u => ?_⟩
  change g (toClosedBall u) = γ u
  rw [← coneMap_zero, hg]
  exact H.apply_zero u

/-- A loop is null-homotopic exactly when it extends to a continuous map of the closed unit
disc. -/
theorem nullhomotopic_iff_exists_extension_closedBall {X : Type*} [TopologicalSpace X]
    (γ : C(Circle, X)) :
    γ.Nullhomotopic ↔
      ∃ g : C(Metric.closedBall (0 : ℂ) 1, X), ∀ u : Circle, g (toClosedBall u) = γ u := by
  constructor
  · exact exists_extension_closedBall_of_nullhomotopic
  · rintro ⟨g, hg⟩
    have e : γ = g.comp toClosedBall := by
      ext u
      exact (hg u).symm
    rw [e]
    exact nullhomotopic_of_extends_closedBall g

end Circle

/-! ### Discs properly embedded relative to a subset -/

namespace Manifold3

/-- `D` is a disc properly embedded in the space `X` relative to the subset `B`: `D` is the image
of a topological embedding of the closed unit disc of `ℂ`, and the points of the disc that are
sent into `B` are exactly the points of the unit circle, so that `D ∩ B` is the boundary circle
of `D`.  The notion `Manifold3.IsProperDisc` is the case where `B` is the boundary of `X`. -/
def IsProperDiscRel {X : Type*} [TopologicalSpace X] (B D : Set X) : Prop :=
  ∃ f : Metric.closedBall (0 : ℂ) 1 → X,
    IsEmbedding f ∧ Set.range f = D ∧
      f ⁻¹' B = {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1}

end Manifold3

/-! ### The equatorial disc and the upper hemisphere of the unit ball of `ℝ³` -/

open Metric

namespace Manifold3.UnitBall

/-- The squared norm of a vector of `ℝ³` in coordinates. -/
theorem norm_sq_vec (a b c : ℝ) : ‖(!₂[a, b, c] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 =
    a ^ 2 + b ^ 2 + c ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp

theorem norm_sq_complex (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

/-- The equatorial disc of the closed unit ball of `ℝ³`, as a map of the closed unit disc:
`z ↦ (re z, im z, 0)`. -/
noncomputable def equatorMap :
    C(closedBall (0 : ℂ) 1, closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) where
  toFun z := ⟨!₂[(z : ℂ).re, (z : ℂ).im, 0], by
    have hz : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
    rw [mem_closedBall_zero_iff, ← abs_norm, ← sq_le_one_iff_abs_le_one, norm_sq_vec]
    nlinarith [norm_sq_complex (z : ℂ), norm_nonneg (z : ℂ)]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop

theorem norm_equatorMap (z : closedBall (0 : ℂ) 1) :
    ‖(equatorMap z : EuclideanSpace ℝ (Fin 3))‖ = ‖(z : ℂ)‖ := by
  have h : ‖(equatorMap z : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = ‖(z : ℂ)‖ ^ 2 := by
    change ‖(!₂[(z : ℂ).re, (z : ℂ).im, 0] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = _
    rw [norm_sq_vec, norm_sq_complex]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

theorem injective_equatorMap : Function.Injective equatorMap := by
  intro z w h
  have h0 := congrArg (fun x : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
    (x : EuclideanSpace ℝ (Fin 3)) 0) h
  have h1 := congrArg (fun x : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
    (x : EuclideanSpace ℝ (Fin 3)) 1) h
  exact Subtype.ext (Complex.ext h0 h1)

/-- The equatorial disc is embedded. -/
theorem isEmbedding_equatorMap : IsEmbedding equatorMap :=
  (equatorMap.continuous.isClosedEmbedding injective_equatorMap).isEmbedding

/-- The image of the equatorial disc is the part of the ball on the plane `x₂ = 0`. -/
theorem range_equatorMap : Set.range equatorMap =
    {x : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 | (x : EuclideanSpace ℝ (Fin 3)) 2 = 0} := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    rfl
  · intro hx
    have hx' : (x : EuclideanSpace ℝ (Fin 3)) 2 = 0 := hx
    have hn : ‖(x : EuclideanSpace ℝ (Fin 3))‖ ≤ 1 := mem_closedBall_zero_iff.1 x.2
    have hsq : ‖(x : EuclideanSpace ℝ (Fin 3))‖ ^ 2 =
        (x : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 +
          (x : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp
    refine ⟨⟨⟨(x : EuclideanSpace ℝ (Fin 3)) 0, (x : EuclideanSpace ℝ (Fin 3)) 1⟩, ?_⟩, ?_⟩
    · rw [mem_closedBall_zero_iff, ← abs_norm, ← sq_le_one_iff_abs_le_one, norm_sq_complex]
      nlinarith [norm_nonneg (x : EuclideanSpace ℝ (Fin 3))]
    · apply Subtype.ext
      ext i
      fin_cases i
      · rfl
      · rfl
      · exact hx'.symm

/-- The upper hemisphere of the unit sphere of `ℝ³`, as a map of the closed unit disc into the
closed unit ball: `w ↦ (re w, im w, √(1 - ‖w‖²))`. -/
noncomputable def hemisphereMap :
    C(closedBall (0 : ℂ) 1, closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) where
  toFun w := ⟨!₂[(w : ℂ).re, (w : ℂ).im, √(1 - ‖(w : ℂ)‖ ^ 2)], by
    have hw : ‖(w : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 w.2
    have h0 : 0 ≤ 1 - ‖(w : ℂ)‖ ^ 2 := by nlinarith [norm_nonneg (w : ℂ)]
    rw [mem_closedBall_zero_iff, ← abs_norm, ← sq_le_one_iff_abs_le_one, norm_sq_vec,
      Real.sq_sqrt h0]
    nlinarith [norm_sq_complex (w : ℂ)]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop

/-- The upper hemisphere lies on the unit sphere. -/
theorem norm_hemisphereMap (w : closedBall (0 : ℂ) 1) :
    ‖(hemisphereMap w : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
  have hw : ‖(w : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 w.2
  have h0 : 0 ≤ 1 - ‖(w : ℂ)‖ ^ 2 := by nlinarith [norm_nonneg (w : ℂ)]
  have h : ‖(hemisphereMap w : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 ^ 2 := by
    change ‖(!₂[(w : ℂ).re, (w : ℂ).im, √(1 - ‖(w : ℂ)‖ ^ 2)] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = _
    rw [norm_sq_vec, Real.sq_sqrt h0]
    nlinarith [norm_sq_complex (w : ℂ)]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 h

theorem injective_hemisphereMap : Function.Injective hemisphereMap := by
  intro z w h
  have h0 := congrArg (fun x : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
    (x : EuclideanSpace ℝ (Fin 3)) 0) h
  have h1 := congrArg (fun x : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
    (x : EuclideanSpace ℝ (Fin 3)) 1) h
  exact Subtype.ext (Complex.ext h0 h1)

/-- The upper hemisphere is an embedded disc. -/
theorem isEmbedding_hemisphereMap : IsEmbedding hemisphereMap :=
  (hemisphereMap.continuous.isClosedEmbedding injective_hemisphereMap).isEmbedding

/-- The image of the upper hemisphere map is the closed upper hemisphere of the unit sphere. -/
theorem range_hemisphereMap : Set.range hemisphereMap =
    {x : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 |
      ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1 ∧ 0 ≤ (x : EuclideanSpace ℝ (Fin 3)) 2} := by
  ext x
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨norm_hemisphereMap w, Real.sqrt_nonneg _⟩
  · rintro ⟨h1, h2⟩
    have hsq : (x : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 +
        (x : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 = 1 := by
      have h := EuclideanSpace.norm_sq_eq (x : EuclideanSpace ℝ (Fin 3))
      rw [h1, Fin.sum_univ_three] at h
      simpa using h.symm
    have hw : ‖(⟨(x : EuclideanSpace ℝ (Fin 3)) 0, (x : EuclideanSpace ℝ (Fin 3)) 1⟩ : ℂ)‖ ^ 2 =
        1 - (x : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 := by
      rw [norm_sq_complex]
      linarith
    refine ⟨⟨⟨(x : EuclideanSpace ℝ (Fin 3)) 0, (x : EuclideanSpace ℝ (Fin 3)) 1⟩, ?_⟩, ?_⟩
    · rw [mem_closedBall_zero_iff, ← abs_norm, ← sq_le_one_iff_abs_le_one, hw]
      nlinarith [sq_nonneg ((x : EuclideanSpace ℝ (Fin 3)) 2)]
    · apply Subtype.ext
      ext i
      fin_cases i
      · rfl
      · rfl
      · change √(1 - ‖(⟨(x : EuclideanSpace ℝ (Fin 3)) 0,
          (x : EuclideanSpace ℝ (Fin 3)) 1⟩ : ℂ)‖ ^ 2) = (x : EuclideanSpace ℝ (Fin 3)) 2
        rw [hw, sub_sub_cancel, Real.sqrt_sq h2]

/-- On the unit circle the upper hemisphere is the equator. -/
theorem hemisphereMap_eq_equatorMap {w : closedBall (0 : ℂ) 1} (hw : ‖(w : ℂ)‖ = 1) :
    hemisphereMap w = equatorMap w := by
  apply Subtype.ext
  change (!₂[(w : ℂ).re, (w : ℂ).im, √(1 - ‖(w : ℂ)‖ ^ 2)] : EuclideanSpace ℝ (Fin 3)) =
    !₂[(w : ℂ).re, (w : ℂ).im, 0]
  rw [hw]
  norm_num

end Manifold3.UnitBall
