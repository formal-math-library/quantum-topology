/-
Product circle bundles over surfaces, and charts of the torus.
-/
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Product circle bundles and charts of the torus

For the product `B × S¹ → B` over a space `B`, a chart of the base gives a chart of the bundle in
the form in which a Seifert fibration asks for it. The torus `S¹ × S¹` has such a chart at every
point: the circle without a point is a line, by the Cayley transform.

## Main definitions and results

* `SeifertModel.exists_chart_fst`: a chart `ψ : U ≃ₜ ℂ` of the base trivialises the product over
  `U`.
* `SeifertModel.circleChart`: the Cayley transform `u ↦ Im u / (1 + Re u)`, a homeomorphism from
  the circle without `-1` onto the line.
* `SeifertModel.exists_chart_torus`: every point of the torus has an open neighbourhood
  homeomorphic to the plane, the point going to `0`.
-/

open Set

namespace SeifertModel

/-- Over an open set `U` of the base that is homeomorphic to the plane by `ψ`, the product
`B × S¹` is `ℂ × S¹`, and the projection becomes the first coordinate. -/
theorem exists_chart_fst {B : Type*} [TopologicalSpace B] {U : Set B} (ψ : U ≃ₜ ℂ) :
    ∃ φ : (Prod.fst ⁻¹' U : Set (B × Circle)) ≃ₜ ℂ × Circle,
      ∀ x : (Prod.fst ⁻¹' U : Set (B × Circle)), ψ ⟨(x : B × Circle).1, x.2⟩ = (φ x).1 :=
  ⟨((Homeomorph.setCongr (by ext x; simp)).trans (Homeomorph.Set.prod U univ)).trans
    (ψ.prodCongr (Homeomorph.Set.univ Circle)), fun _ => rfl⟩

/-- A point of the circle other than `-1` has real part other than `-1`. -/
theorem one_add_re_ne_zero {u : Circle} (hu : u ≠ -1) : 1 + (u : ℂ).re ≠ 0 := fun h => by
  have h1 : (u : ℂ).re * (u : ℂ).re + (u : ℂ).im * (u : ℂ).im = 1 := by
    have := Circle.normSq_coe u
    rwa [Complex.normSq_apply] at this
  have hre : (u : ℂ).re = -1 := by linarith
  have him : (u : ℂ).im = 0 := by
    have : (u : ℂ).im * (u : ℂ).im = 0 := by rw [hre] at h1; linarith
    exact mul_self_eq_zero.1 this
  exact hu (Circle.ext (Complex.ext (by simp [hre]) (by simp [him])))

/-- The Cayley transform `u ↦ Im u / (1 + Re u)`, a homeomorphism from the circle without the
point `-1` onto the real line. Its inverse is `t ↦ (1 + t i) / (1 - t i)`. -/
noncomputable def circleChart : ({-1}ᶜ : Set Circle) ≃ₜ ℝ where
  toFun u := ((u : Circle) : ℂ).im / (1 + ((u : Circle) : ℂ).re)
  invFun t := ⟨Circle.ofConjDivSelf (1 - t * Complex.I) fun h => by
      simpa using congrArg Complex.re h, fun h => by
      have h1 : (starRingEnd ℂ) (1 - (t : ℂ) * Complex.I) / (1 - t * Complex.I) = -1 :=
        congrArg (fun z : Circle => (z : ℂ)) (h : Circle.ofConjDivSelf _ _ = -1)
      rw [div_eq_iff fun h => by simpa using congrArg Complex.re h] at h1
      have h2 := congrArg Complex.re h1
      simp at h2
      linarith⟩
  left_inv u := by
    have hu := one_add_re_ne_zero (u.2 : (u : Circle) ≠ -1)
    have h1 : ((u : Circle) : ℂ).re * ((u : Circle) : ℂ).re +
        ((u : Circle) : ℂ).im * ((u : Circle) : ℂ).im = 1 := by
      have := Circle.normSq_coe (u : Circle)
      rwa [Complex.normSq_apply] at this
    refine Subtype.ext (Circle.ext ?_)
    show (starRingEnd ℂ) (1 - ((((u : Circle) : ℂ).im / (1 + ((u : Circle) : ℂ).re) : ℝ) : ℂ) *
      Complex.I) / (1 - ((((u : Circle) : ℂ).im / (1 + ((u : Circle) : ℂ).re) : ℝ) : ℂ) *
      Complex.I) = ((u : Circle) : ℂ)
    generalize ht : ((u : Circle) : ℂ).im / (1 + ((u : Circle) : ℂ).re) = t
    rw [div_eq_iff hu] at ht
    rw [ht] at h1
    have h3 : t * t * (1 + ((u : Circle) : ℂ).re) = 1 - ((u : Circle) : ℂ).re :=
      mul_right_cancel₀ hu (by linear_combination h1)
    rw [div_eq_iff fun h => by simpa using congrArg Complex.re h]
    apply Complex.ext
    · simp
      rw [ht]
      linear_combination -h3
    · simp
      rw [ht]
      ring
  right_inv t := by
    show ((starRingEnd ℂ) (1 - (t : ℂ) * Complex.I) / (1 - t * Complex.I)).im /
      (1 + ((starRingEnd ℂ) (1 - (t : ℂ) * Complex.I) / (1 - t * Complex.I)).re) = t
    have ht : 1 + t * t ≠ 0 := by nlinarith [mul_self_nonneg t]
    have h2 : 1 + ((1 + t * t)⁻¹ + -(t * t) / (1 + t * t)) = 2 / (1 + t * t) := by
      field_simp
      ring
    simp [Complex.div_re, Complex.div_im, Complex.normSq_apply]
    rw [h2]
    field_simp
    ring
  continuous_toFun := by
    refine Continuous.div ?_ ?_ fun u => one_add_re_ne_zero u.2
    · exact Complex.continuous_im.comp (continuous_subtype_val.comp continuous_subtype_val)
    · exact continuous_const.add
        (Complex.continuous_re.comp (continuous_subtype_val.comp continuous_subtype_val))
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    refine Continuous.div (by fun_prop) (by fun_prop) fun t h => ?_
    simpa using congrArg Complex.re h

/-- The Cayley transform sends `1` to `0`. -/
theorem circleChart_one (h : (1 : Circle) ∈ ({-1}ᶜ : Set Circle)) : circleChart ⟨1, h⟩ = 0 := by
  show ((1 : Circle) : ℂ).im / (1 + ((1 : Circle) : ℂ).re) = 0
  simp

/-- The chart of the circle centred at `a`: the Cayley transform of `u / a`, a homeomorphism from
the circle without `-a` onto the line that sends `a` to `0`. -/
noncomputable def circleChartAt (a : Circle) : ({-a}ᶜ : Set Circle) ≃ₜ ℝ :=
  ((Homeomorph.mulRight a⁻¹).subtype fun u => by
    show u ≠ -a ↔ u * a⁻¹ ≠ -1
    rw [Ne, Ne, mul_inv_eq_iff_eq_mul, neg_one_mul]).trans circleChart

/-- The chart of the circle centred at `a` sends `a` to `0`. -/
theorem circleChartAt_self (a : Circle) (h : a ∈ ({-a}ᶜ : Set Circle)) :
    circleChartAt a ⟨a, h⟩ = 0 := by
  show ((a * a⁻¹ : Circle) : ℂ).im / (1 + ((a * a⁻¹ : Circle) : ℂ).re) = 0
  rw [mul_inv_cancel]
  simp

/-- Every point of the torus `S¹ × S¹` has an open neighbourhood homeomorphic to the plane, the
point going to `0`. -/
theorem exists_chart_torus (a : Circle × Circle) :
    ∃ U : Set (Circle × Circle), IsOpen U ∧ ∃ ha : a ∈ U, ∃ ψ : U ≃ₜ ℂ, ψ ⟨a, ha⟩ = 0 := by
  have h1 : a.1 ∈ ({-a.1}ᶜ : Set Circle) := fun h => Circle.neg_ne_self a.1 h.symm
  have h2 : a.2 ∈ ({-a.2}ᶜ : Set Circle) := fun h => Circle.neg_ne_self a.2 h.symm
  refine ⟨({-a.1}ᶜ : Set Circle) ×ˢ ({-a.2}ᶜ : Set Circle),
    isOpen_compl_singleton.prod isOpen_compl_singleton, ⟨h1, h2⟩,
    ((Homeomorph.Set.prod _ _).trans ((circleChartAt a.1).prodCongr (circleChartAt a.2))).trans
      Complex.equivRealProdCLM.symm.toHomeomorph, ?_⟩
  show Complex.equivRealProdCLM.symm (circleChartAt a.1 ⟨a.1, h1⟩, circleChartAt a.2 ⟨a.2, h2⟩) = 0
  rw [circleChartAt_self, circleChartAt_self]
  exact map_zero _

end SeifertModel
