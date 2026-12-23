/-
Heegaard splittings of the three-sphere of every genus.
-/
import Canon.Lemmas.Manifold3.Heegaard
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Convex.GaugeRescale

/-!
# Heegaard splittings of the three-sphere of every genus

The three-sphere has a Heegaard splitting of every genus `g`.

For `g ≥ 1` the splitting is built on the boundary of the convex body `N × [0, 1] × [0, 1]` in
`ℂ × ℝ × ℝ`, where `N` is a triangle in the plane whose boundary is cut into `2 g + 2` arcs,
alternately of a first and of a second kind. The first piece consists of the boundary points
whose second coordinate is `0` or `1` or whose first coordinate is on an arc of the first kind;
it is the product of an interval with two copies of the triangle joined by `g + 1` bands, a disc
with `g` holes. The second piece is obtained from the first by a symmetry of the convex body.

The disc with holes which arises is a trapezoid without `g` open squares. It is carried onto the
round model `Manifold3.discWithHoles g` by a homeomorphism of the plane composed of radial
interpolations between nested convex sets.

## Main results

* `NestedConvex.interpHomeomorph`: the radial interpolation between two nested pairs of convex
  sets, a homeomorphism of the ambient normed space.
* `Manifold3.SphereSplitting.exists_homeomorph_polyDisc`: the polygonal disc with holes is carried
  onto the round disc with holes by a homeomorphism of the plane.
* `Manifold3.exists_isHeegaardSplitting_sphere`: the unit sphere of `EuclideanSpace ℝ (Fin 4)`
  has a Heegaard splitting of every genus.
* `Manifold3.exists_handlebody_union_sphere`: the three-sphere is the union of two handlebodies
  of genus `g` which meet in a copy of their boundary surface.
-/

section RadialInterpolation

/-!
## Radial interpolation between nested convex sets

Let `X` and `X'` be convex neighbourhoods of the origin whose closures lie in the interiors of
bounded convex sets `Y` and `Y'`. The radial interpolation maps every ray from the origin to
itself: by the gauge rescaling from `X` to `X'` inside `X`, by the gauge rescaling from `Y` to
`Y'` outside `Y`, and linearly in between. It is a homeomorphism of the ambient space that carries
`X` to `X'` and `Y` to `Y'`. With `Y = Y'` it is the identity outside `Y`, and with `X = X'` it is
the identity on `X`.
-/

open Set Metric Bornology Filter
open scoped Topology

namespace NestedConvex

/-- The scalar of the radial interpolation as a function of the gauges `ξ`, `η` of a point with
respect to the first pair of sets and `ξ'`, `η'` with respect to the second pair. -/
noncomputable def coef (ξ η ξ' η' : ℝ) : ℝ :=
  min ξ 1 * max ξ 1 * (1 - min η 1) / (max ξ 1 - min η 1) / ξ' +
    max η 1 * min η 1 * (max ξ 1 - 1) / (max ξ 1 - min η 1) / η'

/-- Inside the inner set the scalar is that of the gauge rescaling of the inner sets. -/
theorem coef_of_le {ξ η ξ' η' : ℝ} (h : η < ξ) (h1 : ξ ≤ 1) : coef ξ η ξ' η' = ξ / ξ' := by
  have h2 : η < 1 := lt_of_lt_of_le h h1
  have h3 : (1 : ℝ) - η ≠ 0 := by linarith
  rw [coef, min_eq_left h1, max_eq_right h1, min_eq_left h2.le, sub_self, mul_zero, zero_div,
    zero_div, add_zero, mul_one, mul_div_assoc, div_self h3, mul_one]

/-- Outside the outer set the scalar is that of the gauge rescaling of the outer sets. -/
theorem coef_of_ge {ξ η ξ' η' : ℝ} (h : η < ξ) (h1 : 1 ≤ η) : coef ξ η ξ' η' = η / η' := by
  have h2 : 1 < ξ := lt_of_le_of_lt h1 h
  have h3 : ξ - 1 ≠ 0 := by linarith
  rw [coef, min_eq_right h2.le, max_eq_left h2.le, min_eq_right h1, max_eq_left h1, sub_self,
    mul_zero, zero_div, zero_div, zero_add, mul_one, mul_div_assoc, div_self h3, mul_one]

/-- Between the two sets the scalar interpolates linearly. -/
theorem coef_of_le_of_le {ξ η ξ' η' : ℝ} (h1 : 1 ≤ ξ) (h2 : η ≤ 1) :
    coef ξ η ξ' η' = ξ * (1 - η) / (ξ - η) / ξ' + η * (ξ - 1) / (ξ - η) / η' := by
  rw [coef, min_eq_right h1, max_eq_left h1, min_eq_left h2, max_eq_right h2, one_mul, one_mul]

/-- The scalar is positive. -/
theorem coef_pos {ξ η ξ' η' : ℝ} (hη : 0 < η) (h : η < ξ) (hη' : 0 < η') (h' : η' < ξ') :
    0 < coef ξ η ξ' η' := by
  have hξ : 0 < ξ := hη.trans h
  have hξ' : 0 < ξ' := hη'.trans h'
  rcases le_total ξ 1 with h1 | h1
  · rw [coef_of_le h h1]
    positivity
  · rcases le_total η 1 with h2 | h2
    · rw [coef_of_le_of_le h1 h2]
      have h3 : 0 < ξ - η := by linarith
      have h4 : 0 ≤ ξ * (1 - η) / (ξ - η) / ξ' :=
        div_nonneg (div_nonneg (mul_nonneg hξ.le (by linarith)) h3.le) hξ'.le
      have h5 : 0 ≤ η * (ξ - 1) / (ξ - η) / η' :=
        div_nonneg (div_nonneg (mul_nonneg hη.le (by linarith)) h3.le) hη'.le
      rcases eq_or_lt_of_le h2 with h6 | h6
      · rw [h6, sub_self, mul_zero, zero_div, zero_div, zero_add, one_mul,
          div_self (by linarith : ξ - 1 ≠ 0)]
        positivity
      · have : 0 < ξ * (1 - η) / (ξ - η) / ξ' :=
          div_pos (div_pos (mul_pos hξ (by linarith)) h3) hξ'
        linarith
    · rw [coef_of_ge h h2]
      positivity

/-- The scalar of the interpolation with the two pairs exchanged, at the image point, is the
inverse of the scalar. -/
theorem coef_mul_coef {ξ η ξ' η' : ℝ} (hη : 0 < η) (h : η < ξ) (hη' : 0 < η') (h' : η' < ξ') :
    coef (coef ξ η ξ' η' * ξ') (coef ξ η ξ' η' * η') (coef ξ η ξ' η' * ξ) (coef ξ η ξ' η' * η) *
      coef ξ η ξ' η' = 1 := by
  have hξ : 0 < ξ := hη.trans h
  have hξ' : 0 < ξ' := hη'.trans h'
  have hμ := coef_pos hη h hη' h'
  set μ := coef ξ η ξ' η' with hμdef
  have hlt : μ * η' < μ * ξ' := mul_lt_mul_of_pos_left h' hμ
  rcases le_total ξ 1 with h1 | h1
  · have e : μ = ξ / ξ' := coef_of_le h h1
    have e1 : μ * ξ' = ξ := by rw [e]; field_simp
    rw [coef_of_le hlt (by rw [e1]; exact h1), e1]
    field_simp
  · rcases le_total η 1 with h2 | h2
    · have e : μ = ξ * (1 - η) / (ξ - η) / ξ' + η * (ξ - 1) / (ξ - η) / η' :=
        coef_of_le_of_le h1 h2
      have h3 : 0 < ξ - η := by linarith
      have h4 : 0 < ξ' - η' := by linarith
      set s := ξ * (1 - η) / (ξ - η) with hs
      have hs' : η * (ξ - 1) / (ξ - η) = 1 - s := by
        rw [hs]; field_simp; ring
      rw [hs'] at e
      have hs0 : 0 ≤ s := div_nonneg (mul_nonneg hξ.le (by linarith)) h3.le
      have hs1 : s ≤ 1 := by
        have : 0 ≤ η * (ξ - 1) / (ξ - η) := div_nonneg (mul_nonneg hη.le (by linarith)) h3.le
        linarith
      have ea : μ * ξ' = s + (1 - s) * ξ' / η' := by rw [e]; field_simp
      have eb : μ * η' = s * η' / ξ' + (1 - s) := by rw [e]; field_simp
      have ha1 : 1 ≤ μ * ξ' := by
        rw [ea]
        have : 1 ≤ ξ' / η' := by rw [one_le_div hη']; exact h'.le
        have : (1 - s) * 1 ≤ (1 - s) * (ξ' / η') := mul_le_mul_of_nonneg_left this (by linarith)
        rw [mul_div_assoc]
        linarith
      have hb1 : μ * η' ≤ 1 := by
        rw [eb]
        have : η' / ξ' ≤ 1 := by rw [div_le_one hξ']; exact h'.le
        have : s * (η' / ξ') ≤ s * 1 := mul_le_mul_of_nonneg_left this hs0
        rw [mul_div_assoc]
        linarith
      rw [coef_of_le_of_le ha1 hb1]
      have hab : μ * ξ' - μ * η' = μ * (ξ' - η') := by ring
      have e2 : μ * ξ' * (1 - μ * η') / (μ * ξ' - μ * η') = s := by
        rw [hab, eb]
        field_simp
        ring
      have e3 : μ * η' * (μ * ξ' - 1) / (μ * ξ' - μ * η') = 1 - s := by
        rw [hab, ea]
        field_simp
        ring
      rw [e2, e3]
      have e4 : s / ξ + (1 - s) / η = 1 := by
        rw [hs]; field_simp; ring
      calc (s / (μ * ξ) + (1 - s) / (μ * η)) * μ = s / ξ + (1 - s) / η := by
            field_simp
        _ = 1 := e4
    · have e : μ = η / η' := coef_of_ge h h2
      have e1 : μ * η' = η := by rw [e]; field_simp
      rw [coef_of_ge hlt (by rw [e1]; exact h2), e1]
      field_simp

end NestedConvex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A nested pair of convex sets about the origin: a convex neighbourhood `X` of the origin whose
closure lies in the interior of a bounded convex set `Y`. -/
structure NestedConvex (X Y : Set E) : Prop where
  /-- The inner set is convex. -/
  convex_inner : Convex ℝ X
  /-- The inner set is a neighbourhood of the origin. -/
  nhds_inner : X ∈ 𝓝 0
  /-- The outer set is convex. -/
  convex_outer : Convex ℝ Y
  /-- The outer set is bounded. -/
  isBounded_outer : IsBounded Y
  /-- The closure of the inner set lies in the interior of the outer set. -/
  closure_subset : closure X ⊆ interior Y

namespace NestedConvex

variable {X Y X' Y' : Set E}

/-- The inner set lies in the outer set. -/
theorem subset (h : NestedConvex X Y) : X ⊆ Y :=
  subset_closure.trans (h.closure_subset.trans interior_subset)

/-- The outer set is a neighbourhood of the origin. -/
theorem nhds_outer (h : NestedConvex X Y) : Y ∈ 𝓝 0 :=
  mem_of_superset h.nhds_inner h.subset

/-- The outer set is von Neumann bounded. -/
theorem isVonNBounded_outer (h : NestedConvex X Y) : IsVonNBounded ℝ Y :=
  NormedSpace.isVonNBounded_of_isBounded _ h.isBounded_outer

/-- The inner set is von Neumann bounded. -/
theorem isVonNBounded_inner (h : NestedConvex X Y) : IsVonNBounded ℝ X :=
  NormedSpace.isVonNBounded_of_isBounded _ (h.isBounded_outer.subset h.subset)

/-- The gauge of the outer set is positive away from the origin. -/
theorem gauge_outer_pos (h : NestedConvex X Y) {x : E} (hx : x ≠ 0) : 0 < gauge Y x :=
  (gauge_pos (absorbent_nhds_zero h.nhds_outer) h.isVonNBounded_outer).2 hx

/-- The gauge of the inner set is positive away from the origin. -/
theorem gauge_inner_pos (h : NestedConvex X Y) {x : E} (hx : x ≠ 0) : 0 < gauge X x :=
  (gauge_pos (absorbent_nhds_zero h.nhds_inner) h.isVonNBounded_inner).2 hx

/-- Away from the origin the gauge of the outer set is strictly smaller than that of the inner
set. -/
theorem gauge_lt (h : NestedConvex X Y) {x : E} (hx : x ≠ 0) : gauge Y x < gauge X x := by
  have hξ := h.gauge_inner_pos hx
  have h1 : gauge X ((gauge X x)⁻¹ • x) ≤ 1 := by
    rw [gauge_smul_of_nonneg (inv_nonneg.2 hξ.le), smul_eq_mul, inv_mul_cancel₀ hξ.ne']
  have h2 : (gauge X x)⁻¹ • x ∈ interior Y :=
    h.closure_subset ((gauge_le_one_iff_mem_closure h.convex_inner h.nhds_inner).1 h1)
  have h3 := (gauge_lt_one_iff_mem_interior h.convex_outer h.nhds_outer).2 h2
  rw [gauge_smul_of_nonneg (inv_nonneg.2 hξ.le), smul_eq_mul, inv_mul_lt_iff₀ hξ, mul_one] at h3
  exact h3

/-- The radial interpolation between two nested pairs `(X, Y)` and `(X', Y')`: every ray from
the origin is mapped to itself, by the gauge rescaling from `X` to `X'` inside `X`, by the gauge
rescaling from `Y` to `Y'` outside `Y`, and linearly in between. -/
noncomputable def interp (X Y X' Y' : Set E) (x : E) : E :=
  coef (gauge X x) (gauge Y x) (gauge X' x) (gauge Y' x) • x

/-- The radial interpolation fixes the origin. -/
theorem interp_zero : interp X Y X' Y' 0 = 0 := smul_zero _

/-- On the closure of the inner set the radial interpolation is the gauge rescaling of the inner
sets. -/
theorem interp_of_gauge_le (h : NestedConvex X Y) {x : E} (hx : gauge X x ≤ 1) :
    interp X Y X' Y' x = gaugeRescale X X' x := by
  rcases eq_or_ne x 0 with rfl | h0
  · rw [interp_zero, gaugeRescale_zero]
  · rw [interp, coef_of_le (h.gauge_lt h0) hx, gaugeRescale]

/-- Off the interior of the outer set the radial interpolation is the gauge rescaling of the
outer sets. -/
theorem interp_of_le_gauge (h : NestedConvex X Y) {x : E} (hx : 1 ≤ gauge Y x) :
    interp X Y X' Y' x = gaugeRescale Y Y' x := by
  rcases eq_or_ne x 0 with rfl | h0
  · rw [interp_zero, gaugeRescale_zero]
  · rw [interp, coef_of_ge (h.gauge_lt h0) hx, gaugeRescale]

/-- The radial interpolation with the two pairs exchanged is a left inverse. -/
theorem interp_interp (h : NestedConvex X Y) (h' : NestedConvex X' Y') (x : E) :
    interp X' Y' X Y (interp X Y X' Y' x) = x := by
  rcases eq_or_ne x 0 with rfl | h0
  · rw [interp_zero, interp_zero]
  · have hp := coef_pos (h.gauge_outer_pos h0) (h.gauge_lt h0) (h'.gauge_outer_pos h0)
      (h'.gauge_lt h0)
    have hm := coef_mul_coef (h.gauge_outer_pos h0) (h.gauge_lt h0) (h'.gauge_outer_pos h0)
      (h'.gauge_lt h0)
    rw [interp, interp, gauge_smul_of_nonneg hp.le, gauge_smul_of_nonneg hp.le,
      gauge_smul_of_nonneg hp.le, gauge_smul_of_nonneg hp.le, smul_smul]
    simp only [smul_eq_mul]
    rw [hm, one_smul]

/-- The radial interpolation is continuous. -/
theorem continuous_interp (h : NestedConvex X Y) (h' : NestedConvex X' Y') :
    Continuous (interp X Y X' Y') := by
  have cX : Continuous (gauge X) := continuous_gauge h.convex_inner h.nhds_inner
  have cY : Continuous (gauge Y) := continuous_gauge h.convex_outer h.nhds_outer
  have cX' : Continuous (gauge X') := continuous_gauge h'.convex_inner h'.nhds_inner
  have cY' : Continuous (gauge Y') := continuous_gauge h'.convex_outer h'.nhds_outer
  refine continuous_iff_continuousAt.2 fun x => ?_
  rcases eq_or_ne x 0 with rfl | h0
  · have hev : interp X Y X' Y' =ᶠ[𝓝 0] gaugeRescale X X' := by
      have : interior X ∈ 𝓝 (0 : E) := interior_mem_nhds.2 h.nhds_inner
      filter_upwards [this] with y hy
      exact interp_of_gauge_le h
        ((gauge_lt_one_iff_mem_interior h.convex_inner h.nhds_inner).2 hy).le
    exact (continuous_gaugeRescale h.convex_inner h.nhds_inner h'.convex_inner h'.nhds_inner
      h'.isVonNBounded_inner).continuousAt.congr hev.symm
  · have hd : max (gauge X x) 1 - min (gauge Y x) 1 ≠ 0 := by
      have := h.gauge_lt h0
      rcases le_total (gauge X x) 1 with h1 | h1
      · rw [max_eq_right h1, min_eq_left (this.le.trans h1)]
        linarith
      · have := min_le_left (gauge Y x) 1
        rw [max_eq_left h1]
        linarith
    have hX' := (h'.gauge_inner_pos h0).ne'
    have hY' := (h'.gauge_outer_pos h0).ne'
    unfold interp coef
    refine ContinuousAt.smul (ContinuousAt.add (ContinuousAt.div (ContinuousAt.div ?_ ?_ hd)
      cX'.continuousAt hX') (ContinuousAt.div (ContinuousAt.div ?_ ?_ hd)
      cY'.continuousAt hY')) continuousAt_id
    all_goals fun_prop

/-- The radial interpolation carries the interior of the first inner set into the interior of the
second. -/
theorem interp_mem_interior_inner (h : NestedConvex X Y) (h' : NestedConvex X' Y') {x : E}
    (hx : x ∈ interior X) : interp X Y X' Y' x ∈ interior X' := by
  have h1 := (gauge_lt_one_iff_mem_interior h.convex_inner h.nhds_inner).2 hx
  rw [interp_of_gauge_le h h1.le, ← gauge_lt_one_iff_mem_interior h'.convex_inner h'.nhds_inner,
    gauge_gaugeRescale _ (absorbent_nhds_zero h'.nhds_inner) h'.isVonNBounded_inner]
  exact h1

/-- The radial interpolation carries the closure of the first inner set into the closure of the
second. -/
theorem interp_mem_closure_inner (h : NestedConvex X Y) (h' : NestedConvex X' Y') {x : E}
    (hx : x ∈ closure X) : interp X Y X' Y' x ∈ closure X' := by
  have h1 := (gauge_le_one_iff_mem_closure h.convex_inner h.nhds_inner).2 hx
  rw [interp_of_gauge_le h h1, ← gauge_le_one_iff_mem_closure h'.convex_inner h'.nhds_inner,
    gauge_gaugeRescale _ (absorbent_nhds_zero h'.nhds_inner) h'.isVonNBounded_inner]
  exact h1

/-- The radial interpolation carries the complement of the interior of the first outer set into
the complement of the interior of the second. -/
theorem interp_notMem_interior_outer (h : NestedConvex X Y) (h' : NestedConvex X' Y') {x : E}
    (hx : x ∉ interior Y) : interp X Y X' Y' x ∉ interior Y' := by
  rw [← gauge_lt_one_iff_mem_interior h.convex_outer h.nhds_outer, not_lt] at hx
  rw [interp_of_le_gauge h hx, ← gauge_lt_one_iff_mem_interior h'.convex_outer h'.nhds_outer,
    gauge_gaugeRescale _ (absorbent_nhds_zero h'.nhds_outer) h'.isVonNBounded_outer, not_lt]
  exact hx

/-- The radial interpolation carries the complement of the closure of the first outer set into
the complement of the closure of the second. -/
theorem interp_notMem_closure_outer (h : NestedConvex X Y) (h' : NestedConvex X' Y') {x : E}
    (hx : x ∉ closure Y) : interp X Y X' Y' x ∉ closure Y' := by
  rw [← gauge_le_one_iff_mem_closure h.convex_outer h.nhds_outer, not_le] at hx
  rw [interp_of_le_gauge h hx.le, ← gauge_le_one_iff_mem_closure h'.convex_outer h'.nhds_outer,
    gauge_gaugeRescale _ (absorbent_nhds_zero h'.nhds_outer) h'.isVonNBounded_outer, not_le]
  exact hx

/-- The radial interpolation between two nested pairs as a homeomorphism of the ambient space. -/
noncomputable def interpHomeomorph (X Y X' Y' : Set E) (h : NestedConvex X Y)
    (h' : NestedConvex X' Y') : E ≃ₜ E where
  toFun := interp X Y X' Y'
  invFun := interp X' Y' X Y
  left_inv := interp_interp h h'
  right_inv := interp_interp h' h
  continuous_toFun := continuous_interp h h'
  continuous_invFun := continuous_interp h' h

/-- Two inner sets of the same outer set are exchanged by a homeomorphism of the ambient space
which is the identity off the interior of the outer set: it carries the interior and the closure
of the first inner set onto those of the second, and preserves the closure of the outer set. -/
theorem exists_homeomorph_inner {K K' C : Set E} (h : NestedConvex K C)
    (h' : NestedConvex K' C) :
    ∃ Φ : E ≃ₜ E, (∀ x, x ∉ interior C → Φ x = x) ∧ (∀ x, Φ x ∈ interior K' ↔ x ∈ interior K) ∧
      (∀ x, Φ x ∈ closure K' ↔ x ∈ closure K) ∧ ∀ x, Φ x ∈ closure C ↔ x ∈ closure C := by
  refine ⟨interpHomeomorph K C K' C h h', fun x hx => ?_, fun x => ⟨fun hx => ?_, fun hx => ?_⟩,
    fun x => ⟨fun hx => ?_, fun hx => ?_⟩, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · rw [← gauge_lt_one_iff_mem_interior h.convex_outer h.nhds_outer, not_lt] at hx
    exact (interp_of_le_gauge h hx).trans
      (gaugeRescale_self_apply (absorbent_nhds_zero h.nhds_outer) h.isVonNBounded_outer x)
  · have := interp_mem_interior_inner h' h hx
    rwa [show interp K' C K C (interpHomeomorph K C K' C h h' x) = x from
      interp_interp h h' x] at this
  · exact interp_mem_interior_inner h h' hx
  · have := interp_mem_closure_inner h' h hx
    rwa [show interp K' C K C (interpHomeomorph K C K' C h h' x) = x from
      interp_interp h h' x] at this
  · exact interp_mem_closure_inner h h' hx
  · by_contra hx'
    exact interp_notMem_closure_outer h h' hx' hx
  · by_contra hx'
    have := interp_notMem_closure_outer h' h hx'
    rw [show interp K' C K C (interpHomeomorph K C K' C h h' x) = x from
      interp_interp h h' x] at this
    exact this hx

/-- Two outer sets of the same inner set are exchanged by a homeomorphism of the ambient space
which is the identity on the closure of the inner set: it carries the closure and the interior of
the first outer set onto those of the second, and preserves the closure of the inner set. -/
theorem exists_homeomorph_outer {A B B' : Set E} (h : NestedConvex A B)
    (h' : NestedConvex A B') :
    ∃ Φ : E ≃ₜ E, (∀ x ∈ closure A, Φ x = x) ∧ (∀ x, Φ x ∈ closure B' ↔ x ∈ closure B) ∧
      (∀ x, Φ x ∈ interior B' ↔ x ∈ interior B) ∧ ∀ x, Φ x ∈ closure A ↔ x ∈ closure A := by
  refine ⟨interpHomeomorph A B A B' h h', fun x hx => ?_, fun x => ⟨fun hx => ?_, fun hx => ?_⟩,
    fun x => ⟨fun hx => ?_, fun hx => ?_⟩, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · rw [← gauge_le_one_iff_mem_closure h.convex_inner h.nhds_inner] at hx
    exact (interp_of_gauge_le h hx).trans
      (gaugeRescale_self_apply (absorbent_nhds_zero h.nhds_inner) h.isVonNBounded_inner x)
  · by_contra hx'
    exact interp_notMem_closure_outer h h' hx' hx
  · by_contra hx'
    have := interp_notMem_closure_outer h' h hx'
    rw [show interp A B' A B (interpHomeomorph A B A B' h h' x) = x from
      interp_interp h h' x] at this
    exact this hx
  · by_contra hx'
    exact interp_notMem_interior_outer h h' hx' hx
  · by_contra hx'
    have := interp_notMem_interior_outer h' h hx'
    rw [show interp A B' A B (interpHomeomorph A B A B' h h' x) = x from
      interp_interp h h' x] at this
    exact this hx
  · have := interp_mem_closure_inner h' h hx
    rwa [show interp A B' A B (interpHomeomorph A B A B' h h' x) = x from
      interp_interp h h' x] at this
  · exact interp_mem_closure_inner h h' hx

end NestedConvex

end RadialInterpolation

section Rounding

/-!
## Rounding a polygonal disc with holes

The polygonal disc with `g` holes is a trapezoid without the open squares of side `1 / 2` about
the points `0, …, g - 1`. A homeomorphism of the plane carries it onto the round disc with holes
`Manifold3.discWithHoles g`: each square hole is rounded inside the disc of radius `2 / 5` about
its centre, and the trapezoid is rounded outside a rectangle that contains these discs.
-/

open Set Metric Bornology Filter
open scoped Topology

namespace Manifold3

namespace SphereSplitting

/-- A linear functional on the plane in real coordinates. -/
theorem isLinearMap_re_im (a b : ℝ) : IsLinearMap ℝ fun w : ℂ => a * w.re + b * w.im :=
  ⟨fun x y => by simp only [Complex.add_re, Complex.add_im]; ring,
    fun t x => by simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul]; ring⟩

/-- The closed square of side `1 / 2` about the origin. -/
def square : Set ℂ := {w | |w.re| ≤ 1 / 4 ∧ |w.im| ≤ 1 / 4}

/-- The square as a product of two intervals. -/
theorem square_eq : square = Icc (-(1 / 4) : ℝ) (1 / 4) ×ℂ Icc (-(1 / 4) : ℝ) (1 / 4) := by
  ext w
  simp only [square, mem_ofPred_eq, Complex.mem_reProdIm, mem_Icc, abs_le]

/-- The square is convex. -/
theorem convex_square : Convex ℝ square := by
  rw [square_eq]
  exact ((convex_Icc _ _).is_linear_preimage ⟨Complex.add_re, Complex.smul_re⟩).inter
    ((convex_Icc _ _).is_linear_preimage ⟨Complex.add_im, Complex.smul_im⟩)

/-- The square is closed. -/
theorem isClosed_square : IsClosed square := by
  rw [square_eq]
  exact isClosed_Icc.reProdIm isClosed_Icc

/-- The interior of the square is the open square. -/
theorem interior_square : interior square = {w | |w.re| < 1 / 4 ∧ |w.im| < 1 / 4} := by
  rw [square_eq, Complex.interior_reProdIm, interior_Icc]
  ext w
  simp only [mem_ofPred_eq, Complex.mem_reProdIm, mem_Ioo, abs_lt]

/-- The square is a neighbourhood of the origin. -/
theorem square_mem_nhds : square ∈ 𝓝 (0 : ℂ) := by
  refine mem_of_superset (ball_mem_nhds 0 (show (0 : ℝ) < 1 / 4 by norm_num)) fun w hw => ?_
  rw [mem_ball_zero_iff] at hw
  exact ⟨(Complex.abs_re_le_norm w).trans hw.le, (Complex.abs_im_le_norm w).trans hw.le⟩

/-- The square lies in the open disc of radius `2 / 5`. -/
theorem norm_lt_of_mem_square {w : ℂ} (hw : w ∈ square) : ‖w‖ < 2 / 5 := by
  obtain ⟨h1, h2⟩ := hw
  have h3 : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have h4 : w.re ^ 2 ≤ (1 / 4) ^ 2 := sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
  have h5 : w.im ^ 2 ≤ (1 / 4) ^ 2 := sq_le_sq' (abs_le.1 h2).1 (abs_le.1 h2).2
  refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
  rw [h3]
  norm_num at h4 h5 ⊢
  linarith

/-- The square is nested in the closed disc of radius `2 / 5`. -/
theorem nestedConvex_square : NestedConvex square (closedBall (0 : ℂ) (2 / 5)) where
  convex_inner := convex_square
  nhds_inner := square_mem_nhds
  convex_outer := convex_closedBall 0 _
  isBounded_outer := isBounded_closedBall
  closure_subset := by
    rw [isClosed_square.closure_eq, interior_closedBall _ (by norm_num)]
    exact fun w hw => mem_ball_zero_iff.2 (norm_lt_of_mem_square hw)

/-- The closed disc of radius `1 / 4` is nested in the closed disc of radius `2 / 5`. -/
theorem nestedConvex_closedBall :
    NestedConvex (closedBall (0 : ℂ) (1 / 4)) (closedBall (0 : ℂ) (2 / 5)) where
  convex_inner := convex_closedBall 0 _
  nhds_inner := closedBall_mem_nhds 0 (by norm_num)
  convex_outer := convex_closedBall 0 _
  isBounded_outer := isBounded_closedBall
  closure_subset := by
    rw [isClosed_closedBall.closure_eq, interior_closedBall _ (by norm_num)]
    exact closedBall_subset_ball (by norm_num)

/-- Rounding a square hole: a homeomorphism of the plane which is the identity off the open disc
of radius `2 / 5` about `c` and carries the open square of side `1 / 2` about `c` onto the open
disc of radius `1 / 4` about `c`. -/
theorem exists_homeomorph_square (c : ℂ) :
    ∃ Φ : ℂ ≃ₜ ℂ, (∀ w, 2 / 5 ≤ ‖w - c‖ → Φ w = w) ∧
      (∀ w, ‖Φ w - c‖ < 1 / 4 ↔ |(w - c).re| < 1 / 4 ∧ |(w - c).im| < 1 / 4) ∧
      ∀ w, ‖Φ w - c‖ ≤ 2 / 5 ↔ ‖w - c‖ ≤ 2 / 5 := by
  obtain ⟨Φ₀, h1, h2, -, h4⟩ :=
    NestedConvex.exists_homeomorph_inner nestedConvex_square nestedConvex_closedBall
  rw [interior_closedBall _ (by norm_num)] at h1 h2
  rw [interior_square] at h2
  rw [isClosed_closedBall.closure_eq] at h4
  refine ⟨(Homeomorph.addRight (-c)).trans (Φ₀.trans (Homeomorph.addRight c)), fun w hw => ?_,
    fun w => ?_, fun w => ?_⟩
  · have : Φ₀ (w - c) = w - c := h1 _ (by rw [mem_ball_zero_iff, not_lt]; exact hw)
    simp only [Homeomorph.trans_apply, Homeomorph.coe_addRight, ← sub_eq_add_neg, this,
      sub_add_cancel]
  · have := h2 (w - c)
    rw [mem_ball_zero_iff, mem_ofPred_eq] at this
    simpa only [Homeomorph.trans_apply, Homeomorph.coe_addRight, ← sub_eq_add_neg,
      add_sub_cancel_right] using this
  · have := h4 (w - c)
    rw [mem_closedBall_zero_iff, mem_closedBall_zero_iff] at this
    simpa only [Homeomorph.trans_apply, Homeomorph.coe_addRight, ← sub_eq_add_neg,
      add_sub_cancel_right] using this

/-- Two distinct integer points are far from a common point: if `v` is within `2 / 5` of `j`, it
is at least `2 / 5` away from `k ≠ j`. -/
theorem le_norm_sub_natCast_of_ne {j k : ℕ} (h : j ≠ k) {v : ℂ} (hv : ‖v - j‖ ≤ 2 / 5) :
    3 / 5 ≤ ‖v - k‖ := by
  have h1 := HandlebodyBoundary.one_le_norm_natCast_sub h
  have h2 : ‖(j : ℂ) - k‖ ≤ ‖v - k‖ + ‖v - j‖ := by
    have := norm_sub_le (v - k) (v - j)
    rwa [show v - k - (v - j) = (j : ℂ) - k by ring] at this
  linarith

/-- Rounding the first `n` square holes: a homeomorphism of the plane which is the identity away
from the discs of radius `2 / 5` about `0, …, n - 1`, preserves each of these discs, and carries
the open square of side `1 / 2` about each of these points onto the open disc of radius
`1 / 4`. -/
theorem exists_homeomorph_squares (n : ℕ) :
    ∃ Ψ : ℂ ≃ₜ ℂ, (∀ w : ℂ, (∀ j : ℕ, j < n → 2 / 5 ≤ ‖w - j‖) → Ψ w = w) ∧
      ∀ j : ℕ, j < n → ∀ w : ℂ, ‖w - j‖ ≤ 2 / 5 → ‖Ψ w - j‖ ≤ 2 / 5 ∧
        (‖Ψ w - j‖ < 1 / 4 ↔ |w.re - j| < 1 / 4 ∧ |w.im| < 1 / 4) := by
  induction n with
  | zero => exact ⟨Homeomorph.refl ℂ, fun w _ => rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | succ n ih =>
    obtain ⟨Ψ, hΨ1, hΨ2⟩ := ih
    obtain ⟨Φ, hΦ1, hΦ2, hΦ3⟩ := exists_homeomorph_square (n : ℂ)
    refine ⟨Ψ.trans Φ, fun w hw => ?_, fun j hj w hw => ?_⟩
    · have h1 : Ψ w = w := hΨ1 w fun j hj => hw j (Nat.lt_succ_of_lt hj)
      rw [Homeomorph.trans_apply, h1]
      exact hΦ1 w (hw n (Nat.lt_succ_self n))
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hjn | hjn
      · obtain ⟨h1, h2⟩ := hΨ2 j hjn w hw
        have h3 : 2 / 5 ≤ ‖Ψ w - n‖ := by
          have := le_norm_sub_natCast_of_ne (ne_of_lt hjn) h1
          linarith
        rw [Homeomorph.trans_apply, hΦ1 _ h3]
        exact ⟨h1, h2⟩
      · subst hjn
        have h1 : Ψ w = w := hΨ1 w fun i hi => by
          have := le_norm_sub_natCast_of_ne (ne_of_gt hi) hw
          linarith
        rw [Homeomorph.trans_apply, h1]
        refine ⟨(hΦ3 w).2 hw, ?_⟩
        have := hΦ2 w
        simpa only [Complex.sub_re, Complex.sub_im, Complex.natCast_re, Complex.natCast_im,
          sub_zero] using this

/-- Small real or imaginary displacements of an interior point stay in the set. -/
theorem exists_pos_add_mem_of_mem_interior {S : Set ℂ} {w : ℂ} (hw : w ∈ interior S) (v : ℂ)
    (hv : ‖v‖ ≤ 1) : ∃ ε : ℝ, 0 < ε ∧ w + ε * v ∈ S ∧ w - ε * v ∈ S := by
  obtain ⟨δ, hδ, hS⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hw)
  have h1 : ‖((δ / 2 : ℝ) : ℂ) * v‖ < δ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    nlinarith [norm_nonneg v]
  refine ⟨δ / 2, by positivity, hS ?_, hS ?_⟩
  · rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact h1
  · rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]
    exact h1

/-- The trapezoid with vertices `-g - 1 / 4 ± (g + 1 / 4) i` and `g - 1 / 4 ± i / 4`. -/
def trapezoid (g : ℕ) : Set ℂ :=
  {w : ℂ | -(g : ℝ) - 1 / 4 ≤ w.re ∧ w.re ≤ g - 1 / 4 ∧ w.re + 2 * w.im ≤ g + 1 / 4 ∧
    w.re - 2 * w.im ≤ g + 1 / 4}

/-- The trapezoid is convex. -/
theorem convex_trapezoid (g : ℕ) : Convex ℝ (trapezoid g) := by
  have h1 : IsLinearMap ℝ fun w : ℂ => w.re + 2 * w.im := by
    simpa only [one_mul] using isLinearMap_re_im 1 2
  have h2 : IsLinearMap ℝ fun w : ℂ => w.re - 2 * w.im := by
    simpa only [one_mul, neg_mul, ← sub_eq_add_neg] using isLinearMap_re_im 1 (-2)
  exact (convex_halfSpace_re_ge _).inter ((convex_halfSpace_re_le _).inter
    ((convex_halfSpace_le h1 _).inter (convex_halfSpace_le h2 _)))

/-- The trapezoid is closed. -/
theorem isClosed_trapezoid (g : ℕ) : IsClosed (trapezoid g) := by
  have h1 : Continuous fun w : ℂ => w.re + 2 * w.im := by fun_prop
  have h2 : Continuous fun w : ℂ => w.re - 2 * w.im := by fun_prop
  exact (isClosed_le continuous_const Complex.continuous_re).inter
    ((isClosed_le Complex.continuous_re continuous_const).inter
      ((isClosed_le h1 continuous_const).inter (isClosed_le h2 continuous_const)))

/-- The interior of the trapezoid: all the inequalities become strict. -/
theorem interior_trapezoid (g : ℕ) :
    interior (trapezoid g) = {w : ℂ | -(g : ℝ) - 1 / 4 < w.re ∧ w.re < g - 1 / 4 ∧
      w.re + 2 * w.im < g + 1 / 4 ∧ w.re - 2 * w.im < g + 1 / 4} := by
  apply Subset.antisymm
  · intro w hw
    obtain ⟨ε, hε, ⟨h1, h2, h3, h4⟩, ⟨h5, h6, h7, h8⟩⟩ :=
      exists_pos_add_mem_of_mem_interior hw 1 (by simp)
    simp only [mul_one, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im] at h1 h2 h3 h4 h5 h6 h7 h8
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · have h1 : Continuous fun w : ℂ => w.re + 2 * w.im := by fun_prop
    have h2 : Continuous fun w : ℂ => w.re - 2 * w.im := by fun_prop
    refine interior_maximal (fun w hw => ⟨hw.1.le, hw.2.1.le, hw.2.2.1.le, hw.2.2.2.le⟩) ?_
    exact (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt Complex.continuous_re continuous_const).inter
        ((isOpen_lt h1 continuous_const).inter (isOpen_lt h2 continuous_const)))


/-- The trapezoid is bounded. -/
theorem isBounded_trapezoid (g : ℕ) : IsBounded (trapezoid g) := by
  refine (isBounded_closedBall (x := (0 : ℂ)) (r := 2 * g + 1)).subset fun w hw => ?_
  obtain ⟨h1, h2, h3, h4⟩ := hw
  rw [mem_closedBall_zero_iff]
  refine (Complex.norm_le_abs_re_add_abs_im w).trans ?_
  have h5 : |w.re| ≤ g + 1 / 4 := abs_le.2 ⟨by linarith, by linarith⟩
  have h6 : |w.im| ≤ g + 1 / 4 := abs_le.2 ⟨by linarith, by linarith⟩
  linarith

/-- The rectangle `[-1 / 2, g - 3 / 5] × [-2 / 5, 2 / 5]`, which contains the discs of radius
`2 / 5` about `0, …, g - 1`. -/
def rect (g : ℕ) : Set ℂ :=
  {w : ℂ | -(1 / 2) ≤ w.re ∧ w.re ≤ g - 3 / 5 ∧ -(2 / 5) ≤ w.im ∧ w.im ≤ 2 / 5}

/-- The rectangle is convex. -/
theorem convex_rect (g : ℕ) : Convex ℝ (rect g) :=
  (convex_halfSpace_re_ge _).inter ((convex_halfSpace_re_le _).inter
    ((convex_halfSpace_im_ge _).inter (convex_halfSpace_im_le _)))

/-- The rectangle is closed. -/
theorem isClosed_rect (g : ℕ) : IsClosed (rect g) :=
  (isClosed_le continuous_const Complex.continuous_re).inter
    ((isClosed_le Complex.continuous_re continuous_const).inter
      ((isClosed_le continuous_const Complex.continuous_im).inter
        (isClosed_le Complex.continuous_im continuous_const)))

/-- The rectangle contains the closed disc of radius `2 / 5` about each of the points
`0, …, g - 1`. -/
theorem closedBall_subset_rect {g j : ℕ} (hj : j < g) : closedBall (j : ℂ) (2 / 5) ⊆ rect g := by
  intro w hw
  rw [mem_closedBall, dist_eq_norm] at hw
  have h1 : (j : ℝ) + 1 ≤ g := by exact_mod_cast hj
  have h2 := (Complex.abs_re_le_norm (w - j)).trans hw
  have h3 := (Complex.abs_im_le_norm (w - j)).trans hw
  rw [Complex.sub_re, Complex.natCast_re, abs_le] at h2
  rw [Complex.sub_im, Complex.natCast_im, sub_zero, abs_le] at h3
  have h4 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  exact ⟨by linarith, by linarith, h3.1, h3.2⟩

/-- The rectangle is a neighbourhood of the origin. -/
theorem rect_mem_nhds {g : ℕ} (hg : 0 < g) : rect g ∈ 𝓝 (0 : ℂ) := by
  refine mem_of_superset (closedBall_mem_nhds 0 (show (0 : ℝ) < 2 / 5 by norm_num)) ?_
  have := closedBall_subset_rect hg
  rwa [Nat.cast_zero] at this

/-- The rectangle lies in the interior of the trapezoid. -/
theorem rect_subset_interior_trapezoid {g : ℕ} (hg : 0 < g) :
    rect g ⊆ interior (trapezoid g) := by
  have h1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  rw [interior_trapezoid]
  rintro w ⟨h2, h3, h4, h5⟩
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The rectangle lies in the open disc of radius `g + 1`. -/
theorem rect_subset_ball {g : ℕ} (hg : 0 < g) : rect g ⊆ ball (0 : ℂ) (g + 1) := by
  have h1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  rintro w ⟨h2, h3, h4, h5⟩
  rw [mem_ball_zero_iff]
  refine lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im w) ?_
  have h6 : |w.re| ≤ g - 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  have h7 : |w.im| ≤ 2 / 5 := abs_le.2 ⟨h4, h5⟩
  linarith

/-- The rectangle is nested in the trapezoid. -/
theorem nestedConvex_rect_trapezoid {g : ℕ} (hg : 0 < g) :
    NestedConvex (rect g) (trapezoid g) where
  convex_inner := convex_rect g
  nhds_inner := rect_mem_nhds hg
  convex_outer := convex_trapezoid g
  isBounded_outer := isBounded_trapezoid g
  closure_subset := by
    rw [(isClosed_rect g).closure_eq]
    exact rect_subset_interior_trapezoid hg

/-- The rectangle is nested in the closed disc of radius `g + 1`. -/
theorem nestedConvex_rect_closedBall {g : ℕ} (hg : 0 < g) :
    NestedConvex (rect g) (closedBall (0 : ℂ) (g + 1)) where
  convex_inner := convex_rect g
  nhds_inner := rect_mem_nhds hg
  convex_outer := convex_closedBall 0 _
  isBounded_outer := isBounded_closedBall
  closure_subset := by
    rw [(isClosed_rect g).closure_eq, interior_closedBall _ (by positivity)]
    exact rect_subset_ball hg

/-- Rounding the trapezoid: a homeomorphism of the plane which is the identity on the rectangle
around the holes and carries the trapezoid onto the closed disc of radius `g + 1`. -/
theorem exists_homeomorph_trapezoid {g : ℕ} (hg : 0 < g) :
    ∃ Ω : ℂ ≃ₜ ℂ, (∀ w ∈ rect g, Ω w = w) ∧ (∀ w, ‖Ω w‖ ≤ g + 1 ↔ w ∈ trapezoid g) ∧
      ∀ w, Ω w ∈ rect g ↔ w ∈ rect g := by
  obtain ⟨Ω, h1, h2, -, h4⟩ := NestedConvex.exists_homeomorph_outer
    (nestedConvex_rect_trapezoid hg) (nestedConvex_rect_closedBall hg)
  rw [(isClosed_rect g).closure_eq] at h1 h4
  rw [isClosed_closedBall.closure_eq, (isClosed_trapezoid g).closure_eq] at h2
  exact ⟨Ω, h1, fun w => by rw [← h2 w, mem_closedBall_zero_iff], h4⟩

/-- The polygonal disc with `g` holes: the trapezoid without the open squares of side `1 / 2`
about the points `0, …, g - 1`. -/
def polyDisc (g : ℕ) : Set ℂ :=
  {w : ℂ | w ∈ trapezoid g ∧ ∀ j : ℕ, j < g → ¬(|w.re - j| < 1 / 4 ∧ |w.im| < 1 / 4)}

/-- The polygonal disc with holes is carried onto the round disc with holes by a homeomorphism of
the plane. -/
theorem exists_homeomorph_polyDisc {g : ℕ} (hg : 0 < g) :
    ∃ Φ : ℂ ≃ₜ ℂ, ∀ w, Φ w ∈ discWithHoles g ↔ w ∈ polyDisc g := by
  obtain ⟨Ψ, hΨ1, hΨ2⟩ := exists_homeomorph_squares g
  obtain ⟨Ω, hΩ1, hΩ2, hΩ3⟩ := exists_homeomorph_trapezoid hg
  have hsub : rect g ⊆ trapezoid g :=
    (rect_subset_interior_trapezoid hg).trans interior_subset
  -- the first homeomorphism preserves the trapezoid
  have hT : ∀ w, Ψ w ∈ trapezoid g ↔ w ∈ trapezoid g := fun w => by
    by_cases hw : ∃ j : ℕ, j < g ∧ ‖w - j‖ ≤ 2 / 5
    · obtain ⟨j, hj, hwj⟩ := hw
      have h1 : Ψ w ∈ trapezoid g := hsub (closedBall_subset_rect hj (by
        rw [mem_closedBall, dist_eq_norm]
        exact (hΨ2 j hj w hwj).1))
      have h2 : w ∈ trapezoid g := hsub (closedBall_subset_rect hj (by
        rwa [mem_closedBall, dist_eq_norm]))
      exact ⟨fun _ => h2, fun _ => h1⟩
    · rw [hΨ1 w fun j hj => le_of_not_ge fun h => hw ⟨j, hj, h⟩]
  -- the first homeomorphism rounds the holes
  have hH : ∀ w, ∀ k : ℕ, k < g →
      (1 / 4 ≤ ‖Ψ w - k‖ ↔ ¬(|w.re - k| < 1 / 4 ∧ |w.im| < 1 / 4)) := fun w k hk => by
    by_cases hwk : ‖w - k‖ ≤ 2 / 5
    · rw [← (hΨ2 k hk w hwk).2, not_lt]
    · have h1 : ¬(|w.re - k| < 1 / 4 ∧ |w.im| < 1 / 4) := fun h => by
        have h2 : w - k ∈ square := by
          refine ⟨?_, ?_⟩
          · rw [Complex.sub_re, Complex.natCast_re]
            exact h.1.le
          · rw [Complex.sub_im, Complex.natCast_im, sub_zero]
            exact h.2.le
        exact hwk (norm_lt_of_mem_square h2).le
      have h2 : 1 / 4 ≤ ‖Ψ w - k‖ := by
        by_cases hw : ∃ j : ℕ, j < g ∧ ‖w - j‖ ≤ 2 / 5
        · obtain ⟨j, hj, hwj⟩ := hw
          have hjk : j ≠ k := fun h => hwk (h ▸ hwj)
          have := le_norm_sub_natCast_of_ne hjk (hΨ2 j hj w hwj).1
          linarith
        · rw [hΨ1 w fun j hj => le_of_not_ge fun h => hw ⟨j, hj, h⟩]
          linarith
      exact ⟨fun _ => h1, fun _ => h2⟩
  -- the second homeomorphism does not move the holes
  have hO : ∀ v, ∀ k : ℕ, k < g → (1 / 4 ≤ ‖Ω v - k‖ ↔ 1 / 4 ≤ ‖v - k‖) := fun v k hk => by
    by_cases hv : v ∈ rect g
    · rw [hΩ1 v hv]
    · have h1 : Ω v ∉ rect g := fun h => hv ((hΩ3 v).1 h)
      have h2 : 2 / 5 < ‖Ω v - k‖ := by
        by_contra h
        exact h1 (closedBall_subset_rect hk (by
          rw [mem_closedBall, dist_eq_norm]
          exact not_lt.1 h))
      have h3 : 2 / 5 < ‖v - k‖ := by
        by_contra h
        exact hv (closedBall_subset_rect hk (by
          rw [mem_closedBall, dist_eq_norm]
          exact not_lt.1 h))
      exact ⟨fun _ => by linarith, fun _ => by linarith⟩
  refine ⟨Ψ.trans Ω, fun w => ?_⟩
  rw [Homeomorph.trans_apply]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(hT w).1 ((hΩ2 _).1 h1), fun j hj => (hH w j hj).1 ((hO _ j hj).1 (h2 j hj))⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(hΩ2 _).2 ((hT w).2 h1), fun j hj => (hO _ j hj).2 ((hH w j hj).2 (h2 j hj))⟩


/-- The polygonal disc with holes is the trapezoid without `g` open rectangles. -/
theorem polyDisc_eq (g : ℕ) :
    polyDisc g = trapezoid g ∩
      ⋂ j < g, (Ioo ((j : ℝ) - 1 / 4) (j + 1 / 4) ×ℂ Ioo (-(1 / 4) : ℝ) (1 / 4))ᶜ := by
  ext w
  simp only [polyDisc, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_compl_iff,
    Complex.mem_reProdIm, mem_Ioo, abs_lt]
  refine and_congr_right fun _ => forall₂_congr fun j _ => not_congr (and_congr_left fun _ => ?_)
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

/-- The polygonal disc with holes is closed. -/
theorem isClosed_polyDisc (g : ℕ) : IsClosed (polyDisc g) := by
  rw [polyDisc_eq]
  exact (isClosed_trapezoid g).inter (isClosed_iInter fun j => isClosed_iInter fun _ =>
    (isOpen_Ioo.reProdIm isOpen_Ioo).isClosed_compl)

/-- The interior of the polygonal disc with holes: the interior of the trapezoid without the
closed squares. -/
theorem interior_polyDisc (g : ℕ) :
    interior (polyDisc g) = {w : ℂ | w ∈ interior (trapezoid g) ∧
      ∀ j : ℕ, j < g → ¬(|w.re - j| ≤ 1 / 4 ∧ |w.im| ≤ 1 / 4)} := by
  rw [polyDisc_eq, interior_inter, interior_iInter₂_lt_nat]
  ext w
  simp only [interior_compl, Complex.closure_reProdIm, mem_inter_iff, mem_iInter,
    mem_compl_iff, Complex.mem_reProdIm, mem_ofPred_eq, abs_le]
  refine and_congr_right fun _ => forall₂_congr fun j _ => not_congr ?_
  rw [closure_Ioo (by linarith), closure_Ioo (by norm_num), mem_Icc, mem_Icc]
  refine and_congr_left fun _ => ?_
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

/-- The frontier of the polygonal disc with holes: its points on the boundary of the trapezoid
or on the boundary of one of the squares. -/
theorem mem_frontier_polyDisc {g : ℕ} {w : ℂ} :
    w ∈ frontier (polyDisc g) ↔ w ∈ polyDisc g ∧
      (w ∉ interior (trapezoid g) ∨ ∃ j : ℕ, j < g ∧ |w.re - j| ≤ 1 / 4 ∧ |w.im| ≤ 1 / 4) := by
  rw [(isClosed_polyDisc g).frontier_eq, Set.mem_sdiff, interior_polyDisc, mem_ofPred_eq]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h
    by_cases h1 : w ∈ interior (trapezoid g)
    · right
      by_contra h2
      exact h ⟨h1, fun j hj hw => h2 ⟨j, hj, hw⟩⟩
    · exact Or.inl h1
  · rintro (h | ⟨j, hj, hw⟩) h1
    · exact h h1.1
    · exact h1.2 j hj hw

end SphereSplitting

end Manifold3

end Rounding

section Unfolding

/-!
## Two triangles joined by bands

The boundary of the triangle `Manifold3.SphereSplitting.triangle g` is cut into `g + 1` arcs of a
first kind and `g + 1` arcs of a second kind, which alternate and are exchanged by an affine
involution of the triangle. Two copies of the triangle joined by the bands over the arcs of the
first kind unfold onto the polygonal disc with `g` holes, and the points over the arcs of the
second kind are exactly those which go to its frontier.
-/

open Set Metric Bornology Filter
open scoped Topology

namespace Manifold3

namespace SphereSplitting

/-- The triangle with vertices `-1 / 4 + i / 4`, `g - 1 / 4 + i / 4` and
`-g - 1 / 4 + (g + 1 / 4) i`. -/
def triangle (g : ℕ) : Set ℂ :=
  {z : ℂ | 1 / 4 ≤ z.im ∧ z.re + 2 * z.im ≤ g + 1 / 4 ∧ 0 ≤ z.re + z.im}

/-- The arcs of the first kind on the boundary of the triangle: the left side, and the `g`
segments of length `1 / 2` about the points `j + 1 / 2 + i / 4` of the bottom side. -/
def side₁ (g : ℕ) : Set ℂ :=
  {z : ℂ | z ∈ triangle g ∧
    (z.re + z.im = 0 ∨ (z.im = 1 / 4 ∧ ∃ j : ℕ, j < g ∧ |z.re - (j + 1 / 2)| ≤ 1 / 4))}

/-- The arcs of the second kind on the boundary of the triangle: the right side, and the `g`
segments of length `1 / 2` about the points `j + i / 4` of the bottom side. -/
def side₂ (g : ℕ) : Set ℂ :=
  {z : ℂ | z ∈ triangle g ∧
    (z.re + 2 * z.im = g + 1 / 4 ∨ (z.im = 1 / 4 ∧ ∃ j : ℕ, j < g ∧ |z.re - j| ≤ 1 / 4))}

/-- The affine involution of the triangle which exchanges the arcs of the two kinds. -/
noncomputable def reflect (g : ℕ) (z : ℂ) : ℂ := ⟨g + 1 / 4 - 3 * z.im - z.re, z.im⟩

/-- A map into the plane with continuous real and imaginary parts is continuous. -/
theorem continuous_complex_mk {X : Type*} [TopologicalSpace X] {f h : X → ℝ} (hf : Continuous f)
    (hh : Continuous h) : Continuous fun x => (⟨f x, h x⟩ : ℂ) :=
  Complex.equivRealProdCLM.symm.continuous.comp (hf.prodMk hh)

/-- The involution of the triangle is continuous. -/
theorem continuous_reflect (g : ℕ) : Continuous (reflect g) :=
  continuous_complex_mk (by fun_prop) Complex.continuous_im

/-- The involution of the triangle is an involution. -/
theorem reflect_reflect (g : ℕ) (z : ℂ) : reflect g (reflect g z) = z := by
  apply Complex.ext
  · simp only [reflect]
    ring
  · rfl

/-- The involution preserves the triangle. -/
theorem reflect_mem_triangle {g : ℕ} {z : ℂ} : reflect g z ∈ triangle g ↔ z ∈ triangle g := by
  simp only [triangle, reflect, mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, by linarith, by linarith⟩

/-- The involution carries the arcs of the second kind to the arcs of the first kind. -/
theorem reflect_mem_side₁ {g : ℕ} {z : ℂ} : reflect g z ∈ side₁ g ↔ z ∈ side₂ g := by
  rw [side₁, side₂, mem_ofPred_eq, mem_ofPred_eq, reflect_mem_triangle]
  refine and_congr_right fun _ => or_congr ?_ (and_congr_right fun hz => ?_)
  · simp only [reflect]
    constructor <;> intro h <;> linarith
  · simp only [reflect] at hz ⊢
    constructor
    · rintro ⟨j, hj, h⟩
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hj
      have hk' : (g : ℝ) = j + k + 1 := by exact_mod_cast hk
      rw [abs_le] at h
      exact ⟨k, by omega, abs_le.2 ⟨by linarith, by linarith⟩⟩
    · rintro ⟨j, hj, h⟩
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hj
      have hk' : (g : ℝ) = j + k + 1 := by exact_mod_cast hk
      rw [abs_le] at h
      exact ⟨k, by omega, abs_le.2 ⟨by linarith, by linarith⟩⟩

/-- The involution carries the arcs of the first kind to the arcs of the second kind. -/
theorem reflect_mem_side₂ {g : ℕ} {z : ℂ} : reflect g z ∈ side₂ g ↔ z ∈ side₁ g := by
  have := reflect_mem_side₁ (g := g) (z := reflect g z)
  rw [reflect_reflect] at this
  exact this.symm

/-- The triangle is convex. -/
theorem convex_triangle (g : ℕ) : Convex ℝ (triangle g) := by
  have h1 : IsLinearMap ℝ fun w : ℂ => w.re + 2 * w.im := by
    simpa only [one_mul] using isLinearMap_re_im 1 2
  have h2 : IsLinearMap ℝ fun w : ℂ => w.re + w.im := by
    simpa only [one_mul] using isLinearMap_re_im 1 1
  exact (convex_halfSpace_im_ge _).inter ((convex_halfSpace_le h1 _).inter
    (convex_halfSpace_ge h2 _))

/-- The triangle is closed. -/
theorem isClosed_triangle (g : ℕ) : IsClosed (triangle g) := by
  have h1 : Continuous fun w : ℂ => w.re + 2 * w.im := by fun_prop
  have h2 : Continuous fun w : ℂ => w.re + w.im := by fun_prop
  exact (isClosed_le continuous_const Complex.continuous_im).inter
    ((isClosed_le h1 continuous_const).inter (isClosed_le continuous_const h2))

/-- The triangle is compact. -/
theorem isCompact_triangle (g : ℕ) : IsCompact (triangle g) := by
  refine (isCompact_closedBall (0 : ℂ) (2 * g + 1)).of_isClosed_subset (isClosed_triangle g) ?_
  rintro w ⟨h1, h2, h3⟩
  rw [mem_closedBall_zero_iff]
  refine (Complex.norm_le_abs_re_add_abs_im w).trans ?_
  have h5 : |w.re| ≤ g + 1 / 4 := abs_le.2 ⟨by linarith, by linarith⟩
  have h6 : |w.im| ≤ g + 1 / 4 := abs_le.2 ⟨by linarith, by linarith⟩
  linarith

/-- The interior of the triangle: all the inequalities become strict. -/
theorem interior_triangle (g : ℕ) :
    interior (triangle g) =
      {z : ℂ | 1 / 4 < z.im ∧ z.re + 2 * z.im < g + 1 / 4 ∧ 0 < z.re + z.im} := by
  apply Subset.antisymm
  · intro w hw
    obtain ⟨ε, hε, ⟨h1, h2, h3⟩, ⟨h5, h6, h7⟩⟩ :=
      exists_pos_add_mem_of_mem_interior hw Complex.I (by simp)
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, mul_one, sub_zero,
      add_zero] at h1 h2 h3 h5 h6 h7
    exact ⟨by linarith, by linarith, by linarith⟩
  · have h1 : Continuous fun w : ℂ => w.re + 2 * w.im := by fun_prop
    have h2 : Continuous fun w : ℂ => w.re + w.im := by fun_prop
    refine interior_maximal (fun w hw => ⟨hw.1.le, hw.2.1.le, hw.2.2.le⟩) ?_
    exact (isOpen_lt continuous_const Complex.continuous_im).inter
      ((isOpen_lt h1 continuous_const).inter (isOpen_lt continuous_const h2))

/-- The arcs of the first kind lie on the boundary of the triangle. -/
theorem notMem_interior_triangle_of_mem_side₁ {g : ℕ} {z : ℂ} (hz : z ∈ side₁ g) :
    z ∉ interior (triangle g) := by
  rw [interior_triangle]
  rintro ⟨h1, h2, h3⟩
  rcases hz.2 with h | ⟨h, -⟩ <;> linarith

/-- The arcs of the second kind lie on the boundary of the triangle. -/
theorem notMem_interior_triangle_of_mem_side₂ {g : ℕ} {z : ℂ} (hz : z ∈ side₂ g) :
    z ∉ interior (triangle g) := by
  rw [interior_triangle]
  rintro ⟨h1, h2, h3⟩
  rcases hz.2 with h | ⟨h, -⟩ <;> linarith

/-- A positive real number at most `g` lies in an interval `(n, n + 1]` with `n < g`. -/
theorem exists_nat_lt_le {g : ℕ} {t : ℝ} (h0 : 0 < t) (hg : t ≤ g) :
    ∃ n : ℕ, n < g ∧ (n : ℝ) < t ∧ t ≤ n + 1 := by
  have h1 : 0 < ⌈t⌉₊ := Nat.ceil_pos.2 h0
  have h2 : t ≤ ⌈t⌉₊ := Nat.le_ceil t
  have h3 : (⌈t⌉₊ : ℝ) < t + 1 := Nat.ceil_lt_add_one h0.le
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ⌈t⌉₊ = n + 1 := ⟨⌈t⌉₊ - 1, by omega⟩
  rw [hn] at h2 h3
  push_cast at h2 h3
  have h4 : (n : ℝ) < g := by linarith
  exact ⟨n, by exact_mod_cast h4, by linarith, h2⟩

/-- Every boundary point of the triangle lies on an arc of the first or of the second kind. -/
theorem mem_side₁_or_mem_side₂ {g : ℕ} {z : ℂ} (hz : z ∈ triangle g)
    (hz' : z ∉ interior (triangle g)) : z ∈ side₁ g ∨ z ∈ side₂ g := by
  rw [interior_triangle, mem_ofPred_eq] at hz'
  obtain ⟨h1, h2, h3⟩ := hz
  by_cases e1 : z.re + 2 * z.im = g + 1 / 4
  · exact Or.inr ⟨⟨h1, h2, h3⟩, Or.inl e1⟩
  by_cases e2 : z.re + z.im = 0
  · exact Or.inl ⟨⟨h1, h2, h3⟩, Or.inl e2⟩
  have e3 : z.im = 1 / 4 := by
    by_contra e3
    exact hz' ⟨lt_of_le_of_ne h1 (Ne.symm e3), lt_of_le_of_ne h2 e1,
      lt_of_le_of_ne h3 (Ne.symm e2)⟩
  have h4 : 0 < z.re + 1 / 4 := by
    rcases eq_or_lt_of_le h3 with h | h
    · exact absurd h.symm e2
    · linarith
  obtain ⟨n, hn, h5, h6⟩ := exists_nat_lt_le h4 (by linarith : z.re + 1 / 4 ≤ g)
  by_cases h7 : z.re ≤ n + 1 / 4
  · exact Or.inr ⟨⟨h1, h2, h3⟩, Or.inr ⟨e3, n, hn, abs_le.2 ⟨by linarith, by linarith⟩⟩⟩
  · exact Or.inl ⟨⟨h1, h2, h3⟩, Or.inr ⟨e3, n, hn, abs_le.2 ⟨by linarith, by linarith⟩⟩⟩


/-- The lower boundary of the triangle as a function of the real coordinate. -/
noncomputable def lower (x : ℝ) : ℝ := max (1 / 4) (-x)

/-- The lower boundary of the triangle lies above the real axis. -/
theorem lower_pos (x : ℝ) : 0 < lower x := lt_of_lt_of_le (by norm_num) (le_max_left _ _)

/-- Two copies of the triangle, at heights `0` and `1`, joined by the bands over the arcs of the
first kind. -/
def sheet (g : ℕ) : Set (ℂ × ℝ) :=
  {p : ℂ × ℝ | p.1 ∈ triangle g ∧ p.2 ∈ Icc (0 : ℝ) 1 ∧ (p.2 = 0 ∨ p.2 = 1 ∨ p.1 ∈ side₁ g)}

/-- The unfolding of the two triangles and the bands into the plane: the triangle at height `1`
stays in place, the triangle at height `0` is reflected in the real axis, and the bands fill the
space in between. -/
noncomputable def unfold (p : ℂ × ℝ) : ℂ := ⟨p.1.re, (2 * p.2 - 1) * p.1.im⟩

/-- The inverse of the unfolding. -/
noncomputable def fold (w : ℂ) : ℂ × ℝ :=
  (⟨w.re, max |w.im| (lower w.re)⟩, (1 + max (-1) (min 1 (w.im / lower w.re))) / 2)

/-- The unfolding is continuous. -/
theorem continuous_unfold : Continuous unfold :=
  continuous_complex_mk (by fun_prop) (by fun_prop)

/-- The inverse of the unfolding is continuous. -/
theorem continuous_fold : Continuous fold := by
  have h1 : Continuous fun w : ℂ => lower w.re := by
    unfold lower
    fun_prop
  have h2 : Continuous fun w : ℂ => w.im / lower w.re :=
    Complex.continuous_im.div h1 fun w => (lower_pos _).ne'
  exact (continuous_complex_mk Complex.continuous_re (by fun_prop)).prodMk (by fun_prop)

/-- Clamping a number at least `1` to the interval `[-1, 1]` gives `1`. -/
theorem clamp_of_le {c : ℝ} (h : 1 ≤ c) : max (-1) (min 1 c) = 1 := by
  rw [min_eq_left h, max_eq_right (by norm_num)]

/-- Clamping a number at most `-1` to the interval `[-1, 1]` gives `-1`. -/
theorem clamp_of_le_neg {c : ℝ} (h : c ≤ -1) : max (-1) (min 1 c) = -1 := by
  rw [min_eq_right (by linarith), max_eq_left h]

/-- Clamping does not change a number of the interval `[-1, 1]`. -/
theorem clamp_of_mem {c : ℝ} (h1 : -1 ≤ c) (h2 : c ≤ 1) : max (-1) (min 1 c) = c := by
  rw [min_eq_right h2, max_eq_right h1]

/-- Folding and then unfolding gives back every point of the plane. -/
theorem unfold_fold (w : ℂ) : unfold (fold w) = w := by
  apply Complex.ext
  · rfl
  · show (2 * ((1 + max (-1) (min 1 (w.im / lower w.re))) / 2) - 1) * max |w.im| (lower w.re) =
      w.im
    have hL := lower_pos w.re
    rcases le_or_gt (lower w.re) |w.im| with h | h
    · rw [max_eq_left h]
      rcases le_abs.1 h with h1 | h1
      · rw [clamp_of_le ((one_le_div hL).2 h1), abs_of_nonneg (by linarith)]
        ring
      · rw [clamp_of_le_neg ((div_le_iff₀ hL).2 (by linarith)), abs_of_nonpos (by linarith)]
        ring
    · rw [max_eq_right h.le, clamp_of_mem ((le_div_iff₀ hL).2 (by linarith [neg_abs_le w.im]))
        ((div_le_iff₀ hL).2 (by linarith [le_abs_self w.im]))]
      field_simp
      ring

/-- Unfolding and then folding gives back every point of the two triangles and the bands. -/
theorem fold_unfold {g : ℕ} {p : ℂ × ℝ} (hp : p ∈ sheet g) : fold (unfold p) = p := by
  obtain ⟨z, y⟩ := p
  obtain ⟨⟨h1, h2, h3⟩, ⟨hy0, hy1⟩, hcase⟩ := hp
  simp only at h1 h2 h3 hy0 hy1 hcase
  have hLt : lower z.re ≤ z.im := max_le h1 (by linarith)
  have hL := lower_pos z.re
  have key : max |(2 * y - 1) * z.im| (lower z.re) = z.im ∧
      max (-1) (min 1 ((2 * y - 1) * z.im / lower z.re)) = 2 * y - 1 := by
    rcases hcase with rfl | rfl | hs
    · constructor
      · rw [show (2 * (0 : ℝ) - 1) * z.im = -z.im by ring, abs_neg,
          abs_of_nonneg (by linarith), max_eq_left hLt]
      · rw [clamp_of_le_neg ((div_le_iff₀ hL).2 (by linarith))]
        ring
    · constructor
      · rw [show (2 * (1 : ℝ) - 1) * z.im = z.im by ring, abs_of_nonneg (by linarith),
          max_eq_left hLt]
      · rw [clamp_of_le ((one_le_div hL).2 (by linarith))]
        ring
    · have hL' : lower z.re = z.im := by
        rcases hs.2 with h | ⟨h, -⟩
        · unfold lower
          rw [max_eq_right (by linarith)]
          linarith
        · unfold lower
          rw [max_eq_left (by linarith)]
          linarith
      have habs : |(2 * y - 1) * z.im| ≤ z.im := by
        rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ z.im by linarith)]
        have : |2 * y - 1| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
        nlinarith
      constructor
      · rw [hL', max_eq_right habs]
      · rw [hL', mul_div_assoc, div_self (by linarith : z.im ≠ 0), mul_one,
          clamp_of_mem (by linarith) (by linarith)]
  apply Prod.ext
  · apply Complex.ext
    · rfl
    · exact key.1
  · show (1 + max (-1) (min 1 ((2 * y - 1) * z.im / lower z.re))) / 2 = y
    rw [key.2]
    ring

/-- The unfolding maps the two triangles and the bands into the polygonal disc with holes. -/
theorem unfold_mem_polyDisc {g : ℕ} {p : ℂ × ℝ} (hp : p ∈ sheet g) : unfold p ∈ polyDisc g := by
  obtain ⟨z, y⟩ := p
  obtain ⟨⟨h1, h2, h3⟩, ⟨hy0, hy1⟩, hcase⟩ := hp
  simp only at h1 h2 h3 hy0 hy1 hcase
  have hup : (2 * y - 1) * z.im ≤ z.im := by nlinarith
  have hlo : -z.im ≤ (2 * y - 1) * z.im := by nlinarith
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun j hj ⟨hj1, hj2⟩ => ?_⟩
  · show -(g : ℝ) - 1 / 4 ≤ z.re
    linarith
  · show z.re ≤ g - 1 / 4
    linarith
  · show z.re + 2 * ((2 * y - 1) * z.im) ≤ g + 1 / 4
    linarith
  · show z.re - 2 * ((2 * y - 1) * z.im) ≤ g + 1 / 4
    linarith
  · change |z.re - j| < 1 / 4 at hj1
    change |(2 * y - 1) * z.im| < 1 / 4 at hj2
    rw [abs_lt] at hj1 hj2
    rcases hcase with rfl | rfl | hs
    · linarith
    · linarith
    · rcases hs.2 with h | ⟨h, k, hk, hk'⟩
      · have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
        linarith
      · rw [abs_le] at hk'
        rcases Nat.lt_or_ge k j with hkj | hkj
        · have : (k : ℝ) + 1 ≤ j := by exact_mod_cast hkj
          linarith
        · have : (j : ℝ) ≤ k := by exact_mod_cast hkj
          linarith

/-- The folding maps the polygonal disc with holes into the two triangles and the bands. -/
theorem fold_mem_sheet {g : ℕ} {w : ℂ} (hw : w ∈ polyDisc g) : fold w ∈ sheet g := by
  obtain ⟨⟨h1, h2, h3, h4⟩, hholes⟩ := hw
  have hL := lower_pos w.re
  have hL1 : (1 : ℝ) / 4 ≤ lower w.re := le_max_left _ _
  have hL2 : -w.re ≤ lower w.re := le_max_right _ _
  have hL3 : lower w.re ≤ (g + 1 / 4 - w.re) / 2 := max_le (by linarith) (by linarith)
  have hv : |w.im| ≤ (g + 1 / 4 - w.re) / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  have hm : max |w.im| (lower w.re) ≤ (g + 1 / 4 - w.re) / 2 := max_le hv hL3
  have hm' : lower w.re ≤ max |w.im| (lower w.re) := le_max_right _ _
  have htri : (fold w).1 ∈ triangle g := by
    refine ⟨?_, ?_, ?_⟩
    · show 1 / 4 ≤ max |w.im| (lower w.re)
      linarith
    · show w.re + 2 * max |w.im| (lower w.re) ≤ g + 1 / 4
      linarith
    · show 0 ≤ w.re + max |w.im| (lower w.re)
      linarith
  refine ⟨htri, ⟨?_, ?_⟩, ?_⟩
  · show 0 ≤ (1 + max (-1) (min 1 (w.im / lower w.re))) / 2
    have := le_max_left (-1 : ℝ) (min 1 (w.im / lower w.re))
    linarith
  · show (1 + max (-1) (min 1 (w.im / lower w.re))) / 2 ≤ 1
    have : max (-1) (min 1 (w.im / lower w.re)) ≤ 1 := max_le (by norm_num) (min_le_left _ _)
    linarith
  · rcases le_or_gt (lower w.re) |w.im| with h | h
    · rcases le_abs.1 h with h5 | h5
      · right
        left
        show (1 + max (-1) (min 1 (w.im / lower w.re))) / 2 = 1
        rw [clamp_of_le ((one_le_div hL).2 h5)]
        norm_num
      · left
        show (1 + max (-1) (min 1 (w.im / lower w.re))) / 2 = 0
        rw [clamp_of_le_neg ((div_le_iff₀ hL).2 (by linarith))]
        norm_num
    · right
      right
      refine ⟨htri, ?_⟩
      show w.re + max |w.im| (lower w.re) = 0 ∨ (max |w.im| (lower w.re) = 1 / 4 ∧
        ∃ j : ℕ, j < g ∧ |w.re - (j + 1 / 2)| ≤ 1 / 4)
      rw [max_eq_right h.le]
      by_cases hx : w.re ≤ -(1 / 4)
      · left
        unfold lower
        rw [max_eq_right (by linarith)]
        ring
      · right
        have hLq : lower w.re = 1 / 4 := by
          unfold lower
          exact max_eq_left (by linarith)
        refine ⟨hLq, ?_⟩
        rw [hLq] at h
        obtain ⟨n, hn, h5, h6⟩ := exists_nat_lt_le (show 0 < w.re + 1 / 4 by linarith)
          (show w.re + 1 / 4 ≤ g by linarith)
        have h7 : ¬|w.re - n| < 1 / 4 := fun h8 => hholes n hn ⟨h8, h⟩
        have h8 : (n : ℝ) + 1 / 4 ≤ w.re := by
          by_contra h9
          exact h7 (abs_lt.2 ⟨by linarith, by linarith⟩)
        exact ⟨n, hn, abs_le.2 ⟨by linarith, by linarith⟩⟩

/-- Under the unfolding, the points over the arcs of the second kind are exactly the points sent
to the frontier of the polygonal disc with holes. -/
theorem unfold_mem_frontier_iff {g : ℕ} {p : ℂ × ℝ} (hp : p ∈ sheet g) :
    unfold p ∈ frontier (polyDisc g) ↔ p.1 ∈ side₂ g := by
  rw [mem_frontier_polyDisc, interior_trapezoid]
  have hpoly := unfold_mem_polyDisc hp
  obtain ⟨z, y⟩ := p
  obtain ⟨⟨h1, h2, h3⟩, ⟨hy0, hy1⟩, hcase⟩ := hp
  simp only at h1 h2 h3 hy0 hy1 hcase
  have hup : (2 * y - 1) * z.im ≤ z.im := by nlinarith
  have hlo : -z.im ≤ (2 * y - 1) * z.im := by nlinarith
  constructor
  · rintro ⟨-, hfr⟩
    refine ⟨⟨h1, h2, h3⟩, ?_⟩
    rcases hfr with hfr | ⟨j, hj, hj1, hj2⟩
    · left
      by_contra hne
      have hlt : z.re + 2 * z.im < g + 1 / 4 := lt_of_le_of_ne h2 hne
      apply hfr
      refine ⟨?_, ?_, ?_, ?_⟩
      · show -(g : ℝ) - 1 / 4 < z.re
        linarith
      · show z.re < g - 1 / 4
        linarith
      · show z.re + 2 * ((2 * y - 1) * z.im) < g + 1 / 4
        linarith
      · show z.re - 2 * ((2 * y - 1) * z.im) < g + 1 / 4
        linarith
    · right
      change |z.re - j| ≤ 1 / 4 at hj1
      change |(2 * y - 1) * z.im| ≤ 1 / 4 at hj2
      have ht : z.im = 1 / 4 := by
        rw [abs_le] at hj1 hj2
        rcases hcase with rfl | rfl | hs
        · linarith
        · linarith
        · rcases hs.2 with h | ⟨h, -⟩
          · have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
            linarith
          · exact h
      exact ⟨ht, j, hj, hj1⟩
  · rintro ⟨-, hs⟩
    refine ⟨hpoly, ?_⟩
    rcases hs with h | ⟨h, j, hj, hj'⟩
    · left
      rintro ⟨s1, s2, s3, s4⟩
      change -(g : ℝ) - 1 / 4 < z.re at s1
      change z.re < g - 1 / 4 at s2
      change z.re + 2 * ((2 * y - 1) * z.im) < g + 1 / 4 at s3
      change z.re - 2 * ((2 * y - 1) * z.im) < g + 1 / 4 at s4
      rcases hcase with rfl | rfl | hs1
      · linarith
      · linarith
      · rcases hs1.2 with h' | ⟨h', -⟩
        · linarith
        · linarith
    · right
      refine ⟨j, hj, hj', ?_⟩
      show |(2 * y - 1) * z.im| ≤ 1 / 4
      exact abs_le.2 ⟨by linarith, by linarith⟩

end SphereSplitting

end Manifold3

end Unfolding

section Splitting

/-!
## The splitting of the boundary of the convex body

The boundary of the convex body `N × [0, 1] × [0, 1]` over the triangle `N` is the union of two
pieces, exchanged by a symmetry of the body. The first piece is the product of an interval with
the two triangles joined by bands, so it is a handlebody of genus `g` by the unfolding and the
rounding above, and its boundary surface is its trace on the second piece. The boundary of a
convex body of dimension four is a three-sphere, which gives a Heegaard splitting of genus `g` of
the three-sphere.
-/

open Set Metric Bornology Filter
open scoped Topology

namespace Manifold3

namespace SphereSplitting

/-- The convex body `N × [0, 1] × [0, 1]` over the triangle `N`. -/
def body (g : ℕ) : Set (ℂ × ℝ × ℝ) := triangle g ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)

/-- The first piece of the boundary of the convex body: the points whose second coordinate is `0`
or `1` or whose first coordinate is on an arc of the first kind. -/
def piece₁ (g : ℕ) : Set (ℂ × ℝ × ℝ) :=
  {p : ℂ × ℝ × ℝ | p ∈ body g ∧ (p.2.1 = 0 ∨ p.2.1 = 1 ∨ p.1 ∈ side₁ g)}

/-- The second piece of the boundary of the convex body: the points whose third coordinate is `0`
or `1` or whose first coordinate is on an arc of the second kind. -/
def piece₂ (g : ℕ) : Set (ℂ × ℝ × ℝ) :=
  {p : ℂ × ℝ × ℝ | p ∈ body g ∧ (p.2.2 = 0 ∨ p.2.2 = 1 ∨ p.1 ∈ side₂ g)}

/-- The body is convex. -/
theorem convex_body (g : ℕ) : Convex ℝ (body g) :=
  (convex_triangle g).prod ((convex_Icc 0 1).prod (convex_Icc 0 1))

/-- The body is compact. -/
theorem isCompact_body (g : ℕ) : IsCompact (body g) :=
  (isCompact_triangle g).prod (isCompact_Icc.prod isCompact_Icc)

/-- The interior of the body is the product of the interiors of its factors. -/
theorem interior_body (g : ℕ) :
    interior (body g) = interior (triangle g) ×ˢ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) := by
  rw [body, interior_prod_eq, interior_prod_eq, interior_Icc]

/-- The body has nonempty interior. -/
theorem interior_body_nonempty {g : ℕ} (hg : 0 < g) : (interior (body g)).Nonempty := by
  have h1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  refine ⟨(⟨0, 1 / 2⟩, 1 / 2, 1 / 2), ?_⟩
  rw [interior_body, interior_triangle]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> norm_num
  linarith

/-- The real vector space `ℂ × ℝ × ℝ` has dimension four. -/
theorem finrank_complex_prod_real_prod_real : Module.finrank ℝ (ℂ × ℝ × ℝ) = 4 := by
  rw [Module.finrank_prod, Module.finrank_prod, Complex.finrank_real_complex, Module.finrank_self]

/-- The boundary of the convex body is the union of the two pieces. -/
theorem frontier_body (g : ℕ) : frontier (body g) = piece₁ g ∪ piece₂ g := by
  rw [(isCompact_body g).isClosed.frontier_eq, interior_body]
  ext p
  simp only [Set.mem_sdiff, mem_prod, mem_Ioo, mem_union, piece₁, piece₂, mem_ofPred_eq]
  constructor
  · rintro ⟨hp, hn⟩
    have hp' := hp
    obtain ⟨hz, ⟨hy0, hy1⟩, hu0, hu1⟩ := hp'
    by_cases hy : p.2.1 = 0 ∨ p.2.1 = 1
    · exact Or.inl ⟨hp, hy.elim Or.inl fun h => Or.inr (Or.inl h)⟩
    by_cases hu : p.2.2 = 0 ∨ p.2.2 = 1
    · exact Or.inr ⟨hp, hu.elim Or.inl fun h => Or.inr (Or.inl h)⟩
    rw [not_or] at hy hu
    have hz' : p.1 ∉ interior (triangle g) := fun h =>
      hn ⟨h, ⟨lt_of_le_of_ne hy0 (Ne.symm hy.1), lt_of_le_of_ne hy1 hy.2⟩,
        lt_of_le_of_ne hu0 (Ne.symm hu.1), lt_of_le_of_ne hu1 hu.2⟩
    rcases mem_side₁_or_mem_side₂ hz hz' with h | h
    · exact Or.inl ⟨hp, Or.inr (Or.inr h)⟩
    · exact Or.inr ⟨hp, Or.inr (Or.inr h)⟩
  · rintro (⟨hp, h⟩ | ⟨hp, h⟩)
    · refine ⟨hp, fun hn => ?_⟩
      rcases h with h | h | h
      · exact absurd h hn.2.1.1.ne'
      · exact absurd h hn.2.1.2.ne
      · exact notMem_interior_triangle_of_mem_side₁ h hn.1
    · refine ⟨hp, fun hn => ?_⟩
      rcases h with h | h | h
      · exact absurd h hn.2.2.1.ne'
      · exact absurd h hn.2.2.2.ne
      · exact notMem_interior_triangle_of_mem_side₂ h hn.1

/-- The symmetry of the convex body which exchanges the two pieces: the involution of the
triangle on the first coordinate and the exchange of the other two coordinates. -/
noncomputable def swap (g : ℕ) : ℂ × ℝ × ℝ ≃ₜ ℂ × ℝ × ℝ where
  toFun p := (reflect g p.1, p.2.2, p.2.1)
  invFun p := (reflect g p.1, p.2.2, p.2.1)
  left_inv p := by
    simp only [reflect_reflect]
  right_inv p := by
    simp only [reflect_reflect]
  continuous_toFun := ((continuous_reflect g).comp continuous_fst).prodMk
    ((continuous_snd.comp continuous_snd).prodMk (continuous_fst.comp continuous_snd))
  continuous_invFun := ((continuous_reflect g).comp continuous_fst).prodMk
    ((continuous_snd.comp continuous_snd).prodMk (continuous_fst.comp continuous_snd))

/-- The symmetry preserves the body. -/
theorem swap_mem_body {g : ℕ} {p : ℂ × ℝ × ℝ} : swap g p ∈ body g ↔ p ∈ body g := by
  show (reflect g p.1 ∈ triangle g ∧ p.2.2 ∈ Icc (0 : ℝ) 1 ∧ p.2.1 ∈ Icc (0 : ℝ) 1) ↔
    (p.1 ∈ triangle g ∧ p.2.1 ∈ Icc (0 : ℝ) 1 ∧ p.2.2 ∈ Icc (0 : ℝ) 1)
  rw [reflect_mem_triangle, and_comm (a := p.2.2 ∈ Icc (0 : ℝ) 1)]

/-- The symmetry carries the second piece to the first. -/
theorem swap_mem_piece₁ {g : ℕ} {p : ℂ × ℝ × ℝ} : swap g p ∈ piece₁ g ↔ p ∈ piece₂ g := by
  show (swap g p ∈ body g ∧ (p.2.2 = 0 ∨ p.2.2 = 1 ∨ reflect g p.1 ∈ side₁ g)) ↔
    (p ∈ body g ∧ (p.2.2 = 0 ∨ p.2.2 = 1 ∨ p.1 ∈ side₂ g))
  rw [swap_mem_body, reflect_mem_side₁]

/-- The symmetry carries the first piece to the second. -/
theorem swap_mem_piece₂ {g : ℕ} {p : ℂ × ℝ × ℝ} : swap g p ∈ piece₂ g ↔ p ∈ piece₁ g := by
  show (swap g p ∈ body g ∧ (p.2.1 = 0 ∨ p.2.1 = 1 ∨ reflect g p.1 ∈ side₂ g)) ↔
    (p ∈ body g ∧ (p.2.1 = 0 ∨ p.2.1 = 1 ∨ p.1 ∈ side₁ g))
  rw [swap_mem_body, reflect_mem_side₂]

/-- The first two coordinates of a point of the first piece lie on the two triangles joined by
bands. -/
theorem mem_sheet_of_mem_piece₁ {g : ℕ} {p : ℂ × ℝ × ℝ} (hp : p ∈ piece₁ g) :
    (p.1, p.2.1) ∈ sheet g :=
  ⟨hp.1.1, hp.1.2.1, hp.2⟩


/-- The symmetry of the body is an involution. -/
theorem swap_swap (g : ℕ) (p : ℂ × ℝ × ℝ) : swap g (swap g p) = p :=
  (swap g).left_inv p

/-- The first piece is a handlebody of genus `g`: it is homeomorphic to the standard handlebody,
its points in the second piece going exactly to the boundary surface. -/
theorem exists_homeomorph_piece₁ {g : ℕ} (hg : 0 < g) :
    ∃ e : piece₁ g ≃ₜ handlebody g, ∀ p : piece₁ g,
      (p : ℂ × ℝ × ℝ) ∈ piece₂ g ↔ (e p : ℂ × ℝ) ∈ frontier (handlebody g) := by
  obtain ⟨Φ, hΦ⟩ := exists_homeomorph_polyDisc hg
  have hpre : Φ ⁻¹' discWithHoles g = polyDisc g := by
    ext w
    exact hΦ w
  have hfr : ∀ w, Φ w ∈ frontier (discWithHoles g) ↔ w ∈ frontier (polyDisc g) := fun w => by
    rw [← hpre, ← Φ.preimage_frontier]
    rfl
  have hto : ∀ p : piece₁ g,
      ((Φ (unfold (p.1.1, p.1.2.1)), p.1.2.2) : ℂ × ℝ) ∈ handlebody g := fun p =>
    ⟨(hΦ _).2 (unfold_mem_polyDisc (mem_sheet_of_mem_piece₁ p.2)), p.2.1.2.2⟩
  have hinv : ∀ q : handlebody g,
      ((fold (Φ.symm q.1.1)).1, (fold (Φ.symm q.1.1)).2, q.1.2) ∈ piece₁ g := fun q => by
    have h1 : Φ.symm q.1.1 ∈ polyDisc g := by
      rw [← hΦ, Φ.apply_symm_apply]
      exact q.2.1
    have h2 := fold_mem_sheet h1
    exact ⟨⟨h2.1, h2.2.1, q.2.2⟩, h2.2.2⟩
  refine ⟨{ toFun := fun p => ⟨_, hto p⟩
            invFun := fun q => ⟨_, hinv q⟩
            left_inv := fun p => ?_
            right_inv := fun q => ?_
            continuous_toFun := ?_
            continuous_invFun := ?_ }, fun p => ?_⟩
  · apply Subtype.ext
    show ((fold (Φ.symm (Φ (unfold (p.1.1, p.1.2.1))))).1,
      (fold (Φ.symm (Φ (unfold (p.1.1, p.1.2.1))))).2, p.1.2.2) = p.1
    rw [Φ.symm_apply_apply, fold_unfold (mem_sheet_of_mem_piece₁ p.2)]
  · apply Subtype.ext
    show (Φ (unfold ((fold (Φ.symm q.1.1)).1, (fold (Φ.symm q.1.1)).2)), q.1.2) = q.1
    rw [Prod.mk.eta, unfold_fold, Φ.apply_symm_apply]
  · refine Continuous.subtype_mk ?_ _
    exact (Φ.continuous.comp (continuous_unfold.comp
      ((continuous_fst.comp continuous_subtype_val).prodMk
        (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))))).prodMk
      (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))
  · refine Continuous.subtype_mk ?_ _
    have h1 : Continuous fun q : handlebody g => fold (Φ.symm q.1.1) :=
      continuous_fold.comp (Φ.symm.continuous.comp (continuous_fst.comp continuous_subtype_val))
    exact (continuous_fst.comp h1).prodMk
      ((continuous_snd.comp h1).prodMk (continuous_snd.comp continuous_subtype_val))
  · show (p : ℂ × ℝ × ℝ) ∈ piece₂ g ↔
      ((Φ (unfold (p.1.1, p.1.2.1)), p.1.2.2) : ℂ × ℝ) ∈ frontier (handlebody g)
    rw [frontier_handlebody]
    have hs := mem_sheet_of_mem_piece₁ p.2
    have h1 := (hΦ _).2 (unfold_mem_polyDisc hs)
    have h2 : p.1.2.2 ∈ Icc (0 : ℝ) 1 := p.2.1.2.2
    have h3 := unfold_mem_frontier_iff hs
    constructor
    · rintro ⟨-, h | h | h⟩
      · exact Or.inl ⟨h1, Or.inl h⟩
      · exact Or.inl ⟨h1, Or.inr h⟩
      · exact Or.inr ⟨(hfr _).2 (h3.2 h), h2⟩
    · rintro (⟨-, h⟩ | ⟨h, -⟩)
      · rcases h with h | h
        · exact ⟨p.2.1, Or.inl h⟩
        · exact ⟨p.2.1, Or.inr (Or.inl h)⟩
      · exact ⟨p.2.1, Or.inr (Or.inr (h3.1 ((hfr _).1 h)))⟩

/-- The second piece is a handlebody of genus `g`: it is homeomorphic to the standard handlebody,
its points in the first piece going exactly to the boundary surface. -/
theorem exists_homeomorph_piece₂ {g : ℕ} (hg : 0 < g) :
    ∃ e : piece₂ g ≃ₜ handlebody g, ∀ p : piece₂ g,
      (p : ℂ × ℝ × ℝ) ∈ piece₁ g ↔ (e p : ℂ × ℝ) ∈ frontier (handlebody g) := by
  obtain ⟨e, he⟩ := exists_homeomorph_piece₁ hg
  let φ : piece₂ g ≃ₜ piece₁ g :=
    { toFun := fun p => ⟨swap g p.1, swap_mem_piece₁.2 p.2⟩
      invFun := fun q => ⟨swap g q.1, swap_mem_piece₂.2 q.2⟩
      left_inv := fun p => Subtype.ext (swap_swap g p.1)
      right_inv := fun q => Subtype.ext (swap_swap g q.1)
      continuous_toFun := Continuous.subtype_mk ((swap g).continuous.comp continuous_subtype_val) _
      continuous_invFun :=
        Continuous.subtype_mk ((swap g).continuous.comp continuous_subtype_val) _ }
  refine ⟨φ.trans e, fun p => ?_⟩
  rw [Homeomorph.trans_apply, ← he]
  exact swap_mem_piece₂.symm

end SphereSplitting

/-- Two subsets of a Hausdorff space, each a handlebody of genus `g` whose boundary surface is
its trace on the other, form a Heegaard splitting of genus `g` of their union. -/
theorem isHeegaardSplitting_of_union {X : Type*} [TopologicalSpace X] [T2Space X] {g : ℕ}
    {S H₁ H₂ : Set X} (hS : S = H₁ ∪ H₂) (e₁ : H₁ ≃ₜ handlebody g)
    (he₁ : ∀ x : H₁, (x : X) ∈ H₂ ↔ (e₁ x : ℂ × ℝ) ∈ frontier (handlebody g))
    (e₂ : H₂ ≃ₜ handlebody g)
    (he₂ : ∀ x : H₂, (x : X) ∈ H₁ ↔ (e₂ x : ℂ × ℝ) ∈ frontier (handlebody g)) :
    IsHeegaardSplitting g {x : S | (x : X) ∈ H₁} {x : S | (x : X) ∈ H₂} := by
  have key : ∀ A B : Set X, A ⊆ S → ∀ e : A ≃ₜ handlebody g,
      (∀ x : A, (x : X) ∈ B ↔ (e x : ℂ × ℝ) ∈ frontier (handlebody g)) →
      ∃ e' : {x : S | (x : X) ∈ A} ≃ₜ handlebody g, ∀ x : {x : S | (x : X) ∈ A},
        (x : S) ∈ {x : S | (x : X) ∈ B} ↔ (e' x : ℂ × ℝ) ∈ frontier (handlebody g) := by
    intro A B hA e he
    let φ : {x : S | (x : X) ∈ A} ≃ₜ A :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun a => ⟨⟨a.1, hA a.2⟩, a.2⟩
        left_inv := fun x => rfl
        right_inv := fun a => rfl
        continuous_toFun :=
          Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
        continuous_invFun :=
          Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _ }
    exact ⟨φ.trans e, fun x => he (φ x)⟩
  refine ⟨?_, key H₁ H₂ (hS ▸ subset_union_left) e₁ he₁,
    key H₂ H₁ (hS ▸ subset_union_right) e₂ he₂⟩
  ext x
  have hx : (x : X) ∈ H₁ ∪ H₂ := hS ▸ x.2
  simpa only [mem_union, mem_ofPred_eq, mem_univ, iff_true] using hx

/-- The three-sphere has a Heegaard splitting of every genus. -/
theorem exists_isHeegaardSplitting_sphere (g : ℕ) :
    ∃ H₁ H₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), IsHeegaardSplitting g H₁ H₂ := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · exact ⟨_, _, isHeegaardSplitting_hemispheres (E := EuclideanSpace ℝ (Fin 4)) (by simp)
      (EuclideanSpace.single 0 1) (by simp)⟩
  · obtain ⟨e₁, he₁⟩ := SphereSplitting.exists_homeomorph_piece₁ hg
    obtain ⟨e₂, he₂⟩ := SphereSplitting.exists_homeomorph_piece₂ hg
    have h := isHeegaardSplitting_of_union (SphereSplitting.frontier_body g) e₁ he₁ e₂ he₂
    obtain ⟨e, he⟩ := Convex.exists_homeomorph_of_finrank_eq
      (SphereSplitting.finrank_complex_prod_real_prod_real.trans
        (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)).symm)
      (SphereSplitting.convex_body g) (SphereSplitting.isCompact_body g)
      (SphereSplitting.interior_body_nonempty hg)
      (convex_closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) (isCompact_closedBall _ _) (by
        rw [interior_closedBall _ one_ne_zero]
        exact ⟨0, mem_ball_self one_pos⟩)
    rw [frontier_closedBall _ one_ne_zero] at he
    obtain ⟨f, -⟩ := exists_homeomorph_subset
      (SphereSplitting.isCompact_body g).isClosed.frontier_subset sphere_subset_closedBall e he
    exact ⟨_, _, h.image f⟩

/-- The three-sphere has a Heegaard splitting of every genus by the complements of two open
sets. -/
theorem exists_opens_isHeegaardSplitting_sphere (g : ℕ) :
    ∃ U₁ U₂ : TopologicalSpace.Opens (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      IsHeegaardSplitting g (U₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ
        (U₁ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ := by
  obtain ⟨H₁, H₂, h⟩ := exists_isHeegaardSplitting_sphere g
  refine ⟨⟨H₂ᶜ, h.isClosed_snd.isOpen_compl⟩, ⟨H₁ᶜ, h.isClosed_fst.isOpen_compl⟩, ?_⟩
  simpa only [TopologicalSpace.Opens.coe_mk, compl_compl] using h

/-- The three-sphere is the union of two handlebodies of genus `g`, for every `g`, which meet in
a copy of the boundary surface of the standard handlebody. -/
theorem exists_handlebody_union_sphere (g : ℕ) :
    ∃ H₁ H₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), H₁ ∪ H₂ = univ ∧
      Nonempty (H₁ ≃ₜ handlebody g) ∧ Nonempty (H₂ ≃ₜ handlebody g) ∧
      Nonempty ((H₁ ∩ H₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ≃ₜ
        frontier (handlebody g)) := by
  obtain ⟨H₁, H₂, h⟩ := exists_isHeegaardSplitting_sphere g
  obtain ⟨e₁, -⟩ := h.exists_homeomorph_fst
  obtain ⟨e₂, -⟩ := h.exists_homeomorph_snd
  exact ⟨H₁, H₂, h.union_eq_univ, ⟨e₁⟩, ⟨e₂⟩, h.nonempty_homeomorph_inter⟩

end Manifold3

end Splitting
