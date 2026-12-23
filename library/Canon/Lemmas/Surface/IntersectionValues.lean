/-
Geometric intersection numbers in the plane, the punctured plane and the torus.
-/
import Canon.Lemmas.Surface.Intersection
import Canon.Lemmas.Surface.Curve
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# Intersection numbers that vanish

In a finite-dimensional normed space a bounded set can be translated off any other bounded set
by an isotopy with compact support: translate inside a large ball and damp the translation to
the identity outside a larger one.  The same damped translation of the line, applied to the
second factor of a product `Y × ℝ` with `Y` compact, pushes a compact set off any other compact
set; the punctured plane is such a product.  So in all these spaces the geometric intersection
number of two compact sets is zero.  On the torus `Circle × Circle` a meridian can be rotated
off itself.

## Main results

* `Surface.exists_cutoff_translation`: the damped translations of a normed space.
* `Surface.geometricIntersection_eq_zero_of_isBounded`, `geometricIntersection_complex_eq_zero`:
  bounded sets of a normed space, compact sets of the plane.
* `Surface.geometricIntersection_prod_real_eq_zero`: compact sets of `Y × ℝ`, `Y` compact.
* `Surface.geometricIntersection_puncturedPlane_eq_zero`: compact sets of the punctured plane.
* `Surface.geometricIntersection_torus_meridian_self`: a meridian of the torus against itself.
* `Surface.geometricIntersection_univ_univ`: the whole space against itself has as many common
  points as the space has points, since it is isotopic only to itself.
* `Surface.IsSimpleClosedCurve.eq_univ_of_circle`: the only simple closed curve of the circle is
  the circle; `Surface.geometricIntersection_circle_univ_univ`: it meets itself infinitely often.
-/

open Knot Set

namespace Surface

/-! ### Normed spaces -/

section Bump

variable {E : Type*} [NormedAddCommGroup E]

/-- A cut-off function on a normed space: `1` on the ball of radius `R`, `0` outside the ball
of radius `R + D`, and decreasing linearly in the norm in between. -/
private noncomputable def bump (R D : ℝ) (x : E) : ℝ :=
  max 0 (min 1 ((R + D - ‖x‖) / D))

private theorem abs_bump_sub_le {R D : ℝ} (hD : 0 < D) (x y : E) :
    |bump R D x - bump R D y| ≤ ‖x - y‖ / D := by
  unfold bump
  have h1 : |max 0 (min 1 ((R + D - ‖x‖) / D)) - max 0 (min 1 ((R + D - ‖y‖) / D))| ≤
      |min 1 ((R + D - ‖x‖) / D) - min 1 ((R + D - ‖y‖) / D)| := by
    have := abs_max_sub_max_le_max 0 (min 1 ((R + D - ‖x‖) / D)) 0 (min 1 ((R + D - ‖y‖) / D))
    simpa using this
  have h2 : |min 1 ((R + D - ‖x‖) / D) - min 1 ((R + D - ‖y‖) / D)| ≤
      |(R + D - ‖x‖) / D - (R + D - ‖y‖) / D| := by
    have := abs_min_sub_min_le_max 1 ((R + D - ‖x‖) / D) 1 ((R + D - ‖y‖) / D)
    simpa using this
  have h3 : |(R + D - ‖x‖) / D - (R + D - ‖y‖) / D| = |‖y‖ - ‖x‖| / D := by
    rw [← sub_div, abs_div, abs_of_pos hD]
    congr 2
    ring
  have h4 : |‖y‖ - ‖x‖| ≤ ‖x - y‖ := by
    rw [norm_sub_rev]
    exact abs_norm_sub_norm_le y x
  calc _ ≤ _ := h1
    _ ≤ _ := h2
    _ = _ := h3
    _ ≤ _ := div_le_div_of_nonneg_right h4 hD.le

private theorem bump_eq_one {R D : ℝ} (hD : 0 < D) {x : E} (hx : ‖x‖ ≤ R) : bump R D x = 1 := by
  unfold bump
  have : 1 ≤ (R + D - ‖x‖) / D := by
    rw [le_div_iff₀ hD]
    linarith
  rw [min_eq_left this]
  exact max_eq_right zero_le_one

private theorem bump_eq_zero {R D : ℝ} (hD : 0 < D) {x : E} (hx : R + D ≤ ‖x‖) :
    bump R D x = 0 := by
  unfold bump
  have : (R + D - ‖x‖) / D ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hD.le
  rw [min_eq_right (this.trans zero_le_one)]
  exact max_eq_left this

private theorem continuous_bump (R D : ℝ) : Continuous (bump (E := E) R D) := by
  unfold bump
  fun_prop

end Bump

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Damped translations: in a normed space whose closed balls are compact there is, for every
radius `R` and every vector `v`, a continuous family of homeomorphisms starting at the identity,
all equal to the identity outside one compact set, whose last stage is the translation by `v`
on the ball of radius `R`. -/
theorem exists_cutoff_translation [ProperSpace E] (R : ℝ) (v : E) :
    ∃ h : unitInterval → E ≃ₜ E, Continuous (fun p : unitInterval × E => h p.1 p.2) ∧
      h 0 = Homeomorph.refl E ∧ (∃ S : Set E, IsCompact S ∧ ∀ t, ∀ x ∉ S, h t x = x) ∧
      ∀ x, ‖x‖ ≤ R → h 1 x = x + v := by
  set D : ℝ := 2 * ‖v‖ + 1 with hDdef
  have hD : 0 < D := by positivity
  -- the stage `t` moves `x` by `t * bump x • v`, a map close to the identity
  let f : unitInterval → E → E := fun t x => x + ((t : ℝ) * bump R D x) • v
  have hf : ∀ t : unitInterval, ApproximatesLinearOn (f t)
      ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) univ (1 / 2 : NNReal) := by
    intro t x _ y _
    have e : f t x - f t y - ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) (x - y)
        = ((t : ℝ) * (bump R D x - bump R D y)) • v := by
      simp only [f, ContinuousLinearEquiv.coe_refl, ContinuousLinearMap.id_apply]
      rw [mul_sub, sub_smul]
      abel
    rw [e, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg t.2.1]
    have h1 := abs_bump_sub_le (R := R) hD x y
    have h2 : ‖x - y‖ / D * ‖v‖ ≤ 1 / 2 * ‖x - y‖ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hD, hDdef]
      nlinarith [norm_nonneg (x - y), norm_nonneg v]
    have h3 : (t : ℝ) * |bump R D x - bump R D y| * ‖v‖ ≤ 1 * (‖x - y‖ / D) * ‖v‖ := by
      gcongr
      exact t.2.2
    have : ((1 / 2 : NNReal) : ℝ) = 1 / 2 := by norm_num
    rw [this]
    linarith
  have hc : Subsingleton E ∨ (1 / 2 : NNReal) <
      ‖(((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E).symm : E ≃L[ℝ] E) : E →L[ℝ] E)‖₊⁻¹ := by
    rcases subsingleton_or_nontrivial E with h | h
    · exact Or.inl h
    · right
      have : ‖(((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E).symm : E ≃L[ℝ] E) : E →L[ℝ] E)‖₊
          = 1 := by
        rw [ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.coe_refl]
        exact ContinuousLinearMap.nnnorm_id
      rw [this, inv_one]
      norm_num
  refine ⟨fun t => (hf t).toHomeomorph (f t) hc, ?_, ?_, ⟨Metric.closedBall 0 (R + D),
    isCompact_closedBall 0 (R + D), ?_⟩, ?_⟩
  · have : Continuous fun p : unitInterval × E => p.2 + ((p.1 : ℝ) * bump R D p.2) • v := by
      have := continuous_bump (E := E) R D
      fun_prop
    exact this
  · ext x
    show x + (((0 : unitInterval) : ℝ) * bump R D x) • v = x
    simp
  · intro t x hx
    show x + ((t : ℝ) * bump R D x) • v = x
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    rw [bump_eq_zero hD hx.le]
    simp
  · intro x hx
    show x + (((1 : unitInterval) : ℝ) * bump R D x) • v = x + v
    rw [bump_eq_one hD hx]
    simp

/-- A bounded set of a normed space whose closed balls are compact is isotopic to each of its
translates by an isotopy with compact support. -/
theorem isotopicWithCompactSupport_translate [ProperSpace E] {K : Set E}
    (hK : Bornology.IsBounded K) (v : E) :
    IsotopicWithCompactSupport K ((fun x => x + v) '' K) := by
  obtain ⟨R, hR⟩ := hK.exists_norm_le
  obtain ⟨h, hc, h0, hS, h1⟩ := exists_cutoff_translation R v
  exact ⟨h, hc, h0, hS, Set.image_congr fun x hx => h1 x (hR x hx)⟩

/-- In a nontrivial normed space whose closed balls are compact, two bounded sets have
geometric intersection number zero: one of them can be translated off the other. -/
theorem geometricIntersection_eq_zero_of_isBounded [ProperSpace E] [Nontrivial E] {α β : Set E}
    (hα : Bornology.IsBounded α) (hβ : Bornology.IsBounded β) : geometricIntersection α β = 0 := by
  obtain ⟨a, ha⟩ := hα.exists_norm_le
  obtain ⟨b, hb⟩ := hβ.exists_norm_le
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  have hu' : 0 < ‖u‖ := norm_pos_iff.2 hu
  -- translate by a vector of norm `|a| + |b| + 1`
  set v : E := ((|a| + |b| + 1) / ‖u‖) • u with hv
  have hvn : ‖v‖ = |a| + |b| + 1 := by
    rw [hv, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    field_simp
  refine geometricIntersection_eq_zero_of_disjoint (isotopicWithCompactSupport_translate hα v) ?_
  rw [Set.disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ hxβ
  have h1 := ha x hx
  have h2 := hb _ hxβ
  have h3 : ‖v‖ ≤ ‖x + v‖ + ‖x‖ := by
    have := norm_sub_le (x + v) x
    simpa using this
  have h4 := le_abs_self a
  have h5 := le_abs_self b
  linarith

/-- In the complex plane two compact sets have geometric intersection number zero. -/
theorem geometricIntersection_complex_eq_zero {α β : Set ℂ} (hα : IsCompact α)
    (hβ : IsCompact β) : geometricIntersection α β = 0 :=
  geometricIntersection_eq_zero_of_isBounded hα.isBounded hβ.isBounded

end Normed

/-! ### Products with the line, and the punctured plane -/

/-- In a product `Y × ℝ` with `Y` compact, two compact sets have geometric intersection number
zero: a damped translation of the second factor pushes one of them beyond the other. -/
theorem geometricIntersection_prod_real_eq_zero {Y : Type*} [TopologicalSpace Y]
    [CompactSpace Y] {α β : Set (Y × ℝ)} (hα : IsCompact α) (hβ : IsCompact β) :
    geometricIntersection α β = 0 := by
  obtain ⟨a, ha⟩ := (hα.image continuous_snd).isBounded.exists_norm_le
  obtain ⟨b, hb⟩ := (hβ.image continuous_snd).isBounded.exists_norm_le
  obtain ⟨h, hc, h0, ⟨S, hS, hsupp⟩, h1⟩ := exists_cutoff_translation a (|a| + |b| + 1)
  have hα' : IsotopicWithCompactSupport α ((Homeomorph.refl Y).prodCongr (h 1) '' α) := by
    refine IsotopicWithCompactSupport.of_family (fun t => (Homeomorph.refl Y).prodCongr (h t))
      ?_ ?_ (isCompact_univ.prod hS) ?_ α
    · have : Continuous fun p : unitInterval × (Y × ℝ) => (p.2.1, h p.1 p.2.2) :=
        (continuous_fst.comp continuous_snd).prodMk
          (hc.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
      exact this
    · ext p <;> simp [h0]
    · intro t p hp
      have hp2 : p.2 ∉ S := fun hpS => hp ⟨Set.mem_univ _, hpS⟩
      ext
      · rfl
      · exact hsupp t p.2 hp2
  refine geometricIntersection_eq_zero_of_disjoint hα' ?_
  rw [Set.disjoint_left]
  rintro _ ⟨p, hp, rfl⟩ hpβ
  have h2 : ‖p.2‖ ≤ a := ha _ (Set.mem_image_of_mem Prod.snd hp)
  have h3 := hb _ (Set.mem_image_of_mem Prod.snd hpβ)
  have h4 : ((Homeomorph.refl Y).prodCongr (h 1) p).2 = p.2 + (|a| + |b| + 1) := h1 p.2 h2
  rw [h4, Real.norm_eq_abs] at h3
  rw [Real.norm_eq_abs] at h2
  have h5 := neg_abs_le p.2
  have h6 := le_abs_self (p.2 + (|a| + |b| + 1))
  have h7 := le_abs_self a
  have h8 := le_abs_self b
  linarith

/-- In the punctured plane two compact sets have geometric intersection number zero: in polar
coordinates the punctured plane is the product of the unit circle and a line. -/
theorem geometricIntersection_puncturedPlane_eq_zero {α β : Set {z : ℂ // z ≠ 0}}
    (hα : IsCompact α) (hβ : IsCompact β) : geometricIntersection α β = 0 := by
  let e : {z : ℂ // z ≠ 0} ≃ₜ Metric.sphere (0 : ℂ) 1 × ℝ :=
    (homeomorphUnitSphereProd ℂ).trans
      ((Homeomorph.refl _).prodCongr Real.expOrderIso.toHomeomorph.symm)
  rw [← geometricIntersection_image e α β]
  exact geometricIntersection_prod_real_eq_zero (hα.image e.continuous) (hβ.image e.continuous)

/-! ### The torus -/

/-- A subset of the torus is ambient isotopic to its image under a rotation of the second
factor. -/
theorem ambientIsotopic_torus_rotate (K : Set (Circle × Circle)) (θ : ℝ) :
    AmbientIsotopic K ((fun p : Circle × Circle => (p.1, p.2 * Circle.exp θ)) '' K) := by
  refine ⟨fun t => Homeomorph.mulRight ((1 : Circle), Circle.exp ((t : ℝ) * θ)), ?_, ?_, ?_⟩
  · have : Continuous fun p : unitInterval × (Circle × Circle) =>
        p.2 * ((1 : Circle), Circle.exp ((p.1 : ℝ) * θ)) := by fun_prop
    exact this
  · ext p <;> simp
  · congr 1
    ext p <;> simp

/-- On the torus `Circle × Circle` the meridian `{w = 1}` has geometric intersection number
zero with itself: a rotation of the second factor moves it off itself. -/
theorem geometricIntersection_torus_meridian_self :
    geometricIntersection {p : Circle × Circle | p.2 = 1} {p : Circle × Circle | p.2 = 1} = 0 := by
  refine geometricIntersection_eq_zero_of_disjoint
    (IsotopicWithCompactSupport.of_ambientIsotopic (ambientIsotopic_torus_rotate _ Real.pi)) ?_
  rw [Set.disjoint_left]
  rintro _ ⟨p, hp, rfl⟩ hq
  have hp' : p.2 = 1 := hp
  have hq' : p.2 * Circle.exp Real.pi = 1 := hq
  rw [hp', one_mul] at hq'
  have h1 : ((Circle.exp Real.pi : Circle) : ℂ) = 1 := by rw [hq']; rfl
  rw [Circle.coe_exp] at h1
  have h2 : Complex.exp (Real.pi * Complex.I) = -1 := Complex.exp_pi_mul_I
  rw [h2] at h1
  norm_num at h1

/-! ### The whole space, and the circle -/

/-- The whole space is isotopic only to itself, so its geometric intersection number with itself
is its number of points. -/
theorem geometricIntersection_univ_univ {X : Type*} [TopologicalSpace X] :
    geometricIntersection (univ : Set X) univ = (univ : Set X).encard := by
  apply le_antisymm
  · simpa using geometricIntersection_le_encard_inter_self (univ : Set X) univ
  · refine le_geometricIntersection fun α' β' hα hβ => ?_
    obtain ⟨f, rfl⟩ := hα.exists_homeomorph
    obtain ⟨g, rfl⟩ := hβ.exists_homeomorph
    rw [image_univ, image_univ, f.surjective.range_eq, g.surjective.range_eq, inter_self]

/-- A simple closed curve of the circle is the whole circle: the circle minus a point embeds in
the line, which contains no simple closed curve. -/
theorem IsSimpleClosedCurve.eq_univ_of_circle {C : Set Circle} (h : IsSimpleClosedCurve C) :
    C = univ := by
  obtain ⟨γ, hγ, rfl⟩ := h
  by_contra hne
  obtain ⟨p, hp⟩ := (ne_univ_iff_exists_notMem _).1 hne
  have hp0 : (p : ℂ) ≠ 0 := p.coe_ne_zero
  -- `-γ z / p` is a unit complex number other than `-1`
  have hnorm : ∀ z : Circle, ‖-(γ z : ℂ) / (p : ℂ)‖ = 1 := fun z => by
    rw [norm_div, norm_neg, Circle.norm_coe, Circle.norm_coe, div_one]
  have hmem : ∀ z : Circle, -(γ z : ℂ) / (p : ℂ) ∈ Complex.slitPlane := by
    intro z
    rw [Complex.mem_slitPlane_iff]
    by_contra hcon
    rw [not_or, not_lt, not_not] at hcon
    have hw : -(γ z : ℂ) / (p : ℂ) = ((-(γ z : ℂ) / (p : ℂ)).re : ℂ) :=
      Complex.ext rfl (by simpa using hcon.2)
    have habs : |(-(γ z : ℂ) / (p : ℂ)).re| = 1 := by
      have := hnorm z
      rw [hw, Complex.norm_real, Real.norm_eq_abs] at this
      exact this
    have hre : (-(γ z : ℂ) / (p : ℂ)).re = -1 := by
      rcases abs_eq (zero_le_one' ℝ) |>.1 habs with h1 | h1
      · linarith [hcon.1]
      · exact h1
    rw [hre] at hw
    have hz : (γ z : ℂ) = p := by
      have h2 : -(γ z : ℂ) = -(p : ℂ) := by
        rw [div_eq_iff hp0] at hw
        rw [hw]
        push_cast
        ring
      exact neg_injective h2
    exact hp ⟨z, Circle.ext hz⟩
  refine Circle.not_injective_of_continuous_real
    (f := fun z : Circle => Complex.arg (-(γ z : ℂ) / (p : ℂ))) ?_ ?_
  · refine continuous_iff_continuousAt.2 fun z => ?_
    have hc : ContinuousAt (fun z : Circle => -(γ z : ℂ) / (p : ℂ)) z :=
      (((continuous_subtype_val.comp hγ.continuous).neg).div_const _).continuousAt
    exact ContinuousAt.comp (f := fun z : Circle => -(γ z : ℂ) / (p : ℂ)) (g := Complex.arg)
      (Complex.continuousAt_arg (hmem z)) hc
  · intro z z' hzz
    have h1 : -(γ z : ℂ) / (p : ℂ) = -(γ z' : ℂ) / (p : ℂ) :=
      Complex.ext_norm_arg ((hnorm z).trans (hnorm z').symm) hzz
    have h2 : (γ z : ℂ) = γ z' := by
      have h3 := (div_left_inj' hp0).1 h1
      exact neg_injective h3
    exact hγ.injective (Circle.ext h2)

/-- The circle is a simple closed curve of itself. -/
theorem isSimpleClosedCurve_circle_univ : IsSimpleClosedCurve (univ : Set Circle) :=
  ⟨id, Topology.IsEmbedding.id, range_id⟩

/-- On the circle, the whole circle has infinite geometric intersection number with itself. -/
theorem geometricIntersection_circle_univ_univ :
    geometricIntersection (univ : Set Circle) univ = ⊤ := by
  rw [geometricIntersection_univ_univ, Set.encard_eq_top_iff]
  exact isSimpleClosedCurve_circle_univ.infinite

end Surface
