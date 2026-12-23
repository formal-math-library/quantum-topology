import Canon.Lemmas.Port.Notions.Knot.Diagram.Projection
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.DiscreteSubset

/-!
# General position of links

For almost all pairs `(a, b)` the projection of a link along `(-a, -b, 1)` is generic. Directions
of tangents form a null set as the image of a null set, directions of tangential secants form one
by Sard's theorem in equal dimensions, and so do the directions of trisecants: a point of the
curve lies on only countably many trisecants that project to transversal double points.
Shearing moves the link so that the projection along this direction becomes the vertical one.
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace Port.GeneralPosition

private abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- The projection of a vector along `(-v.1, -v.2, 1)` to the horizontal plane. -/
def tilt (v : ℝ × ℝ) (x : Space) : ℝ × ℝ := (x 0 + v.1 * x 2, x 1 + v.2 * x 2)

/-- The pair that gives the direction of a vector that is not horizontal. -/
def slope (x : Space) : ℝ × ℝ := (-x 0 / x 2, -x 1 / x 2)

lemma eq_slope_of_tilt_eq_zero {v : ℝ × ℝ} {x : Space} (hx : x 2 ≠ 0) (h : tilt v x = 0) :
    v = slope x := by
  simp only [tilt, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h
  refine Prod.ext ?_ ?_ <;> simp only [slope] <;> rw [eq_div_iff hx] <;> linarith

lemma tilt_slope {x : Space} (hx : x 2 ≠ 0) : tilt (slope x) x = 0 := by
  simp [tilt, slope, div_mul_cancel₀ _ hx]

lemma ne_zero_of_tilt_eq_zero {v : ℝ × ℝ} {x : Space} (hne : x ≠ 0) (h : tilt v x = 0) :
    x 2 ≠ 0 := by
  intro h₂
  simp [tilt, h₂] at h
  exact hne (by ext j; fin_cases j <;> simp [h.1, h.2, h₂])

lemma hasFDerivAt_slope {x : Space} (hx : x 2 ≠ 0) :
    ∃ f : Space →L[ℝ] ℝ × ℝ, HasFDerivAt slope f x ∧
      ∀ h, f h = (-(x 2)⁻¹) • tilt (slope x) h := by
  have hc : ∀ j : Fin 3, HasFDerivAt (fun y : Space => y j)
      (EuclideanSpace.proj (𝕜 := ℝ) j : Space →L[ℝ] ℝ) x :=
    fun j => (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt
  have hinv := (hasDerivAt_inv hx).comp_hasFDerivAt x (hc 2)
  have h := ((hc 0).neg.mul hinv).prodMk ((hc 1).neg.mul hinv)
  refine ⟨_, h.congr_of_eventuallyEq (.of_eq ?_), fun w => ?_⟩
  · funext y
    simp [slope, div_eq_mul_inv]
  · ext <;> simp [tilt, slope] <;> field_simp <;> ring

local instance : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure _ _

lemma volume_axis : volume (univ ×ˢ ({0} : Set ℝ) : Set (ℝ × ℝ)) = 0 := by
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]

variable {p q r : ℝ → Space}

/-- The directions of the tangents of a curve form a null set. -/
lemma volume_tangentSlopes (hp : ContDiff ℝ ∞ p) :
    volume ((fun t => slope (deriv p t)) '' {t | deriv p t 2 ≠ 0}) = 0 := by
  let f : ℝ × ℝ → ℝ × ℝ := fun x => slope (deriv p x.1)
  have hsub : (fun t => slope (deriv p t)) '' {t | deriv p t 2 ≠ 0} ⊆
      f '' {x | x.2 = 0 ∧ deriv p x.1 2 ≠ 0} := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨(t, 0), ⟨rfl, ht⟩, rfl⟩
  refine measure_mono_null hsub ?_
  refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    (fun x hx => ?_) (measure_mono_null (fun x hx => ?_) volume_axis)
  · obtain ⟨g, hg, -⟩ := hasFDerivAt_slope hx.2
    have hd : Differentiable ℝ (deriv p) :=
      (contDiff_infty_iff_deriv.1 hp).2.differentiable (by simp)
    exact (hg.differentiableAt.comp x ((hd x.1).comp x differentiableAt_fst)).differentiableWithinAt
  · exact ⟨trivial, hx.1⟩

/-- The vector from a point of `q` to a point of `p`. -/
def chord (p q : ℝ → Space) (x : ℝ × ℝ) : Space := p x.1 - q x.2

lemma hasFDerivAt_slope_chord (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q) {x : ℝ × ℝ}
    (hx : chord p q x 2 ≠ 0) :
    ∃ f : ℝ × ℝ →L[ℝ] ℝ × ℝ, HasFDerivAt (fun y => slope (chord p q y)) f x ∧
      ∀ h, f h = (-(chord p q x 2)⁻¹) •
        (h.1 • tilt (slope (chord p q x)) (deriv p x.1) -
          h.2 • tilt (slope (chord p q x)) (deriv q x.2)) := by
  have hp' := ((hp.differentiable (by simp)) x.1).hasDerivAt.hasFDerivAt.comp x
    (hasFDerivAt_fst : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) x)
  have hq' := ((hq.differentiable (by simp)) x.2).hasDerivAt.hasFDerivAt.comp x
    (hasFDerivAt_snd : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) x)
  obtain ⟨g, hg, hg'⟩ := hasFDerivAt_slope hx
  refine ⟨_, hg.comp x (hp'.sub hq'), fun h => ?_⟩
  simp [hg', tilt]
  exact ⟨by ring, by ring⟩

/-- The directions of the secants that project to tangential double points form a null set. -/
lemma volume_tangentialSlopes (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q) :
    volume ((fun x => slope (chord p q x)) '' {x | chord p q x 2 ≠ 0 ∧
      Link.planeCross (tilt (slope (chord p q x)) (deriv p x.1))
        (tilt (slope (chord p q x)) (deriv q x.2)) = 0}) = 0 := by
  classical
  have hf := fun x (hx : chord p q x 2 ≠ 0) => hasFDerivAt_slope_chord hp hq hx
  choose! f hf hf' using hf
  refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume (f' := f)
    (fun x hx => (hf x hx.1).hasFDerivWithinAt) fun x hx => ?_
  show LinearMap.det (f x : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) = 0
  rw [LinearMap.det_eq_zero_iff_ker_ne_bot]
  set u := tilt (slope (chord p q x)) (deriv p x.1) with hu
  set v := tilt (slope (chord p q x)) (deriv q x.2) with hv
  have hc : u.1 * v.2 - u.2 * v.1 = 0 := hx.2
  obtain ⟨h, hh, hh0⟩ : ∃ h : ℝ × ℝ, h ≠ 0 ∧ h.1 • u - h.2 • v = 0 := by
    by_cases h₁ : (v.1, u.1) = (0 : ℝ × ℝ)
    · obtain ⟨h₁, h₁'⟩ := Prod.ext_iff.1 h₁
      by_cases h₂ : (v.2, u.2) = (0 : ℝ × ℝ)
      · obtain ⟨h₂, h₂'⟩ := Prod.ext_iff.1 h₂
        refine ⟨(1, 0), by simp, ?_⟩
        ext <;> simp_all
      · refine ⟨(v.2, u.2), h₂, ?_⟩
        ext <;> simp_all [mul_comm]
    · refine ⟨(v.1, u.1), h₁, ?_⟩
      ext <;> simp <;> linarith
  refine fun hker => hh ((LinearMap.ker_eq_bot'.1 hker) h ?_)
  simp [hf' x hx.1 h, ← hu, ← hv, hh0]

/-- The projection of `x` along `d`, multiplied by the height of `d`. -/
def scaledTilt (d x : Space) : ℝ × ℝ := (d 2 * x 0 - d 0 * x 2, d 2 * x 1 - d 1 * x 2)

lemma scaledTilt_eq {d : Space} (hd : d 2 ≠ 0) (x : Space) :
    scaledTilt d x = d 2 • tilt (slope d) x := by
  ext <;> simp [scaledTilt, tilt, slope] <;> field_simp <;> ring

/-- Triples of parameters of collinear points at which the chord from the first point is not
horizontal and the second and third point project to a transversal double point. -/
def goodTriple (p q r : ℝ → Space) : Set (ℝ × ℝ × ℝ) :=
  {x | scaledTilt (chord p q (x.1, x.2.1)) (chord p r (x.1, x.2.2)) = 0 ∧
    chord p q (x.1, x.2.1) 2 * chord p r (x.1, x.2.2) 2 *
      Link.planeCross (scaledTilt (chord p q (x.1, x.2.1)) (deriv q x.2.1))
        (scaledTilt (chord p q (x.1, x.2.1)) (deriv r x.2.2)) ≠ 0}

lemma countable_slice_goodTriple (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q)
    (hr : ContDiff ℝ ∞ r) (s : ℝ) : {y : ℝ × ℝ | (s, y) ∈ goodTriple p q r}.Countable := by
  set A := {y : ℝ × ℝ | (s, y) ∈ goodTriple p q r}
  suffices hiso : ∀ y ∈ A, ∀ᶠ z in 𝓝[≠] y, z ∉ A from
    (HereditarilyLindelofSpace.isLindelof A).countable_of_isDiscrete
      (isDiscrete_iff_nhdsNE.2 fun y hy => inf_principal_eq_bot.2 (hiso y hy))
  intro y hy
  obtain ⟨hy₀, hy₁⟩ := hy
  simp only [ne_eq, mul_eq_zero, not_or] at hy₁
  obtain ⟨⟨hd, hd'⟩, hcross⟩ := hy₁
  rw [scaledTilt_eq hd] at hy₀
  have hslope : slope (chord p q (s, y.1)) = slope (chord p r (s, y.2)) :=
    eq_slope_of_tilt_eq_zero hd' ((smul_eq_zero.1 hy₀).resolve_left hd)
  obtain ⟨f₁, hf₁, hf₁'⟩ := hasFDerivAt_slope_chord hp hq hd
  obtain ⟨f₂, hf₂, hf₂'⟩ := hasFDerivAt_slope_chord hp hr hd'
  have hF : HasFDerivAt
      (fun z : ℝ × ℝ => slope (chord p q (s, z.1)) - slope (chord p r (s, z.2)))
      (f₁.comp ((0 : ℝ × ℝ →L[ℝ] ℝ).prod (.fst ℝ ℝ ℝ)) -
        f₂.comp ((0 : ℝ × ℝ →L[ℝ] ℝ).prod (.snd ℝ ℝ ℝ))) y :=
    (hf₁.comp (f := fun z : ℝ × ℝ => (s, z.1)) y
      ((hasFDerivAt_const s y).prodMk hasFDerivAt_fst)).sub
      (hf₂.comp (f := fun z : ℝ × ℝ => (s, z.2)) y
        ((hasFDerivAt_const s y).prodMk hasFDerivAt_snd))
  refine (hF.eventually_ne (c := (0 : ℝ × ℝ)) ?_).mono fun z hz hzA => ?_
  · set f := f₁.comp ((0 : ℝ × ℝ →L[ℝ] ℝ).prod (.fst ℝ ℝ ℝ)) -
      f₂.comp ((0 : ℝ × ℝ →L[ℝ] ℝ).prod (.snd ℝ ℝ ℝ)) with hf
    suffices hker : ∀ h, f h = 0 → h = 0 by
      obtain ⟨C, -, hC⟩ := LinearMap.exists_antilipschitzWith f.toLinearMap
        (LinearMap.ker_eq_bot'.2 hker)
      exact ⟨C, hC⟩
    intro h hh
    rw [scaledTilt_eq hd, scaledTilt_eq hd] at hcross
    set a := tilt (slope (chord p q (s, y.1))) (deriv q y.1) with ha
    set b := tilt (slope (chord p q (s, y.1))) (deriv r y.2) with hb
    simp [hf, hf₁', hf₂', ← hslope, ← hb] at hh
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 hh
    simp [Link.planeCross] at e₁ e₂ hcross
    have hab : a.1 * b.2 - a.2 * b.1 ≠ 0 := fun h0 => hcross (by
      linear_combination h0 * (chord p q (s, y.1) 2) ^ 2)
    have k₁ : (chord p q (s, y.1) 2)⁻¹ * h.1 * (a.1 * b.2 - a.2 * b.1) = 0 := by
      linear_combination b.2 * e₁ - b.1 * e₂
    have k₂ : (chord p r (s, y.2) 2)⁻¹ * h.2 * (a.1 * b.2 - a.2 * b.1) = 0 := by
      linear_combination a.2 * e₁ - a.1 * e₂
    simp [hab, hd, hd'] at k₁ k₂
    exact Prod.ext k₁ k₂
  · obtain ⟨hz₀, hz₁⟩ := hzA
    simp only [ne_eq, mul_eq_zero, not_or] at hz₁
    rw [scaledTilt_eq hz₁.1.1] at hz₀
    exact hz (sub_eq_zero.2 (eq_slope_of_tilt_eq_zero hz₁.1.2
      ((smul_eq_zero.1 hz₀).resolve_left hz₁.1.1)))

/-- The directions of the trisecants that project to transversal double points form a null
set. -/
lemma volume_trisecantSlopes (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q) (hr : ContDiff ℝ ∞ r) :
    volume ((fun x => slope (chord p q x)) ''
      {x | ∃ u, (x.1, x.2, u) ∈ goodTriple p q r}) = 0 := by
  let g : ℝ × ℝ × ℝ → ℝ := fun x =>
    chord p q (x.1, x.2.1) 2 * chord p r (x.1, x.2.2) 2 *
      Link.planeCross (scaledTilt (chord p q (x.1, x.2.1)) (deriv q x.2.1))
        (scaledTilt (chord p q (x.1, x.2.1)) (deriv r x.2.2))
  let K : ℕ → Set (ℝ × ℝ × ℝ) := fun n => Metric.closedBall 0 n ∩
    {x | scaledTilt (chord p q (x.1, x.2.1)) (chord p r (x.1, x.2.2)) = 0 ∧
      ((n : ℝ) + 1)⁻¹ ≤ |g x|}
  let π₁₂ : ℝ × ℝ × ℝ → ℝ × ℝ := fun x => (x.1, x.2.1)
  have hg : Continuous g := by
    have := hp.continuous; have := hq.continuous; have := hr.continuous
    have := (contDiff_infty_iff_deriv.1 hq).2.continuous
    have := (contDiff_infty_iff_deriv.1 hr).2.continuous
    simp only [g, Link.planeCross, scaledTilt, chord]
    fun_prop
  have hK : ∀ n, IsCompact (K n) := fun n => by
    refine (isCompact_closedBall _ _).inter_right (.inter (isClosed_eq ?_ continuous_const)
      (isClosed_le continuous_const hg.abs))
    have := hp.continuous; have := hq.continuous; have := hr.continuous
    simp only [scaledTilt, chord]
    fun_prop
  have hnull : ∀ n, volume (π₁₂ '' K n) = 0 := fun n => by
    have hm : MeasurableSet (π₁₂ '' K n) :=
      ((hK n).image (by fun_prop)).measurableSet
    rw [Measure.volume_eq_prod, Measure.measure_prod_null hm]
    refine Filter.Eventually.of_forall fun s => ?_
    refine Set.Countable.measure_zero (((countable_slice_goodTriple hp hq hr s).image
      Prod.fst).mono ?_) volume
    rintro t ⟨⟨s', t', u⟩, ⟨-, he, hle⟩, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
    refine ⟨(t', u), ⟨he, fun h0 => ?_⟩, rfl⟩
    have : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
    rw [show g (s', t', u) = 0 from h0, abs_zero] at hle
    linarith
  refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume ?_
    (measure_mono_null ?_ (measure_iUnion_null hnull))
  · rintro x ⟨u, -, hx⟩
    simp only [ne_eq, mul_eq_zero, not_or] at hx
    obtain ⟨f, hf, -⟩ := hasFDerivAt_slope_chord hp hq hx.1.1
    exact hf.differentiableAt.differentiableWithinAt
  · rintro ⟨s, t⟩ ⟨u, he, hne⟩
    have hpos : 0 < |g (s, t, u)| := abs_pos.2 hne
    obtain ⟨n, hn⟩ := exists_nat_ge (max ‖(s, t, u)‖ |g (s, t, u)|⁻¹)
    refine mem_iUnion.2 ⟨n, (s, t, u), ⟨?_, he, ?_⟩, rfl⟩
    · simpa using le_of_max_le_left hn
    · refine inv_le_of_inv_le₀ hpos ?_
      linarith [le_of_max_le_right hn]

/-- The shear that carries the direction `(-v.1, -v.2, 1)` to the vertical one. -/
def shearBy (v : ℝ × ℝ) (x : Space) : Space := !₂[x 0 + v.1 * x 2, x 1 + v.2 * x 2, x 2]

lemma shearBy_shearBy (v w : ℝ × ℝ) (x : Space) :
    shearBy v (shearBy w x) = shearBy (v + w) x := by
  ext j; fin_cases j <;> simp [shearBy] <;> ring

lemma shearBy_zero (x : Space) : shearBy 0 x = x := by
  ext j; fin_cases j <;> simp [shearBy]

/-- The shears by the multiples of `v`, as an ambient isotopy. -/
def shearIsotopy (v : ℝ × ℝ) : AmbientIsotopy where
  toFun t := shearBy (t • v)
  invFun t := shearBy (-(t • v))
  smooth := contDiff_euclidean.2 fun j => by
    fin_cases j <;> simp [shearBy, Function.uncurry_def] <;> fun_prop
  smooth_inv := contDiff_euclidean.2 fun j => by
    fin_cases j <;> simp [shearBy, Function.uncurry_def] <;> fun_prop
  left_inv t x := by rw [shearBy_shearBy, neg_add_cancel, shearBy_zero]
  right_inv t x := by rw [shearBy_shearBy, add_neg_cancel, shearBy_zero]
  map_zero x := by rw [zero_smul, shearBy_zero]

/-- The link moved by a shear. -/
def shearLink (L : Link) (v : ℝ × ℝ) : Link where
  numComponents := L.numComponents
  curve i t := shearBy v (L.curve i t)
  smooth i := contDiff_euclidean.2 fun j => by
    have := contDiff_euclidean.1 (L.smooth i)
    fin_cases j <;> simp [shearBy] <;> fun_prop
  periodic i t := congrArg (shearBy v) (L.periodic i t)
  deriv_ne_zero i t h := by
    have hd := ((L.smooth i).differentiable (by simp) t).hasDerivAt
    let f : Space →L[ℝ] Space := LinearMap.toContinuousLinearMap
      { toFun := shearBy v
        map_add' := fun a b => by ext j; fin_cases j <;> simp [shearBy] <;> ring
        map_smul' := fun c a => by ext j; fin_cases j <;> simp [shearBy] <;> ring }
    have hlin : HasFDerivAt (shearBy v) f (L.curve i t) := f.hasFDerivAt
    have he : deriv (fun u => shearBy v (L.curve i u)) t = shearBy v (deriv (L.curve i) t) :=
      (hlin.comp_hasDerivAt t hd).deriv
    rw [he] at h
    refine L.deriv_ne_zero i t ?_
    have := congrArg (shearBy (-v)) h
    rw [shearBy_shearBy, neg_add_cancel, shearBy_zero] at this
    rw [this]
    ext j; fin_cases j <;> simp [shearBy]
  eq_imp i j s t h := L.eq_imp i j s t <| by
    simpa [shearBy_shearBy, shearBy_zero] using congrArg (shearBy (-v)) h

lemma isIsotopic_shearLink (L : Link) (v : ℝ × ℝ) : L.IsIsotopic (shearLink L v) :=
  ⟨Equiv.refl _, shearIsotopy v, fun _ => .id, fun i t => by
    show shearBy ((1 : ℝ) • v) (L.curve i t) = shearBy v (L.curve i t)
    rw [one_smul]⟩

lemma shadow_shearLink (L : Link) (v : ℝ × ℝ) (i : Fin L.numComponents) (t : ℝ) :
    (shearLink L v).shadow i t = tilt v (L.curve i t) := by
  simp [Link.shadow, shearLink, shearBy, tilt]

lemma deriv_shadow_shearLink (L : Link) (v : ℝ × ℝ) (i : Fin L.numComponents) (t : ℝ) :
    deriv ((shearLink L v).shadow i) t = tilt v (deriv (L.curve i) t) := by
  have hd := ((L.smooth i).differentiable (by simp) t).hasDerivAt
  have hc : ∀ j : Fin 3, HasDerivAt (fun u => L.curve i u j) (deriv (L.curve i) t j) t :=
    fun j => (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt t hd
  rw [funext (shadow_shearLink L v i)]
  exact (((hc 0).add ((hc 2).const_mul v.1)).prodMk ((hc 1).add ((hc 2).const_mul v.2))).deriv

lemma tilt_sub (v : ℝ × ℝ) (x y : Space) : tilt v (x - y) = tilt v x - tilt v y := by
  simp [tilt]; exact ⟨by ring, by ring⟩

/-- The shears that do not put a link in general position form a null set. -/
theorem volume_not_isGeneric_shearLink (L : Link) :
    volume {v | ¬ (shearLink L v).IsGeneric} = 0 := by
  let T (i : Fin L.numComponents) : Set (ℝ × ℝ) :=
    (fun t => slope (deriv (L.curve i) t)) '' {t | deriv (L.curve i) t 2 ≠ 0}
  let C (i j : Fin L.numComponents) : Set (ℝ × ℝ) :=
    (fun x => slope (chord (L.curve i) (L.curve j) x)) ''
      {x | chord (L.curve i) (L.curve j) x 2 ≠ 0 ∧ Link.planeCross
        (tilt (slope (chord (L.curve i) (L.curve j) x)) (deriv (L.curve i) x.1))
        (tilt (slope (chord (L.curve i) (L.curve j) x)) (deriv (L.curve j) x.2)) = 0}
  let R (i j k : Fin L.numComponents) : Set (ℝ × ℝ) :=
    (fun x => slope (chord (L.curve i) (L.curve j) x)) ''
      {x | ∃ u, (x.1, x.2, u) ∈ goodTriple (L.curve i) (L.curve j) (L.curve k)}
  refine measure_mono_null
    (t := (⋃ i, T i) ∪ (⋃ i, ⋃ j, C i j) ∪ ⋃ i, ⋃ j, ⋃ k, R i j k) (fun v hgen => ?_)
    (measure_union_null (measure_union_null ?_ ?_) ?_)
  rotate_left
  · exact measure_iUnion_null fun i => volume_tangentSlopes (L.smooth i)
  · exact measure_iUnion_null fun i => measure_iUnion_null fun j =>
      volume_tangentialSlopes (L.smooth i) (L.smooth j)
  · exact measure_iUnion_null fun i => measure_iUnion_null fun j =>
      measure_iUnion_null fun k => volume_trisecantSlopes (L.smooth i) (L.smooth j) (L.smooth k)
  by_contra hv
  simp only [mem_union, mem_iUnion, not_or, not_exists] at hv
  obtain ⟨⟨hT, hC⟩, hR⟩ := hv
  have htrans : ∀ p q : Fin L.numComponents × ℝ, p.2 ∈ Ico (0 : ℝ) 1 → q.2 ∈ Ico (0 : ℝ) 1 →
      p ≠ q → tilt v (L.curve p.1 p.2) = tilt v (L.curve q.1 q.2) →
      chord (L.curve p.1) (L.curve q.1) (p.2, q.2) 2 ≠ 0 ∧
        v = slope (chord (L.curve p.1) (L.curve q.1) (p.2, q.2)) ∧
        Link.planeCross (tilt v (deriv (L.curve p.1) p.2))
          (tilt v (deriv (L.curve q.1) q.2)) ≠ 0 := by
    intro p q hp hq hne h
    have hne' : chord (L.curve p.1) (L.curve q.1) (p.2, q.2) ≠ 0 := by
      intro h0
      obtain ⟨e, k, hk⟩ := L.eq_imp _ _ _ _ (sub_eq_zero.1 h0)
      refine hne (Prod.ext e ?_)
      have h₁ : (k : ℝ) < (1 : ℤ) := by push_cast; linarith [hp.1, hq.2]
      have h₂ : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith [hp.2, hq.1]
      have := Int.cast_lt.1 h₁
      have := Int.cast_lt.1 h₂
      obtain rfl : k = 0 := by omega
      simpa using hk.symm
    have h0 : tilt v (chord (L.curve p.1) (L.curve q.1) (p.2, q.2)) = 0 := by
      rw [chord, tilt_sub, h, sub_self]
    have h₂ := ne_zero_of_tilt_eq_zero hne' h0
    have hv' := eq_slope_of_tilt_eq_zero h₂ h0
    refine ⟨h₂, hv', fun hcross => hC p.1 q.1 ⟨(p.2, q.2), ⟨h₂, ?_⟩, hv'.symm⟩⟩
    rw [← hv']
    exact hcross
  refine hgen ⟨fun i t h => ?_, ?_, ?_⟩
  · replace h := (deriv_shadow_shearLink L v i t).symm.trans h
    have h₂ := ne_zero_of_tilt_eq_zero (L.deriv_ne_zero i t) h
    exact hT i ⟨t, h₂, (eq_slope_of_tilt_eq_zero h₂ h).symm⟩
  · intro p q r hp hq hr h₁ h₂
    change Fin L.numComponents × ℝ at p q r
    replace h₁ : tilt v (L.curve p.1 p.2) = tilt v (L.curve q.1 q.2) :=
      ((shadow_shearLink L v p.1 p.2).symm.trans h₁).trans (shadow_shearLink L v q.1 q.2)
    replace h₂ : tilt v (L.curve p.1 p.2) = tilt v (L.curve r.1 r.2) :=
      ((shadow_shearLink L v p.1 p.2).symm.trans h₂).trans (shadow_shearLink L v r.1 r.2)
    by_contra hne
    simp only [not_or] at hne
    obtain ⟨hpq, hpr, hqr⟩ := hne
    obtain ⟨a₁, a₂, -⟩ := htrans p q hp hq hpq h₁
    obtain ⟨b₁, b₂, -⟩ := htrans p r hp hr hpr h₂
    obtain ⟨-, -, c₃⟩ := htrans q r hq hr hqr (h₁.symm.trans h₂)
    refine hR p.1 q.1 r.1 ⟨(p.2, q.2), ⟨r.2, ?_, ?_⟩, a₂.symm⟩
    · rw [scaledTilt_eq a₁, ← a₂, b₂, tilt_slope b₁, smul_zero]
    · simp only [ne_eq, mul_eq_zero, a₁, b₁, false_or]
      rw [scaledTilt_eq a₁, scaledTilt_eq a₁, ← a₂]
      intro hz
      refine c₃ (mul_left_cancel₀ (pow_ne_zero 2 a₁) ?_)
      rw [mul_zero, ← hz]
      simp [Link.planeCross]
      ring
  · intro p q hp hq hne h
    change Fin L.numComponents × ℝ at p q
    replace h : tilt v (L.curve p.1 p.2) = tilt v (L.curve q.1 q.2) :=
      ((shadow_shearLink L v p.1 p.2).symm.trans h).trans (shadow_shearLink L v q.1 q.2)
    erw [deriv_shadow_shearLink, deriv_shadow_shearLink]
    exact (htrans p q hp hq hne h).2.2

/-- Every non-empty open set of shears contains one that puts a link in general position. -/
theorem exists_mem_isGeneric_shearLink (L : Link) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hne : U.Nonempty) : ∃ v ∈ U, (shearLink L v).IsGeneric := by
  by_contra h
  simp only [not_exists, not_and] at h
  exact (hU.measure_pos volume hne).ne'
    (measure_mono_null (fun v hv => h v hv) (volume_not_isGeneric_shearLink L))

/-- Every link has an isotopic one in general position. -/
theorem _root_.Port.Link.exists_isIsotopic_isGeneric (L : Link) :
    ∃ L' : Link, L.IsIsotopic L' ∧ L'.IsGeneric :=
  let ⟨v, _, hv⟩ := exists_mem_isGeneric_shearLink L isOpen_univ univ_nonempty
  ⟨shearLink L v, isIsotopic_shearLink L v, hv⟩

end Port.GeneralPosition
