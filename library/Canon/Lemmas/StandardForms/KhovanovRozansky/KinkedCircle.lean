/-
A closed curve with one kink, isotopic to a round circle.
-/
import Canon.Lemmas.Tangle.Examples
import Canon.Lemmas.Tangle.GraphDiagram
import Canon.Lemmas.Tangle.Isotopy
import Canon.Lemmas.Tangle.PresentsPlanar
import Canon.Tangle.EvenTangle
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The circle with one kink

The closed curve `θ ↦ (cos θ, sin θ, sin 2θ)`, shrunk into a box, is an unknot whose projection to
the `(x, z)`-plane has exactly one double point.  The curves
`θ ↦ (cos θ, u sin θ, (1 - u) sin θ + u sin 2θ)` join it to the round circle of the plane `y = 0`.
So one tangle without end points has a diagram without crossings and a diagram with one crossing.

## Main results

* `StandardForms.KhovanovRozansky.twistedCircle`: the family of tangles.
* `StandardForms.KhovanovRozansky.crossings_twistedCircle_one`: its last member has one crossing.
* `StandardForms.KhovanovRozansky.exists_presents_circle_kinked`: the two diagram codes.
-/

open Set TangleB
open scoped ContDiff Real

namespace StandardForms.KhovanovRozansky

/-- The curve `θ ↦ (cos θ, u sin θ, (1 - u) sin θ + u sin 2θ)`, of radius `1/8` about the point
`(1, 0, 1/2)`, with `θ = 2πt`. -/
noncomputable def twistCurve (u t : ℝ) : ℝ × ℝ × ℝ :=
  (1 + 1 / 8 * Real.cos (2 * π * t), 1 / 8 * u * Real.sin (2 * π * t),
    1 / 2 + 1 / 8 * ((1 - u) * Real.sin (2 * π * t) + u * Real.sin (2 * (2 * π * t))))

/-- The twisted circle is jointly smooth in the amount of twist and the parameter. -/
theorem contDiff_twistCurve_uncurry :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => twistCurve p.1 p.2 := by
  unfold twistCurve
  fun_prop

/-- The twisted circle is smooth. -/
theorem contDiff_twistCurve (u : ℝ) : ContDiff ℝ ∞ (twistCurve u) := by
  unfold twistCurve
  fun_prop

/-- The twisted circle has period `1`. -/
theorem twistCurve_periodic (u : ℝ) : Function.Periodic (twistCurve u) 1 := by
  intro t
  have h1 : 2 * π * (t + 1) = 2 * π * t + 2 * π := by ring
  have h2 : 2 * (2 * π * t + 2 * π) =
      2 * (2 * π * t) + 2 * π + 2 * π := by ring
  simp only [twistCurve, h1, h2, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The velocity of the twisted circle. -/
theorem hasDerivAt_twistCurve (u t : ℝ) :
    HasDerivAt (twistCurve u)
      (-(π / 4) * Real.sin (2 * π * t), π / 4 * u * Real.cos (2 * π * t),
        π / 4 * ((1 - u) * Real.cos (2 * π * t) + 2 * u * Real.cos (2 * (2 * π * t)))) t := by
  have h1 : HasDerivAt (fun t : ℝ => 2 * π * t) (2 * π) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * π)
  have hc := h1.cos
  have hs := h1.sin
  have hs2 := (h1.const_mul 2).sin
  have hx : HasDerivAt (fun t : ℝ => 1 + 1 / 8 * Real.cos (2 * π * t))
      (-(π / 4) * Real.sin (2 * π * t)) t :=
    ((hc.const_mul (1 / 8)).const_add 1).congr_deriv (by ring)
  have hy : HasDerivAt (fun t : ℝ => 1 / 8 * u * Real.sin (2 * π * t))
      (π / 4 * u * Real.cos (2 * π * t)) t :=
    (hs.const_mul (1 / 8 * u)).congr_deriv (by ring)
  have hz : HasDerivAt (fun t : ℝ => 1 / 2 + 1 / 8 * ((1 - u) * Real.sin (2 * π * t) +
        u * Real.sin (2 * (2 * π * t))))
      (π / 4 * ((1 - u) * Real.cos (2 * π * t) + 2 * u * Real.cos (2 * (2 * π * t)))) t :=
    ((((hs.const_mul (1 - u)).add (hs2.const_mul u)).const_mul (1 / 8)).const_add (1 / 2)
      ).congr_deriv (by ring)
  exact hx.prodMk (hy.prodMk hz)

/-- Where the sine vanishes, the cosine is `1` or `-1` and the cosine of twice the angle is
`1`. -/
theorem cos_of_sin_eq_zero {θ : ℝ} (h : Real.sin θ = 0) :
    (Real.cos θ = 1 ∨ Real.cos θ = -1) ∧ Real.cos (2 * θ) = 1 := by
  have hc : Real.cos θ ^ 2 = 1 := by
    have h1 := Real.sin_sq_add_cos_sq θ
    rw [h] at h1
    linarith
  exact ⟨sq_eq_one_iff.1 hc, by rw [Real.cos_two_mul]; linarith⟩

/-- Where the cosine vanishes, the sine is `1` or `-1` and the cosine of twice the angle is
`-1`. -/
theorem sin_of_cos_eq_zero {θ : ℝ} (h : Real.cos θ = 0) :
    (Real.sin θ = 1 ∨ Real.sin θ = -1) ∧ Real.cos (2 * θ) = -1 := by
  have hc : Real.sin θ ^ 2 = 1 := by
    have h1 := Real.sin_sq_add_cos_sq θ
    rw [h] at h1
    linarith
  exact ⟨sq_eq_one_iff.1 hc, by rw [Real.cos_two_mul, h]; norm_num⟩

/-- The twisted circle is immersed. -/
theorem deriv_twistCurve_ne_zero (u t : ℝ) : deriv (twistCurve u) t ≠ 0 := by
  rw [(hasDerivAt_twistCurve u t).deriv]
  intro h
  simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, mul_eq_zero] at h
  obtain ⟨hx, hy, hz⟩ := h
  have hp : π / 4 ≠ 0 := by positivity
  have hs : Real.sin (2 * π * t) = 0 := hx.resolve_left (neg_ne_zero.2 hp)
  obtain ⟨hc | hc, hc2⟩ := cos_of_sin_eq_zero hs <;>
    · simp only [hc, hc2, mul_neg, mul_one] at hy hz
      rcases hy with (hy | hy) | hy
      · exact hp hy
      · subst hy
        rcases hz with hz | hz
        · exact hp hz
        · norm_num at hz
      · norm_num at hy

/-- The twisted circle passes through no point twice. -/
theorem twistCurve_injOn (u : ℝ) : InjOn (twistCurve u) (Ico (0 : ℝ) 1) := by
  intro t ht t' ht' e
  simp only [twistCurve, Prod.ext_iff] at e
  obtain ⟨hx, hy, hz⟩ := e
  refine Curve.circle_injOn 1 0 (r := (1 / 8 : ℝ)) (by norm_num) ht ht' ?_
  have hs : Real.sin (2 * π * t) = Real.sin (2 * π * t') := by
    rcases eq_or_ne u 0 with rfl | hu
    · linarith
    · exact mul_left_cancel₀ (mul_ne_zero (by norm_num) hu) hy
  simp only [Curve.circle, Prod.ext_iff]
  exact ⟨hx, trivial, by linarith⟩

/-- A twisted circle with a twist between `0` and `1` lies in the box of width `2` and height
`1`. -/
theorem twistCurve_mem_openBox {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) (t : ℝ) :
    twistCurve u t ∈ openBox 2 1 := by
  have c1 := Real.neg_one_le_cos (2 * π * t)
  have c2 := Real.cos_le_one (2 * π * t)
  have s1 := Real.neg_one_le_sin (2 * π * t)
  have s2 := Real.sin_le_one (2 * π * t)
  have d1 := Real.neg_one_le_sin (2 * (2 * π * t))
  have d2 := Real.sin_le_one (2 * (2 * π * t))
  simp only [twistCurve, openBox, mem_ofPred_eq]
  refine ⟨by linarith, by linarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-- The family of tangles without end points given by the twisted circles: the round circle for
`s ≤ 0` and the circle with one kink for `1 ≤ s`. -/
noncomputable def twistedCircle (s : ℝ) : TangleB 0 1 where
  width := 2
  height := 1
  width_pos := two_pos
  height_pos := one_pos
  arc := fun i => i.elim0
  circle := fun _ => twistCurve (Real.smoothTransition s)
  arc_contDiff := fun i => i.elim0
  circle_contDiff := fun _ => contDiff_twistCurve _
  circle_periodic := fun _ => twistCurve_periodic _
  arc_deriv_ne_zero := fun i => i.elim0
  circle_deriv_ne_zero := fun _ t => deriv_twistCurve_ne_zero _ t
  arc_injective := fun i => i.elim0
  circle_injective := fun j j' _ ht _ ht' e =>
    ⟨Subsingleton.elim j j', twistCurve_injOn _ ht ht' e⟩
  arc_ne_circle := fun i => i.elim0
  arc_mem_openBox := fun i => i.elim0
  circle_mem_openBox := fun _ t =>
    twistCurve_mem_openBox (Real.smoothTransition.nonneg s) (Real.smoothTransition.le_one s) t
  arc_zero_mem := fun i => i.elim0
  arc_one_mem := fun i => i.elim0

/-- The round circle and the circle with one kink are isotopic. -/
theorem fixedEndIsotopic_twistedCircle : (twistedCircle 0).FixedEndIsotopic (twistedCircle 1) := by
  refine ⟨twistedCircle, ⟨fun _ => rfl, fun _ => rfl, fun i => i.elim0, fun _ => ?_⟩,
    fun _ i => i.elim0, IsReparam.refl _, IsReparam.refl _⟩
  exact contDiff_twistCurve_uncurry.comp
    ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)

/-- A point of the carrier of a member of the family is a point of the curve. -/
theorem exists_of_mem_carrier {s : ℝ} {p : ℝ × ℝ × ℝ} (hp : p ∈ (twistedCircle s).carrier) :
    ∃ t, twistCurve (Real.smoothTransition s) t = p := by
  rcases hp with hp | hp
  · obtain ⟨i, -⟩ := mem_iUnion.1 hp
    exact i.elim0
  · obtain ⟨_, t, ht⟩ := mem_iUnion.1 hp
    exact ⟨t, ht⟩

/-- A jet of a member of the family is a point of the curve with its velocity. -/
theorem exists_of_mem_jets {s : ℝ} {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}
    (hj : j ∈ (twistedCircle s).jets) :
    ∃ t, j = (twistCurve (Real.smoothTransition s) t,
      deriv (twistCurve (Real.smoothTransition s)) t) := by
  rcases hj with ⟨i, -⟩ | ⟨_, t, ht⟩
  · exact i.elim0
  · exact ⟨t, ht⟩

/-- The first member of the family is planar and in generic position, without crossings. -/
theorem hasGenericProjection_and_crossings_twistedCircle_zero :
    (twistedCircle 0).HasGenericProjection ∧ (twistedCircle 0).crossings = ∅ := by
  have hp : ∀ p ∈ (twistedCircle 0).carrier, p.2.1 = 0 := by
    intro p hp
    obtain ⟨t, rfl⟩ := exists_of_mem_carrier hp
    simp [twistCurve, Real.smoothTransition.zero]
  refine ⟨hasGenericProjection_of_planar hp fun j hj => ?_, crossings_eq_empty_of_planar hp⟩
  obtain ⟨t, rfl⟩ := exists_of_mem_jets hj
  refine ⟨?_, deriv_twistCurve_ne_zero _ t⟩
  show (deriv (twistCurve _) t).2.1 = 0
  rw [(hasDerivAt_twistCurve _ t).deriv]
  simp [Real.smoothTransition.zero]

/-- Two different points of the fully twisted circle over one point of the plane have cosine `0`
and different sines, and lie over `(1, 1/2)`. -/
theorem cos_eq_zero_of_proj_eq {t t' : ℝ} (hne : twistCurve 1 t ≠ twistCurve 1 t')
    (h : proj (twistCurve 1 t) = proj (twistCurve 1 t')) :
    Real.cos (2 * π * t) = 0 ∧ Real.cos (2 * π * t') = 0 ∧
      Real.sin (2 * π * t) ≠ Real.sin (2 * π * t') ∧ proj (twistCurve 1 t) = (1, 1 / 2) := by
  simp only [twistCurve, proj, Prod.ext_iff] at h
  obtain ⟨hx, hz⟩ := h
  have hc : Real.cos (2 * π * t) = Real.cos (2 * π * t') := by linarith
  rw [Real.sin_two_mul, Real.sin_two_mul, hc] at hz
  have hs : Real.sin (2 * π * t) ≠ Real.sin (2 * π * t') := by
    intro hs
    apply hne
    simp only [twistCurve, Real.sin_two_mul, hc, hs]
  have h0 : Real.cos (2 * π * t') = 0 := by
    by_contra hne0
    apply hs
    have hm : Real.cos (2 * π * t') * (Real.sin (2 * π * t) - Real.sin (2 * π * t')) = 0 := by
      linarith
    exact sub_eq_zero.1 ((mul_eq_zero.1 hm).resolve_left hne0)
  have h0' : Real.cos (2 * π * t) = 0 := hc.trans h0
  refine ⟨h0', h0, hs, ?_⟩
  simp [twistCurve, proj, Real.sin_two_mul, h0']

/-- The circle with one kink is in generic position. -/
theorem hasGenericProjection_twistedCircle_one : (twistedCircle 1).HasGenericProjection := by
  have hp : π / 4 ≠ 0 := by positivity
  refine ⟨fun j hj h => ?_, fun j hj j' hj' hne h => ?_, fun p hp' q hq' r hr' h h' => ?_⟩
  · obtain ⟨t, rfl⟩ := exists_of_mem_jets hj
    rw [Real.smoothTransition.one, (hasDerivAt_twistCurve 1 t).deriv] at h
    simp only [proj, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, mul_eq_zero] at h
    obtain ⟨hx, hz⟩ := h
    obtain ⟨-, hc2⟩ := cos_of_sin_eq_zero (hx.resolve_left (neg_ne_zero.2 hp))
    rw [hc2] at hz
    rcases hz with hz | hz
    · exact hp hz
    · norm_num at hz
  · obtain ⟨t, rfl⟩ := exists_of_mem_jets hj
    obtain ⟨t', rfl⟩ := exists_of_mem_jets hj'
    rw [Real.smoothTransition.one] at hne h ⊢
    obtain ⟨h0, h0', hs, -⟩ := cos_eq_zero_of_proj_eq hne h
    obtain ⟨-, hc2⟩ := sin_of_cos_eq_zero h0
    obtain ⟨-, hc2'⟩ := sin_of_cos_eq_zero h0'
    rw [(hasDerivAt_twistCurve 1 t).deriv, (hasDerivAt_twistCurve 1 t').deriv]
    simp only [det2, proj, h0, h0', hc2, hc2', sub_self, zero_mul, zero_add, mul_one, mul_neg]
    intro hd
    have hm : π / 4 * (π / 4) * (Real.sin (2 * π * t) - Real.sin (2 * π * t')) = 0 := by
      linarith
    exact hs (sub_eq_zero.1 ((mul_eq_zero.1 hm).resolve_left (mul_ne_zero hp hp)))
  · obtain ⟨t, rfl⟩ := exists_of_mem_carrier hp'
    obtain ⟨t', rfl⟩ := exists_of_mem_carrier hq'
    obtain ⟨t'', rfl⟩ := exists_of_mem_carrier hr'
    rw [Real.smoothTransition.one] at h h' ⊢
    by_contra hcon
    push Not at hcon
    obtain ⟨h0, h0', hs, -⟩ := cos_eq_zero_of_proj_eq hcon.1 h
    obtain ⟨-, h0'', hs', -⟩ := cos_eq_zero_of_proj_eq hcon.2.1 h'
    obtain ⟨-, -, hs'', -⟩ := cos_eq_zero_of_proj_eq hcon.2.2 (h.trans h')
    obtain ⟨e | e, -⟩ := sin_of_cos_eq_zero h0 <;> obtain ⟨e' | e', -⟩ := sin_of_cos_eq_zero h0' <;>
      obtain ⟨e'' | e'', -⟩ := sin_of_cos_eq_zero h0'' <;>
      rw [e, e'] at hs <;> rw [e', e''] at hs' <;> rw [e, e''] at hs'' <;>
      first
        | exact hs rfl
        | exact hs' rfl
        | exact hs'' rfl

/-- The circle with one kink has exactly one crossing. -/
theorem crossings_twistedCircle_one : (twistedCircle 1).crossings = {(1, 1 / 2)} := by
  ext c
  rw [mem_singleton_iff]
  constructor
  · rintro ⟨p, hp, q, hq, hne, rfl, h⟩
    obtain ⟨t, rfl⟩ := exists_of_mem_carrier hp
    obtain ⟨t', rfl⟩ := exists_of_mem_carrier hq
    rw [Real.smoothTransition.one] at hne h ⊢
    exact (cos_eq_zero_of_proj_eq hne h.symm).2.2.2
  · rintro rfl
    have m : ∀ t, twistCurve 1 t ∈ (twistedCircle 1).carrier := fun t =>
      Or.inr (mem_iUnion.2 ⟨0, t, by
        show twistCurve (Real.smoothTransition 1) t = _
        rw [Real.smoothTransition.one]⟩)
    have hs1 : Real.sin (2 * π * (1 / 4)) = 1 := by
      rw [show 2 * π * (1 / 4) = π / 2 by ring, Real.sin_pi_div_two]
    have hc1 : Real.cos (2 * π * (1 / 4)) = 0 := by
      rw [show 2 * π * (1 / 4) = π / 2 by ring, Real.cos_pi_div_two]
    have hs3 : Real.sin (2 * π * (3 / 4)) = -1 := by
      rw [show 2 * π * (3 / 4) = π / 2 + π by ring, Real.sin_add_pi, Real.sin_pi_div_two]
    have hc3 : Real.cos (2 * π * (3 / 4)) = 0 := by
      rw [show 2 * π * (3 / 4) = π / 2 + π by ring, Real.cos_add_pi, Real.cos_pi_div_two,
        neg_zero]
    refine ⟨_, m (1 / 4), _, m (3 / 4), ?_, ?_, ?_⟩
    · intro e
      simp only [twistCurve, hs1, hs3, Prod.ext_iff] at e
      norm_num at e
    · simp only [twistCurve, proj, Real.sin_two_mul, hc1]
      norm_num
    · simp only [twistCurve, proj, Real.sin_two_mul, hc3]
      norm_num

/-- A member of the family is an even tangle without end points. -/
theorem isEvenTangle_twistedCircle (s : ℝ) : (twistedCircle s).IsEvenTangle 0 0 := by
  exact ⟨rfl, by simp [Set.range_eq_empty], fun i => i.elim0⟩

/-- Some tangle is fixed-end isotopic to a tangle with a diagram of one crossing and to a tangle
with a diagram of one circle without crossings. -/
theorem exists_presents_circle_kinked :
    ∃ (L : TangleB 0 1) (D D' : TangleB.PD 0 0) (o : D.Orientation) (o' : D'.Orientation),
      (∃ T : TangleB 0 1, L.FixedEndIsotopic T ∧ D.Presents o T) ∧
      (∃ T : TangleB 0 1, L.FixedEndIsotopic T ∧ D'.Presents o' T) ∧
      D.numCrossings = 0 ∧ D.loops = 1 ∧ D'.numCrossings = 1 := by
  obtain ⟨hg, hc⟩ := hasGenericProjection_and_crossings_twistedCircle_zero
  obtain ⟨D, o, hD⟩ :=
    TangleB.PD.exists_presents_of_isEvenTangle _ (isEvenTangle_twistedCircle 0) hg
  obtain ⟨D', o', hD'⟩ :=
    TangleB.PD.exists_presents_of_isEvenTangle _ (isEvenTangle_twistedCircle 1)
      hasGenericProjection_twistedCircle_one
  have count : ∀ {P : TangleB.PD 0 0} {q : P.Orientation} {T : TangleB 0 1},
      P.Presents q T → T.crossings.ncard = P.numCrossings := by
    rintro P q T ⟨-, comp, par, hm⟩
    have hb := hm.2.2.2.2.2.1
    rw [← hb.image_eq, hb.injOn.ncard_image, Set.ncard_univ, Nat.card_fin]
  refine ⟨twistedCircle 0, D, D', o, o', ⟨_, FixedEndIsotopic.refl _, hD⟩,
    ⟨_, fixedEndIsotopic_twistedCircle, hD'⟩, ?_, ?_, ?_⟩
  · have := count hD
    simpa [hc] using this.symm
  · obtain ⟨-, comp, par, hm⟩ := hD
    rw [hm.2.2.2.2.2.2.2.2.2.2.2.2.2, hc]
    have e : {j : Fin 1 // ∀ t, proj ((twistedCircle 0).circle j t) ∉ (∅ : Set (ℝ × ℝ))} ≃ Fin 1 :=
      Equiv.subtypeUnivEquiv fun j t => notMem_empty _
    rw [Nat.card_congr e, Nat.card_fin]
  · have := count hD'
    simpa [crossings_twistedCircle_one] using this.symm

end StandardForms.KhovanovRozansky
