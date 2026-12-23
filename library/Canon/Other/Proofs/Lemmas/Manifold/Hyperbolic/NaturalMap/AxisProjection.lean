import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.NaturalMap.IdealSphereAction
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Segments and projections to lines

Combinations of forms give the segment between two points and the projection to the line between
two ideal points, both continuous and carried along by the isometries.

## Main definitions

* `Canon.UpperHalfSpace3.segmentPoint`
* `Canon.UpperHalfSpace3.axisProjection`

## Main results

* `Canon.UpperHalfSpace3.dist_segmentPoint_le`
* `Canon.UpperHalfSpace3.axisProjection_segmentPoint`
* `Canon.UpperHalfSpace3.exists_segment`: the points of the axis of a dilation are carried by its
  powers into a compact null set.
-/

noncomputable section

namespace Canon.UpperHalfSpace3

/-- The point of the segment from `p` to `q` that divides their forms in the ratio `τ : 1 - τ`. -/
def segmentPoint (p q : UpperHalfSpace3) (τ : ℝ) : UpperHalfSpace3 :=
  rayPoint ((1 - τ) • lorentzPoint p + τ • lorentzPoint q)

/-- The nearest point of the line between two ideal points. -/
def axisProjection (l₁ l₂ : IdealSphere) (p : UpperHalfSpace3) : UpperHalfSpace3 :=
  rayPoint (formInner (lorentzPoint p) l₂.1 • l₁.1 + formInner (lorentzPoint p) l₁.1 • l₂.1)

open MeasureTheory Set

/-- The isometries carry the point of a form to the point of its image. -/
theorem map_rayPoint (e : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) {x : Fin 4 → ℝ}
    (hx : x ∈ timelike) : e (rayPoint x) = rayPoint (formAction e x) := by
  conv_rhs => rw [eq_smul_lorentzPoint hx, map_smul, formAction_lorentzPoint,
    rayPoint_smul_lorentzPoint (Real.sqrt_pos.2 (formInner_self_pos hx))]

/-- The form of the segment is timelike. -/
theorem segmentForm_mem_timelike (p q : UpperHalfSpace3) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    (1 - τ) • lorentzPoint p + τ • lorentzPoint q ∈ timelike :=
  convex_timelike (lorentzPoint_timelike p) (lorentzPoint_timelike q) (sub_nonneg.2 hτ.2) hτ.1
    (sub_add_cancel 1 τ)

/-- The segment depends continuously on its ends and the ratio. -/
theorem continuous_segmentPoint :
    Continuous fun z : (UpperHalfSpace3 × UpperHalfSpace3) × Icc (0 : ℝ) 1 =>
      segmentPoint z.1.1 z.1.2 z.2 := by
  refine continuousOn_rayPoint.comp_continuous ?_ fun z => segmentForm_mem_timelike _ _ z.2.2
  exact ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).smul
      (continuous_lorentzPoint.comp (continuous_fst.comp continuous_fst))).add
    ((continuous_subtype_val.comp continuous_snd).smul
      (continuous_lorentzPoint.comp (continuous_snd.comp continuous_fst)))

/-- The segment starts at its first point. -/
theorem segmentPoint_zero_left (p q : UpperHalfSpace3) : segmentPoint p q 0 = p := by
  simpa [segmentPoint] using rayPoint_smul_lorentzPoint one_pos p

/-- The segment stops at its second point. -/
theorem segmentPoint_one_right (p q : UpperHalfSpace3) : segmentPoint p q 1 = q := by
  simpa [segmentPoint] using rayPoint_smul_lorentzPoint one_pos q

/-- Segments between continuously moving points, divided continuously, move continuously. -/
theorem continuous_segmentPoint_comp {X : Type*} [TopologicalSpace X] {f f' : X → UpperHalfSpace3}
    {u : X → Icc (0 : ℝ) 1} (hf : Continuous f) (hf' : Continuous f') (hu : Continuous u) :
    Continuous fun x => segmentPoint (f x) (f' x) (u x) :=
  continuous_segmentPoint.comp (f := fun x => ((f x, f' x), u x)) ((hf.prodMk hf').prodMk hu)

/-- The isometries carry segments to segments. -/
theorem map_segmentPoint (e : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) (p q : UpperHalfSpace3) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) : e (segmentPoint p q τ) = segmentPoint (e p) (e q) τ := by
  rw [segmentPoint, map_rayPoint e (segmentForm_mem_timelike p q hτ), map_add, map_smul, map_smul,
    formAction_lorentzPoint, formAction_lorentzPoint, segmentPoint]

/-- A point of a segment is no farther from an end than the other end. -/
theorem dist_segmentPoint_le (p q : UpperHalfSpace3) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    dist (segmentPoint p q τ) q ≤ dist p q := by
  rw [← abs_of_nonneg (dist_nonneg (x := segmentPoint p q τ) (y := q)),
    ← abs_of_nonneg (dist_nonneg (x := p) (y := q)), ← Real.cosh_le_cosh]
  set x := (1 - τ) • lorentzPoint p + τ • lorentzPoint q with hxdef
  set C := Real.cosh (dist p q)
  have hC : 1 ≤ C := Real.one_le_cosh _
  have hx := segmentForm_mem_timelike p q hτ
  have hτ' := sub_nonneg.2 hτ.2
  have hxq : formInner x (lorentzPoint q) = (1 - τ) * C + τ := by
    rw [← formBilin_apply, hxdef, map_add, map_smul, map_smul]
    simp [formInner_lorentzPoint, C]
  have hxx : 1 ≤ formInner x x := by
    rw [← formBilin_apply, hxdef]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, formBilin_apply,
      formInner_lorentzPoint, dist_self, Real.cosh_zero, smul_eq_mul, dist_comm q p]
    nlinarith [mul_nonneg (mul_nonneg hτ' hτ.1) (sub_nonneg.2 hC)]
  have h := formInner_eq_cosh hx (lorentzPoint_timelike q)
  rw [formInner_lorentzPoint q q, dist_self, Real.cosh_zero, Real.sqrt_one, mul_one,
    ← one_smul ℝ (lorentzPoint q), rayPoint_smul_lorentzPoint one_pos, one_smul, hxq] at h
  show Real.cosh (dist (rayPoint x) q) ≤ C
  have h1 := le_mul_of_one_le_left (Real.cosh_pos (dist (rayPoint x) q)).le (Real.one_le_sqrt.2 hxx)
  nlinarith [mul_nonneg hτ.1 (sub_nonneg.2 hC)]

/-- A positive combination of two distinct ideal points is timelike. -/
theorem lineForm_mem_timelike {l₁ l₂ : IdealSphere} (hl : l₁ ≠ l₂) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) : a • l₁.1 + b • l₂.1 ∈ timelike := by
  have hd := IdealSphere.formInner_pos_of_ne hl
  obtain ⟨-, h₁, -, -⟩ := l₁.isConeForm
  obtain ⟨-, h₁', -, -⟩ := l₂.isConeForm
  have h := mul_pos (mul_pos ha hb) hd
  have hn := l₁.2.1
  have hn' := l₂.2.1
  simp only [formInner] at h hn hn'
  set z := a • l₁.1 + b • l₂.1 with hz
  have hsq : z 2 ^ 2 + z 3 ^ 2 < z 0 * z 1 := by
    simp only [hz, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination 2 * h - a ^ 2 * hn - b ^ 2 * hn'
  refine ⟨lt_of_le_of_ne (add_nonneg (mul_nonneg ha.le h₁) (mul_nonneg hb.le h₁')) fun e => ?_, hsq⟩
  rw [show z 1 = 0 from e.symm, mul_zero] at hsq
  exact absurd hsq (add_nonneg (sq_nonneg _) (sq_nonneg _)).not_gt

/-- The form of the projection is timelike. -/
theorem axisForm_mem_timelike {l₁ l₂ : IdealSphere} (hl : l₁ ≠ l₂) (p : UpperHalfSpace3) :
    formInner (lorentzPoint p) l₂.1 • l₁.1 + formInner (lorentzPoint p) l₁.1 • l₂.1 ∈ timelike :=
  lineForm_mem_timelike hl (l₂.formInner_pos p) (l₁.formInner_pos p)

/-- The projection to a line is continuous. -/
theorem continuous_axisProjection {l₁ l₂ : IdealSphere} (hl : l₁ ≠ l₂) :
    Continuous (axisProjection l₁ l₂) := by
  have hc : ∀ l : IdealSphere, Continuous fun p => formInner (lorentzPoint p) l.1 := fun l =>
    (formBilin.flip l.1).continuous_of_finiteDimensional.comp continuous_lorentzPoint
  exact continuousOn_rayPoint.comp_continuous
    (((hc l₂).smul continuous_const).add ((hc l₁).smul continuous_const)) (axisForm_mem_timelike hl)

/-- An isometry that fixes the ends of a line commutes with the projection to it. -/
theorem map_axisProjection {l₁ l₂ : IdealSphere} (hl : l₁ ≠ l₂)
    (e : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) (h₁ : e • l₁ = l₁) (h₂ : e • l₂ = l₂)
    (p : UpperHalfSpace3) : e (axisProjection l₁ l₂ p) = axisProjection l₁ l₂ (e p) := by
  obtain ⟨k₁, hk₁, e₁⟩ := IdealSphere.exists_formAction_eq_smul h₁
  obtain ⟨k₂, hk₂, e₂⟩ := IdealSphere.exists_formAction_eq_smul h₂
  have hx := axisForm_mem_timelike hl p
  have key : ∀ (l : IdealSphere) (k : ℝ), formAction e l.1 = k • l.1 →
      formInner (lorentzPoint p) l.1 = k * formInner (lorentzPoint (e p)) l.1 := fun l k hk => by
    rw [← formInner_formAction e, formAction_lorentzPoint, hk, ← formBilin_apply, map_smul]
    rfl
  rw [axisProjection, map_rayPoint e hx, axisProjection, map_add, map_smul, map_smul, e₁, e₂,
    key l₂ k₂ e₂, key l₁ k₁ e₁, smul_smul, smul_smul,
    ← rayPoint_smul (axisForm_mem_timelike hl (e p)) (mul_pos hk₁ hk₂), smul_add, smul_smul,
    smul_smul]
  congr 3 <;> ring

/-- The projection fixes the points of its line. -/
theorem axisProjection_rayPoint {l₁ l₂ : IdealSphere} (hl : l₁ ≠ l₂) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) :
    axisProjection l₁ l₂ (rayPoint (a • l₁.1 + b • l₂.1)) = rayPoint (a • l₁.1 + b • l₂.1) := by
  set z := a • l₁.1 + b • l₂.1 with hz
  have hzm : z ∈ timelike := lineForm_mem_timelike hl ha hb
  rw [axisProjection, lorentzPoint_rayPoint hzm]
  have hr := Real.sqrt_pos.2 (formInner_self_pos hzm)
  set r := √(formInner z z)
  set D := formInner l₁.1 l₂.1
  have hf : formInner (r⁻¹ • z) l₂.1 = r⁻¹ * D * a ∧ formInner (r⁻¹ • z) l₁.1 = r⁻¹ * D * b := by
    rw [← formBilin_apply, ← formBilin_apply, hz]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, formBilin_apply,
      smul_eq_mul, l₁.2.1, l₂.2.1, formInner_comm l₂.1 l₁.1]
    exact ⟨by ring, by ring⟩
  rw [hf.1, hf.2, mul_smul (r⁻¹ * D) a l₁.1, mul_smul (r⁻¹ * D) b l₂.1, ← smul_add, ← hz,
    rayPoint_smul hzm (mul_pos (inv_pos.2 hr) (IdealSphere.formInner_pos_of_ne hl))]

/-- The segment between two points of a line lies on the line. -/
theorem axisProjection_segmentPoint {l₁ l₂ : IdealSphere} (hl : l₁ ≠ l₂) (p q : UpperHalfSpace3)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    segmentPoint (axisProjection l₁ l₂ p) (axisProjection l₁ l₂ q) τ ∈
      Set.range (axisProjection l₁ l₂) := by
  have hP : ∀ p, ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      lorentzPoint (axisProjection l₁ l₂ p) = a • l₁.1 + b • l₂.1 := fun p => by
    have hz := axisForm_mem_timelike hl p
    have hr := inv_pos.2 (Real.sqrt_pos.2 (formInner_self_pos hz))
    refine ⟨_, _, mul_pos hr (l₂.formInner_pos p), mul_pos hr (l₁.formInner_pos p), ?_⟩
    rw [mul_smul, mul_smul, ← smul_add]
    exact lorentzPoint_rayPoint hz
  obtain ⟨a, b, ha, hb, hp⟩ := hP p
  obtain ⟨a', b', ha', hb', hq⟩ := hP q
  have hpos : ∀ {u v : ℝ}, 0 < u → 0 < v → 0 < (1 - τ) * u + τ * v := fun {u v} hu hv =>
    convex_Ioi (0 : ℝ) hu hv (sub_nonneg.2 hτ.2) hτ.1 (sub_add_cancel 1 τ)
  refine ⟨segmentPoint (axisProjection l₁ l₂ p) (axisProjection l₁ l₂ q) τ, ?_⟩
  rw [segmentPoint, hp, hq, show (1 - τ) • (a • l₁.1 + b • l₂.1) + τ • (a' • l₁.1 + b' • l₂.1) =
    ((1 - τ) * a + τ * a') • l₁.1 + ((1 - τ) * b + τ * b') • l₂.1 by module,
    axisProjection_rayPoint hl (hpos ha ha') (hpos hb hb')]

/-- The points of the axis of a dilation are carried by its powers into a compact null set. -/
theorem exists_segment {l₁ l₂ : IdealSphere} (hl : l₁ ≠ l₂)
    (e : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) {c : ℝ} (hc : 1 < c)
    (h₁ : formAction e l₁.1 = c • l₁.1) (h₂ : formAction e l₂.1 = c⁻¹ • l₂.1) :
    ∃ S : Set UpperHalfSpace3, IsCompact S ∧ hyperbolicMeasure S = 0 ∧
      ∀ y ∈ Set.range (axisProjection l₁ l₂), ∃ n : ℤ, (e ^ n) y ∈ S := by
  let z : ℝ → Fin 4 → ℝ := fun t => Real.exp t • l₁.1 + (1 : ℝ) • l₂.1
  have hz : ∀ t, z t ∈ timelike := fun t => lineForm_mem_timelike hl (Real.exp_pos t) one_pos
  have hc0 : 0 < c := one_pos.trans hc
  set L := 2 * Real.log c with hL
  have hL0 : 0 < L := mul_pos two_pos (Real.log_pos hc)
  have step : ∀ t, e (rayPoint (z t)) = rayPoint (z (t + L)) := fun t => by
    rw [map_rayPoint e (hz t), ← rayPoint_smul (hz (t + L)) (inv_pos.2 hc0)]
    simp only [z, map_add, map_smul, h₁, h₂, smul_add, smul_smul]
    rw [hL, Real.exp_add, two_mul, Real.exp_add, Real.exp_log hc0]
    congr 3 <;> field_simp
  have pow : ∀ n : ℤ, ∀ t, (e ^ n) (rayPoint (z t)) = rayPoint (z (t + n * L)) := by
    intro n
    induction n using Int.induction_on with
    | zero => intro t; simp
    | succ n ih =>
      intro t
      rw [zpow_add_one, IsometryEquiv.mul_apply, step, ih]
      congr 2
      push_cast
      ring
    | pred n ih =>
      intro t
      have hback : e⁻¹ (rayPoint (z t)) = rayPoint (z (t - L)) := by
        rw [← e.injective.eq_iff, IsometryEquiv.apply_inv_self, step, sub_add_cancel]
      rw [zpow_sub_one, IsometryEquiv.mul_apply, hback, ih]
      congr 2
      push_cast
      ring
  have hzc : Continuous fun t => rayPoint (z t) :=
    continuousOn_rayPoint.comp_continuous ((Real.continuous_exp.smul continuous_const).add
      continuous_const) hz
  refine ⟨(fun t => rayPoint (z t)) '' Icc 0 L, isCompact_Icc.image hzc, ?_, ?_⟩
  · set V := Submodule.span ℝ ({l₁.1, l₂.1} : Set (Fin 4 → ℝ))
    have hsub : (fun t => rayPoint (z t)) '' Icc 0 L ⊆ coneRegion V := by
      rintro _ ⟨t, -, rfl⟩
      refine mem_coneRegion.2 ?_
      show lorentzPoint (rayPoint (z t)) ∈ V
      rw [lorentzPoint_rayPoint (hz t)]
      exact V.smul_mem _ (V.add_mem (V.smul_mem _ (Submodule.subset_span (mem_insert _ _)))
        (V.smul_mem _ (Submodule.subset_span (mem_insert_of_mem _ rfl))))
    have hV : V ≠ ⊤ := fun h => by
      have hle := finrank_range_le_card (R := ℝ) ![l₁.1, l₂.1]
      rw [Set.finrank, Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, union_empty,
        singleton_union, show Submodule.span ℝ ({l₁.1, l₂.1} : Set (Fin 4 → ℝ)) = ⊤ from h,
        finrank_top, Module.finrank_fin_fun, Fintype.card_fin] at hle
      omega
    refine measure_mono_null hsub ?_
    rw [hyperbolicMeasure_coneRegion V.closed_of_finiteDimensional.measurableSet
      fun x hx k _ => V.smul_mem k hx, measure_mono_null inter_subset_left
        (Measure.addHaar_submodule volume V hV), mul_zero]
  · rintro _ ⟨p, rfl⟩
    have ha := l₂.formInner_pos p
    have hb := l₁.formInner_pos p
    set t := Real.log (formInner (lorentzPoint p) l₂.1 / formInner (lorentzPoint p) l₁.1) with ht
    have hy : axisProjection l₁ l₂ p = rayPoint (z t) := by
      rw [axisProjection, ← rayPoint_smul (axisForm_mem_timelike hl p) (inv_pos.2 hb)]
      simp only [z, ht, Real.exp_log (div_pos ha hb), smul_add, smul_smul,
        inv_mul_cancel₀ hb.ne', inv_mul_eq_div]
    refine ⟨-⌊t / L⌋, t + (-⌊t / L⌋ : ℤ) * L, ⟨?_, ?_⟩, by rw [hy, pow]⟩
    · have := (le_div_iff₀ hL0).1 (Int.floor_le (t / L))
      push_cast
      linarith
    · have := (div_lt_iff₀ hL0).1 (Int.lt_floor_add_one (t / L))
      push_cast
      linarith

end Canon.UpperHalfSpace3

end
