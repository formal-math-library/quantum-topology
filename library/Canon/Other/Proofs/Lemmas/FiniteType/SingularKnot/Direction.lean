import Canon.Other.Proofs.FiniteType.SingularKnot
import Canon.Other.Proofs.Lemmas.Knot.GenericProjection

/-!
# A projection in general position for a singular knot

For almost every direction the projection of a singular knot is immersed, covers no point three
times and has transversal double points only, those at the double points of the knot included.
-/

noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace Canon.SingularKnot

open GeneralPosition

local instance : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure _ _

/-- The directions of the vectors along a curve form a null set. -/
lemma volume_curveSlopes {g : ℝ → EuclideanSpace ℝ (Fin 3)} (hg : Differentiable ℝ g) :
    volume ((fun t => slope (g t)) '' {t | g t 2 ≠ 0}) = 0 := by
  let f : ℝ × ℝ → ℝ × ℝ := fun x => slope (g x.1)
  have hsub : (fun t => slope (g t)) '' {t | g t 2 ≠ 0} ⊆
      f '' {x | x.2 = 0 ∧ g x.1 2 ≠ 0} := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨(t, 0), ⟨rfl, ht⟩, rfl⟩
  refine measure_mono_null hsub ?_
  refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    (fun x hx => ?_) (measure_mono_null (fun x hx => ?_) volume_axis)
  · obtain ⟨f', hf', -⟩ := hasFDerivAt_slope hx.2
    exact (hf'.differentiableAt.comp x
      ((hg x.1).comp x differentiableAt_fst)).differentiableWithinAt
  · exact ⟨trivial, hx.1⟩

/-- The directions lying in a given plane form a null set. -/
lemma volume_planeSlopes {a b : EuclideanSpace ℝ (Fin 3)} (h : LinearIndependent ℝ ![a, b]) :
    volume {v : ℝ × ℝ | Link.planeCross (tilt v a) (tilt v b) = 0} = 0 := by
  set c₀ := a 0 * b 1 - a 1 * b 0 with hc₀
  set c₁ := a 2 * b 1 - a 1 * b 2 with hc₁
  set c₂ := a 0 * b 2 - a 2 * b 0 with hc₂
  have hform : {v : ℝ × ℝ | Link.planeCross (tilt v a) (tilt v b) = 0} =
      {v : ℝ × ℝ | c₀ + c₁ * v.1 + c₂ * v.2 = 0} := by
    ext v
    simp only [mem_ofPred_eq, Link.planeCross, tilt, hc₀, hc₁, hc₂]
    exact Iff.of_eq (congrArg (· = 0) (by ring))
  have hne : ¬(c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0) := by
    rintro ⟨h₀, h₁, h₂⟩
    rw [linearIndependent_fin2] at h
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h
    obtain ⟨hb, hab⟩ := h
    obtain ⟨j, hj⟩ : ∃ j, b j ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hb (by ext j; simpa using hcon j)
    refine hab (a j / b j) ?_
    ext i
    simp only [PiLp.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, div_eq_iff hj]
    rw [hc₀] at h₀
    rw [hc₁] at h₁
    rw [hc₂] at h₂
    fin_cases i <;> fin_cases j <;> simp <;> linarith
  rw [hform]
  have hms : MeasurableSet {v : ℝ × ℝ | c₀ + c₁ * v.1 + c₂ * v.2 = 0} :=
    (isClosed_eq (by fun_prop) continuous_const).measurableSet
  by_cases h₂ : c₂ = 0
  · by_cases h₁ : c₁ = 0
    · rw [show {v : ℝ × ℝ | c₀ + c₁ * v.1 + c₂ * v.2 = 0} = ∅ from
        eq_empty_of_forall_notMem fun v hv => hne ⟨by simpa [h₁, h₂] using hv, h₁, h₂⟩,
        measure_empty]
    · refine measure_mono_null (t := ({-c₀ / c₁} : Set ℝ) ×ˢ univ) (fun v hv => ⟨?_, trivial⟩) ?_
      · simp only [mem_ofPred_eq, h₂, zero_mul, add_zero] at hv
        rw [mem_singleton_iff, eq_div_iff h₁]
        linarith
      · rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
  · rw [Measure.volume_eq_prod, Measure.measure_prod_null hms]
    refine Filter.Eventually.of_forall fun x => ?_
    refine measure_mono_null (t := {-(c₀ + c₁ * x) / c₂}) (fun y hy => ?_) Real.volume_singleton
    simp only [mem_preimage, mem_ofPred_eq] at hy
    rw [mem_singleton_iff, eq_div_iff h₂]
    linarith

variable (S : SingularKnot)

/-- A direction along which the projection of a singular knot is in general position. -/
theorem exists_generic_direction : ∃ v : ℝ × ℝ,
    (∀ t, tilt v (deriv S.toFun t) ≠ 0) ∧
    (∀ s t : ℝ, tilt v (S.toFun s) = tilt v (S.toFun t) → (s : UnitAddCircle) ≠ t →
      Link.planeCross (tilt v (deriv S.toFun s)) (tilt v (deriv S.toFun t)) ≠ 0) ∧
    ∀ r s t : ℝ, tilt v (S.toFun r) = tilt v (S.toFun s) →
      tilt v (S.toFun r) = tilt v (S.toFun t) →
      (r : UnitAddCircle) = s ∨ (r : UnitAddCircle) = t ∨ (s : UnitAddCircle) = t := by
  choose a b hab ha hb using fun p : S.doublePoints =>
    (Set.Finite.mem_toFinset _).1 p.2
  let T : Set (ℝ × ℝ) := (fun t => slope (deriv S.toFun t)) '' {t | deriv S.toFun t 2 ≠ 0}
  let C : Set (ℝ × ℝ) := (fun x => slope (chord S.toFun S.toFun x)) ''
    {x | chord S.toFun S.toFun x 2 ≠ 0 ∧ Link.planeCross
      (tilt (slope (chord S.toFun S.toFun x)) (deriv S.toFun x.1))
      (tilt (slope (chord S.toFun S.toFun x)) (deriv S.toFun x.2)) = 0}
  let R : Set (ℝ × ℝ) := (fun x => slope (chord S.toFun S.toFun x)) ''
    {x | ∃ u, (x.1, x.2, u) ∈ goodTriple S.toFun S.toFun S.toFun}
  let A : S.doublePoints → Set (ℝ × ℝ) := fun p => {v |
    Link.planeCross (tilt v (deriv S.toFun (a p))) (tilt v (deriv S.toFun (b p))) = 0}
  let B : S.doublePoints → Set (ℝ × ℝ) := fun p =>
    (fun t => slope (S.toFun t - p)) '' {t | (S.toFun t - p) 2 ≠ 0}
  obtain ⟨v, hv⟩ : ∃ v, v ∉ T ∪ C ∪ R ∪ (⋃ p, A p) ∪ ⋃ p, B p := by
    by_contra h
    push Not at h
    have h0 : volume (univ : Set (ℝ × ℝ)) = 0 := by
      refine measure_mono_null (fun v _ => h v) ?_
      refine measure_union_null (measure_union_null (measure_union_null (measure_union_null
        (volume_tangentSlopes S.smooth) (volume_tangentialSlopes S.smooth S.smooth))
        (volume_trisecantSlopes S.smooth S.smooth S.smooth))
        (measure_iUnion_null fun p => volume_planeSlopes
          (S.transverse _ _ ((ha p).trans (hb p).symm) (hab p)))) ?_
      exact measure_iUnion_null fun p =>
        volume_curveSlopes ((S.smooth.differentiable (by simp)).sub_const _)
    exact (isOpen_univ.measure_pos volume univ_nonempty).ne' h0
  simp only [mem_union, mem_iUnion, not_or, not_exists] at hv
  obtain ⟨⟨⟨⟨hT, hC⟩, hR⟩, hA⟩, hB⟩ := hv
  have hper : ∀ x y : ℝ, (x : UnitAddCircle) = y →
      S.toFun x = S.toFun y ∧ deriv S.toFun x = deriv S.toFun y := fun x y h => by
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp ((QuotientAddGroup.eq).mp h)
    simp at hk
    have hf : (fun u => S.toFun (u + k)) = S.toFun :=
      funext fun u => by simpa using S.periodic.int_mul k u
    rw [show y = x + k by linarith]
    refine ⟨(congrFun hf x).symm, ?_⟩
    rw [← deriv_comp_add_const, hf]
  -- a parameter over a double point is one of its two
  have hloc : ∀ (p : S.doublePoints) x, S.toFun x = p →
      (x : UnitAddCircle) = a p ∨ (x : UnitAddCircle) = b p := fun p x hx => by
    rcases S.eq_or_eq x (a p) (b p) (hx.trans (ha p).symm) (hx.trans (hb p).symm) with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h (hab p)
  have hcross : ∀ x y : ℝ × ℝ, Link.planeCross y x = -Link.planeCross x y := fun x y => by
    simp [Link.planeCross]; ring
  have hsecant : ∀ s t, tilt v (S.toFun s) = tilt v (S.toFun t) → S.toFun s ≠ S.toFun t →
      chord S.toFun S.toFun (s, t) 2 ≠ 0 ∧ v = slope (chord S.toFun S.toFun (s, t)) := by
    intro s t h hne
    have h0 : tilt v (chord S.toFun S.toFun (s, t)) = 0 := by rw [chord, tilt_sub, h, sub_self]
    have h₂ := ne_zero_of_tilt_eq_zero (show chord S.toFun S.toFun (s, t) ≠ 0 from
      sub_ne_zero.2 hne) h0
    exact ⟨h₂, eq_slope_of_tilt_eq_zero h₂ h0⟩
  have htrans : ∀ s t : ℝ, tilt v (S.toFun s) = tilt v (S.toFun t) → (s : UnitAddCircle) ≠ t →
      Link.planeCross (tilt v (deriv S.toFun s)) (tilt v (deriv S.toFun t)) ≠ 0 := by
    intro s t h hne hcr
    by_cases he : S.toFun s = S.toFun t
    · let p : S.doublePoints :=
        ⟨S.toFun s, (Set.Finite.mem_toFinset _).2 ⟨s, t, hne, rfl, he.symm⟩⟩
      rcases hloc p s rfl with hs | hs <;> rcases hloc p t he.symm with ht | ht
      · exact hne (hs.trans ht.symm)
      · rw [(hper _ _ hs).2, (hper _ _ ht).2] at hcr
        exact hA p hcr
      · rw [(hper _ _ hs).2, (hper _ _ ht).2, hcross, neg_eq_zero] at hcr
        exact hA p hcr
      · exact hne (hs.trans ht.symm)
    · obtain ⟨h₂, hv⟩ := hsecant s t h he
      exact hC ⟨(s, t), ⟨h₂, by rw [← hv]; exact hcr⟩, hv.symm⟩
  -- no third branch lies over a double point
  have hover : ∀ r s t : ℝ, (r : UnitAddCircle) ≠ s → S.toFun r = S.toFun s →
      tilt v (S.toFun t) = tilt v (S.toFun r) → S.toFun t = S.toFun r := by
    intro r s t hne he h
    by_contra ht
    let p : S.doublePoints := ⟨S.toFun r, (Set.Finite.mem_toFinset _).2 ⟨r, s, hne, rfl, he.symm⟩⟩
    obtain ⟨h₂, hv⟩ := hsecant t r h ht
    exact hB p ⟨t, h₂, hv.symm⟩
  refine ⟨v, fun t h => hT ⟨t, ne_zero_of_tilt_eq_zero (S.deriv_ne_zero t) h,
    (eq_slope_of_tilt_eq_zero (ne_zero_of_tilt_eq_zero (S.deriv_ne_zero t) h) h).symm⟩,
    htrans, fun r s t hrs hrt => ?_⟩
  by_contra hne
  simp only [not_or] at hne
  obtain ⟨hne₁, hne₂, hne₃⟩ := hne
  have hthird : ∀ x y z : ℝ, (x : UnitAddCircle) ≠ y → (x : UnitAddCircle) ≠ z →
      (y : UnitAddCircle) ≠ z → tilt v (S.toFun z) = tilt v (S.toFun x) →
      S.toFun x ≠ S.toFun y := fun x y z h₁ h₂ h₃ h he => by
    rcases S.eq_or_eq x y z he (hover x y z h₁ he h).symm with e | e | e
    exacts [h₁ e, h₂ e, h₃ e]
  obtain ⟨a₁, a₂⟩ := hsecant r s hrs (hthird r s t hne₁ hne₂ hne₃ hrt.symm)
  obtain ⟨b₁, b₂⟩ := hsecant r t hrt (hthird r t s hne₂ hne₁ (Ne.symm hne₃) hrs.symm)
  refine hR ⟨(r, s), ⟨t, ?_, ?_⟩, a₂.symm⟩
  · rw [scaledTilt_eq a₁, ← a₂, b₂, tilt_slope b₁, smul_zero]
  · simp only [ne_eq, mul_eq_zero, a₁, b₁, false_or]
    rw [scaledTilt_eq a₁, scaledTilt_eq a₁, ← a₂]
    intro hz
    refine htrans s t (hrs.symm.trans hrt) hne₃ (mul_left_cancel₀ (pow_ne_zero 2 a₁) ?_)
    rw [mul_zero, ← hz]
    simp [Link.planeCross]
    ring

end Canon.SingularKnot
