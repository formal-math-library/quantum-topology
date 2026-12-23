/-
Linear forms on the stated skein algebra of the half-plane without the origin, one of which
kills the ideal of bad arcs.
-/
import Canon.Lemmas.Skein.BadArcs
import Canon.Skein.ReducedStated
import Canon.Lemmas.Skein.PuncturedEndWeight
import Canon.Lemmas.Skein.StatedAlgebra

/-!
# The bad arcs of the half-plane without the origin

Let `3 = 0` in the commutative ring `R` and let `r` be a unit of `R` with `r² = -1`.  For a sign
`s`, the gauged end weight for the gauge `Skein.PuncturedHalfPlane.gauge s` is a linear form
`Skein.PuncturedHalfPlane.edgeWeight s` on the stated skein algebra of the half-plane without
the origin, with the value `1` on the unit.

A corner arc of this surface has its two ends over the two different boundary edges.  So for
`s = -1` the linear form vanishes on every product with a corner arc whose two states are
different, hence on the ideal of bad arcs, while its value on the arc around the origin with the
states `μ`, `ν` is `μ + ν`.  For `s = 1` its value on that arc is `r⁻¹ (μ - ν)`.

## Main definitions and statements

* `Skein.StatedTangle.gaugedEndWeight_stack_stack_eq_zero`: a stack containing a component with
  two equal gauged labels has gauged end weight zero.
* `Skein.StatedSkein.eq_zero_of_mem_badArcIdeal`: a linear form which kills the stacks with a bad
  arc in the middle kills the ideal of bad arcs.
* `Skein.PuncturedHalfPlane.gaugedEndWeight_stack_cornerArc`: the stacks with a corner arc with
  two different states.
* `Skein.PuncturedHalfPlane.edgeWeight_one`,
  `Skein.PuncturedHalfPlane.edgeWeight_eq_zero_of_mem_badArcIdeal`: the linear forms have the
  value `1` on the unit, and the form for the sign `-1` kills the ideal of bad arcs.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {R : Type*} [CommRing R]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- **A stack containing a component with two equal gauged labels.**  If the stated tangle `T`
has two end points, over different components of the end locus, which are joined inside `T` and
whose labels, multiplied by the signs of the points under them, are equal, then every stack with
`T` in the middle has the gauged end weight zero. -/
theorem StatedTangle.gaugedEndWeight_stack_stack_eq_zero [T2Space S] {X : Set S}
    (G : EndGauge X) (ρ : ℤˣ → R) (c₀ : R) (T₁ T T₂ : StatedTangle I X ℤˣ) {p q : S × ℝ}
    {μ ν : ℤˣ} (hp : p ∈ T.1.2 μ) (hq : q ∈ T.1.2 ν) (hJ : Joined T.1.1 p q) (hpq : p.1 ≠ q.1)
    (hs : G.sign p.1 * μ = G.sign q.1 * ν) :
    ((T₁.stack T).stack T₂).gaugedEndWeight G ρ c₀ = 0 := by
  have hφ : Continuous fun y : S × ℝ => Prod.map id Height.up (Prod.map id Height.down y) :=
    (continuous_id.prodMap Height.contDiff_up.continuous).comp
      (continuous_id.prodMap Height.contDiff_down.continuous)
  refine StatedTangle.gaugedEndWeight_eq_zero G ρ c₀ _
    (p := Prod.map id Height.up (Prod.map id Height.down p))
    (q := Prod.map id Height.up (Prod.map id Height.down q)) (μ := μ) (ν := ν) ?_ ?_ ?_ hpq hs
  · exact Or.inl ⟨_, Or.inr ⟨p, hp, rfl⟩, rfl⟩
  · exact Or.inl ⟨_, Or.inr ⟨q, hq, rfl⟩, rfl⟩
  · refine Joined.of_isPreconnected ((isPreconnected_connectedComponentIn (x := p)
      (F := T.1.1)).image _ hφ.continuousOn) ?_ ⟨p, mem_connectedComponentIn hJ.mem_left, rfl⟩
      ⟨q, hJ, rfl⟩
    rintro _ ⟨y, hy, rfl⟩
    exact Or.inl ⟨_, Or.inr ⟨y, connectedComponentIn_subset _ _ hy, rfl⟩, rfl⟩

/-- **A linear form that kills the ideal of bad arcs.**  A linear form on the stated skein
algebra which vanishes on the class of every stack with a bad arc in the middle vanishes on the
two-sided ideal that the bad arcs generate. -/
theorem StatedSkein.eq_zero_of_mem_badArcIdeal (o : Manifold.Orientation I S) (r : Rˣ)
    (W : StatedSkein o R r →ₗ[R] R)
    (h : ∀ T₁ T T₂ : StatedTangle I (I.boundary S) ℤˣ, T.IsCornerArc o (-1) 1 →
      W (StatedSkein.mk o R r ((T₁.stack T).stack T₂)) = 0)
    {z : StatedSkein o R r} (hz : z ∈ StatedSkein.badArcIdeal o R r) : W z = 0 := by
  have hle : StatedSkein.badArcIdeal o R r ≤
      TwoSidedIdeal.mk' {z : StatedSkein o R r | ∀ x y, W (x * z * y) = 0}
        (fun x y => by rw [mul_zero, zero_mul, map_zero])
        (fun {a b} ha hb x y => by rw [mul_add, add_mul, map_add, ha x y, hb x y, add_zero])
        (fun {a} ha x y => by rw [mul_neg, neg_mul, map_neg, ha x y, neg_zero])
        (fun {a b} hb x y => by rw [← mul_assoc]; exact hb (x * a) y)
        (fun {a b} ha x y => by rw [← mul_assoc, mul_assoc]; exact ha x (b * y)) := by
    refine TwoSidedIdeal.span_le.2 ?_
    intro w hw
    obtain ⟨T, hT, rfl⟩ := StatedSkein.mem_badArcs_iff.1 hw
    rw [SetLike.mem_coe, TwoSidedIdeal.mem_mk']
    intro x y
    refine StatedSkein.induction_on (p := fun x => W (x * StatedSkein.mk o R r T * y) = 0)
      o R r x ?_ ?_ ?_ ?_
    · intro T₁
      refine StatedSkein.induction_on
        (p := fun y => W (StatedSkein.mk o R r T₁ * StatedSkein.mk o R r T * y) = 0)
        o R r y ?_ ?_ ?_ ?_
      · intro T₂
        rw [StatedSkein.mk_mul_mk, StatedSkein.mk_mul_mk]
        exact h T₁ T T₂ hT
      · rw [mul_zero, map_zero]
      · intro a b ha hb
        rw [mul_add, map_add, ha, hb, add_zero]
      · intro c a ha
        rw [mul_smul_comm, map_smul, ha, smul_zero]
    · rw [zero_mul, zero_mul, map_zero]
    · intro a b ha hb
      rw [add_mul, add_mul, map_add, ha, hb, add_zero]
    · intro c a ha
      rw [smul_mul_assoc, smul_mul_assoc, map_smul, ha, smul_zero]
  have h1 := (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ z).1 (hle hz) 1 1
  rwa [one_mul, mul_one] at h1

end General

namespace PuncturedHalfPlane

/-- The half-plane is a Hausdorff space. -/
local instance : T2Space (EuclideanHalfSpace 2) :=
  inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})

variable {R : Type*} [CommRing R]

/-- **The stacks with a corner arc with two different states.**  A corner arc of the half-plane
without the origin has its two ends over the two different boundary edges.  So for the gauge
which gives the two edges the signs `-1` and `1`, every stack with a corner arc with the states
`μ`, `-μ` in the middle has the gauged end weight zero. -/
theorem gaugedEndWeight_stack_cornerArc (ρ : ℤˣ → R) (c₀ : R) {μ : ℤˣ}
    {T : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary puncturedHalfPlane) ℤˣ}
    (hT : T.IsCornerArc (halfPlaneOrientation.restrictOpens puncturedHalfPlane) μ (-μ))
    (T₁ T₂ : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary puncturedHalfPlane) ℤˣ) :
    ((T₁.stack T).stack T₂).gaugedEndWeight (gauge (-1)) ρ c₀ = 0 := by
  obtain ⟨ψ, f, hψ, hf, hB, hE⟩ := hT
  have hne := not_pos_iff_pos_of_isClosedEmbedding hψ.2.2.1 hψ.2.2.2.1
  have hb1 : ψ (bd 1) ∈ (𝓡∂ 2).boundary puncturedHalfPlane :=
    (hψ.2.2.2.1 _ (bd_ne_zero one_ne_zero)).2 (by rw [bd, pt_val_zero])
  have hb2 : ψ (bd (-1)) ∈ (𝓡∂ 2).boundary puncturedHalfPlane :=
    (hψ.2.2.2.1 _ (bd_ne_zero (neg_ne_zero.2 one_ne_zero))).2 (by rw [bd, pt_val_zero])
  have hp : (ψ (bd (-1)), f 0) ∈ T.1.2 μ := by
    rw [hE]
    exact Or.inl (Or.inr ⟨⟨(bd (-1), 0),
      ⟨by rw [bd, pt_val_zero], by rw [bd, pt_val_one], by norm_num⟩, rfl⟩, rfl⟩)
  have hq : (ψ (bd 1), f 1) ∈ T.1.2 (-μ) := by
    rw [hE]
    exact Or.inr ⟨⟨(bd 1, 1),
      ⟨by rw [bd, pt_val_zero], by rw [bd, pt_val_one], by norm_num⟩, rfl⟩, rfl⟩
  have hJ : Joined T.1.1 (ψ (bd (-1)), f 0) (ψ (bd 1), f 1) := by
    rw [hB]
    have hγ : Continuous fun s : ℝ => halfPlanePt ((1 - s ^ 2) / 4) s :=
      continuous_halfPlanePt.comp
        (((continuous_const.sub (continuous_id.pow 2)).div_const 4).prodMk continuous_id)
    have h0 : ∀ s ∈ Icc (-1 : ℝ) 1, 0 ≤ (1 - s ^ 2) / 4 := fun s hs => by
      nlinarith [hs.1, hs.2]
    have hmem : ∀ s ∈ Icc (-1 : ℝ) 1,
        (halfPlanePt ((1 - s ^ 2) / 4) s, (1 + s) / 2) ∈ cornerArc := by
      intro s hs
      refine ⟨?_, ?_⟩
      · change 4 * (halfPlanePt ((1 - s ^ 2) / 4) s).val 0 =
          1 - (halfPlanePt ((1 - s ^ 2) / 4) s).val 1 ^ 2
        rw [halfPlanePt_val_zero, halfPlanePt_val_one, max_eq_left (h0 s hs)]
        ring
      · change |(1 + s) / 2 - (1 + (halfPlanePt ((1 - s ^ 2) / 4) s).val 1) / 2| ≤ 1 / 4
        rw [halfPlanePt_val_one, sub_self, abs_zero]
        norm_num
    have hne0 : ∀ s ∈ Icc (-1 : ℝ) 1,
        halfPlanePt ((1 - s ^ 2) / 4) s ∈ ({0}ᶜ : Set (EuclideanHalfSpace 2)) := by
      intro s hs h
      have e0 : (halfPlanePt ((1 - s ^ 2) / 4) s).val 0 = 0 := by
        rw [mem_singleton_iff.1 h]
        rfl
      have e1 : (halfPlanePt ((1 - s ^ 2) / 4) s).val 1 = 0 := by
        rw [mem_singleton_iff.1 h]
        rfl
      rw [halfPlanePt_val_zero, max_eq_left (h0 s hs)] at e0
      rw [halfPlanePt_val_one] at e1
      rw [e1] at e0
      norm_num at e0
    have hcont : ContinuousOn
        (fun s : ℝ => Prod.map ψ f (halfPlanePt ((1 - s ^ 2) / 4) s, (1 + s) / 2))
        (Icc (-1 : ℝ) 1) :=
      (hψ.1.continuousOn.comp hγ.continuousOn hne0).prodMk
        (hf.1.continuous.comp ((continuous_const.add continuous_id).div_const 2)).continuousOn
    refine Joined.of_isPreconnected (isPreconnected_Icc.image _ hcont) ?_
      ⟨-1, ⟨le_rfl, by norm_num⟩, ?_⟩ ⟨1, ⟨by norm_num, le_rfl⟩, ?_⟩
    · rintro _ ⟨s, hs, rfl⟩
      exact mem_image_of_mem _ (hmem s hs)
    · have e : halfPlanePt ((1 - (-1 : ℝ) ^ 2) / 4) (-1) = bd (-1) := by
        refine halfPlane_ext ?_ ?_
        · rw [halfPlanePt_val_zero, bd, pt_val_zero]
          norm_num
        · rw [halfPlanePt_val_one, bd, pt_val_one]
      change (ψ (halfPlanePt ((1 - (-1 : ℝ) ^ 2) / 4) (-1)), f ((1 + -1) / 2)) = _
      rw [e]
      norm_num
    · have e : halfPlanePt ((1 - (1 : ℝ) ^ 2) / 4) 1 = bd 1 := by
        refine halfPlane_ext ?_ ?_
        · rw [halfPlanePt_val_zero, bd, pt_val_zero]
          norm_num
        · rw [halfPlanePt_val_one, bd, pt_val_one]
      change (ψ (halfPlanePt ((1 - (1 : ℝ) ^ 2) / 4) 1), f ((1 + 1) / 2)) = _
      rw [e]
      norm_num
  have hpq : (ψ (bd (-1)), f 0).1 ≠ (ψ (bd 1), f 1).1 := fun h =>
    hne (by rw [show ψ (bd (-1)) = ψ (bd 1) from h])
  have hs : (gauge (-1)).sign (ψ (bd (-1)), f 0).1 * μ =
      (gauge (-1)).sign (ψ (bd 1), f 1).1 * -μ := by
    change (gauge (-1)).sign (ψ (bd (-1))) * μ = (gauge (-1)).sign (ψ (bd 1)) * -μ
    by_cases h1 : 0 < (ψ (bd 1) : EuclideanHalfSpace 2).val 1
    · have h2 : (ψ (bd (-1)) : EuclideanHalfSpace 2).val 1 < 0 :=
        lt_of_le_of_ne (not_lt.1 fun h2 => hne ⟨fun _ => h2, fun _ => h1⟩)
          (val_one_ne_zero_of_mem_boundary hb2)
      rw [gauge_sign_of_pos _ h1, gauge_sign_of_neg _ h2, one_mul, neg_mul_neg, one_mul]
    · have h1' : (ψ (bd 1) : EuclideanHalfSpace 2).val 1 < 0 :=
        lt_of_le_of_ne (not_lt.1 h1) (val_one_ne_zero_of_mem_boundary hb1)
      have h2 : 0 < (ψ (bd (-1)) : EuclideanHalfSpace 2).val 1 := by
        by_contra h2
        exact hne ⟨fun h => absurd h h1, fun h => absurd h h2⟩
      rw [gauge_sign_of_neg _ h1', gauge_sign_of_pos _ h2, one_mul, neg_one_mul]
  exact StatedTangle.gaugedEndWeight_stack_stack_eq_zero _ ρ c₀ T₁ T T₂ hp hq hJ hpq hs

variable {r : Rˣ}

/-- The linear forms have the value `1` on the unit of the stated skein algebra. -/
theorem edgeWeight_one (s : ℤˣ) (h3 : (3 : R) = 0) (hr : (r : R) ^ 2 = -1) :
    edgeWeight s h3 hr 1 = 1 := by
  rw [StatedSkein.one_def, edgeWeight, StatedSkein.gaugedEndWeightFunctional_mk]
  exact StatedTangle.gaugedEndWeight_eq_one _ _ _ _ fun _ => rfl

/-- **The linear form for the sign `-1` kills the ideal of bad arcs.** -/
theorem edgeWeight_eq_zero_of_mem_badArcIdeal (h3 : (3 : R) = 0) (hr : (r : R) ^ 2 = -1)
    {z : StatedSkein (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r}
    (hz : z ∈ StatedSkein.badArcIdeal (halfPlaneOrientation.restrictOpens puncturedHalfPlane)
      R r) :
    edgeWeight (-1) h3 hr z = 0 := by
  refine StatedSkein.eq_zero_of_mem_badArcIdeal _ r _ (fun T₁ T T₂ hT => ?_) hz
  rw [edgeWeight, StatedSkein.gaugedEndWeightFunctional_mk]
  have hT' : T.IsCornerArc (halfPlaneOrientation.restrictOpens puncturedHalfPlane)
      (-1) (-(-1)) := by
    rw [neg_neg]
    exact hT
  exact gaugedEndWeight_stack_cornerArc _ _ hT' T₁ T₂

end PuncturedHalfPlane

end Skein
