/-
Belts: round ribbons in a plane of constant height.
-/
import Canon.Lemmas.SurgeredRibbon.Round
import Canon.Lemmas.SurgeredRibbon.BeltBand

/-!
# Belts

A belt is a round ribbon in a level plane: the round circle of centre `q` and radius `ρ` in the
plane of height `q.2.2`, framed by the upward normal of that plane.  It is a ribbon diagram as
soon as the closed cube of centre `q` and half side `ρ` lies in the open cube, and it goes
around the vertical line through its centre.

## Main definitions

* `RibbonGraphB.Diagram.beltLoop`: the diagram of one belt.

## Main results

* `RibbonGraphB.Diagram.bands_figure_beltLoop`: its stripped ribbon.
* `RibbonGraphB.ESRG.Rep.exists_adjoin_belt`: a belt adjoined to the surgery ribbons.
-/

noncomputable section

open CategoryTheory MonoidalCategory Set
open scoped ContDiff

universe v u

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The circle of a belt is a smooth curve. -/
theorem contDiff_beltCircle (q : ℝ × ℝ × ℝ) (ρ : ℝ) : ContDiff ℝ ∞ (beltCircle q ρ) := by
  unfold beltCircle
  fun_prop

/-- The velocity of the circle of a belt of radius `ρ` at the parameter `s` is `2 * Real.pi * ρ`
times its unit tangent vector. -/
theorem hasDerivAt_beltCircle (q : ℝ × ℝ × ℝ) (ρ s : ℝ) :
    HasDerivAt (beltCircle q ρ) ((2 * Real.pi * ρ) • beltTangent s) s := by
  have hl : HasDerivAt (fun s : ℝ => 2 * Real.pi * s) (2 * Real.pi) s := by
    simpa using (hasDerivAt_id s).const_mul (2 * Real.pi)
  have h1 : HasDerivAt (fun s : ℝ => q.1 + ρ * Real.cos (2 * Real.pi * s))
      (2 * Real.pi * ρ * -Real.sin (2 * Real.pi * s)) s := by
    have h := (((Real.hasDerivAt_cos _).comp s hl).const_mul ρ).const_add q.1
    exact h.congr_deriv (by ring)
  have h2 : HasDerivAt (fun s : ℝ => q.2.1 + ρ * Real.sin (2 * Real.pi * s))
      (2 * Real.pi * ρ * Real.cos (2 * Real.pi * s)) s := by
    have h := (((Real.hasDerivAt_sin _).comp s hl).const_mul ρ).const_add q.2.1
    exact h.congr_deriv (by ring)
  have h := h1.prodMk (h2.prodMk (hasDerivAt_const s q.2.2))
  have e : (2 * Real.pi * ρ) • beltTangent s =
      (2 * Real.pi * ρ * -Real.sin (2 * Real.pi * s),
        2 * Real.pi * ρ * Real.cos (2 * Real.pi * s), (0 : ℝ)) := by
    simp [beltTangent, Prod.smul_mk]
  rw [e]
  exact h

/-- The circle of a belt has period `1` in its parameter. -/
theorem beltCircle_periodic (q : ℝ × ℝ × ℝ) (ρ : ℝ) : Function.Periodic (beltCircle q ρ) 1 := by
  intro s
  simp only [beltCircle, mul_add, mul_one, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The unit tangent vector of the circles of belts has period `1`. -/
theorem beltTangent_periodic : Function.Periodic beltTangent 1 := by
  intro s
  simp only [beltTangent, mul_add, mul_one, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The circle of a belt is a round circle with its coordinates permuted: its three coordinates
are the second, the third and the first coordinate of a round circle. -/
theorem beltCircle_eq (q : ℝ × ℝ × ℝ) (ρ s : ℝ) :
    beltCircle q ρ s = ((roundCircle (q.2.2, q.1, q.2.1) ρ s).2.1,
      (roundCircle (q.2.2, q.1, q.2.1) ρ s).2.2, (roundCircle (q.2.2, q.1, q.2.1) ρ s).1) :=
  rfl

/-- The circle is run through once: two parameters of `[0, 1]` give the same point only when
they are equal or are the two ends of the interval. -/
theorem beltCircle_eq_iff (q : ℝ × ℝ × ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) {s s' : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1)
    (h : beltCircle q ρ s = beltCircle q ρ s') : s = s' ∨ |s - s'| = 1 := by
  refine roundCircle_eq_iff (q.2.2, q.1, q.2.1) hρ hs hs' ?_
  rw [beltCircle_eq, beltCircle_eq] at h
  have h1 := congrArg (fun z : ℝ × ℝ × ℝ => z.1) h
  have h2 := congrArg (fun z : ℝ × ℝ × ℝ => z.2.1) h
  have h3 := congrArg (fun z : ℝ × ℝ × ℝ => z.2.2) h
  exact Prod.ext h3 (Prod.ext h1 h2)

/-- The circle lies in the closed cube of centre `q` and half side `ρ`. -/
theorem beltCircle_mem_closedBall (q : ℝ × ℝ × ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) (s : ℝ) :
    beltCircle q ρ s ∈ Metric.closedBall q ρ := by
  have h1 := mul_le_of_le_one_right hρ (Real.abs_cos_le_one (2 * Real.pi * s))
  have h2 := mul_le_of_le_one_right hρ (Real.abs_sin_le_one (2 * Real.pi * s))
  rw [mem_closedBall_space]
  simp only [beltCircle, sub_self, abs_zero, add_sub_cancel_left, abs_mul, abs_of_nonneg hρ]
  exact ⟨h1, h2, hρ⟩

/-- The points of the circle of a belt are at the distance `ρ` from the vertical line through
its centre, and at the height of its centre. -/
theorem beltCircle_sq (q : ℝ × ℝ × ℝ) (ρ s : ℝ) :
    ((beltCircle q ρ s).1 - q.1) ^ 2 + ((beltCircle q ρ s).2.1 - q.2.1) ^ 2 = ρ ^ 2 ∧
      (beltCircle q ρ s).2.2 = q.2.2 := by
  refine ⟨?_, rfl⟩
  have e := Real.sin_sq_add_cos_sq (2 * Real.pi * s)
  simp only [beltCircle]
  linear_combination ρ ^ 2 * e

/-- The velocity of the circle of a belt and the upward normal are independent. -/
theorem linearIndependent_belt (q : ℝ × ℝ × ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (s : ℝ) :
    LinearIndependent ℝ ![deriv (beltCircle q ρ) s, ((0, 0, 1) : ℝ × ℝ × ℝ)] := by
  rw [(hasDerivAt_beltCircle q ρ s).deriv, LinearIndependent.pair_iff]
  intro a b hab
  simp only [beltTangent, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.mk_eq_zero, mul_zero,
    zero_add, add_zero, mul_one] at hab
  obtain ⟨h1, h2, h3⟩ := hab
  have e := Real.sin_sq_add_cos_sq (2 * Real.pi * s)
  have ha1 : a * (2 * Real.pi * ρ) = 0 := by
    have : a * (2 * Real.pi * ρ) *
        (Real.sin (2 * Real.pi * s) ^ 2 + Real.cos (2 * Real.pi * s) ^ 2) = 0 := by
      linear_combination -Real.sin (2 * Real.pi * s) * h1 + Real.cos (2 * Real.pi * s) * h2
    rwa [e, mul_one] at this
  have ha : a = 0 := by
    rcases mul_eq_zero.1 ha1 with h | h
    · exact h
    · exact absurd h (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hρ)
  exact ⟨ha, h3⟩

namespace Diagram

/-- The diagram of one annulus of colour `X` and direction `ε`, between two boundaries without
points: the circle of radius `ρ` around `q` in the plane of height `q.2.2`, framed by the
upward normal of that plane. -/
def beltLoop {A B : Boundary C} (hA : A.pts = ∅) (hB : B.pts = ∅) (q : ℝ × ℝ × ℝ) {ρ : ℝ}
    (hρ : 0 < ρ) (hq : Metric.closedBall q ρ ⊆ openCube) (X : C) (ε : Bool) :
    Diagram A B where
  graph := loopGraph ε
  colouring := ⟨fun _ => X, fun c => c.elim0⟩
  strand := fun _ => beltCircle q ρ
  framing := fun _ _ => (0, 0, 1)
  plaque := fun c => c.elim0
  boundary_covered := by
    intro top a ha
    cases top <;> simp [hA, hB] at ha
  plaque_upward := fun c => c.elim0
  strand_contDiff := fun _ => contDiff_beltCircle q ρ
  framing_contDiff := fun _ => contDiff_const
  plaque_contDiff := fun c => c.elim0
  framing_independent := fun _ s _ => linearIndependent_belt q hρ.ne' s
  plaque_immersion := fun c => c.elim0
  annular_periodic := fun _ _ => ⟨beltCircle_periodic q ρ, fun _ => rfl⟩
  strand_injective := by
    intro r r' s s' hs hs' h
    refine ⟨Subsingleton.elim (α := Fin 1) r r', ?_⟩
    rcases beltCircle_eq_iff q hρ.ne' hs hs' h with h1 | h1
    · exact Or.inl h1
    · exact Or.inr ⟨rfl, h1⟩
  plaque_injective := fun c => c.elim0
  strand_plaque := fun _ c => c.elim0
  legs_attached := fun c => c.elim0
  strand_mem_openCube := fun _ s _ _ => hq (beltCircle_mem_closedBall q hρ.le s)
  plaque_mem_openCube := fun c => c.elim0
  free_end := by
    rintro b ⟨hb, -⟩
    exact absurd hb (by simp)

variable {A B : Boundary C}

/-- The points of the diagram of a belt are points of its circle. -/
theorem support_beltLoop_subset (hA : A.pts = ∅) (hB : B.pts = ∅) (q : ℝ × ℝ × ℝ) {ρ : ℝ}
    (hρ : 0 < ρ) (hq : Metric.closedBall q ρ ⊆ openCube) (X : C) (ε : Bool) :
    (beltLoop hA hB q hρ hq X ε : Diagram A B).support ⊆ range (beltCircle q ρ) := by
  rintro p (hp | hp)
  · obtain ⟨r, hp⟩ := mem_iUnion.1 hp
    obtain ⟨s, -, rfl⟩ := hp
    exact mem_range_self s
  · obtain ⟨c, -⟩ := mem_iUnion.1 hp
    exact c.elim0

/-- The stripped ribbon of the diagram of a belt: the points of the circle, each with the non-zero
multiples of the unit tangent vector and with the framing vectors. It depends neither on the
colour nor on the direction. -/
theorem bands_figure_beltLoop (hA : A.pts = ∅) (hB : B.pts = ∅) (q : ℝ × ℝ × ℝ) {ρ : ℝ}
    (hρ : 0 < ρ) (hq : Metric.closedBall q ρ ⊆ openCube) (X : C) (ε : Bool) :
    (beltLoop hA hB q hρ hq X ε : Diagram A B).figure.bands = beltBand q ρ := by
  have ho : outward ε ≠ 0 := by cases ε <;> norm_num [outward]
  have ho' : outward ε * outward ε = 1 := by cases ε <;> norm_num [outward]
  have hπ : 2 * Real.pi * ρ ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hρ.ne'
  ext z
  constructor
  · rintro ⟨w, ⟨r, s, hs, a', ha', b, hb, c, rfl⟩, a, ha, rfl⟩
    refine ⟨s, a * (a' * outward ε) * (2 * Real.pi * ρ), b, c * (2 * Real.pi * ρ),
      mul_ne_zero (mul_ne_zero ha (mul_ne_zero ha'.ne' ho)) hπ, hb, ?_⟩
    show (beltCircle q ρ s, a • (a' * outward ε) • deriv (beltCircle q ρ) s,
      b • ((0, 0, 1) : ℝ × ℝ × ℝ) + c • deriv (beltCircle q ρ) s) = _
    rw [(hasDerivAt_beltCircle q ρ s).deriv, smul_smul, smul_smul, smul_smul]
  · rintro ⟨s, a, b, c, ha, hb, rfl⟩
    have hs₀ : Int.fract s ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
    refine ⟨(beltCircle q ρ (Int.fract s),
      (1 * outward ε) • deriv (beltCircle q ρ) (Int.fract s),
      b • ((0, 0, 1) : ℝ × ℝ × ℝ) +
        (c / (2 * Real.pi * ρ)) • deriv (beltCircle q ρ) (Int.fract s), X),
      ⟨(0 : Fin 1), Int.fract s, hs₀, 1, one_pos, b, hb, c / (2 * Real.pi * ρ), rfl⟩,
      a * outward ε / (2 * Real.pi * ρ), div_ne_zero (mul_ne_zero ha ho) hπ, ?_⟩
    have e1 : a * outward ε / (2 * Real.pi * ρ) * (1 * outward ε) * (2 * Real.pi * ρ) = a := by
      have e : a * outward ε / (2 * Real.pi * ρ) * (1 * outward ε) * (2 * Real.pi * ρ) =
          a * (outward ε * outward ε) := by field_simp
      rw [e, ho', mul_one]
    have e2 : c / (2 * Real.pi * ρ) * (2 * Real.pi * ρ) = c := by field_simp
    show (beltCircle q ρ s, a • beltTangent s,
        b • ((0, 0, 1) : ℝ × ℝ × ℝ) + c • beltTangent s) =
      (beltCircle q ρ (Int.fract s), (a * outward ε / (2 * Real.pi * ρ)) •
        (1 * outward ε) • deriv (beltCircle q ρ) (Int.fract s),
        b • ((0, 0, 1) : ℝ × ℝ × ℝ) +
          (c / (2 * Real.pi * ρ)) • deriv (beltCircle q ρ) (Int.fract s))
    rw [(hasDerivAt_beltCircle q ρ (Int.fract s)).deriv, smul_smul, smul_smul, smul_smul,
      periodic_fract (beltCircle_periodic q ρ), periodic_fract beltTangent_periodic, e1, e2]

end Diagram

namespace ESRG.Rep

variable {A B : Boundary C} {P : Set C}

/-- A belt adjoined to the surgery ribbons. If the circle of centre `q` and radius `ρ` in the
plane of height `q.2.2` lies in a closed cube inside the open cube and meets neither the graph
nor the surgery ribbons of `R`, then the graph of `R` with the surgery ribbons of `R` and the
belt of centre `q` and radius `ρ` is a ribbon diagram with surgery ribbons. -/
theorem exists_adjoin_belt (R : ESRG.Rep P A B) (q : ℝ × ℝ × ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (hq : Metric.closedBall q ρ ⊆ openCube)
    (h : ∀ s, beltCircle q ρ s ∉ R.graph.support ∪
      (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => z.1) '' R.ribbons) :
    ∃ R' : ESRG.Rep P A B, R'.graph = R.graph ∧
      R'.ribbons = R.ribbons ∪ beltBand q ρ := by
  obtain ⟨Λ, hΛ⟩ := R.exists_link
  have hG := Diagram.support_beltLoop_subset (C := C) Boundary.empty_pts Boundary.empty_pts q hρ
    hq (𝟙_ C) true
  obtain ⟨Λ₁, hΛ₁⟩ := hΛ.exists_union _ rfl
    (disjoint_left.2 fun p hp hpG => by
      obtain ⟨s, rfl⟩ := hG hpG
      exact h s (Or.inl hp))
    (disjoint_left.2 fun p hp hpG => by
      obtain ⟨s, rfl⟩ := hG hpG
      rw [hΛ.support_eq] at hp
      exact h s (Or.inr hp))
  rw [Diagram.bands_figure_beltLoop] at hΛ₁
  exact ⟨⟨(R.graph, R.ribbons ∪ beltBand q ρ), R.colour_mem, Λ₁, hΛ₁⟩, rfl, rfl⟩

end ESRG.Rep

end RibbonGraphB
