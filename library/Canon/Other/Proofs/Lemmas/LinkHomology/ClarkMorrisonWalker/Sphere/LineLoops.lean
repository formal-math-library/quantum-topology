import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.ForgottenLoops
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Vertical lines as loops of the pole

A vertical line, closed up at the pole, is parametrised by the angle from the upper end. Lines
that are far from a link are forgotten, and being forgotten does not change near a line that
misses the link.

## Main definitions

* `SphereTurn.vertPoint`, `SphereTurn.lineLoop`, `SphereTurn.horizPart`, `SphereTurn.vertAngle`.

## Main results

* `SphereTurn.vertPoint_horizPart`;
* `ClarkMorrisonWalker.exists_isForgotten_lineLoop_far`,
  `ClarkMorrisonWalker.eventually_isForgotten_lineLoop_iff`.
-/

noncomputable section

open Set Function Filter
open scoped ContDiff Topology
open Real (smoothTransition sin cos arctan)
open scoped Real

namespace Canon

open SphereTurn

namespace SphereTurn

/-- The vector of the vertical line over `q` at the angle `θ`. -/
def vertVector (q : ℝ × ℝ) (θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[sin θ * q.1, sin θ * q.2, cos θ]

theorem vertVector_ne_zero (q : ℝ × ℝ) (θ : ℝ) : vertVector q θ ≠ 0 ∨ sin θ ≠ 0 := by
  refine or_iff_not_imp_right.2 fun h e => ?_
  have h2 := Real.sin_sq_add_cos_sq θ
  have hc : cos θ = 0 := by simpa [vertVector] using congrArg (fun v => v 2) e
  simp [not_not.1 h, hc] at h2

/-- The point of the vertical line over `q` at the angle `θ`. -/
def vertPoint (q : ℝ × ℝ) (θ : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  homPoint (vertVector q θ) (sin θ)

theorem contDiff_vertVector : ContDiff ℝ ∞ fun z : (ℝ × ℝ) × ℝ => vertVector z.1 z.2 := by
  refine contDiff_euclidean.2 fun j => ?_
  fin_cases j <;> simp [vertVector] <;> fun_prop

theorem contDiff_vertPoint : ContDiff ℝ ∞ fun z : (ℝ × ℝ) × ℝ => vertPoint z.1 z.2 :=
  contDiff_homPoint contDiff_vertVector (Real.contDiff_sin.comp contDiff_snd)
    fun z => vertVector_ne_zero z.1 z.2

theorem norm_vertPoint (q : ℝ × ℝ) (θ : ℝ) : ‖vertPoint q θ‖ = 1 :=
  norm_homPoint (vertVector_ne_zero q θ)

theorem vertPoint_of_sin_eq_zero {q : ℝ × ℝ} {θ : ℝ} (h : sin θ = 0) : vertPoint q θ = pole := by
  rw [vertPoint, h, homPoint_zero_weight]
  exact (vertVector_ne_zero q θ).resolve_right (by simp [h])

theorem toSphereThree_ne_vertPoint {q : ℝ × ℝ} {p : EuclideanSpace ℝ (Fin 3)}
    (h : (p 0, p 1) ≠ q) (θ : ℝ) : (toSphereThree p).1 ≠ vertPoint q θ :=
  toSphereThree_ne_homPoint (vertVector_ne_zero q θ) fun hw e => h <| by
    rw [e]
    ext <;> simp [vertVector, hw]

/-- The loop along the vertical line over `q`, downwards. -/
def lineLoop (q : ℝ × ℝ) (s : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  vertPoint q (π * smoothTransition s)

theorem isRestingPath_lineLoop (q : ℝ × ℝ) : SphereIsotopy.IsRestingPath (lineLoop q) :=
  ⟨(contDiff_vertPoint.comp ((contDiff_const (c := q)).prodMk
      ((contDiff_const (c := π)).mul smoothTransition.contDiff)) :), fun _ => norm_vertPoint _ _,
    fun s hs => vertPoint_of_sin_eq_zero (by simp [smoothTransition.zero_of_nonpos hs]),
    fun s hs => vertPoint_of_sin_eq_zero (by simp [smoothTransition.one_of_one_le hs])⟩

/-- The horizontal part of the point of space under a point of the sphere. -/
def horizPart (x : EuclideanSpace ℝ (Fin 4)) : ℝ × ℝ := (x 0 / (1 - x 3), x 1 / (1 - x 3))

/-- The angle of a point of the sphere on the vertical line through it. -/
def vertAngle (x : EuclideanSpace ℝ (Fin 4)) : ℝ := π / 2 - arctan (x 2 / (1 - x 3))

theorem vertAngle_mem (x : EuclideanSpace ℝ (Fin 4)) : vertAngle x ∈ Ioo 0 π := by
  have h₁ := Real.arctan_lt_pi_div_two (x 2 / (1 - x 3))
  have h₂ := Real.neg_pi_div_two_lt_arctan (x 2 / (1 - x 3))
  constructor <;> simp only [vertAngle] <;> linarith

theorem continuousAt_horizPart {x : EuclideanSpace ℝ (Fin 4)} (h : x 3 ≠ 1) :
    ContinuousAt horizPart x := by
  have h' : 1 - x 3 ≠ 0 := sub_ne_zero.2 h.symm
  have hc : ∀ j, Continuous fun y : EuclideanSpace ℝ (Fin 4) => y j := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous
  exact ((hc 0).continuousAt.div (continuous_const.sub (hc 3)).continuousAt h').prodMk
    ((hc 1).continuousAt.div (continuous_const.sub (hc 3)).continuousAt h')

theorem continuousAt_vertAngle {x : EuclideanSpace ℝ (Fin 4)} (h : x 3 ≠ 1) :
    ContinuousAt vertAngle x := by
  have h' : 1 - x 3 ≠ 0 := sub_ne_zero.2 h.symm
  have hc : ∀ j, Continuous fun y : EuclideanSpace ℝ (Fin 4) => y j := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous
  exact continuousAt_const.sub (Real.continuous_arctan.continuousAt.comp
    ((hc 2).continuousAt.div (continuous_const.sub (hc 3)).continuousAt h'))

theorem vertPoint_horizPart {x : EuclideanSpace ℝ (Fin 4)} (hn : ‖x‖ = 1) (h : x ≠ pole) :
    vertPoint (horizPart x) (vertAngle x) = x := by
  have hw : sin (vertAngle x) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (vertAngle_mem x).1 (vertAngle_mem x).2).ne'
  obtain ⟨p, rfl⟩ : ∃ p, (toSphereThree p).1 = x :=
    ⟨_, toSphereThree_stereographicExtension hn h⟩
  rw [vertPoint, homPoint_eq_toSphereThree hw]
  refine congrArg (fun p => (toSphereThree p).1) ?_
  have h0 := (sqLength_add_one_pos p).ne'
  have h3 : 1 - (toSphereThree p).1 3 = 2 / (sqLength p + 1) := by
    simp [toSphereThree, SphereThree.mk']
    field_simp
    ring
  have hj : ∀ j : Fin 3, (toSphereThree p).1 (Fin.castSucc j) / (1 - (toSphereThree p).1 3) =
      p j := fun j => by
    rw [h3]
    fin_cases j <;> simp [toSphereThree, SphereThree.mk'] <;> field_simp
  have h2 : cos (vertAngle (toSphereThree p).1) = p 2 * sin (vertAngle (toSphereThree p).1) := by
    rw [vertAngle, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, ← Real.tan_mul_cos
      (Real.cos_arctan_pos _).ne', Real.tan_arctan]
    exact congrArg (· * _) (hj 2)
  ext j
  fin_cases j <;> simp [vertVector, horizPart]
  · rw [inv_mul_cancel_left₀ hw]; exact hj 0
  · rw [inv_mul_cancel_left₀ hw]; exact hj 1
  · rw [h2, mul_comm (p 2), inv_mul_cancel_left₀ hw]

end SphereTurn

namespace Link

variable {A : Link} {q : ℝ × ℝ}

theorem isPolePath_lineLoop (h : ∀ i t, A.shadow i t ≠ q) :
    (SphereIsotopy.refl A.toSphereLink).IsPolePath (lineLoop q) :=
  ⟨isRestingPath_lineLoop q, fun i _ t => toSphereThree_ne_vertPoint (h i t) _⟩

theorem isClosed_shadow (A : Link) : IsClosed {q | ∃ i t, A.shadow i t = q} := by
  have : {q | ∃ i t, A.shadow i t = q} = ⋃ i, range (A.shadow i) := by ext; simp
  rw [this]
  exact isClosed_iUnion_of_finite fun i =>
    ((show Periodic (A.shadow i) 1 from fun t => by
      simp only [Link.shadow, A.periodic i t]).compact_of_continuous one_ne_zero
        (A.contDiff_shadow i).continuous).isClosed

end Link

namespace ClarkMorrisonWalker

variable {R : Type} [CommRing R] {u : Rˣ}
  {hsq : ∀ X : DrawnDiagram, IsSquareZero R u X.diagram}
  {cls : ∀ X Y : DrawnDiagram, (X.link ⟶ Y.link) →
    (X.disorientedKh (hsq X) ⟶ Y.disorientedKh (hsq Y))}
  {A : Link}

/-- Whether a vertical line is forgotten does not change nearby. -/
theorem eventually_isForgotten_lineLoop_iff {q : ℝ × ℝ} (h : ∀ i t, A.shadow i t ≠ q) :
    ∀ᶠ q' in 𝓝 q, (∀ i t, A.shadow i t ≠ q') ∧
      (IsForgotten cls A (lineLoop q') ↔ IsForgotten cls A (lineLoop q)) := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 A.isClosed_shadow.isOpen_compl q
    (by simpa using h)
  filter_upwards [Metric.ball_mem_nhds q hε] with q' hq'
  have hoff : ∀ x ∈ Icc (0 : ℝ) 1, ∀ i t, A.shadow i t ≠ (1 - x) • q + x • q' :=
    fun x hx i t e => hball (convex_ball q ε (Metric.mem_ball_self hε) hq'
      (sub_nonneg.2 hx.2) hx.1 (sub_add_cancel 1 x)) ⟨i, t, e⟩
  refine ⟨fun i t => by simpa using hoff 1 (by simp) i t, ?_⟩
  have hz : Continuous fun z : ℝ × ℝ => ((1 - z.1) • q + z.1 • q', π * smoothTransition z.2) :=
    (((continuous_const.sub continuous_fst).smul continuous_const).add
      (continuous_fst.smul continuous_const)).prodMk
        (continuous_const.mul (smoothTransition.continuous.comp continuous_snd))
  have key := isForgotten_iff_of_family (cls := cls) (A := A)
    (Γ := fun x => lineLoop ((1 - x) • q + x • q')) (contDiff_vertPoint.continuous.comp hz :)
    fun x hx => Link.isLoopOff_of_isPolePath (Link.isPolePath_lineLoop (hoff x hx))
  simpa using key.symm

/-- Lines far from the link are forgotten. -/
theorem exists_isForgotten_lineLoop_far (hF : IsMovieFunctor hsq cls) (A : Link) :
    ∃ r : ℝ, ∀ q : ℝ × ℝ, r < ‖q‖ →
      (∀ i t, A.shadow i t ≠ q) ∧ IsForgotten cls A (lineLoop q) := by
  obtain ⟨r, hr⟩ : ∃ r, ∀ q ∈ {q | ∃ i t, A.shadow i t = q}, ‖q‖ ≤ r := by
    have : {q | ∃ i t, A.shadow i t = q} = ⋃ i, range (A.shadow i) := by ext; simp
    rw [this]
    refine (isCompact_iUnion fun i => ?_).isBounded.exists_norm_le
    exact (show Periodic (A.shadow i) 1 from fun t => by
      simp only [Link.shadow, A.periodic i t]).compact_of_continuous one_ne_zero
        (A.contDiff_shadow i).continuous
  refine ⟨max r 0, fun q hq => ⟨fun i t e =>
    ((le_max_left _ _).trans_lt hq).not_ge (hr q ⟨i, t, e⟩), ?_⟩⟩
  have hq0 : q ≠ 0 := norm_pos_iff.1 ((le_max_right _ _).trans_lt hq)
  have hV : ∀ θ, vertVector q θ ≠ 0 := fun θ e => by
    rcases vertVector_ne_zero q θ with h | h
    · exact h e
    · refine hq0 (Prod.ext ?_ ?_)
      · simpa [vertVector, h] using congrArg (fun v => v 0) e
      · simpa [vertVector, h] using congrArg (fun v => v 1) e
  -- the weight shrinks and the line moves away
  have hθ : Continuous fun s => π * smoothTransition s :=
    continuous_const.mul smoothTransition.continuous
  have key := isForgotten_iff_of_pairs (cls := cls) (A := A)
    (Y := fun _ s => vertVector q (π * smoothTransition s))
    (w := fun x s => (1 - x) * sin (π * smoothTransition s))
    (contDiff_vertVector.continuous.comp
      ((continuous_const (y := q)).prodMk (hθ.comp (continuous_snd (X := ℝ)))) :)
    (((continuous_const (y := (1 : ℝ))).sub continuous_fst).mul
      (Real.continuous_sin.comp (hθ.comp (continuous_snd (X := ℝ)))) :)
    fun x hx => ⟨fun s => .inl (hV _), fun s hs => by
      rcases hs with hs | hs
      · simp [smoothTransition.zero_of_nonpos hs]
      · simp [smoothTransition.one_of_one_le hs], fun s hs i t e => ?_⟩
  · simp only [sub_zero, one_mul, sub_self, zero_mul, homPoint_zero_weight (hV _)] at key
    exact key.2 (isForgotten_const hF A)
  -- the moved line is further out
  obtain ⟨hx0, hs0⟩ := mul_ne_zero_iff.1 hs
  have he : A.shadow i t = (1 - x)⁻¹ • q := by
    rw [Link.shadow, e]
    ext <;> simp [vertVector] <;> field_simp
  have hle := hr _ ⟨i, t, he⟩
  rw [norm_smul, norm_inv, Real.norm_eq_abs] at hle
  have hx1 : |1 - x| ≤ 1 := abs_le.2 ⟨by linarith [hx.1, hx.2], by linarith [hx.1]⟩
  have : ‖q‖ ≤ |1 - x|⁻¹ * ‖q‖ :=
    le_mul_of_one_le_left (norm_nonneg q) ((one_le_inv₀ (abs_pos.2 hx0)).2 hx1)
  linarith [le_max_left r 0]

end ClarkMorrisonWalker

end Canon

end
