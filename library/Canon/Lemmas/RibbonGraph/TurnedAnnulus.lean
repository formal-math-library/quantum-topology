/-
The round annulus of the cube whose framing makes one full turn, and its self-linking.
-/
import Canon.Lemmas.RibbonGraph.DeformationTangle
import Canon.Lemmas.RibbonGraph.RoundAnnulus
import Canon.Lemmas.Tangle.CircleFraming

/-!
# The round annulus with one full turn

`RibbonGraphB.Diagram.turnedAnnulus X` has the core, the graph and the colour of
`RibbonGraphB.Diagram.roundAnnulus X true`, and its framing makes one full turn around the core.
Its self-linking number differs by one from that of the flat annulus, so it cannot be deformed
into it.

* `RibbonGraphB.Diagram.turnedAnnulus`: the diagram.
* `RibbonGraphB.Diagram.not_isDeformableTo_turnedAnnulus`: it is not deformable into the flat
  annulus.
-/

open CategoryTheory MonoidalCategory Set Filter
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

/-- The framing of the turned annulus at the parameter `s` of the round circle: the vertical
vector turned by the angle `2 π s` towards the radius. -/
def turnedFrame (s : ℝ) : ℝ × ℝ × ℝ :=
  (Real.sin (2 * Real.pi * s) * Real.cos (2 * Real.pi * s),
    Real.sin (2 * Real.pi * s) * Real.sin (2 * Real.pi * s), Real.cos (2 * Real.pi * s))

theorem contDiff_turnedFrame : ContDiff ℝ ∞ turnedFrame := by
  unfold turnedFrame
  fun_prop

theorem periodic_turnedFrame : Function.Periodic turnedFrame 1 := by
  intro s
  simp only [turnedFrame, mul_add, mul_one, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The turned framing is nowhere tangent to the round circle. -/
theorem linearIndependent_turnedFrame (s : ℝ) :
    LinearIndependent ℝ ![deriv roundStrand s, turnedFrame s] := by
  rw [deriv_roundStrand, turnedFrame, LinearIndependent.pair_iff]
  intro a b h
  simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, mul_zero, zero_add, Prod.mk_eq_zero] at h
  obtain ⟨h1, h2, h3⟩ := h
  have e := Real.sin_sq_add_cos_sq (2 * Real.pi * s)
  have ha : a = 0 := by
    have : a * (Real.pi / 2) = 0 := by
      linear_combination Real.cos (2 * Real.pi * s) * h2 - Real.sin (2 * Real.pi * s) * h1 -
        a * (Real.pi / 2) * e
    simpa [Real.pi_ne_zero] using this
  subst ha
  exact ⟨rfl, by linear_combination h2 + Real.cos (2 * Real.pi * s) * h3 - b * e⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

/-- The round annulus coloured `X`, directed counterclockwise, whose framing makes one full turn
around the core. -/
def turnedAnnulus (X : C) : Diagram (Boundary.empty : Boundary C) Boundary.empty where
  __ := roundAnnulus X true
  framing := fun _ => turnedFrame
  framing_contDiff := fun _ => contDiff_turnedFrame
  framing_independent := fun _ s _ => linearIndependent_turnedFrame s
  annular_periodic := fun _ _ => ⟨periodic_roundStrand, periodic_turnedFrame⟩
  legs_attached := fun c => Fin.elim0 c
  free_end := by
    rintro ⟨r, e⟩ hb
    exact absurd hb.1 (by simp [roundAnnulus, annulusGraph])

/-- **A full turn of the framing of the round annulus cannot be undone by a deformation.** -/
theorem not_isDeformableTo_turnedAnnulus (X : C) :
    ¬ (roundAnnulus X true).IsDeformableTo (turnedAnnulus X) := by
  intro h
  obtain ⟨T, hT⟩ : ∃ T, T = (roundAnnulus X true).tangle rfl Boundary.isCentred_empty
    Boundary.isCentred_empty := ⟨_, rfl⟩
  obtain ⟨T', hT'⟩ : ∃ T' : FramedTangleB (roundAnnulus X true).graph.numArcs
      (roundAnnulus X true).graph.numCircles, T' = (turnedAnnulus X).tangle rfl
      Boundary.isCentred_empty Boundary.isCentred_empty := ⟨_, rfl⟩
  have hiso : T.FreeEndIsotopic T' := by
    subst hT hT'
    exact (TangleB.FramedHom.mk_eq_mk_iff _ _).1
      (h.tangleClass_eq rfl rfl Boundary.isCentred_empty Boundary.isCentred_empty)
  obtain ⟨τ, hτ⟩ := hiso.exists_perm_selfLinking_eq
  obtain ⟨j⟩ : Nonempty (Fin (roundAnnulus X true).graph.numCircles) :=
    ⟨(roundAnnulus X true).graph.circleEquiv.symm ⟨(0 : Fin 1), rfl⟩⟩
  -- the curve and the two fields in the box of tangles
  set γ : ℝ → ℝ × ℝ × ℝ := fun t => toBox (roundStrand (1 - t)) with hγ
  set v : ℝ → ℝ × ℝ × ℝ := fun _ => (0, 0, 1) with hv
  set M : ℝ → ℝ × ℝ × ℝ := fun t =>
    (Real.sin (2 * Real.pi * t), Real.cos (2 * Real.pi * t), 0) with hM
  have hc : ∀ t : ℝ, Real.cos (2 * Real.pi * (1 - t)) = Real.cos (2 * Real.pi * t) := by
    intro t
    rw [mul_sub, mul_one, Real.cos_two_pi_sub]
  have hs : ∀ t : ℝ, Real.sin (2 * Real.pi * (1 - t)) = -Real.sin (2 * Real.pi * t) := by
    intro t
    rw [mul_sub, mul_one, Real.sin_two_pi_sub]
  have hγ' : γ = fun t => (1 / 2 - 1 / 4 * Real.sin (2 * Real.pi * t),
      -(1 / 4 * Real.cos (2 * Real.pi * t)), (1 / 2 : ℝ)) := by
    funext t
    simp only [hγ, toBox, roundStrand, hc, hs]
    refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> ring
  have hd : ∀ t, deriv γ t = (-(Real.pi / 2 * Real.cos (2 * Real.pi * t)),
      Real.pi / 2 * Real.sin (2 * Real.pi * t), 0) := by
    intro t
    rw [hγ']
    have hx : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
    rw [(((hx.sin.const_mul (1 / 4 : ℝ)).const_sub (1 / 2)).prodMk
      (((hx.cos.const_mul (1 / 4 : ℝ)).fun_neg).prodMk (hasDerivAt_const t (1 / 2 : ℝ)))).deriv]
    refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> ring
  obtain ⟨ε₀, hε₀, key⟩ := GaussLinking.exists_pos_forall_gaussLinking_turns (γ := γ) (v := v)
    (M := M) (by rw [hγ']; fun_prop) (by fun_prop) (by fun_prop)
    (fun t => by simp only [hγ', mul_add, mul_one, Real.cos_add_two_pi, Real.sin_add_two_pi])
    (fun t => rfl)
    (fun t => by simp only [hM, mul_add, mul_one, Real.cos_add_two_pi, Real.sin_add_two_pi])
    (fun t t' e => by
      obtain ⟨k, hk⟩ := roundStrand_eq_iff.1 (toBox_injective e)
      exact ⟨k, by linarith⟩)
    (fun t => by
      rw [hd]
      simp only [hv, hM, GaussLinking.det3]
      nlinarith [Real.pi_pos, Real.sin_sq_add_cos_sq (2 * Real.pi * t)]) 1
  have e1 : ∀ i, T.circle i = γ ∧ T.circleFrame i = v := by
    intro i
    subst hT
    refine ⟨rfl, funext fun t => ?_⟩
    show toBoxL ((0 : ℝ), (0 : ℝ), (1 : ℝ)) = _
    simp [hv]
  have e2 : ∀ i, T'.circle i = γ ∧ T'.circleFrame i = fun t =>
      Real.cos (2 * Real.pi * ((1 : ℤ) : ℝ) * t) • v t +
        Real.sin (2 * Real.pi * ((1 : ℤ) : ℝ) * t) • M t := by
    intro i
    subst hT'
    refine ⟨rfl, funext fun t => ?_⟩
    show toBoxL (turnedFrame (1 - t)) = _
    simp only [turnedFrame, hc, hs, toBoxL_apply, hv, hM, Int.cast_one, mul_one, Prod.smul_mk,
      smul_eq_mul, Prod.mk_add_mk]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> ring
  obtain ⟨ε, h1, h2, h3⟩ := ((T.eventually_pushOffLinking_eq j).and
    ((T'.eventually_pushOffLinking_eq (τ j)).and (Ioc_mem_nhdsGT hε₀))).exists
  have key' := key ε h3
  rw [hτ j] at h2
  rw [← h1] at h2
  unfold FramedTangleB.pushOffLinking at h2
  rw [(e2 _).1, (e2 _).2, (e1 _).1, (e1 _).2, key'] at h2
  have hπ := Real.pi_pos
  rw [div_left_inj' (by positivity)] at h2
  push_cast at h2
  linarith

end Diagram

end RibbonGraphB

end
