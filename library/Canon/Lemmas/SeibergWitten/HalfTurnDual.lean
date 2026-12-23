/-
The Hodge star of a one-form of the half-turn manifold, in the twisted frame.
-/
import Canon.Lemmas.Manifold.HalfTurnOrientation
import Canon.Lemmas.SeibergWitten.FrameForm

/-!
# Hodge duals of one-forms on the half-turn manifold

A two-form on a three-manifold with a frame `e` is determined by its values on the pairs
`(e (i + 1), e (i + 2))`, its components in the frame.  On the half-turn manifold with its flat
metric, its standard orientation and its twisted frame, the Hodge star of a one-form `a` is the
two-form with components `a (e i)`; the Hodge star of `dx₀` is the form `θ¹ ∧ θ²` of the dual
coframe.

## Main results

* `Manifold.eq_frameTwoForm_of_apply_succ`: a two-form with the components `c` in the frame is
  `Manifold.frameTwoForm he c`.
* `Manifold.HalfTurn.hodgeStar_eq_frameTwoForm`: the Hodge star of a one-form of the half-turn
  manifold in the twisted frame.
* `Manifold.HalfTurn.hodgeStar_axisForm`: `⋆dx₀ = θ¹ ∧ θ²`.
-/

open scoped Manifold ContDiff
open Set Module Manifold

noncomputable section

namespace Manifold

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- A two-form on a three-manifold with a global frame `e` is determined by its components, its
values on the pairs `(e (i + 1), e (i + 2))`, indices modulo three: the form with the components
`c` is `Manifold.frameTwoForm he c`. -/
theorem eq_frameTwoForm_of_apply_succ (he : IsLocalFrameOn I E ∞ e univ)
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} {c : M → Fin 3 → ℝ}
    (h : ∀ x i, η x ![e (i + 1) x, e (i + 2) x] = c x i) : η = frameTwoForm he c := by
  funext x
  have hc : ∀ j, he.toBasisAt (mem_univ x) j = e j x :=
    fun j => IsLocalFrameOn.toBasisAt_coe he (mem_univ x) j
  have hsw : ∀ (a : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (v w : TangentSpace I x),
      a ![w, v] = -a ![v, w] := by
    intro a v w
    have hs : a (![v, w] ∘ Equiv.swap 0 1) = -a ![v, w] :=
      a.toAlternatingMap.map_swap ![v, w] (show (0 : Fin 2) ≠ 1 by decide)
    rw [← hs]
    congr 1
    funext i
    fin_cases i <;> rfl
  have key : ∀ i, η x ![e (i + 1) x, e (i + 2) x] =
      frameTwoForm he c x ![e (i + 1) x, e (i + 2) x] :=
    fun i => (h x i).trans (frameTwoForm_apply_succ he c x i).symm
  refine ContinuousAlternatingMap.toAlternatingMap_injective
    ((he.toBasisAt (mem_univ x)).ext_alternating fun v hv => ?_)
  have hv' : v 0 ≠ v 1 := fun h01 => absurd (hv h01) (by decide)
  have hvec : (fun i => he.toBasisAt (mem_univ x) (v i)) = ![e (v 0) x, e (v 1) x] := by
    funext i
    fin_cases i
    · exact hc (v 0)
    · exact hc (v 1)
  rw [hvec]
  change η x ![e (v 0) x, e (v 1) x] = frameTwoForm he c x ![e (v 0) x, e (v 1) x]
  generalize v 0 = p at hv' ⊢
  generalize v 1 = q at hv' ⊢
  have h0 := key 0
  have h1 := key 1
  have h2 := key 2
  fin_cases p <;> fin_cases q <;> first
    | exact absurd rfl hv'
    | assumption
    | (rw [hsw (η x), hsw (frameTwoForm he c x)]; exact congrArg Neg.neg (by assumption))

end General

namespace HalfTurn

/-- On the half-turn manifold with its flat metric and its standard orientation, the Hodge star
of a one-form `a` is the two-form with the components `a (e i)` in the twisted frame: the sum
of the `a (e i) • θ^(i+1) ∧ θ^(i+2)` for the dual coframe `θ`, indices modulo three. -/
theorem hodgeStar_eq_frameTwoForm
    (hframe : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ frame univ)
    (a : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 1]→L[ℝ] ℝ) :
    hodgeStar metric orientation 2 a = frameTwoForm hframe fun Q i => a Q ![frame i Q] :=
  eq_frameTwoForm_of_apply_succ hframe fun Q i => hodgeStar_one_form_apply_frame a Q i

/-- On the half-turn manifold the Hodge star of the form `dx₀` is the form `θ¹ ∧ θ²` of the
coframe dual to the twisted frame: the form with the constant components `(1, 0, 0)`. -/
theorem hodgeStar_axisForm
    (hframe : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ frame univ) :
    hodgeStar metric orientation 2 axisForm = frameTwoForm hframe fun _ => ![1, 0, 0] := by
  rw [hodgeStar_eq_frameTwoForm hframe]
  congr 1
  funext Q i
  rw [axisForm_apply_frame]
  fin_cases i <;> rfl

end HalfTurn

end Manifold
