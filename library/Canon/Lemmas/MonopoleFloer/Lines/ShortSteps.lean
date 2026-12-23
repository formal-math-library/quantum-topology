/-
Short steps along a path of exact one-forms.
-/
import Canon.Lemmas.MonopoleFloer.Lines.Moving
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.ExactPerturbation
import Canon.Lemmas.SeibergWitten.LargeField.AntiSelfDual

/-!
# Short steps

Exact one-forms between two given ones are a path of data of monopole Floer theory, with one metric.
Short steps along this path lead from one of the one-forms to the other one.

## Main definitions

* `FurtherProofs.MonopoleKnot.TimeLine.step`: a function that leads from one value to another one
  within a unit of time.
* `FurtherProofs.MonopoleKnot.TimeLine.stopped`: a time that comes to rest.
* `FurtherProofs.MonopoleKnot.DataPath.exactPath P s hl`: the path of the exact one-forms with the
  primitives `l t`, for the metric at the time `s`.
* `FurtherProofs.MonopoleKnot.DataPath.exactLine P s hξ hξ'`: the case `l t = ξ + t • ξ'`.
* `FurtherProofs.MonopoleKnot.DataPath.KeepsNear`: near equations keep the allowed pairs.
-/

open Manifold MonopoleFloer Set
open Real (smoothTransition)
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The function that leads from `s` to `s'` within the interval `[0, 1]`. -/
def TimeLine.step (s s' : V) : TimeLine s s' where
  toFun τ := s + smoothTransition τ • (s' - s)
  contDiff := contDiff_const.add (smoothTransition.contDiff.smul contDiff_const)
  bound := 1
  one_le_bound := le_rfl
  eq_left τ hτ := by simp [smoothTransition.zero_of_nonpos (show τ ≤ 0 by linarith)]
  eq_right τ hτ := by simp [smoothTransition.one_of_one_le hτ.le]

/-- The identity on `[-S, S]`, which comes to rest within a unit of time before and after it. -/
def TimeLine.stopped {S : ℝ} (hS : 0 ≤ S) : TimeLine (-(S + 1)) (S + 1) where
  toFun t := t + smoothTransition (t - S) * (S + 1 - t) - smoothTransition (-t - S) * (S + 1 + t)
  contDiff := by
    have h1 : ContDiff ℝ ∞ fun t : ℝ => smoothTransition (t - S) :=
      smoothTransition.contDiff.comp (by fun_prop)
    have h2 : ContDiff ℝ ∞ fun t : ℝ => smoothTransition (-t - S) :=
      smoothTransition.contDiff.comp (by fun_prop)
    fun_prop
  bound := S + 1
  one_le_bound := by linarith
  eq_left t ht := by
    rw [smoothTransition.zero_of_nonpos (x := t - S) (by linarith),
      smoothTransition.one_of_one_le (x := -t - S) (by linarith)]
    ring
  eq_right t ht := by
    rw [smoothTransition.zero_of_nonpos (x := -t - S) (by linarith),
      smoothTransition.one_of_one_le (x := t - S) (by linarith)]
    ring

/-- A function which rests off `[-S, S]` does not change if the time comes to rest there. -/
theorem TimeLine.apply_stopped {X : Type*} {S : ℝ} (hS : 0 ≤ S) {f : ℝ → X}
    (h : ∀ t ≤ -S, f t = f (-S)) (h' : ∀ t ≥ S, f t = f S) (t : ℝ) :
    f ((TimeLine.stopped hS).toFun t) = f t := by
  have h0 (x : ℝ) := smoothTransition.nonneg x
  have h1 (x : ℝ) := smoothTransition.le_one x
  change f (t + smoothTransition (t - S) * (S + 1 - t) -
    smoothTransition (-t - S) * (S + 1 + t)) = f t
  rcases le_total t (-S) with ht | ht
  · rw [smoothTransition.zero_of_nonpos (x := t - S) (by linarith), h t ht, h]
    nlinarith [h0 (-t - S), h1 (-t - S)]
  rcases le_total t S with ht' | ht'
  · rw [smoothTransition.zero_of_nonpos (x := t - S) (by linarith),
      smoothTransition.zero_of_nonpos (x := -t - S) (by linarith)]
    simp
  · rw [smoothTransition.zero_of_nonpos (x := -t - S) (by linarith), h' t ht', h']
    nlinarith [h0 (t - S), h1 (t - S)]

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] (P : DataPath Y) (s : ℝ)

/-- The path of the exact one-forms with the primitives `l t`.  Its frames are those at the time
`s`. -/
@[simps frame direction form]
def exactPath {l : ℝ → Y → Fin 3 → ℝ} (hl : IsSmoothFunctionFamily l) : DataPath Y where
  frame _ := P.frame s
  isLocalFrameOn _ := P.isLocalFrameOn s
  contMDiff_frame i j := (P.contMDiff_frameMatrix s i j).comp
    (contMDiff_const.prodMk contMDiff_snd)
  direction := P.direction
  contMDiff_direction := P.contMDiff_direction
  direction_ne_zero := P.direction_ne_zero
  form t := exactForm (P.isLocalFrameOn s) (l t)
  contMDiff_form := SeibergWitten.LargeField.isSmoothFunctionFamily_frameCurl hl
  isTame t := by
    borelize Y
    exact isTame_exactPerturbation (ContMDiff.comp (g := fun p : ℝ × Y => l p.1 p.2) hl
      (contMDiff_const.prodMk contMDiff_id))

/-- The path of the exact one-forms with the primitives `ξ + t • ξ'`. -/
@[simps! frame direction form]
def exactLine {ξ ξ' : Y → Fin 3 → ℝ} (hξ : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ ξ)
    (hξ' : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ ξ') : DataPath Y :=
  P.exactPath s (l := fun t => ξ + t • ξ')
    ((hξ.comp contMDiff_snd).add (contMDiff_fst.smul (hξ'.comp contMDiff_snd)))

variable {s}

/-- A change of the datum at the time `s` is one of the data on the path of exact one-forms. -/
def onPath {l : ℝ → Y → Fin 3 → ℝ} (hl : IsSmoothFunctionFamily l) (u : ℝ)
    (c : (P.datum s).Change) : ((P.exactPath s hl).datum u).Change where
  perturbation := c.perturbation
  isTame := c.isTame
  allowed := c.allowed
  gaugeField_mem := c.gaugeField_mem

/-- A change of the datum at the time `s` is one of the data on the path of exact one-forms. -/
def onLine {ξ ξ' : Y → Fin 3 → ℝ} (hξ : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ ξ)
    (hξ' : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ ξ') (u : ℝ) (c : (P.datum s).Change) :
    ((P.exactLine s hξ hξ').datum u).Change :=
  P.onPath _ u c

/-- Equations on slow lines near the time `t` keep the allowed pairs, if they are near those of the
path, up to `ρ`, and change during `n` intervals of length one only. -/
def KeepsNear (P : DataPath Y V) (t : V) (ρ : ℝ) (n : ℕ) {s s' : V} (c : (P.datum s).Change)
    (c' : (P.datum s').Change) : Prop :=
  ∀ {L : TimeLine s s'}, (∀ τ, ‖L.toFun τ - t‖ ≤ ρ ∧ ‖deriv L.toFun τ‖ ≤ ρ) →
    ∀ {Q : (P.line L).Family Unit}, Q.metric () = 1 →
      P.IsNearTerm L c.perturbation c'.perturbation ρ n (Q.term ()) →
        Q.KeepsAllowed ((P.toLine L).change c c').ends

end DataPath

end FurtherProofs.MonopoleKnot
