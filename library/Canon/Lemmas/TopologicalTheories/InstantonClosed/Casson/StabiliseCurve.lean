/-
Twist curves of a surface in the surface with one more handle.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.TwistWord

/-!
# Twist curves after a stabilisation

A twist curve of a surface of genus `g` is one of the surface with one more handle, put last.
Its flows act on the old handles as before and leave the new one alone.

## Main definitions

* `SU2Rep.TwistCurve.stabilise`: the curve in the larger surface.

## Main statements

* `FarTopology.InstantonClosed.Casson.layerWord_stabilise`: words of old curves on tuples of the
  larger surface.
-/

noncomputable section

open SU2Rep Matrix

namespace SU2Rep.TwistCurve

variable {g : ℕ}

/-- A twist curve in the surface with one more handle, put last. -/
def stabilise : TwistCurve g → TwistCurve (g + 1)
  | .first i => .first i.castSucc
  | .second i => .second i.castSucc
  | .mix i j h => .mix i.castSucc j.castSucc h

variable {G : Type*} [Group G]

/-- The value of an old curve is that of the old handles. -/
theorem curveValue_stabilise (T : TwistCurve g) (x : Fin (g + 1) × Fin 2 → G) :
    curveValue T.stabilise x = curveValue T fun j => x (j.1.castSucc, j.2) := by
  cases T <;> rfl

/-- A twist along an old curve twists the old handles. -/
theorem twistMove_stabilise_castSucc (T : TwistCurve g) (h : G) (x : Fin (g + 1) × Fin 2 → G)
    (j : Fin g × Fin 2) :
    twistMove T.stabilise h x (j.1.castSucc, j.2) =
      twistMove T h (fun j => x (j.1.castSucc, j.2)) j := by
  cases T <;> simp [twistMove, stabilise, Function.update_apply, Prod.ext_iff]

/-- A twist along an old curve leaves the new handle alone. -/
theorem twistMove_stabilise_last (T : TwistCurve g) (h : G) (x : Fin (g + 1) × Fin 2 → G)
    (l : Fin 2) : twistMove T.stabilise h x (Fin.last g, l) = x (Fin.last g, l) := by
  have hne : ∀ i : Fin g, Fin.last g ≠ i.castSucc := fun i => i.castSucc_ne_last.symm
  cases T <;> simp [twistMove, stabilise, Prod.ext_iff, hne]

end SU2Rep.TwistCurve

namespace FarTopology.InstantonClosed.Casson

variable {g N : ℕ}

/-- **Words of old curves** act on the old handles as in the old surface and leave the new one
alone. -/
theorem layerWord_stabilise (T : Fin N → TwistCurve g) (s : Fin N → ℝ)
    (x : Fin (g + 1) × Fin 2 → specialUnitaryGroup (Fin 2) ℂ) :
    (∀ j : Fin g × Fin 2, layerWord (fun i => (T i).stabilise) s x (j.1.castSucc, j.2) =
        layerWord T s (fun j => x (j.1.castSucc, j.2)) j) ∧
      ∀ l, layerWord (fun i => (T i).stabilise) s x (Fin.last g, l) = x (Fin.last g, l) := by
  induction N generalizing x with
  | zero => simp
  | succ N ih =>
    have h : (fun j : Fin g × Fin 2 =>
        twistFlow (T 0).stabilise (s 0) x (j.1.castSucc, j.2)) =
          twistFlow (T 0) (s 0) fun j => x (j.1.castSucc, j.2) := by
      funext j
      rw [twistFlow, twistFlow, TwistCurve.twistMove_stabilise_castSucc,
        TwistCurve.curveValue_stabilise]
    obtain ⟨ha, hb⟩ := ih (fun i => T i.succ) (fun i => s i.succ)
      (twistFlow (T 0).stabilise (s 0) x)
    refine ⟨fun j => ?_, fun l => ?_⟩
    · rw [layerWord_succ, layerWord_succ, ha, h]
    · rw [layerWord_succ, hb, twistFlow, TwistCurve.twistMove_stabilise_last]

end FarTopology.InstantonClosed.Casson

end
