import Canon.Other.Proofs.Lemmas.Knot.LinkingNumber
import Canon.Other.Proofs.Lemmas.Knot.Linking.Loop

/-!
# Linking numbers of loops under changes of parameter

The linking number of loops is symmetric, a change of parameter keeps it and a reversal negates
it.

## Main results

* `Canon.AreDisjointLoops.loopLinking_comm`;
* `Canon.loopLinking_eq_sign_mul`.
-/

noncomputable section

open Set Function
open scoped ContDiff

namespace Canon

variable {γ δ : ℝ → EuclideanSpace ℝ (Fin 3)}

/-- The linking number of differentiable loops is symmetric. -/
theorem AreDisjointLoops.loopLinking_comm (h : AreDisjointLoops γ δ) :
    loopLinking δ γ = loopLinking γ δ := by
  rw [loopLinking_eq_linkingNumber h, loopLinking_eq_linkingNumber h.symm, linkingNumber_comm h]

/-- A change of parameter of the first loop keeps the linking number. -/
theorem loopLinking_comp_circleReparam (hγ : Continuous γ) (hδ : Continuous δ)
    (pγ : Periodic γ 1) (pδ : Periodic δ 1) (h : ∀ s t, γ s ≠ δ t) (g : CircleReparam) :
    loopLinking (fun t => γ (g.toFun t)) δ = loopLinking γ δ := by
  have := loopLinking_eq_of_homotopy (Γ := fun u t => γ ((1 - u) * g.toFun t + u * t))
    (Δ := fun _ => δ)
    (hγ.comp (((continuous_const.sub continuous_fst).mul
      (g.smooth.continuous.comp continuous_snd)).add (continuous_fst.mul continuous_snd)))
    (hδ.comp continuous_snd)
    (fun u t => by
      show γ ((1 - u) * g.toFun (t + 1) + u * (t + 1)) = γ ((1 - u) * g.toFun t + u * t)
      rw [g.map_add_one, show (1 - u) * (g.toFun t + 1) + u * (t + 1) =
        (1 - u) * g.toFun t + u * t + 1 by ring, pγ])
    (fun _ => pδ) fun u _ s t => h _ t
  simpa using this

/-- A reparametrisation, reversed or not, changes every linking number of a loop by one sign. -/
theorem loopLinking_eq_sign_mul {γ' : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hd : AreDisjointLoops γ δ) (r : Bool) (g : CircleReparam)
    (h : ∀ t, γ' (if r then -t else t) = γ (g.toFun t)) :
    loopLinking γ' δ = (if r then -1 else 1) * loopLinking γ δ := by
  have hg : loopLinking (fun t => γ (g.toFun t)) δ = loopLinking γ δ :=
    loopLinking_comp_circleReparam hd.contDiff_left.continuous hd.contDiff_right.continuous
      hd.periodic_left hd.periodic_right hd.apply_ne g
  cases r
  · simp only [Bool.false_eq_true, if_false, one_mul] at h ⊢
    rw [← hg, funext h]
  · simp only [if_true] at h ⊢
    have hdg : AreDisjointLoops δ fun t => γ (g.toFun t) :=
      ⟨hd.contDiff_right, hd.contDiff_left.comp (g.smooth.of_le (by simp)), hd.periodic_right,
        fun t => by simp only [g.map_add_one, hd.periodic_left (g.toFun t)],
        fun s t e => hd.apply_ne _ _ e.symm⟩
    rw [show γ' = fun t => γ (g.toFun (-t)) from funext fun t => by simpa using h (-t),
      hdg.comp_neg_right.loopLinking_comm, loopLinking_eq_linkingNumber hdg.comp_neg_right,
      linkingNumber_comp_neg_right hdg, ← loopLinking_eq_linkingNumber hdg,
      ← hdg.loopLinking_comm, hg, neg_one_mul]

end Canon

end
