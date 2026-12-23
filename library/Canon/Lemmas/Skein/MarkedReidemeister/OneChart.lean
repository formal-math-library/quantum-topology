/-
Marked shadows along a family of band germs which moves in one fibre chart.
-/
import Canon.Lemmas.Skein.MarkedReidemeister.EventStep
import Canon.Lemmas.Skein.MarkedReidemeister.EventStepCusp
import Canon.Lemmas.Skein.MarkedReidemeister.EventStepTangency
import Canon.Lemmas.Skein.MarkedReidemeister.EventStepTriple
import Canon.Lemmas.Skein.Fibred.LocalGeneric

/-!
# Marked shadows along a family which moves in one fibre chart

Let `p : M → F` be a fibred map with a smooth section from an oriented three-manifold to a
surface, and `G` a smooth family of band germs which moves only over the unit disc of the base
chart of a fibre chart and is regular at its two ends.  Every marked shadow of the cores of the
start is carried by a chain of isotopies and moves to a marked shadow of the cores of the end
(`Skein.Fibred.IsGermFamily.shadowStep_of_isLocalFamily`).

The family is replaced by one with the same ends whose shadows are regular except at finitely
many times, at each of which they have one nondegenerate cusp, tangency or triple point
(`Skein.Fibred.IsLocalFamily.exists_generic_cores`).  Along an interval of regular shadows the
marked shadows move by isotopies (`Skein.Fibred.shadowStep_of_forall_isRegularOver`); across an
event they move by isotopies and the step at the hybrid
(`Skein.Fibred.IsLocalFamily.shadowStep_of_hybrid_step`), which is a first move at a cusp
(`Skein.Fibred.IsCuspEvent.shadowStep_hybrid`), a second move at a tangency
(`Skein.Fibred.IsTangencyEvent.shadowStep_hybrid`) and a third move at a triple point
(`Skein.Fibred.IsTripleEvent.shadowStep_hybrid`).
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein.Fibred

open Diagram

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {F : Type*} [TopologicalSpace F] [ChartedSpace H' F] {n : ℕ}
  {o : Manifold.Orientation I M} {p : M → F} {s : F → M}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}

/-- **Marked shadows in one fibre chart.**  Let `p : M → F` be a fibred map with a smooth
section from an oriented three-manifold to a surface, and let a smooth family of band germs move
only over the unit disc of the base chart of a fibre chart, with regular ends.  Then every
marked shadow of the cores of the start of the family is carried by a chain of isotopies and
moves to a marked shadow of the cores of its end. -/
theorem IsGermFamily.shadowStep_of_isLocalFamily [T2Space M] [T2Space F] [IsManifold J ∞ F]
    (hE' : Module.finrank ℝ E' = 2) (hp : IsFibred o p) (hps : IsSectioned I J p s)
    (hψ : IsFibreChart o p e ψ) {G : ℝ → Fin n → ℝ × ℝ → M} (hG : IsGermFamily I G)
    (hloc : IsLocalFamily p e 1 G) (h0 : IsRegularGerm o p (G 0))
    (h1 : IsRegularGerm o p (G 1)) :
    ShadowStep o p J (fun i s => G 0 i (s, 0)) fun i s => G 1 i (s, 0) := by
  obtain ⟨G', m, τ, hG's, hG'b, hG0, hG1, hG'loc, -, hτ0, hτm, hτlt, -, hsteps⟩ :=
    hloc.exists_generic_cores hp hψ hG h0 h1
  have hG' : IsGermFamily I G' := ⟨hG's, fun u _ => hG'b u⟩
  have hloc' : IsLocalFamily p e (3 / 2) G' := fun i s =>
    (hG'loc i s).imp (fun h u _ => h u) fun h u _ => h u
  -- the times are increasing
  have hmono : ∀ k, ∀ j ≤ k, k ≤ m → τ j ≤ τ k := by
    intro k
    induction k with
    | zero =>
      intro j hj _
      rw [Nat.le_zero.1 hj]
    | succ k ih =>
      intro j hj hk
      rcases Nat.lt_or_ge j (k + 1) with hlt | hge
      · exact (ih j (Nat.lt_succ_iff.1 hlt) (Nat.le_of_succ_le hk)).trans (hτlt k hk).le
      · rw [le_antisymm hj hge]
  have hge0 : ∀ j ≤ m, 0 ≤ τ j := fun j hj => hτ0 ▸ hmono j 0 (Nat.zero_le j) hj
  have hle1 : ∀ j ≤ m, τ j ≤ 1 := fun j hj => hτm ▸ hmono m j hj le_rfl
  have hC' := hG'.isCoreFamily
  have hlocC' := hloc'.isLocalCoreFamily
  -- the marked shadows of the start are carried to marked shadows at all the times `τ j`
  have hchain : ∀ j ≤ m, ShadowStep o p J (fun i s => G' 0 i (s, 0))
      fun i s => G' (τ j) i (s, 0) := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [hτ0]
      exact ShadowStep.refl o p _
    | succ j ih =>
      intro hj
      have hj' : j < m := hj
      refine (ih hj'.le).trans ?_
      have ha := hge0 j hj'.le
      have hb := hle1 (j + 1) hj
      have hab := hτlt j hj'
      rcases hsteps j hj' with hreg | ⟨c, hc, hreg, hev⟩
      · exact shadowStep_of_forall_isRegularOver hp hps hψ hC' hlocC' ha hab.le hb hreg
      · have hc01 : c ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt ha hc.1, lt_of_lt_of_le hc.2 hb⟩
        -- away from the point of the event the shadows are regular
        have hregc : ∀ y₀ : M, p y₀ ∈ e.source →
            IsRegularOver o p (fun i s => G' c i (s, 0)) {p y₀}ᶜ →
            IsRegularOver o p (fun i s => G' c i (s, 0)) {e.symm (e (p y₀))}ᶜ := by
          intro y₀ hsrc h
          rw [e.left_inv hsrc]
          exact h
        rcases hev with ⟨i, s₀, hev⟩ | ⟨i, j, s₁, s₂, hev⟩ | ⟨i, j, k, s₁, s₂, s₃, hev⟩
        · exact hloc'.shadowStep_of_hybrid_step hp hps hψ hG' ha hc.1 hc.2 hb hreg
            (hregc _ hev.mem_source hev.isRegularOver)
            (hev.shadowStep_hybrid hE' hp hps hψ hC' hlocC' hc01)
        · exact hloc'.shadowStep_of_hybrid_step hp hps hψ hG' ha hc.1 hc.2 hb hreg
            (hregc _ hev.mem_source hev.isRegularOver)
            (hev.shadowStep_hybrid hE' hp hps hψ hC' hlocC' hc01)
        · exact hloc'.shadowStep_of_hybrid_step hp hps hψ hG' ha hc.1 hc.2 hb hreg
            (hregc _ hev.mem_source hev.isRegularOver)
            (hev.shadowStep_hybrid hE' hp hps hψ hC' hlocC' hc01)
  have hend := hchain m le_rfl
  rw [hτm, hG0, hG1] at hend
  exact hend

end Skein.Fibred
