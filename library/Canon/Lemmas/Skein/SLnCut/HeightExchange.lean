/-
Two crossings of a cut exchange their heights.
-/
import Canon.Lemmas.Skein.SLnCut.DoubleBase
import Canon.Lemmas.Skein.SLnCut.ParallelExchange

/-!
# The exchange of heights on the two sides of a cut

Two strands of the same direction cross a cut next to each other.  On one side their ends are in
negative order, on the other, where the wall runs the other way, in positive order.  The sum over
the states does not change when the heights are exchanged.

## Main results

* `Skein.WallTangle.IsDoubleBase.sum_mk_plugTwo_swap`: the identity.
-/

open scoped Manifold ContDiff Topology
open Set

universe u

noncomputable section

namespace Skein

namespace WallTangle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type u} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {n nC nE : ℕ}
  {o : Manifold.Orientation I S} {ψ ψ' : EuclideanHalfSpace 2 → S} {f f' : ℝ → ℝ}
  {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {loc loc' : Fin 2 → Fin nE × Bool} {δ δ' line line' : Fin 2 → ℝ}
  {R : Type*} [CommRing R] {v : Rˣ}

/-- **The exchange of heights of two parallel strands at a cut**: the sum over the states of the
webs with level legs on both sides is unchanged when the two heights are exchanged. -/
theorem IsDoubleBase.sum_mk_plugTwo_swap
    (hD : IsDoubleBase o ψ ψ' f f' n c e loc loc' δ δ' line line')
    (s : Fin nE → Bool → Fin n) {a a' h : Fin 2 → ℝ}
    (hl : ∀ i, |line i| ≤ 3) (hl' : ∀ i, |line' i| ≤ 3) (ha : ∀ i, |a i| ≤ 3)
    (ha' : ∀ i, |a' i| ≤ 3) (hh : ∀ i, |h i| ≤ 3) (hij : line 0 < line 1) (hij' : line' 1 < line' 0)
    (hlt : h 0 < h 1) (hside : (loc 0).2 = (loc 1).2) (hside' : (loc' 0).2 = (loc' 1).2)
    (hT : ∀ st, IsTangle (fun i => (loc i).2) line
      (levelTangle (fun i => (loc i).2) line a h (st : Fin 2 → Fin n)))
    (hT' : ∀ st, IsTangle (fun i => (loc' i).2) line'
      (levelTangle (fun i => (loc' i).2) line' a' h (st : Fin 2 → Fin n)))
    (hU : ∀ st, IsTangle (fun i => (loc i).2) line
      (levelTangle (fun i => (loc i).2) line a (h ∘ Equiv.swap 0 1) (st : Fin 2 → Fin n)))
    (hU' : ∀ st, IsTangle (fun i => (loc' i).2) line'
      (levelTangle (fun i => (loc' i).2) line' a' (h ∘ Equiv.swap 0 1) (st : Fin 2 → Fin n))) :
    ∑ st, StatedSLnSkein.mk o R v (hD.plugTwo s (hT st) (hT' st)) =
      ∑ st, StatedSLnSkein.mk o R v (hD.plugTwo s (hU st) (hU' st)) := by
  have hline : Function.Injective line := by
    intro i j hh'
    fin_cases i <;> fin_cases j <;> simp_all
  have hline' : Function.Injective line' := by
    intro i j hh'
    fin_cases i <;> fin_cases j <;> simp_all
  have hinj : Function.Injective h := by
    intro i j hh'
    fin_cases i <;> fin_cases j <;> simp_all
  have hcons : ∀ l : Fin 2, l ≠ 0 → l ≠ 1 → False := fun l => by fin_cases l <;> simp
  have hswap : ∀ g : Fin 2 → Fin n, (g ∘ Equiv.swap 0 1) ∘ Equiv.swap 0 1 = g := fun g => by
    ext l
    simp
  let P : (Fin 2 → Fin n) → (Fin 2 → Fin n) → StatedSLnSkein n o R v := fun st t =>
    StatedSLnSkein.mk o R v (hD.plugTwo s (hT st) (hU' t))
  have hR : ∀ st, StatedSLnSkein.mk o R v (hD.plugTwo s (hT st) (hT' st)) =
      SLnSkein.posStay v (st 0) (st 1) • P st (st ∘ Equiv.swap 0 1) +
        SLnSkein.posSwap v (st 0) (st 1) • P st st := by
    intro st
    have h1 := (hD.isBase_plug (hT st)).mk_plug_level_pos (R := R) (v := v) (a := a') (h := h)
      (st := st) (i := (1 : Fin 2)) (j := (0 : Fin 2))
      (plugState s loc (levelTangle (fun i => (loc i).2) line a h st)) hl' hline' ha' hh hinj hij'
      hside'.symm hlt (fun l h1 h0 => (hcons l h0 h1).elim) (hT' st)
      (Equiv.swap_comm (0 : Fin 2) 1 ▸ hU' (st ∘ Equiv.swap 0 1))
      (Equiv.swap_comm (0 : Fin 2) 1 ▸ hU' st)
    simp only [Equiv.swap_comm (1 : Fin 2) 0] at h1
    exact h1
  have hL : ∀ st, StatedSLnSkein.mk o R v (hD.plugTwo s (hU st) (hU' st)) =
      SLnSkein.posStay v (st 1) (st 0) • P (st ∘ Equiv.swap 0 1) st +
        SLnSkein.posSwap v (st 1) (st 0) • P st st := by
    intro st
    have h1 := (hD.symm.isBase_plug (hU' st)).mk_plug_level_pos (R := R) (v := v) (a := a)
      (h := h ∘ Equiv.swap 0 1) (st := st) (i := (0 : Fin 2)) (j := (1 : Fin 2))
      (plugState s loc' (levelTangle (fun i => (loc' i).2) line' a' (h ∘ Equiv.swap 0 1) st))
      hl hline ha (fun i => hh _) (hinj.comp (Equiv.injective _)) hij hside (by simpa using hlt)
      (fun l h0 h1 => (hcons l h0 h1).elim) (hU st)
    have hswap' : (h ∘ Equiv.swap (0 : Fin 2) 1) ∘ Equiv.swap 0 1 = h := by
      ext l
      simp
    simp only [hswap'] at h1
    have h2 := h1 (hT _) (hT _)
    rw [hD.plugTwo_comm (hU st) (hU' st)]
    simp only [P, hD.plugTwo_comm]
    exact h2
  rw [Finset.sum_congr rfl fun st _ => hR st, Finset.sum_congr rfl fun st _ => hL st,
    Finset.sum_add_distrib, Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_nbij' (fun st => st ∘ Equiv.swap 0 1) (fun st => st ∘ Equiv.swap 0 1)
      (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _) (fun st _ => hswap st)
      (fun st _ => hswap st) fun st _ => ?_
    simp [hswap]
  · refine Finset.sum_congr rfl fun st _ => ?_
    congr 1
    simp [SLnSkein.posSwap, eq_comm]

end WallTangle

end Skein
