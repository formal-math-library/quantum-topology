import Mathlib.Topology.Homotopy.Lifting

/-!
# Using monodromy to show that loops do not commute

Over a covering map, a path lifts uniquely once the source of the lift is chosen. Lifts can be
joined and reversed, and the target of a lift depends only on the homotopy class of the path.
From this we get a criterion: if one loop fixes exactly one point of its fibre and another loop
fixes no point of its own, then the first loop commutes with no conjugate of the second.
-/

namespace TrefoilComplement
namespace Monodromy

open unitInterval

section Lifting

variable {T : Type*} {S : Type*}
variable [TopologicalSpace T] [TopologicalSpace S]
variable {q : T → S}

/-- When one lift ends where the next begins, the two join to a lift of the composite path. -/
theorem exists_lift_trans
    {a b d : S} {c : Path a b} {c' : Path b d} {u v : C(I, T)}
    (meet : u 1 = v 0) (overU : ∀ s, q (u s) = c s) (overV : ∀ s, q (v s) = c' s) :
    ∃ K : C(I, T), K 0 = u 0 ∧ K 1 = v 1 ∧ ∀ s, q (K s) = (c.trans c') s := by
  let k : Path (u 0) (v 0) := { toContinuousMap := u, source' := rfl, target' := meet }
  let k' : Path (v 0) (v 1) := { toContinuousMap := v, source' := rfl, target' := rfl }
  refine ⟨k.trans k', (k.trans k').source, (k.trans k').target, fun s => ?_⟩
  change q ((k.trans k') s) = (c.trans c') s
  simp only [Path.trans_apply]
  split_ifs
  · exact overU _
  · exact overV _

/-- The reverse of a lift is a lift of the reversed path. -/
theorem exists_lift_symm
    {a b : S} {c : Path a b} {u : C(I, T)} (overU : ∀ s, q (u s) = c s) :
    ∃ K : C(I, T), K 0 = u 1 ∧ K 1 = u 0 ∧ ∀ s, q (K s) = c.symm s := by
  let k : Path (u 0) (u 1) := { toContinuousMap := u, source' := rfl, target' := rfl }
  exact ⟨k.symm, k.symm.source, k.symm.target, fun s => overU (σ s)⟩

variable (cov : IsCoveringMap q)
include cov

/-- A path can be lifted starting from any point above its source. -/
theorem exists_lift {a b : S} (c : Path a b) (e : T) (over : q e = a) :
    ∃ K : C(I, T), K 0 = e ∧ ∀ s, q (K s) = c s := by
  have base : (c : C(I, S)) 0 = q e := c.source.trans over.symm
  have lifts := cov.liftPath_lifts c e base
  exact ⟨cov.liftPath c e base, cov.liftPath_zero _ _ base, fun s => congrFun lifts s⟩

/-- Two lifts of one path agree as soon as their sources do. -/
theorem lift_unique (u v : C(I, T)) (start : u 0 = v 0)
    (agree : ∀ s, q (u s) = q (v s)) : u = v := by
  have same : ⇑u = ⇑v :=
    cov.eq_of_comp_eq u.continuous v.continuous (funext agree) 0 start
  exact ContinuousMap.ext fun s => congrFun same s

/-- Lifts with a common source also have a common target, provided that their projections are
homotopic relative to the endpoints. -/
theorem end_eq_of_homotopicRel (u v : C(I, T)) (start : u 0 = v 0)
    (down : ContinuousMap.HomotopicRel
      ((ContinuousMap.mk q cov.continuous).comp u)
      ((ContinuousMap.mk q cov.continuous).comp v) {0, 1}) :
    u 1 = v 1 := by
  have ends : (0 : I) ∈ ({0, 1} : Set I) ∧ (1 : I) ∈ ({0, 1} : Set I) :=
    ⟨by simp, by simp⟩
  rcases (cov.homotopicRel_iff_comp ⟨0, ends.1, start⟩).mpr down with ⟨K⟩
  calc
    u 1 = K (0, 1) := (K.eq_fst 0 ends.2).symm
    _ = v 1 := K.eq_snd 0 ends.2

/-- Lifting homotopic paths from the same point leads to the same point. -/
theorem end_eq_of_homotopic
    {a b : S} {c c' : Path a b} (hom : c.Homotopic c') (u v : C(I, T))
    (start : u 0 = v 0) (overU : ∀ s, q (u s) = c s) (overV : ∀ s, q (v s) = c' s) :
    u 1 = v 1 := by
  have downU : (ContinuousMap.mk q cov.continuous).comp u = (c : C(I, S)) :=
    ContinuousMap.ext overU
  have downV : (ContinuousMap.mk q cov.continuous).comp v = (c' : C(I, S)) :=
    ContinuousMap.ext overV
  apply end_eq_of_homotopicRel cov u v start
  rw [downU, downV]
  exact hom

end Lifting

/-- Let `α` fix the point `z` of its fibre and no other, and let `β` fix no point of its fibre.
Then `α` does not commute, up to homotopy, with the conjugate of `β` along `c`. -/
theorem not_homotopic_of_monodromy
    {T S : Type} [TopologicalSpace T] [TopologicalSpace S] {q : T → S}
    (cov : IsCoveringMap q) {a b : S}
    (α : Path a a) (β : Path b b) (c : Path a b) (z : T) (over : q z = a)
    (fixed : ∃ K : C(I, T), K 0 = z ∧ K 1 = z ∧ ∀ s, q (K s) = α s)
    (moved : ∀ w, q w = a → w ≠ z →
      ∃ K : C(I, T), K 0 = w ∧ K 1 ≠ w ∧ ∀ s, q (K s) = α s)
    (free : ∀ w, q w = b →
      ∃ K : C(I, T), K 0 = w ∧ K 1 ≠ w ∧ ∀ s, q (K s) = β s) :
    ¬ Path.Homotopic
      (α.trans ((c.trans β).trans c.symm))
      (((c.trans β).trans c.symm).trans α) := by
  intro comm
  -- `W` lifts the conjugate of `β`, starting from `z`
  obtain ⟨D, D0, overD⟩ := exists_lift cov c z over
  obtain ⟨M, M0, M1, overM⟩ := free (D 1) ((overD 1).trans c.target)
  obtain ⟨U, U0, U1, overU⟩ := exists_lift_trans M0.symm overD overM
  obtain ⟨R, R0, overR⟩ :=
    exists_lift cov c.symm (U 1) ((overU 1).trans (c.trans β).target)
  obtain ⟨W, W0, W1, overW⟩ := exists_lift_trans R0.symm overU overR
  have Wz : W 0 = z := by rw [W0, U0, D0]
  -- since the loops commute, `α` fixes the target of `W`, which must therefore be `z`
  have closed : W 1 = z := by
    by_contra away
    obtain ⟨F, F0, F1, overF⟩ := fixed
    obtain ⟨G, G0, G1, overG⟩ :=
      moved (W 1) ((overW 1).trans ((c.trans β).trans c.symm).target) away
    obtain ⟨P, P0, P1, overP⟩ := exists_lift_trans (F1.trans Wz.symm) overF overW
    obtain ⟨Q, Q0, Q1, overQ⟩ := exists_lift_trans G0.symm overW overG
    have start : P 0 = Q 0 := by rw [P0, F0, Q0, Wz]
    refine G1 ?_
    calc
      G 1 = Q 1 := Q1.symm
      _ = P 1 := (end_eq_of_homotopic cov comm P Q start overP overQ).symm
      _ = W 1 := P1
  -- so the last leg of `W` retraces `D`, and `β` fixes the target of `D`
  obtain ⟨V, V0, V1, overV⟩ := exists_lift_symm overR
  have start : V 0 = D 0 := by rw [V0, ← W1, closed, D0]
  have retrace : V = D :=
    lift_unique cov V D start fun s =>
      (overV s).trans (by rw [Path.symm_symm, overD])
  exact M1 (by rw [← U1, ← R0, ← V1, retrace])

end Monodromy
end TrefoilComplement
