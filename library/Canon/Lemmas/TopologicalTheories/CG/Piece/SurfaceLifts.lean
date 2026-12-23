/-
Lifts of tubes of derived surfaces to coverings with commutative groups.
-/
import Canon.Lemmas.FundamentalGroup.BasePoint
import Mathlib.GroupTheory.Solvable
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.Homotopy.Lifting

/-!
# Lifts of tubes of derived surfaces

A map whose loops lie in the `(n + 1)`-st derived group lifts to a covering with commutative group
as a map whose loops lie in the `n`-th.  A tube has the loops of its core, and a deformation of a
space into an open piece puts the derived loops of the space that lie in the piece into the derived
group of the piece.

## Main results

* `FarTopology.CG.exists_lift_of_range_le_derivedSeries`: the lift.
* `FarTopology.CG.range_map_tube_le`: the loops of a tube.
* `FarTopology.CG.mem_derivedSeries_of_push`: loops pushed into an open piece.
-/

open Topology
open scoped unitInterval

namespace FarTopology.CG

variable {E W D : Type*} [TopologicalSpace E] [TopologicalSpace W] [CommGroup D] [MulAction D E]

/-- Loops in the first derived subgroup lift to a covering with commutative group. -/
theorem derivedSeries_one_le_range {q : C(E, W)} (hq : IsQuotientCoveringMap q D) (e : E) :
    derivedSeries (FundamentalGroup W (q e)) 1 ≤ (FundamentalGroup.map q e).range := by
  have h : (FundamentalGroup.mapOfEq q (rfl : q e = q e)).range =
      (FundamentalGroup.map q e).range := by
    congr 1
    ext γ
    simp [FundamentalGroup.mapOfEq_apply]
  rw [derivedSeries_one, ← h]
  refine le_trans ?_ ((hq.ker_fundamentalGroupToMulOpposite ⟨e, rfl⟩).trans
    (hq.ker_monodromyPerm ⟨e, rfl⟩)).le
  rw [commutator_def, Subgroup.commutator_le]
  intro a _ b _
  rw [MonoidHom.mem_ker, commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv]
  exact MulOpposite.unop_injective (by simp)

/-- The derived groups of the base come from those of one step less upstairs. -/
theorem derivedSeries_succ_le_map {q : C(E, W)} (hq : IsQuotientCoveringMap q D) (e : E) (n : ℕ) :
    derivedSeries (FundamentalGroup W (q e)) (n + 1) ≤
      (derivedSeries (FundamentalGroup E e) n).map (FundamentalGroup.map q e) := by
  induction n with
  | zero =>
    rw [derivedSeries_zero, ← MonoidHom.range_eq_map]
    exact derivedSeries_one_le_range hq e
  | succ n ih =>
    rw [derivedSeries_succ, derivedSeries_succ (G := FundamentalGroup E e), Subgroup.map_commutator]
    exact Subgroup.commutator_mono ih ih

/-- **Lifting derived maps.**  A map with loops in the derived group of level `n + 1` lifts as one
with loops in the derived group of level `n`. -/
theorem exists_lift_of_range_le_derivedSeries {S : Type*} [TopologicalSpace S]
    [PathConnectedSpace S] [LocallyPathConnectedSpace S] {q : C(E, W)}
    (hq : IsQuotientCoveringMap q D) (f : C(S, W)) {s₀ : S} {e : E} (he : q e = f s₀) {n : ℕ}
    (h : (FundamentalGroup.map f s₀).range ≤ derivedSeries (FundamentalGroup W (f s₀)) (n + 1)) :
    ∃ F : C(S, E), F s₀ = e ∧ q.comp F = f ∧
      (FundamentalGroup.map F s₀).range ≤ derivedSeries (FundamentalGroup E (F s₀)) n := by
  obtain ⟨F, ⟨hF, hqF⟩, -⟩ := hq.isCoveringMap.existsUnique_continuousMap_lifts_of_range_le
    (f := f) (a₀ := s₀) (e₀ := e) he (le_trans h (by
      revert he
      generalize f s₀ = x
      rintro rfl
      refine ((derivedSeries_antitone _ (Nat.succ_le_succ n.zero_le)).trans
        (derivedSeries_one_le_range hq e)).trans_eq ?_
      congr 1
      ext γ
      simp [FundamentalGroup.mapOfEq_apply]
      rfl))
  obtain rfl : q.comp F = f := ContinuousMap.ext (congrFun hqF)
  refine ⟨F, hF, rfl, ?_⟩
  rintro _ ⟨γ, rfl⟩
  have h2 : FundamentalGroup.map q (F s₀) (FundamentalGroup.map F s₀ γ) ∈
      derivedSeries (FundamentalGroup W (q (F s₀))) (n + 1) := h ⟨γ, by
    simp [Path.Homotopic.Quotient.map_comp]⟩
  obtain ⟨δ, hδ, hδe⟩ := derivedSeries_succ_le_map hq (F s₀) n h2
  have hinj : Function.Injective (FundamentalGroup.map q (F s₀)) :=
    hq.isCoveringMap.injective_path_homotopic_map (F s₀) (F s₀)
  rwa [← hinj hδe]

/-- The loops of a tube are those of its core. -/
theorem range_map_tube_le {S P : Type*} [TopologicalSpace S] [TopologicalSpace P]
    [SimplyConnectedSpace P] (ν : C(S × P, W)) (s : S) (p : P)
    {N : Subgroup (FundamentalGroup W (ν (s, p)))}
    (h : ∀ γ : Path s s, FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      ((γ.prod (Path.refl p)).map ν.continuous)) ∈ N) :
    (FundamentalGroup.map ν (s, p)).range ≤ N := by
  rintro _ ⟨c, rfl⟩
  induction c using Quotient.ind with
  | _ γ =>
    have hh : γ.Homotopic ((γ.map continuous_fst).prod (Path.refl p)) := by
      rw [show γ = (γ.map continuous_fst).prod (γ.map continuous_snd) from
        Path.ext (funext fun t => rfl)]
      exact ⟨Path.Homotopic.prodHomotopy (Path.Homotopy.refl _)
        (SimplyConnectedSpace.paths_homotopic _ _).some⟩
    show FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ.map ν.continuous)) ∈ N
    rw [Path.Homotopic.Quotient.eq.2 (hh.map ν)]
    exact h (γ.map continuous_fst)

/-- **Pushing derived loops.**  When a deformation carries a space into a piece that it keeps,
the loops of the piece that are derived in the space are derived in the piece. -/
theorem mem_derivedSeries_of_push {V : Set W} (H : C(I × W, W)) (h0 : ∀ y, H (0, y) = y)
    (hV : ∀ s, ∀ y ∈ V, H (s, y) ∈ V) (h1 : ∀ y, H (1, y) ∈ V) {x : V} {n : ℕ}
    {c : FundamentalGroup V x}
    (h : FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(V, W)) x c ∈
      derivedSeries (FundamentalGroup W (x : W)) n) :
    c ∈ derivedSeries (FundamentalGroup V x) n := by
  let r : C(W, V) := ⟨fun y => ⟨H (1, y), h1 y⟩, by fun_prop⟩
  let v : C(V, W) := ⟨Subtype.val, continuous_subtype_val⟩
  let K : (ContinuousMap.id V).Homotopy (r.comp v) :=
    { toFun := fun p => ⟨H (p.1, p.2.1), hV _ _ p.2.2⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun y => Subtype.ext (h0 y.1)
      map_one_left := fun y => rfl }
  have hr : FundamentalGroup.map r (v x) (FundamentalGroup.map v x c) ∈
      derivedSeries (FundamentalGroup V (r (v x))) n :=
    map_derivedSeries_le_derivedSeries (FundamentalGroup.map r (v x)) n ⟨_, h, rfl⟩
  let e := FundamentalGroup.fundamentalGroupMulEquivOfPath (K.evalAt x).symm
  have hc : e (FundamentalGroup.map r (v x) (FundamentalGroup.map v x c)) = c := by
    induction c using Quotient.ind with
    | _ γ =>
      have h2 := Path.Homotopic.Quotient.eq.2 (Path.Homotopic.map_trans_evalAt K γ)
      simp only [Path.Homotopic.Quotient.mk_trans] at h2
      rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_apply, Path.symm_symm]
      show (Path.Homotopic.Quotient.mk (K.evalAt x)).trans
        ((Path.Homotopic.Quotient.mk (γ.map (r.comp v).continuous)).trans
          (Path.Homotopic.Quotient.mk (K.evalAt x).symm)) = Path.Homotopic.Quotient.mk γ
      rw [← Path.Homotopic.Quotient.trans_assoc, ← h2, Path.Homotopic.Quotient.trans_assoc,
        Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_symm,
        Path.Homotopic.Quotient.trans_refl]
      exact congrArg _ (Path.ext (funext fun t => rfl))
  rw [← hc]
  exact map_derivedSeries_le_derivedSeries e.toMonoidHom n ⟨_, hr, rfl⟩

end FarTopology.CG
