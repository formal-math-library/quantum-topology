/-
Connected diagrams of a turned pair.
-/
import Canon.Diagram.PlaneConnected
import Canon.Lemmas.StandardForms.OddMutation.TurnedRanks

/-!
# Ranks for connected diagrams

A connected plane diagram has a crossing on every component or is one simple closed curve.  So
the chains of two connected projections of a turned pair have equal ranks.

* `StandardForms.OddMutation.eq_one_or_forall_exists_crossing`: the two cases.
* `StandardForms.OddMutation.finrank_chainPiece_eq_of_isConnected`: the ranks.
-/

open Set Diagram
open scoped Manifold

noncomputable section

namespace StandardForms.OddMutation

variable {n n' : ℕ} {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n'}
  {D : PlaneDiagram n} {D' : PlaneDiagram n'}

/-- The curves of a diagram of a link have closed images. -/
theorem isClosed_range_component (hD : D.IsProjectionOf L) (i : Fin n) :
    IsClosed (range (D i)) := by
  have hc : Continuous (D i) := by
    have e : D i = fun t => vertProj (L i t) := funext fun t => hD.1 i t
    rw [e]
    exact vertProjL.continuous.comp (L.contDiff i).continuous
  exact (Function.Periodic.compact_of_continuous (D.periodic i) Real.two_pi_pos.ne' hc).isClosed

/-- A component without crossings of a connected diagram is the only component. -/
theorem eq_one_or_forall_exists_crossing (hD : D.IsProjectionOf L) (hc : D.IsConnected) :
    n = 1 ∨ ∀ i, ∃ t, D i t ∈ D.crossings := by
  refine or_iff_not_imp_right.2 fun hno => ?_
  push Not at hno
  obtain ⟨i, hi⟩ := hno
  by_contra hn
  obtain ⟨j, hj⟩ : ∃ j : Fin n, j ≠ i := by
    by_contra h
    push Not at h
    have : Subsingleton (Fin n) := ⟨fun a b => by rw [h a, h b]⟩
    have h1 := Fintype.card_le_one_iff_subsingleton.2 this
    rw [Fintype.card_fin] at h1
    have := i.pos
    omega
  set U := ⋃ k, range (D k)
  set V := ⋃ k : {k // k ≠ i}, range (D k.1)
  have hV : IsClosed V := isClosed_iUnion_of_finite fun k => isClosed_range_component hD k.1
  obtain ⟨x, -, hx₁, hx₂⟩ := isPreconnected_closed_iff.1 hc.isPreconnected (range (D i)) V
    (isClosed_range_component hD i) hV
    (iUnion_subset fun k x hx => by
      rcases eq_or_ne k i with rfl | hk
      exacts [Or.inl hx, Or.inr (mem_iUnion.2 ⟨⟨k, hk⟩, hx⟩)])
    ⟨D i 0, mem_iUnion.2 ⟨i, mem_range_self _⟩, mem_range_self _⟩
    ⟨D j 0, mem_iUnion.2 ⟨j, mem_range_self _⟩, mem_iUnion.2 ⟨⟨j, hj⟩, mem_range_self _⟩⟩
  obtain ⟨s, hs⟩ := hx₁
  obtain ⟨⟨k, hk⟩, t, ht⟩ := mem_iUnion.1 hx₂
  exact hi s (D.mem_crossings (hs.trans ht.symm) fun hsp => hk hsp.1.symm)

variable {P : PD} {o : P.Orientation}

/-- A code of a diagram without crossings has one circle for each component, in its only state. -/
theorem card_circle_of_no_crossings (hP : P.Presents o D) (h0 : D.crossings = ∅) (s : P.State) :
    P.numCrossings = 0 ∧ Fintype.card (P.Circle s) = n := by
  obtain ⟨comp, par, h⟩ := hP
  have hz : P.numCrossings = 0 := by
    by_contra hz
    have := h.bijOn.mapsTo (mem_univ (⟨0, Nat.pos_of_ne_zero hz⟩ : Fin P.numCrossings))
    rwa [h0] at this
  refine ⟨hz, ?_⟩
  have hl : P.loops = n := by
    rw [h.2.2.2.2.2.2, Nat.card_congr (Equiv.subtypeUnivEquiv fun i t => by simp [h0]),
      Nat.card_fin]
  rw [← hl, ← Fintype.card_fin P.loops]
  refine (Fintype.card_of_bijective (f := P.loopCircle s) ⟨P.loopCircle_injective s, fun C => ?_⟩).symm
  rcases P.exists_eq_dartCircle_or_eq_loopCircle s C with ⟨d, rfl⟩ | ⟨l, rfl⟩
  exacts [absurd d.1.pos (by omega), ⟨l, rfl⟩]

/-- **Ranks for connected diagrams.**  The chains of each bidegree of codes of two connected
projections of a turned pair have equal ranks. -/
theorem finrank_chainPiece_eq_of_isConnected (hM : Knot.TurnedPair L L')
    (hD : D.IsProjectionOf L) (hD' : D'.IsProjectionOf L') {P' : PD} {o' : P'.Orientation}
    (hP : P.Presents o D) (hP' : P'.Presents o' D') (hc : D.IsConnected) (hc' : D'.IsConnected)
    (i j : ℤ) :
    Module.finrank ℤ (OddKhovanov.chainPiece ℤ P o i j) =
      Module.finrank ℤ (OddKhovanov.chainPiece ℤ P' o' i j) := by
  by_cases h0 : D.crossings = ∅
  swap
  · have hne' : D'.crossings ≠ ∅ := fun h0' => h0 (eq_empty_of_forall_notMem fun y hy => by
      obtain ⟨a, b, x, z, hx, hz, hne⟩ := hy
      obtain ⟨a', x', hx'⟩ := hM.symm.exists_apply_eq a x
      rw [Knot.TurnedPair.symm_move] at hx'
      have := (hM.mem_crossings_iff hD hD' (i := a) (s := x) (i' := a') (s' := x')
        (by rw [hx', Knot.TurnedPair.move_move])).2
          (D.mem_crossings (hx.trans hz.symm) hne)
      rw [h0'] at this
      exact this)
    have aux : ∀ {m : ℕ} {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
        {E : PlaneDiagram m}, E.IsProjectionOf K → E.IsConnected → E.crossings ≠ ∅ →
        ∀ k, ∃ t, E k t ∈ E.crossings := by
      intro m K E hE hEc hne k
      rcases eq_one_or_forall_exists_crossing hE hEc with rfl | h
      · obtain ⟨y, hy⟩ := nonempty_iff_ne_empty.2 hne
        obtain ⟨a, b, x, z, hx, hz, hsp⟩ := hy
        obtain rfl : a = k := Subsingleton.elim _ _
        exact ⟨x, E.mem_crossings (hx.trans hz.symm) hsp⟩
      · exact h k
    exact finrank_chainPiece_eq hM hD hD' hP hP' (aux hD hc h0) (aux hD' hc' hne') i j
  have h0' : D'.crossings = ∅ := eq_empty_of_forall_notMem fun y hy => by
    obtain ⟨a, b, x, z, hx, hz, hne⟩ := hy
    obtain ⟨a', x', hx'⟩ := hM.exists_apply_eq a x
    have := (hM.mem_crossings_iff hD hD' hx').1 (D'.mem_crossings (hx.trans hz.symm) hne)
    rwa [h0] at this
  have one : ∀ {m : ℕ} {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
      {E : PlaneDiagram m}, E.IsProjectionOf K → E.IsConnected → E.crossings = ∅ → m = 1 := by
    intro m K E hE hEc h0
    rcases eq_one_or_forall_exists_crossing hE hEc with h | h
    · exact h
    · obtain ⟨y, hy⟩ := hEc.nonempty
      obtain ⟨k, -⟩ := mem_iUnion.1 hy
      obtain ⟨t, ht⟩ := h k
      simp [h0] at ht
  obtain rfl := one hD hc h0
  obtain rfl := one hD' hc' h0'
  have hsame : ∀ (Q : PD) (q : Q.Orientation), Q.numCrossings = 0 →
      (∀ s, Fintype.card (Q.Circle s) = 1) →
      Module.finrank ℤ (OddKhovanov.chainPiece ℤ Q q i j) =
        Nat.card {l : Bool // (0 : ℤ) = i ∧ (if l then -1 else 1 : ℤ) = j} := by
    intro Q q hQ hcirc
    have : IsEmpty (Fin Q.numCrossings) := ⟨fun c => absurd c.pos (by omega)⟩
    have : IsEmpty Q.Crossing := this
    choose Z hZ using fun s => Fintype.card_eq_one_iff.1 (hcirc s)
    have hst : Subsingleton Q.State := ⟨fun s t => funext fun c => isEmptyElim c⟩
    let E : KhovanovB.EnhancedState Q ≃ Bool :=
      { toFun := fun x => x.label (Z x.state)
        invFun := fun b => ⟨fun _ => false, fun _ => b⟩
        left_inv := fun x => by
          obtain ⟨s, l⟩ := x
          obtain rfl : s = fun _ => false := Subsingleton.elim _ _
          exact congrArg (KhovanovB.EnhancedState.mk _)
            (funext fun W => congrArg l (hZ _ W).symm)
        right_inv := fun b => rfl }
    rw [KhovanovOdd.finrank_of_mem_iff_repr (KhovanovOdd.chainBasis ℤ Q) _ _
      (KhovanovOdd.mem_chainPiece_iff q i j)]
    refine Nat.card_congr (E.subtypeEquiv fun x => ?_)
    obtain ⟨s, l⟩ := x
    have hl : ∀ W, l W = E ⟨s, l⟩ := fun W => congrArg l (hZ s W)
    have hsg : ∀ v : ℤ, (Finset.univ.filter fun c => Q.sign q c = v) = ∅ :=
      fun v => Finset.eq_empty_of_isEmpty _
    have hcard : (Finset.univ : Finset (Q.Circle s)).card = 1 := hcirc s
    unfold KhovanovB.EnhancedState.qDegree KhovanovB.EnhancedState.height
    simp only [hl, hsg, Finset.eq_empty_of_isEmpty (Finset.univ.filter fun c => s c = true),
      Finset.card_empty]
    cases E ⟨s, l⟩ <;> simp [hcard]
  rw [hsame P o (card_circle_of_no_crossings hP h0 fun _ => false).1
      fun s => (card_circle_of_no_crossings hP h0 s).2,
    hsame P' o' (card_circle_of_no_crossings hP' h0' fun _ => false).1
      fun s => (card_circle_of_no_crossings hP' h0' s).2]

end StandardForms.OddMutation
