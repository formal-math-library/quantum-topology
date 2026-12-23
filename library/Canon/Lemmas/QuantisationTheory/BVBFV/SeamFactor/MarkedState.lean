/-
Sums over graphs with marked variables.
-/
import Canon.Lemmas.FieldTheoryResults.BVBFV.StateFormal

/-!
# Sums over graphs with marked variables

A boundary vertex of one field and the residual coordinate that this field carries form a component
of a graph by themselves.  With some variables marked as lying in no such component, and some as
forming such components among themselves, the sums over the graphs that respect the marks refine
the state.  Like the state they are graded symmetric, the marks moving with their variables.

## Main definitions

* `QuantisationTheory.BVBFV.IsLeafPair`: two positions form such a component.
* `QuantisationTheory.BVBFV.PairMark`, `QuantisationTheory.BVBFV.RespectsMarks`: the marks.
* `QuantisationTheory.BVBFV.markedState`: the sum over the graphs that respect them.

## Main results

* `QuantisationTheory.BVBFV.markedState_free`: without marks it is the state.
* `QuantisationTheory.BVBFV.markedState_append_swap`: exchanging two neighbours.
* `QuantisationTheory.BVBFV.markedState_split`: a free variable is single or in a component.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N}
  {k : ℕ} {τ : Fin k → V.Monomial} {l l' : List (G.variables ι).Point}

/-- The position `c` is a leaf at the only field of the boundary vertex at the position `a`. -/
def IsLeafAt (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) (c a : Fin l.length) :
    Prop :=
  ∃ (b : Fin (boundaryCount G l)) (p : Fin (blockAt G l b).2.length),
    (blockAt G l b).2.length = 1 ∧ P (Sum.inr ⟨b, p⟩) = Sum.inr c ∧
      (boundaryPositions G l).get b = a

/-- The positions `a` and `c` form a component: a boundary vertex of one field and its leaf. -/
def IsLeafPair (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) (a c : Fin l.length) :
    Prop :=
  IsLeafAt P a c ∨ IsLeafAt P c a

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The relation is symmetric. -/
theorem IsLeafPair.symm {P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length}
    {a c : Fin l.length} (h : IsLeafPair P a c) : IsLeafPair P c a :=
  Or.symm h

/-- The marks of variables: no condition, in no component, in a component with another of these. -/
inductive PairMark
  | free
  | single
  | paired
  deriving DecidableEq

/-- The graph respects the marks. -/
def RespectsMarks (m : Fin l.length → PairMark)
    (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) : Prop :=
  ∀ a, (m a = PairMark.single → ∀ c, ¬ IsLeafPair P a c) ∧
    (m a = PairMark.paired → ∃ c, m c = PairMark.paired ∧ IsLeafPair P a c)

section Transport

variable (e : Fin l.length ≃ Fin l'.length) (hget : ∀ a, l'.get (e a) = l.get a)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Leaves move with their variables. -/
theorem isLeafAt_variableMap (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length)
    (c a : Fin l.length) :
    IsLeafAt (variableMap V τ e hget P) (e c) (e a) ↔ IsLeafAt P c a := by
  have hlen : ∀ b, (blockAt G l' (vertexEquiv e hget b)).2.length = (blockAt G l b).2.length :=
    fun b => congrArg (fun z => z.2.length) (blockAt_vertexEquiv e hget b)
  constructor
  · rintro ⟨b', p', hone, hP, hpos⟩
    obtain ⟨b, rfl⟩ := (vertexEquiv e hget).surjective b'
    refine ⟨b, Fin.cast (hlen b) p', (hlen b).symm.trans hone, ?_,
      e.injective ((boundaryPositions_get_vertexEquiv e hget b).symm.trans hpos)⟩
    rw [show (Sum.inr ⟨vertexEquiv e hget b, p'⟩ : HalfEdge V G τ l') =
      insertionEquiv V τ e hget (Sum.inr ⟨b, Fin.cast (hlen b) p'⟩) from rfl,
      variableMap_apply] at hP
    rcases hu : P (Sum.inr ⟨b, Fin.cast (hlen b) p'⟩) with u | u <;> rw [hu] at hP
    · cases hP
    · exact congrArg Sum.inr (e.injective (Sum.inr_injective hP))
  · rintro ⟨b, p, hone, hP, hpos⟩
    refine ⟨vertexEquiv e hget b, Fin.cast (hlen b).symm p, (hlen b).trans hone, ?_,
      (boundaryPositions_get_vertexEquiv e hget b).trans (congrArg e hpos)⟩
    rw [show (Sum.inr ⟨vertexEquiv e hget b, Fin.cast (hlen b).symm p⟩ : HalfEdge V G τ l') =
      insertionEquiv V τ e hget (Sum.inr ⟨b, p⟩) from rfl, variableMap_apply, hP]
    rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Marks move with their variables. -/
theorem respectsMarks_variableMap {m : Fin l.length → PairMark} {m' : Fin l'.length → PairMark}
    (hm : ∀ a, m' (e a) = m a) (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) :
    RespectsMarks m' (variableMap V τ e hget P) ↔ RespectsMarks m P := by
  unfold RespectsMarks
  refine e.forall_congr_right.symm.trans (forall_congr' fun a => ?_)
  simp only [IsLeafPair, hm, ← e.forall_congr_right, ← e.exists_congr_right,
    isLeafAt_variableMap]

end Transport

section State

variable [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N]

open Classical in
variable (V G) in
/-- The sum of the state over the graphs that respect the marks. -/
def markedState (oM : Manifold.Orientation (𝓡∂ (n + 1)) M) (oN : Manifold.Orientation (𝓡 n) N)
    (l : List (G.variables ι).Point) (m : Fin l.length → PairMark) : StateRing :=
  PowerSeries.mk fun K => (K.factorial : ℂ)⁻¹ • ∑ τ : Fin K → V.Monomial,
    ∑ P ∈ Finset.univ.filter (fun P => IsGraph V G τ l P ∧ RespectsMarks m P),
      graphWeight V G oM oN τ l P

variable {oM : Manifold.Orientation (𝓡∂ (n + 1)) M} {oN : Manifold.Orientation (𝓡 n) N}

/-- The sum depends on the list and the marks at each position. -/
theorem markedState_congr {m : Fin l.length → PairMark} {m' : Fin l'.length → PairMark}
    (h : l = l') (hm : ∀ a, m' (Fin.cast (congrArg List.length h) a) = m a) :
    markedState V G oM oN l' m' = markedState V G oM oN l m := by
  subst h
  exact congrArg _ (funext hm)

/-- Without marks it is the state. -/
theorem markedState_free (m : Fin l.length → PairMark) (hm : ∀ a, m a = PairMark.free) :
    markedState V G oM oN l m = feynmanState V G oM oN l := by
  classical
  ext1 K
  rw [markedState, PowerSeries.coeff_mk, coeff_feynmanState]
  refine congrArg _ (Finset.sum_congr rfl fun τ _ => Finset.sum_congr ?_ fun _ _ => rfl)
  ext P
  simp [RespectsMarks, hm]

/-- **The marks and the variables moved by one exchange of neighbours.** -/
theorem markedState_append_swap (hdeg : ∀ r, G.deg r ≤ n + 1)
    (pre post : List (G.variables ι).Point) (x y : (G.variables ι).Point)
    (m : Fin (pre ++ x :: y :: post).length → PairMark) :
    markedState V G oM oN (pre ++ x :: y :: post) m =
      koszulSign StateRing ((G.variables ι).degree x.1) ((G.variables ι).degree y.1) *
        markedState V G oM oN (pre ++ y :: x :: post)
          (fun a => m ((swapPositions pre post x y).symm a)) := by
  classical
  ext1 K
  rw [markedState, markedState, coeff_koszulSign_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
    mul_smul_comm, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_equiv (variableMap V τ (swapPositions pre post x y)
      (get_swapPositions pre post x y))
    (fun P => by
      simp [isGraph_variableMap, respectsMarks_variableMap (m := m)
        (m' := fun a => m ((swapPositions pre post x y).symm a)) _ _ fun a => congrArg m (Equiv.symm_apply_apply _ a)])
    fun P hP => ?_
  have hP := (Finset.mem_filter.1 hP).2.1
  rw [graphWeight_variableMap _ _ hP hdeg, signs_swapPositions pre post x y hP, hbarMonomial,
    LaurentPolynomial.T_zero, mul_one, ← mul_assoc, ← map_mul, mul_comm ((G.variables ι).degree y.1)]
  rcases Int.units_eq_one_or
      ((G.variables ι).degree x.1 * (G.variables ι).degree y.1).negOnePow with h | h <;>
    simp [signValue, h]

omit [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N] [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- A position lies in one component at most. -/
theorem IsLeafPair.unique {P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length}
    (hP : IsGraph V G τ l P) {a c c' : Fin l.length} (h : IsLeafPair P a c)
    (h' : IsLeafPair P a c') : c = c' := by
  have hget : Function.Injective (boundaryPositions G l).get :=
    List.nodup_iff_injective_get.1 ((List.nodup_finRange _).filter _)
  have hleaf : ∀ {u v}, IsLeafAt P u v → CompositeIndex.block? (l.get u).1 = none :=
    fun ⟨_, _, _, hp, _⟩ => block_eq_none_of_isGraph hP _ _ hp
  have hvert : ∀ {u v}, IsLeafAt P u v → (CompositeIndex.block? (l.get v).1).isSome :=
    fun ⟨b, _, _, _, hb⟩ => hb ▸ isSome_block_boundaryPositions b
  rcases h with h | h <;> rcases h' with h' | h'
  · obtain ⟨b, p, -, hp, hb⟩ := h
    obtain ⟨b', p', -, hp', hb'⟩ := h'
    have := (hP.2.2 a (block_eq_none_of_isGraph hP _ _ hp)).unique hp hp'
    simp only [Sum.inr.injEq, Sigma.mk.injEq] at this
    obtain rfl := this.1
    exact hb.symm.trans hb'
  · have e := hvert h'
    rw [hleaf h] at e
    simp at e
  · have e := hvert h
    rw [hleaf h'] at e
    simp at e
  · obtain ⟨b, p, h1, hp, hb⟩ := h
    obtain ⟨b', p', -, hp', hb'⟩ := h'
    obtain rfl := hget (hb.trans hb'.symm)
    obtain rfl : p = p' := Fin.ext (by omega)
    exact Sum.inr_injective (hp.symm.trans hp')

omit [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N] [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- A position is in no component with itself. -/
theorem not_isLeafPair_self {P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length}
    (hP : IsGraph V G τ l P) (a : Fin l.length) : ¬ IsLeafPair P a a := fun h => by
  have h' : IsLeafAt P a a := h.elim id id
  obtain ⟨b, p, -, hp, hb⟩ := h'
  have h2 := hb ▸ isSome_block_boundaryPositions (G := G) b
  rw [block_eq_none_of_isGraph hP _ _ hp] at h2
  simp at h2

open Classical in
/-- **A free variable is single or in a component with one other free one**, when none is
paired. -/
theorem markedState_split (m : Fin l.length → PairMark) (hm : ∀ a, m a ≠ PairMark.paired)
    (a : Fin l.length) (ha : m a = PairMark.free) :
    markedState V G oM oN l m =
      markedState V G oM oN l (Function.update m a PairMark.single) +
        ∑ c ∈ Finset.univ.filter (fun c => c ≠ a ∧ m c = PairMark.free),
          markedState V G oM oN l
            (Function.update (Function.update m a PairMark.paired) c PairMark.paired) := by
  ext1 K
  simp only [map_add, map_sum, markedState, PowerSeries.coeff_mk, ← Finset.smul_sum, ← smul_add]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun τ _ => ?_)
  simp only [Finset.sum_filter]
  simp only [Finset.ite_sum_zero]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun P _ => ?_
  by_cases hP : IsGraph V G τ l P
  swap
  · simp [hP]
  simp only [hP, true_and]
  by_cases hex : ∃ c, IsLeafPair P a c
  · obtain ⟨c, hc⟩ := hex
    have hca : c ≠ a := fun e => not_isLeafPair_self hP a (e ▸ hc)
    have hs : ¬ RespectsMarks (Function.update m a PairMark.single) P := fun h =>
      (h a).1 (Function.update_self ..) c hc
    rw [if_neg hs, zero_add, Finset.sum_eq_single c]
    · by_cases hR : RespectsMarks m P
      · have hcf : m c = PairMark.free := by
          rcases hmc : m c with _ | _ | _
          · rfl
          · exact absurd hc.symm ((hR c).1 hmc a)
          · exact absurd hmc (hm c)
        rw [if_pos hR, if_pos ⟨hca, hcf⟩, if_pos]
        intro b
        rcases eq_or_ne b c with rfl | hbc
        · exact ⟨fun h => by simp at h, fun _ => ⟨a, by simp [hca.symm], hc.symm⟩⟩
        rcases eq_or_ne b a with rfl | hba
        · exact ⟨fun h => by simp [hbc] at h, fun _ => ⟨c, by simp, hc⟩⟩
        simp only [Function.update_of_ne hbc, Function.update_of_ne hba]
        exact ⟨(hR b).1, fun h => absurd h (hm b)⟩
      · rw [if_neg hR]
        by_cases hcf : c ≠ a ∧ m c = PairMark.free
        · rw [if_pos hcf, if_neg]
          refine fun h => hR fun b => ⟨fun hb => (h b).1 ?_, fun hb => absurd hb (hm b)⟩
          rw [Function.update_of_ne (by rintro rfl; rw [hcf.2] at hb; cases hb),
            Function.update_of_ne (by rintro rfl; rw [ha] at hb; cases hb)]
          exact hb
        · rw [if_neg hcf]
    · intro c' _ hc'
      split_ifs with h1 h2
      · obtain ⟨c'', hc'', hp⟩ := (h2 a).2 (by simp [Function.update_of_ne h1.1.symm])
        obtain rfl := hc.unique hP hp
        rcases eq_or_ne c a with e | e
        · exact absurd e hca
        · rw [Function.update_of_ne (Ne.symm hc'), Function.update_of_ne e] at hc''
          exact absurd hc'' (hm c)
      · rfl
      · rfl
    · simp
  · have hR : RespectsMarks (Function.update m a PairMark.single) P ↔ RespectsMarks m P := by
      refine forall_congr' fun b => ?_
      rcases eq_or_ne b a with rfl | hba
      · simp only [Function.update_self, ha, reduceCtorEq, false_implies, and_true, forall_const,
          iff_true]
        exact fun c hc => hex ⟨c, hc⟩
      · rw [Function.update_of_ne hba]
        exact and_congr_right fun _ => ⟨fun _ h => absurd h (hm b), fun _ h => absurd h (hm b)⟩
    simp only [hR]
    rw [Finset.sum_eq_zero, add_zero]
    intro c _
    split_ifs with h1 h2
    · obtain ⟨c', -, hp⟩ := (h2 a).2 (by simp [Function.update_of_ne h1.1.symm])
      exact absurd ⟨c', hp⟩ hex
    · rfl
    · rfl

end State

end QuantisationTheory.BVBFV
