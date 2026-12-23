/-
Edge rows and edge weights under a 0–2 move.
-/
import Canon.Lemmas.ThreeDIndex.LatticeSum
import Canon.Lemmas.ThreeDIndex.Moves.ZeroTwo
import Canon.Lemmas.ThreeDIndex.Moves.ZeroTwo.Edges
import Canon.Lemmas.ThreeDIndex.Moves.ZeroTwo.PillowType

/-!
# Rows and weights under a 0–2 move

The edges after the move are read as the edges before it other than the common edge, its two
halves and the new edge.  A kept tetrahedron keeps its rows, the rows of the halves adding up to
that of the common edge.  The two new tetrahedra have the same rows at the named pairs away from
the common edge, and weights in the cusp lattice after the move are those whose values on the old
edges are in the old one.
-/

noncomputable section

open Finset Equiv ThreeDIndex.Moves

namespace TuraevViro.GluedTetrahedra.ZeroTwoMove

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M'] {T : GluedTetrahedra M}
  {T' : GluedTetrahedra M'} (m : ZeroTwoMove T T')

/-- The identification of the edges after the move with the old ones, the halves and the new
edge. -/
def edgeEquiv : Option ({e // e ≠ m.splitEdge} ⊕ Fin 2) ≃ T'.Edge :=
  m.exists_edgeEquiv.choose

open Classical in
/-- The identification of the old edges with the common edge and the others. -/
def oldEdgeEquiv : Option {e // e ≠ m.splitEdge} ≃ T.Edge :=
  Equiv.optionSubtypeNe m.splitEdge

theorem edgeEquiv_none : m.edgeEquiv none = m.middleEdge :=
  m.exists_edgeEquiv.choose_spec.1

theorem edgeEquiv_half (p : Fin 2) : m.edgeEquiv (some (Sum.inr p)) = m.halfEdge p :=
  m.exists_edgeEquiv.choose_spec.2.1 p

/-- A kept edge is an old edge other than the common one, or a half of that. -/
theorem joinEdge_keep_cases (t : T.Tet) {a c : Fin 4} (hac : a ≠ c) :
    (∃ h : T.joinEdge t a c ≠ m.splitEdge,
      T'.joinEdge (m.keep t).1 a c = m.edgeEquiv (some (Sum.inl ⟨_, h⟩))) ∨
    (T.joinEdge t a c = m.splitEdge ∧
      ∃ p, T'.joinEdge (m.keep t).1 a c = m.edgeEquiv (some (Sum.inr p))) := by
  by_cases h : T.joinEdge t a c = m.splitEdge
  · obtain ⟨p, hp⟩ := m.exists_halfEdge t hac h
    exact Or.inr ⟨h, p, hp.trans (m.edgeEquiv_half p).symm⟩
  · exact Or.inl ⟨h, m.exists_edgeEquiv.choose_spec.2.2 t a c hac h⟩

open Classical in
/-- A kept tetrahedron keeps its rows, the halves sharing that of the common edge. -/
theorem edgeCount_keep (t : T.Tet) (j : Fin 3) :
    (∀ e : {e // e ≠ m.splitEdge},
      (T'.edgeCount (m.edgeEquiv (some (Sum.inl e))) (m.keep t).1 j : ℤ) = T.edgeCount e.1 t j) ∧
    (T'.edgeCount (m.edgeEquiv (some (Sum.inr 0))) (m.keep t).1 j : ℤ) +
        T'.edgeCount (m.edgeEquiv (some (Sum.inr 1))) (m.keep t).1 j =
      T.edgeCount m.splitEdge t j ∧
    (T'.edgeCount (m.edgeEquiv none) (m.keep t).1 j : ℤ) = 0 := by
  obtain ⟨n, hn, rfl⟩ := exists_pairIndex_eq j
  have one {a c : Fin 4} (hac : a ≠ c) :
      (∀ e : {e // e ≠ m.splitEdge},
        (if T'.joinEdge (m.keep t).1 a c = m.edgeEquiv (some (Sum.inl e)) then (1 : ℤ) else 0) =
          if T.joinEdge t a c = e.1 then 1 else 0) ∧
      (if T'.joinEdge (m.keep t).1 a c = m.edgeEquiv (some (Sum.inr 0)) then (1 : ℤ) else 0) +
        (if T'.joinEdge (m.keep t).1 a c = m.edgeEquiv (some (Sum.inr 1)) then (1 : ℤ) else 0) =
          (if T.joinEdge t a c = m.splitEdge then 1 else 0) ∧
      (if T'.joinEdge (m.keep t).1 a c = m.edgeEquiv none then (1 : ℤ) else 0) = 0 := by
    obtain ⟨h, hk⟩ | ⟨h, p, hk⟩ := m.joinEdge_keep_cases t hac
    · simp only [hk, EmbeddingLike.apply_eq_iff_eq, Option.some.injEq, reduceCtorEq, Sum.inl.injEq,
        Subtype.ext_iff, if_false, if_neg h, add_zero, implies_true, and_self]
    · refine ⟨fun e => ?_, ?_, ?_⟩
      · simp [hk, h, Ne.symm e.2]
      · obtain rfl | rfl : p = 0 ∨ p = 1 := by omega
        all_goals simp [hk, h]
      · simp [hk]
  obtain ⟨a1, a2, a3⟩ := one (hn.ne (show (0 : Fin 4) ≠ 1 by decide))
  obtain ⟨b1, b2, b3⟩ := one (hn.ne (show (2 : Fin 4) ≠ 3 by decide))
  simp only [T'.incidence_pairIndex _ _ hn, T.incidence_pairIndex _ _ hn]
  exact ⟨fun e => by rw [a1, b1], by rw [← a2, ← b2]; ring, by rw [a3, b3, add_zero]⟩

/-- The ends of the named pairs are different. -/
theorem namedOrder_ne (k : Fin 3) (p : Fin 2) :
    Function.Injective fun a => m.label p (namedOrder k a) :=
  (m.label p).injective.comp (namedOrder k).injective

open Classical in
/-- The row of a new tetrahedron at a named pair. -/
theorem edgeCount_pillowType (e : T'.Edge) (p : Fin 2) (k : Fin 3) :
    (T'.edgeCount e (m.pillow p) (m.pillowType p k) : ℤ) =
      (if T'.joinEdge (m.pillow p) (m.label p (namedOrder k 0)) (m.label p (namedOrder k 1)) = e
        then 1 else 0) +
      if T'.joinEdge (m.pillow p) (m.label p (namedOrder k 2)) (m.label p (namedOrder k 3)) = e
        then 1 else 0 := by
  rw [← T'.incidence_pairIndex e (m.pillow p) (m.namedOrder_ne k p)]
  exact congrArg (fun j => (T'.edgeCount e (m.pillow p) j : ℤ))
    (parameterIndex_eq_pairIndex rfl)

/-- The named pairs away from the common edge. -/
theorem namedOrder_avoids : ∀ k : Fin 3, k ≠ 0 →
    ({namedOrder k 0, namedOrder k 1} : Finset (Fin 4)) ≠ {0, 1} ∧
    ({namedOrder k 2, namedOrder k 3} : Finset (Fin 4)) ≠ {0, 1} ∧
    ({namedOrder k 0, namedOrder k 1} : Finset (Fin 4)) ≠ {2, 3} ∧
    ({namedOrder k 2, namedOrder k 3} : Finset (Fin 4)) ≠ {2, 3} := by
  decide +kernel

/-- Away from the common edge the two new tetrahedra have the same rows. -/
theorem edgeCount_exchange (e : T'.Edge) {k : Fin 3} (hk : k ≠ 0) :
    (T'.edgeCount e (m.pillow 1) (m.pillowType 1 k) : ℤ) =
      T'.edgeCount e (m.pillow 0) (m.pillowType 0 k) := by
  obtain ⟨h1, h2, -, -⟩ := namedOrder_avoids k hk
  have e1 := m.joinEdge_pillow_succ 0 ((namedOrder k).injective.ne (by decide)) h1
  have e2 := m.joinEdge_pillow_succ 0 ((namedOrder k).injective.ne (by decide)) h2
  rw [show (0 : Fin 2) + 1 = 1 from rfl] at e1 e2
  rw [m.edgeCount_pillowType, m.edgeCount_pillowType, e1, e2]

/-- An edge of a new tetrahedron other than the new edge is a kept edge. -/
theorem exists_keep_eq_pillow (p : Fin 2) {v w : Fin 4} (h : v ≠ w)
    (h23 : ({v, w} : Finset (Fin 4)) ≠ {2, 3}) :
    ∃ t a c, a ≠ c ∧ T'.joinEdge (m.pillow p) (m.label p v) (m.label p w) =
        T'.joinEdge (m.keep t).1 a c ∧
      T.joinEdge t a c = T.joinEdge (m.outerSide (faceOf v w)).1 (m.outerMap (faceOf v w) v)
        (m.outerMap (faceOf v w) w) := by
  obtain ⟨hv, hw⟩ := faceOf_spec v w h h23
  exact ⟨_, _, _, (m.cutMap p _).injective.ne h, (m.joinEdge_pillow_outer p _ h hv hw).symm,
    m.joinEdge_cutSide p _ h hv hw⟩

open Classical in
/-- The new edge lies in neither pair away from the common edge. -/
theorem edgeCount_none_pillow (p : Fin 2) {k : Fin 3} (hk : k ≠ 0) :
    (T'.edgeCount (m.edgeEquiv none) (m.pillow p) (m.pillowType p k) : ℤ) = 0 := by
  obtain ⟨-, -, h3, h4⟩ := namedOrder_avoids k hk
  have h {v w : Fin 4} (hvw : v ≠ w) (h23 : ({v, w} : Finset (Fin 4)) ≠ {2, 3}) :
      T'.joinEdge (m.pillow p) (m.label p v) (m.label p w) ≠ m.edgeEquiv none := by
    obtain ⟨t, a, c, hac, he, -⟩ := m.exists_keep_eq_pillow p hvw h23
    rw [he]
    obtain ⟨_, hk'⟩ | ⟨_, q, hk'⟩ := m.joinEdge_keep_cases t hac <;> simp [hk']
  rw [m.edgeCount_pillowType, if_neg (h ((namedOrder k).injective.ne (by decide)) h3),
    if_neg (h ((namedOrder k).injective.ne (by decide)) h4), add_zero]

/-- The pair of the common edge is that half and the new edge. -/
theorem joinEdge_pillow_zero (p : Fin 2) :
    T'.joinEdge (m.pillow p) (m.label p (namedOrder 0 0)) (m.label p (namedOrder 0 1)) =
        m.edgeEquiv (some (Sum.inr p)) ∧
      T'.joinEdge (m.pillow p) (m.label p (namedOrder 0 2)) (m.label p (namedOrder 0 3)) =
        m.edgeEquiv none := by
  obtain ⟨e0, e1, e2, e3⟩ : namedOrder 0 0 = 0 ∧ namedOrder 0 1 = 1 ∧ namedOrder 0 2 = 2 ∧
      namedOrder 0 3 = 3 := by decide
  rw [e0, e1, e2, e3, m.edgeEquiv_half, m.edgeEquiv_none]
  refine ⟨rfl, ?_⟩
  obtain rfl | rfl : p = 0 ∨ p = 1 := by omega
  · rfl
  · exact m.joinEdge_pillow_succ 0 (by decide) (by decide)

open Classical in
/-- The row at the pair of the common edge. -/
theorem edgeCount_pillow_zero (p : Fin 2) (x : Option ({e // e ≠ m.splitEdge} ⊕ Fin 2)) :
    (T'.edgeCount (m.edgeEquiv x) (m.pillow p) (m.pillowType p 0) : ℤ) =
      if x = none ∨ x = some (Sum.inr p) then 1 else 0 := by
  rw [m.edgeCount_pillowType, (m.joinEdge_pillow_zero p).1, (m.joinEdge_pillow_zero p).2]
  simp only [EmbeddingLike.apply_eq_iff_eq]
  rcases x with _ | e | q
  · simp
  · simp
  · simp [eq_comm]

/-- Weights after the move read off weights before it, with the new one left free. -/
theorem weight_keep (W : Option ({e // e ≠ m.splitEdge} ⊕ Fin 2) → ℤ)
    (w : Option {e // e ≠ m.splitEdge} → ℤ) (hW : ∀ y, W (some y) = duplicateWeight w y)
    (t : T.Tet) {a c : Fin 4} (hac : a ≠ c) :
    W (m.edgeEquiv.symm (T'.joinEdge (m.keep t).1 a c)) =
      w (m.oldEdgeEquiv.symm (T.joinEdge t a c)) := by
  classical
  obtain ⟨h, hk⟩ | ⟨h, p, hk⟩ := m.joinEdge_keep_cases t hac
  · rw [hk, symm_apply_apply, hW,
      show m.oldEdgeEquiv.symm (T.joinEdge t a c) = some ⟨_, h⟩ by simp [oldEdgeEquiv, h]]
    rfl
  · rw [hk, symm_apply_apply, hW, h,
      show m.oldEdgeEquiv.symm m.splitEdge = none by simp [oldEdgeEquiv]]
    rfl

/-- The two edges of a pair of opposite edges have distinct ends. -/
theorem pairWeight_ends : ∀ j : Fin 3, (0 : Fin 4) ≠ ![1, 2, 3] j ∧
    (![2, 1, 1] : Fin 3 → Fin 4) j ≠ ![3, 3, 2] j := by decide

/-- On a kept tetrahedron the pairs have their old weights. -/
theorem pairWeight_keep (W : Option ({e // e ≠ m.splitEdge} ⊕ Fin 2) → ℤ)
    (w : Option {e // e ≠ m.splitEdge} → ℤ) (hW : ∀ y, W (some y) = duplicateWeight w y)
    (t : T.Tet) (j : Fin 3) :
    T'.pairWeight (fun e => W (m.edgeEquiv.symm e)) (m.keep t).1 j =
      T.pairWeight (fun e => w (m.oldEdgeEquiv.symm e)) t j := by
  simp only [pairWeight, m.weight_keep W w hW t (pairWeight_ends j).1,
    m.weight_keep W w hW t (pairWeight_ends j).2]

/-- The weights of a new tetrahedron at a named pair. -/
theorem pairWeight_pillowType (s : T'.Edge → ℤ) (p : Fin 2) (k : Fin 3) :
    T'.pairWeight s (m.pillow p) (m.pillowType p k) =
      s (T'.joinEdge (m.pillow p) (m.label p (namedOrder k 0)) (m.label p (namedOrder k 1))) +
        s (T'.joinEdge (m.pillow p) (m.label p (namedOrder k 2)) (m.label p (namedOrder k 3))) := by
  rw [← T'.sum_mul_edgeCount]
  exact sum_mul_edgeCount_leadingEdge s (m.pillow p) (m.label p * namedOrder k)

/-- The weights of a new tetrahedron at the pair of the common edge. -/
theorem pairWeight_pillow_zero (W : Option ({e // e ≠ m.splitEdge} ⊕ Fin 2) → ℤ) (p : Fin 2) :
    T'.pairWeight (fun e => W (m.edgeEquiv.symm e)) (m.pillow p) (m.pillowType p 0) =
      W (some (Sum.inr p)) + W none := by
  rw [m.pairWeight_pillowType, (m.joinEdge_pillow_zero p).1, (m.joinEdge_pillow_zero p).2,
    symm_apply_apply, symm_apply_apply]

/-- The weights of a new tetrahedron at the other named pairs. -/
theorem pairWeight_pillow_ne (W : Option ({e // e ≠ m.splitEdge} ⊕ Fin 2) → ℤ)
    (w : Option {e // e ≠ m.splitEdge} → ℤ) (hW : ∀ y, W (some y) = duplicateWeight w y)
    (p : Fin 2) {k : Fin 3} (hk : k ≠ 0) :
    T'.pairWeight (fun e => W (m.edgeEquiv.symm e)) (m.pillow p) (m.pillowType p k) =
      w (m.oldEdgeEquiv.symm (T.joinEdge
          (m.outerSide (faceOf (namedOrder k 0) (namedOrder k 1))).1
          (m.outerMap (faceOf (namedOrder k 0) (namedOrder k 1)) (namedOrder k 0))
          (m.outerMap (faceOf (namedOrder k 0) (namedOrder k 1)) (namedOrder k 1)))) +
        w (m.oldEdgeEquiv.symm (T.joinEdge
          (m.outerSide (faceOf (namedOrder k 2) (namedOrder k 3))).1
          (m.outerMap (faceOf (namedOrder k 2) (namedOrder k 3)) (namedOrder k 2))
          (m.outerMap (faceOf (namedOrder k 2) (namedOrder k 3)) (namedOrder k 3)))) := by
  obtain ⟨-, -, h3, h4⟩ := namedOrder_avoids k hk
  have h {v v' : Fin 4} (hv : v ≠ v') (h23 : ({v, v'} : Finset (Fin 4)) ≠ {2, 3}) :
      W (m.edgeEquiv.symm (T'.joinEdge (m.pillow p) (m.label p v) (m.label p v'))) =
        w (m.oldEdgeEquiv.symm (T.joinEdge (m.outerSide (faceOf v v')).1
          (m.outerMap (faceOf v v') v) (m.outerMap (faceOf v v') v'))) := by
    obtain ⟨t, a, c, hac, he, he'⟩ := m.exists_keep_eq_pillow p hv h23
    rw [he, m.weight_keep W w hW t hac, he']
  rw [m.pairWeight_pillowType, h ((namedOrder k).injective.ne (by decide)) h3,
    h ((namedOrder k).injective.ne (by decide)) h4]

/-- The new weight is fixed by the others. -/
theorem eq_zero_of_extendWeight_mem {z : ℤ}
    (hz : (fun e => extendWeight (0 : {e // e ≠ m.splitEdge} ⊕ Fin 2 → ℤ) z (m.edgeEquiv.symm e)) ∈
      T'.cuspLattice) : z = 0 := by
  have hW : ∀ y, extendWeight (0 : {e // e ≠ m.splitEdge} ⊕ Fin 2 → ℤ) z (some y) =
      duplicateWeight (0 : Option {e // e ≠ m.splitEdge} → ℤ) y := fun y => by cases y <;> rfl
  rw [cuspLattice_eq_redundantWeights] at hz
  have h := (hz (m.pillow 0) (m.pillowType 0 0)).trans (hz (m.pillow 0) (m.pillowType 0 1)).symm
  rw [m.pairWeight_pillow_zero, m.pairWeight_pillow_ne _ _ hW 0 (show (1 : Fin 3) ≠ 0 by decide),
    hW] at h
  simpa [extendWeight, duplicateWeight] using h

/-- Weights after the move restrict to redundant weights before it. -/
theorem mem_cuspLattice_of_restrict (W : Option ({e // e ≠ m.splitEdge} ⊕ Fin 2) → ℤ)
    (w : Option {e // e ≠ m.splitEdge} → ℤ) (hW : ∀ y, W (some y) = duplicateWeight w y)
    (h : (fun e => W (m.edgeEquiv.symm e)) ∈ T'.cuspLattice) :
    (fun e => w (m.oldEdgeEquiv.symm e)) ∈ T.cuspLattice := by
  rw [cuspLattice_eq_redundantWeights] at h ⊢
  intro t j
  rw [← m.pairWeight_keep W w hW, ← m.pairWeight_keep W w hW]
  exact h _ j

/-- Redundant weights before the move extend. -/
theorem exists_extendWeight_mem
    {w : Option {e // e ≠ m.splitEdge} → ℤ}
    (hw : (fun e => w (m.oldEdgeEquiv.symm e)) ∈ T.cuspLattice) :
    ∃ z, (fun e => extendWeight (duplicateWeight w) z (m.edgeEquiv.symm e)) ∈ T'.cuspLattice := by
  set wT : T.Edge → ℤ := fun e => w (m.oldEdgeEquiv.symm e)
  set R : Fin 3 → ℤ := fun k =>
    wT (T.joinEdge (m.outerSide (faceOf (namedOrder k 0) (namedOrder k 1))).1
        (m.outerMap (faceOf (namedOrder k 0) (namedOrder k 1)) (namedOrder k 0))
        (m.outerMap (faceOf (namedOrder k 0) (namedOrder k 1)) (namedOrder k 1))) +
      wT (T.joinEdge (m.outerSide (faceOf (namedOrder k 2) (namedOrder k 3))).1
        (m.outerMap (faceOf (namedOrder k 2) (namedOrder k 3)) (namedOrder k 2))
        (m.outerMap (faceOf (namedOrder k 2) (namedOrder k 3)) (namedOrder k 3))) with hR
  obtain ⟨u, hu⟩ := T.mem_cuspLattice_iff.1 hw
  have hne (i : Fin 2) {v v' : Fin 4} (h : v ≠ v') : m.outerMap i v ≠ m.outerMap i v' :=
    (m.outerMap i).injective.ne h
  have c0 : T.cuspAt (m.outerSide 0).1 (m.outerMap 0 0) =
      T.cuspAt (m.outerSide 1).1 (m.outerMap 1 0) :=
    congrArg (CuspVertex.cusp T) (m.common_ends)
  have c1 : T.cuspAt (m.outerSide 0).1 (m.outerMap 0 1) =
      T.cuspAt (m.outerSide 1).1 (m.outerMap 1 1) :=
    congrArg (fun v => CuspVertex.cusp T (CuspVertex.opposite T v)) (m.common_ends)
  have hR12 : R 2 = R 1 := by
    obtain ⟨a0, a1, a2, a3, b0, b1, b2, b3⟩ : namedOrder 1 0 = 0 ∧ namedOrder 1 1 = 2 ∧
        namedOrder 1 2 = 1 ∧ namedOrder 1 3 = 3 ∧ namedOrder 2 0 = 0 ∧ namedOrder 2 1 = 3 ∧
        namedOrder 2 2 = 2 ∧ namedOrder 2 3 = 1 := by decide
    obtain ⟨f02, f13, f03, f21⟩ : faceOf 0 2 = 0 ∧ faceOf 1 3 = 1 ∧ faceOf 0 3 = 1 ∧
        faceOf 2 1 = 0 := by decide
    simp only [hR, a0, a1, a2, a3, b0, b1, b2, b3, f02, f13, f03, f21]
    have e02 := hu (m.outerSide 0).1 _ _ (hne 0 (show (0 : Fin 4) ≠ 2 by decide))
    have e13 := hu (m.outerSide 1).1 _ _ (hne 1 (show (1 : Fin 4) ≠ 3 by decide))
    have e03 := hu (m.outerSide 1).1 _ _ (hne 1 (show (0 : Fin 4) ≠ 3 by decide))
    have e21 := hu (m.outerSide 0).1 _ _ (hne 0 (show (2 : Fin 4) ≠ 1 by decide))
    rw [c0] at e02
    rw [c1] at e21
    refine Int.cast_injective (α := ℚ) ?_
    push_cast
    linarith
  refine ⟨R 1 - w none, ?_⟩
  have hW : ∀ y, extendWeight (duplicateWeight w) (R 1 - w none) (some y) = duplicateWeight w y :=
    fun _ => rfl
  rw [cuspLattice_eq_redundantWeights] at hw ⊢
  intro t' j
  rcases m.tet_cases t' with ⟨p, rfl⟩ | ⟨t, rfl⟩
  · suffices h : ∀ k, T'.pairWeight
        (fun e => extendWeight (duplicateWeight w) (R 1 - w none) (m.edgeEquiv.symm e))
        (m.pillow p) (m.pillowType p k) = R 1 by
      obtain ⟨k, rfl⟩ := (m.pillowType_bijective p).2 j
      obtain ⟨k', hk'⟩ := (m.pillowType_bijective p).2 1
      have h1 := h k'
      rw [hk'] at h1
      rw [h, h1]
    intro k
    obtain rfl | hk := eq_or_ne k 0
    · rw [m.pairWeight_pillow_zero, hW, extendWeight_none]
      simp [duplicateWeight]
    · rw [m.pairWeight_pillow_ne _ _ hW p hk]
      obtain rfl | rfl : k = 1 ∨ k = 2 := by omega
      · rfl
      · exact hR12
  · rw [m.pairWeight_keep _ _ hW, m.pairWeight_keep _ _ hW]
    exact hw t j

end TuraevViro.GluedTetrahedra.ZeroTwoMove

end
