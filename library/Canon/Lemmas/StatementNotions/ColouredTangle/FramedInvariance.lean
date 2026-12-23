/-
The coloured complex of a tangle diagram under all three Reidemeister moves.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.TangleInvariance
import Canon.Lemmas.StatementNotions.ColouredTangle.CurlClass

/-!
# Coloured complexes are invariants of framed tangles

A curl moves the complex of a diagram with `m` strands and a projector on each arc by `m * m - m`
in the quantum degree, up or down with its sign.  When the complex is moved back by this number
for each unit of the writhe, all three Reidemeister moves keep it up to homotopy equivalence.  So
the complex itself is the same for diagrams of one tangle that have the same writhe, as diagrams
of one framed tangle have.

## Main definitions

* `StatementNotions.ColouredTangle.curlFreeComplex`: the complex in which curls do not count.

## Main results

* `StatementNotions.ColouredTangle.nonempty_curlFreeComplex_of_rMove`: all three moves keep it.
* `StatementNotions.ColouredTangle.nonempty_homotopyEquiv_of_eqvGen`: framed tangles.
-/

open BarNatan BarNatan.ArcDiagram CategoryTheory OrientedTangleDiagram ShiftedDotted

noncomputable section

namespace StatementNotions

namespace ColouredTangle

attribute [local instance] additive_mapMat

variable {R : Type} [CommRing R]

section Shift

/-- The class of a complex moved in both degrees. -/
theorem mk_shiftedComplex {N : ℕ} (X : BddTangleComplex R N) (a d : ℤ) :
    StackClass.mk (⟨shiftedComplex (shiftBy R (N + N) (a + d)) a (Or.inl rfl) X.1,
      boundedAbove_shiftedComplex _ _ _ X.2⟩ : BddTangleComplex R N) =
      quantumClass R N d * (shiftClass R N a * StackClass.mk X) := by
  rw [← mk_shift, ← mk_quantumShift]
  exact StackClass.mk_eq_mk.2 ⟨HomotopyEquiv.ofIso
    (mapShiftedComplexIso (shiftByAddIso R (N + N) a d) a (Or.inl rfl) X.1).symm⟩

/-- A class moved by `-d` and `-e` gives a complex equivalent to the one moved back. -/
theorem nonempty_shifted_of_mk_eq {N k : ℕ} (h : k = N + N)
    {X Y : CochainComplex (Mat_ (ShiftedDotted R k)) ℤ} (hX : boundedAbove X) (hY : boundedAbove Y)
    {d e : ℤ} (he : StackClass.mk (⟨h ▸ X, boundedAbove_rec h hX⟩ : BddTangleComplex R N) =
      shiftClass R N (-d) * (quantumClass R N (-e) * StackClass.mk ⟨h ▸ Y, boundedAbove_rec h hY⟩))
    {a b a' b' : ℤ} (ha : a = d + e) (hb : d = b) (ha' : a' = 0) (hb' : b' = 0) :
    Nonempty (HomotopyEquiv (shiftedComplex (shiftBy R k a) b (Or.inl rfl) X)
      (shiftedComplex (shiftBy R k a') b' (Or.inl rfl) Y)) := by
  subst h ha hb ha' hb'
  refine (StackClass.mk_eq_mk (X := ⟨_, boundedAbove_shiftedComplex _ _ _ hX⟩)
    (Y := BddTangleComplex.shift ⟨Y, hY⟩ 0)).1 ((mk_shiftedComplex ⟨X, hX⟩ d e).trans ?_)
  rw [mk_shift_zero, show StackClass.mk (⟨X, hX⟩ : BddTangleComplex R N) = _ from he,
    ← mul_assoc (shiftClass R N d), ← shiftClass_add, add_neg_cancel, shiftClass_zero, one_mul,
    ← mul_assoc, ← quantumClass_add, add_neg_cancel, quantumClass_zero, one_mul]

/-- Equivalent moved complexes stay equivalent when both are moved on. -/
theorem nonempty_shifted_add {k : ℕ} {K K' : CochainComplex (Mat_ (ShiftedDotted R k)) ℤ}
    {a a' b b' : ℤ} (d : ℤ)
    (h : Nonempty (HomotopyEquiv (shiftedComplex (shiftBy R k a) b (Or.inl rfl) K)
      (shiftedComplex (shiftBy R k a') b' (Or.inl rfl) K'))) :
    Nonempty (HomotopyEquiv (shiftedComplex (shiftBy R k (a + d)) b (Or.inl rfl) K)
      (shiftedComplex (shiftBy R k (a' + d)) b' (Or.inl rfl) K')) :=
  h.map fun e => (HomotopyEquiv.ofIso
    (mapShiftedComplexIso (shiftByAddIso R k a d) b (Or.inl rfl) K).symm).trans
      (((shiftBy R k d).mapMat_.mapHomotopyEquiv e).trans (HomotopyEquiv.ofIso
        (mapShiftedComplexIso (shiftByAddIso R k a' d) b' (Or.inl rfl) K')))

end Shift

variable {m : ℕ} {s : List Bool}

section CurlFree

/-- The quantum degree by which the complex of a diagram is moved so that curls do not count. -/
def curlFreeShift (m : ℕ) (T : OrientedTangleDiagram s) : ℤ :=
  m * T.numPositive - (m * m + m) * T.numNegative

/-- **The complex in which curls do not count**: the coloured complex of the diagram, with `C` in
the boxes, moved back by `m * m - m` for each unit of the writhe. -/
def curlFreeComplex (T : OrientedTangleDiagram s) (C : BddTangleComplex R m) :
    CochainComplex (Mat_ (ShiftedDotted R (s.length * m))) ℤ :=
  shiftedComplex (shiftBy R (s.length * m) (curlFreeShift m T)) (-((m * m : ℤ) * T.numNegative))
    (Or.inl rfl) (T.boxedBracket R m C.1 C.2)

/-- For diagrams with the same writhe it does not matter whether curls count. -/
theorem nonempty_curlFreeComplex_iff {T T' : OrientedTangleDiagram s} (C : BddTangleComplex R m)
    (h : (T.numPositive : ℤ) - T.numNegative = T'.numPositive - T'.numNegative) :
    Nonempty (HomotopyEquiv (curlFreeComplex T C) (curlFreeComplex T' C)) ↔
      Nonempty (HomotopyEquiv (T.boxedTangleComplex R m C.1 C.2)
        (T'.boxedTangleComplex R m C.1 C.2)) := by
  let d (U : OrientedTangleDiagram s) : ℤ := (m * m - m) * (U.numPositive - U.numNegative)
  let e (U : OrientedTangleDiagram s) : ℤ := (m * m : ℤ) * (U.numPositive - 2 * U.numNegative)
  have hd : d T' = d T := congrArg ((m * m - m : ℤ) * ·) h.symm
  have he : ∀ U, curlFreeShift m U + d U = e U := fun U => by
    simp only [curlFreeShift, d, e]
    ring
  have he' : ∀ U, e U + -d U = curlFreeShift m U := fun U => by rw [← he, add_neg_cancel_right]
  refine ⟨fun f => ?_, fun f => ?_⟩
  · have g := nonempty_shifted_add (d T) f
    rwa [he, ← hd, he] at g
  · have g := nonempty_shifted_add (-d T) f
    rwa [he', ← hd, he'] at g

/-- Records of one diagram have equivalent complexes. -/
theorem nonempty_curlFreeComplex_of_iso {T T' : OrientedTangleDiagram s} (C : BddTangleComplex R m)
    (h : T.Iso T') : Nonempty (HomotopyEquiv (curlFreeComplex T C) (curlFreeComplex T' C)) := by
  obtain ⟨hn, hn'⟩ := h.numNegative_eq
  have hp := T.numPositive_add_numNegative
  have hp' := T'.numPositive_add_numNegative
  exact (nonempty_curlFreeComplex_iff C (by omega)).2
    (h.nonempty_homotopyEquiv_boxedTangleComplex R m C.1 C.2)

variable {C : BddTangleComplex R m} (hC : C.IsProjectorLike)

include hC

/-- **The first move in a small disk.** -/
theorem nonempty_curlFreeComplex_kink [Nontrivial R] (b a : Bool) :
    Nonempty (HomotopyEquiv (curlFreeComplex (kink b a) C) (curlFreeComplex (strand a) C)) := by
  obtain ⟨p, n, p', n'⟩ : (kink b a).numPositive = (bif b then 0 else 1) ∧
      (kink b a).numNegative = (bif b then 1 else 0) ∧
      (strand a).numPositive = 0 ∧ (strand a).numNegative = 0 := by
    cases b <;> cases a <;> decide +kernel
  refine nonempty_shifted_of_mk_eq (two_mul m) (boundedAbove_boxedBracket _ C)
    (boundedAbove_boxedBracket _ C) (d := (m * m : ℤ) * signedShift b)
    (e := m * bif b then -1 else 1) ?_ ?_ ?_ ?_ ?_
  · rw [mk_boxedBracket_kink b a hC, mk_boxedBracket_strand a hC]
    cases b <;> simp
  · rw [curlFreeShift, p, n]
    cases b <;> simp [signedShift]
    ring
  · rw [n]
    cases b <;> simp [signedShift]
  · simp [curlFreeShift, p', n']
  · simp [n']

end CurlFree

section Composite

/-- How far the complex in a hole is moved in the quantum degree. -/
def holeShift {d : ℕ} {ss : Fin d → List Bool} {κ : Type} (m : ℕ)
    (T : ∀ i, OrientedTangleDiagram (ss i)) : Fin d ⊕ₗ κ → ℤ
  | Sum.inl i => curlFreeShift m (T i)
  | Sum.inr _ => 0

variable {C : BddTangleComplex R m} (hC : C.IsProjectorLike) {d : ℕ} {ss : Fin d → List Bool}
  (D : OrientedPlanarArcCode (Fin d) ss s)

include hC

/-- The complex of a composite is the operation of a diagram, which depends only on the outer
diagram, on those of the pieces and further copies of `C`. -/
theorem exists_homotopyEquiv_curlFreeComplex_composite :
    ∃ (κ : Type) (_ : Fintype κ) (_ : LinearOrder κ)
      (Dm : ArcDiagram (Fin d ⊕ₗ κ) (cutSizes (fun i => (ss i).length * m) fun _ => m)
        (s.length * m)) (hDm : Dm.IsDrawable),
      ∀ (T : ∀ i, OrientedTangleDiagram (ss i)) {n : ℕ} (J : D.PieceRegion T → Fin n)
        (ν : Fin (Fintype.card (D.SeamLoop T)) ≃ D.SeamLoop T) (hJ : D.IsRegionGluing T J),
        Nonempty (HomotopyEquiv (curlFreeComplex (D.composite T J ν hJ) C)
          (Dm.aboveComplexOp hDm (Or.inl rfl) (fun c => shiftedComplex
              (shiftBy R _ (holeShift m T c)) (slotDegree m T c) (Or.inl rfl)
              (compositeSlots R m C.1 C.2 T c))
            fun c => boundedAbove_shiftedComplex _ _ _
              (boundedAbove_compositeSlots R m C.1 C.2 T c))) := by
  obtain ⟨κ, _, _, Dm, hDm, hop⟩ := compositesCompose R m C.1 C.2 hC D
  refine ⟨κ, inferInstance, inferInstance, Dm, hDm, fun T {n} J ν hJ => ?_⟩
  have hΩ := boundedAbove_compositeSlots R m C.1 C.2 (κ := κ) T
  obtain ⟨φ⟩ := nonempty_boundedAboveOperation_shift (fun c => shiftBy R _ (holeShift m T c))
    (shiftBy R (s.length * m) (∑ c, holeShift (κ := κ) m T c))
    (Dm.shiftedDotOpShiftIso hDm (holeShift m T)) (isSlotAdditive_shiftedDotOp R Dm hDm)
    (isSlotAdditive_shiftedDotOp R Dm hDm) (Or.inl rfl) (slotDegree m T)
    (compositeSlots R m C.1 C.2 T) hΩ
  obtain ⟨hp, hn⟩ := numPositive_composite D T J ν hJ
  have hs : ∑ c, holeShift (κ := κ) m T c = curlFreeShift m (D.composite T J ν hJ) := by
    rw [← (toLex : Fin d ⊕ κ ≃ Fin d ⊕ₗ κ).sum_comp, Fintype.sum_sum_type, curlFreeShift, hp, hn]
    change ∑ i, curlFreeShift m (T i) + ∑ _j : κ, (0 : ℤ) = _
    simp [curlFreeShift, Finset.mul_sum, Finset.sum_sub_distrib]
  have ha : ∑ c, slotDegree (κ := κ) m T c =
      -((m * m : ℤ) * (D.composite T J ν hJ).numNegative) := by
    rw [← (toLex : Fin d ⊕ κ ≃ Fin d ⊕ₗ κ).sum_comp, Fintype.sum_sum_type, hn]
    change ∑ i, -((m * m : ℤ) * (T i).numNegative) + ∑ _j : κ, (0 : ℤ) = _
    simp [Finset.mul_sum]
  rw [hs, ha] at φ
  obtain ⟨g⟩ := nonempty_homotopyEquiv_shiftedComplex (shiftBy R _ _)
    (-((m * m : ℤ) * (D.composite T J ν hJ).numNegative)) (Or.inl rfl)
    (hop T J ν hJ (compositeSlots R m C.1 C.2 T) hΩ (fun _ => rfl) fun _ => rfl)
  exact ⟨g.trans (HomotopyEquiv.ofIso φ).symm⟩

/-- **Composites** of diagrams with equivalent complexes have equivalent complexes. -/
theorem nonempty_curlFreeComplex_composite {T T' : ∀ i, OrientedTangleDiagram (ss i)}
    (h : ∀ i, Nonempty (HomotopyEquiv (curlFreeComplex (T i) C) (curlFreeComplex (T' i) C)))
    {n n' : ℕ} (J : D.PieceRegion T → Fin n)
    (ν : Fin (Fintype.card (D.SeamLoop T)) ≃ D.SeamLoop T) (hJ : D.IsRegionGluing T J)
    (J' : D.PieceRegion T' → Fin n')
    (ν' : Fin (Fintype.card (D.SeamLoop T')) ≃ D.SeamLoop T') (hJ' : D.IsRegionGluing T' J') :
    Nonempty (HomotopyEquiv (curlFreeComplex (D.composite T J ν hJ) C)
      (curlFreeComplex (D.composite T' J' ν' hJ') C)) := by
  obtain ⟨κ, _, _, Dm, hDm, hop⟩ := exists_homotopyEquiv_curlFreeComplex_composite hC D
  obtain ⟨g⟩ := hop T J ν hJ
  obtain ⟨g'⟩ := hop T' J' ν' hJ'
  obtain ⟨e⟩ := nonempty_homotopyEquiv_boundedAboveOperation (F := Dm.shiftedDotOp hDm)
    (fun c => boundedAbove_shiftedComplex (shiftBy R _ (holeShift m T c)) (slotDegree m T c)
      (Or.inl rfl) (boundedAbove_compositeSlots R m C.1 C.2 T c))
    (fun c => boundedAbove_shiftedComplex (shiftBy R _ (holeShift m T' c)) (slotDegree m T' c)
      (Or.inl rfl) (boundedAbove_compositeSlots R m C.1 C.2 T' c))
    (isSlotAdditive_shiftedDotOp R Dm hDm) (Or.inl rfl) fun
      | Sum.inl i => h i
      | Sum.inr _ => ⟨HomotopyEquiv.refl _⟩
  exact ⟨g.trans (e.trans g'.symm)⟩

end Composite

section Moves

variable [Nontrivial R] {C : BddTangleComplex R m} (hC : C.IsProjectorLike)
  {T T' : OrientedTangleDiagram s}

include hC

/-- **All three moves** keep the complex in which curls do not count. -/
theorem nonempty_curlFreeComplex_of_rMove (h : RMove T T') :
    Nonempty (HomotopyEquiv (curlFreeComplex T C) (curlFreeComplex T' C)) := by
  induction h with
  | r1 b a => exact nonempty_curlFreeComplex_kink hC b a
  | r2 a c =>
    obtain ⟨p, n, p', n'⟩ := numPositive_bigon a c
    exact (nonempty_curlFreeComplex_iff C (by rw [p, n, p', n']; rfl)).2
      (nonempty_homotopyEquiv_bigon C.2 hC a c)
  | r3 h a b c =>
    obtain ⟨p, n⟩ := numPositive_triangle h a b c
    exact (nonempty_curlFreeComplex_iff C (by rw [p, n])).2
      (nonempty_homotopyEquiv_triangle C.2 hC h a b c)
  | symm _ ih => exact ih.map .symm
  | relabel _ hiso ih =>
    obtain ⟨e⟩ := nonempty_curlFreeComplex_of_iso C hiso
    exact ih.map fun f => f.trans e
  | act D T T' i J ν hJ J' ν' hJ' _ hj ih =>
    refine nonempty_curlFreeComplex_composite hC D (fun j => ?_) J ν hJ J' ν' hJ'
    by_cases hji : j = i
    · exact hji ▸ ih
    · exact hj j hji ▸ ⟨HomotopyEquiv.refl _⟩

/-- **The coloured complex is an invariant of framed tangles**: it is the same for diagrams that
are joined by moves of all three kinds and have the same writhe. -/
theorem nonempty_homotopyEquiv_of_eqvGen
    (h : Relation.EqvGen (fun U U' : OrientedTangleDiagram s => U.Iso U' ∨ RMove U U') T T')
    (hw : (T.numPositive : ℤ) - T.numNegative = T'.numPositive - T'.numNegative) :
    Nonempty (HomotopyEquiv (T.boxedTangleComplex R m C.1 C.2)
      (T'.boxedTangleComplex R m C.1 C.2)) := by
  refine (nonempty_curlFreeComplex_iff C hw).1 ?_
  clear hw
  induction h with
  | rel _ _ h =>
    exact h.elim (nonempty_curlFreeComplex_of_iso C) (nonempty_curlFreeComplex_of_rMove hC)
  | refl _ => exact ⟨HomotopyEquiv.refl _⟩
  | symm _ _ _ ih => exact ih.map .symm
  | trans _ _ _ _ _ ih ih' => exact ⟨ih.some.trans ih'.some⟩

end Moves

end ColouredTangle

end StatementNotions

end
