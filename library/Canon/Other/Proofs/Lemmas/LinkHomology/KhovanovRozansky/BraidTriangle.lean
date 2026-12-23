import Canon.Other.Proofs.Lemmas.Knot.Tangle.LocalMove
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.BraidStates
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.CodeInvariance

/-!
# The third move

The two sides of the slide of a positive triangle whose strands enter side by side are the codes
of `σ₁σ₀σ₁` and `σ₀σ₁σ₀`, whose Rouquier complexes are homotopy equivalent. So their
Khovanov–Rozansky complexes are isomorphic.
-/

noncomputable section

open CategoryTheory

namespace Canon.LinkHomology.KhovanovRozansky

open VirtualTangleDiagram MatrixFactorization Canon.Lemmas.LinkHomology Sum

/-- The code of `σ₁σ₀σ₁`, crossings from the top, with the ends running round it from the top
left. -/
def leftBraidCode : VirtualTangleDiagram 6 :=
  ofSlotTable 3 ![true, true, true]
    (fun a => ![![inl (2, 1), inr 4, inr 5, inl (1, 1)],
      ![inl (2, 2), inl (0, 3), inr 0, inr 1],
      ![inr 3, inl (0, 0), inl (1, 0), inr 2]] a.1 a.2)
    ![(1, 2), (1, 3), (2, 3), (2, 0), (0, 1), (0, 2)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The code of `σ₀σ₁σ₀`, crossings from the top, with the ends running round it from the top
left. -/
def rightBraidCode : VirtualTangleDiagram 6 :=
  ofSlotTable 3 ![true, true, true]
    (fun a => ![![inl (1, 2), inr 5, inr 0, inl (2, 2)],
      ![inr 3, inr 4, inl (0, 0), inl (2, 1)],
      ![inr 2, inl (1, 3), inl (0, 3), inr 1]] a.1 a.2)
    ![(0, 2), (2, 3), (2, 0), (1, 0), (1, 1), (0, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The ends round a triangle as ends of three strands: above from the left action, below from the
right. -/
def triangleSide : Fin 6 → Fin 3 ⊕ Fin 3 := ![inl 0, inr 0, inr 1, inr 2, inl 2, inl 1]

/-- The resolutions of three crossings as states of a word of three letters. -/
def threeStates (i j k : Fin (3 - 1)) :
    BraidState (positiveWord (n := 3) [i, j, k]) ≃ Finset (Fin 3) where
  toFun st := Finset.univ.filter fun c => ![st.1, st.2.1, st.2.2.1] c = true
  invFun s := (decide (0 ∈ s), decide (1 ∈ s), decide (2 ∈ s), PUnit.unit)
  left_inv := by rintro ⟨x, y, z, ⟨⟩⟩; cases x <;> cases y <;> cases z <;> rfl
  right_inv s := by revert s; revert i j k; decide +kernel

/-- The sign that turns the signs of the cube into those of the Rouquier complex. -/
def cubeSign (s : Finset (Fin 3)) : ℤˣ :=
  (-1) ^ ((∑ c ∈ s, (c : ℕ)) + s.card * (s.card + 1) / 2)

/-- The variables at the slots of a code of three letters, read from its relations. -/
def threeSlots (i j k : Fin (3 - 1)) (y : Fin 3 × Fin 4) : WordVar (n := 3) [i, j, k] :=
  (wordRowData [i, j, k] ((threeStates i j k).symm ∅) (finProdFinEquiv (m := 3)
      (n := 2) (y.1, 0))).2.1
    (![2, 1, 0, 3] y.2)

/-- The labelling of `σ₁σ₀σ₁`. -/
def leftLabelling : WordLabelling leftBraidCode [(1 : Fin (3 - 1)), 0, 1] triangleSide where
  state := threeStates 1 0 1
  slot := threeSlots 1 0 1
  sign st := cubeSign (threeStates 1 0 1 st)
  numFreeCircles_eq := rfl
  isPositive_eq := by decide +kernel
  ends := by decide +kernel
  rows_eq := rfl
  slot_eq y := by revert y; show ∀ y : Fin 3 × Fin 4, _; decide +kernel
  bijective := by decide +kernel
  rowData_eq := by decide +kernel
  height_eq := by decide +kernel
  entry_sign := by decide +kernel

/-- The labelling of `σ₀σ₁σ₀`. -/
def rightLabelling : WordLabelling rightBraidCode [(0 : Fin (3 - 1)), 1, 0] triangleSide where
  state := threeStates 0 1 0
  slot := threeSlots 0 1 0
  sign st := cubeSign (threeStates 0 1 0 st)
  numFreeCircles_eq := rfl
  isPositive_eq := by decide +kernel
  ends := by decide +kernel
  rows_eq := rfl
  slot_eq y := by revert y; show ∀ y : Fin 3 × Fin 4, _; decide +kernel
  bijective := by decide +kernel
  rowData_eq := by decide +kernel
  height_eq := by decide +kernel
  entry_sign := by decide +kernel

/-- The triangle is the code of `σ₁σ₀σ₁`. -/
lemma isIso_triangleAt (hs : IsTriangleShape true true true 1 3 1) :
    (triangleAt true true true 1 3 1 hs).IsIso leftBraidCode :=
  ⟨rfl, by revert hs; decide +kernel, (Equiv.swap 0 1 : Equiv.Perm (Fin 3)),
    by revert hs; decide +kernel,
    by revert hs; decide +kernel⟩

/-- The slid triangle is the code of `σ₀σ₁σ₀`. -/
lemma isIso_slidTriangle (hs : IsTriangleShape true true true 1 3 1) :
    (slidTriangle true true true 1 3 1 hs).IsIso rightBraidCode :=
  ⟨rfl, by revert hs; decide +kernel, (finRotate 3 : Equiv.Perm (Fin 3)),
    by revert hs; decide +kernel,
    by revert hs; decide +kernel⟩

/-- Sliding the positive triangle whose strands enter side by side does not change the complex. -/
theorem isShiftedComplex_triangle (n : ℕ) (hs : IsTriangleShape true true true 1 3 1) :
    IsShiftedComplex n (triangleAt true true true 1 3 1 hs)
      (slidTriangle true true true 1 3 1 hs) := by
  refine (IsShiftedComplex.of_isIso n (isIso_triangleAt hs)).trans
    (IsShiftedComplex.trans ?_ (IsShiftedComplex.of_isIso n (isIso_slidTriangle hs)).symm)
  intro ε hε
  have hε' : rightBraidCode.isInward = ε := by rw [← hε]; decide +kernel
  refine ⟨hε', fun μ μ' => ?_⟩
  obtain ⟨i⟩ := Marking.nonempty_tangleComplex_iso_marking n hε μ
      (Marking.onInnerEdges leftBraidCode)
  obtain ⟨j⟩ := Marking.nonempty_tangleComplex_iso_marking n hε'
      (Marking.onInnerEdges rightBraidCode) μ'
  obtain ⟨e⟩ := leftLabelling.nonempty_tangleComplex_iso n hε rightLabelling rfl
    (by
      simp only [positiveWord, List.map_cons, List.map_nil, BraidGroup.ofWord_cons, cond_true,
        BraidGroup.ofWord_nil, mul_one]
      have h := BraidGroup.σ_braid (n := 3) (i := 0) (j := 1) rfl
      rw [mul_assoc, mul_assoc] at h
      exact h.symm) hε'
  exact ⟨i ≪≫ e ≪≫ j ≪≫ (shiftComplexesZero n _ _ _).symm ≪≫
    shiftComplexesCongr n _ _ (show (0 : ZMod 2) = ((3 : ℕ) : ZMod 2) +
        ((3 : ℕ) : ZMod 2) by decide)
      rfl _⟩

end Canon.LinkHomology.KhovanovRozansky
