/-
The translation of the face variables that implements a gauge transformation.
-/
import Canon.Lemmas.ThreeDIndex.CuspKernel
import Canon.QuantumTeichmuller.LeveledMoves
import Canon.QuantumTeichmuller.PartitionFunction

/-!
# Face shifts of gauge functions

A function `g` of the edges, zero off the internal ones, gives to the face with edges `jk`
(`j < k` in `0, 1, 2`) the numbers `g₁₂ - g₀₂` and `g₀₁ - g₀₂`.  The first, as a function of the
faces, lies in the kernel of the face forms and vanishes on the boundary; the signed sum of the
second times any face variables vanishes.

## Main results

* `OrderedTriangulation.faceForms_faceShift`
* `OrderedTriangulation.sum_sideCharge_eq_zero`
-/

noncomputable section

open TuraevViro Finset

namespace QuantumTeichmuller

namespace OrderedTriangulation

variable {X : OrderedTriangulation}

/-- The value of a function of the edges at the edge from the `j`-th to the `k`-th vertex of a
side. -/
def sideValue (g : X.Edge → ℝ) (s : X.Tet × Fin 4) (j k : Fin 3) : ℝ :=
  g (X.edge s.1 (TetEdge.join (s.2.succAbove j) (s.2.succAbove k)))

theorem join_val : ∀ a b : Fin 4, a ≠ b → (TetEdge.join a b).1 = {a, b} := by decide

/-- Glued sides have the same values. -/
theorem sideValue_partner (g : X.Edge → ℝ) (s : X.Tet × Fin 4) {j k : Fin 3} (hjk : j ≠ k) :
    sideValue g (X.partner s) j k = sideValue g s j k := by
  rcases eq_or_ne (X.partner s) s with h | h
  · rw [h]
  · refine (congrArg g (Quot.sound ⟨s.2, j, k, h, rfl, ?_, ?_⟩)).symm
    · exact join_val _ _ (Fin.succAbove_right_injective.ne hjk)
    · exact join_val _ _ (Fin.succAbove_right_injective.ne hjk)

/-- A gauge function vanishes on the edges of a boundary side. -/
theorem sideValue_eq_zero {g : X.Edge → ℝ} (hg : ∀ d, ¬ X.IsInternalEdge d → g d = 0)
    {s : X.Tet × Fin 4} (hs : X.partner s = s) {j k : Fin 3} (hjk : j ≠ k) :
    sideValue g s j k = 0 := by
  refine hg _ fun h => h s.1 s.2 _ hs ?_ rfl
  rw [join_val _ _ (Fin.succAbove_right_injective.ne hjk)]
  simp [(Fin.succAbove_ne s.2 j).symm, (Fin.succAbove_ne s.2 k).symm]

/-- The shift `g₁₂ - g₀₂` of a side. -/
def sideShift (g : X.Edge → ℝ) (s : X.Tet × Fin 4) : ℝ :=
  sideValue g s 1 2 - sideValue g s 0 2

/-- The charge `g₀₁ - g₀₂` of a side. -/
def sideCharge (g : X.Edge → ℝ) (s : X.Tet × Fin 4) : ℝ :=
  sideValue g s 0 1 - sideValue g s 0 2

/-- The shift as a function of the faces. -/
def faceShift (g : X.Edge → ℝ) : X.Face → ℝ :=
  Quot.lift (sideShift g) fun s s' h => by
    rw [← h, sideShift, sideShift, sideValue_partner g s (by decide),
      sideValue_partner g s (by decide)]

theorem faceShift_face (g : X.Edge → ℝ) (t : X.Tet) (i : Fin 4) :
    faceShift g (X.face t i) = sideShift g (t, i) :=
  rfl

/-- The shift vanishes on the boundary. -/
theorem faceShift_boundary {g : X.Edge → ℝ} (hg : ∀ d, ¬ X.IsInternalEdge d → g d = 0)
    (s : X.BoundaryFace) : faceShift g (X.face s.1.1 s.1.2) = 0 := by
  rw [faceShift_face, sideShift, sideValue_eq_zero hg s.2 (by decide),
    sideValue_eq_zero hg s.2 (by decide), sub_zero]

/-- The values of a function of the edges at the six edges of a tetrahedron. -/
def tetValue (g : X.Edge → ℝ) (t : X.Tet) (a b : Fin 4) : ℝ :=
  g (X.edge t (TetEdge.join a b))

theorem sideValue_eq (g : X.Edge → ℝ) (t : X.Tet) (i : Fin 4) (j k : Fin 3) :
    sideValue g (t, i) j k = tetValue g t (i.succAbove j) (i.succAbove k) :=
  rfl

/-- The shift lies in the kernel of the face forms. -/
theorem faceForms_faceShift (g : X.Edge → ℝ) : X.faceForms (faceShift g) = 0 := by
  funext t
  change faceShift g (X.face t 0) - faceShift g (X.face t 1) + faceShift g (X.face t 2) = 0
  simp only [faceShift_face, sideShift, sideValue_eq,
    show (0 : Fin 4).succAbove 0 = 1 by decide, show (0 : Fin 4).succAbove 1 = 2 by decide,
    show (0 : Fin 4).succAbove 2 = 3 by decide, show (1 : Fin 4).succAbove 0 = 0 by decide,
    show (1 : Fin 4).succAbove 1 = 2 by decide, show (1 : Fin 4).succAbove 2 = 3 by decide,
    show (2 : Fin 4).succAbove 0 = 0 by decide, show (2 : Fin 4).succAbove 1 = 1 by decide,
    show (2 : Fin 4).succAbove 2 = 3 by decide]
  ring

/-- The edges of a tetrahedron. -/
theorem univ_tetEdge : (univ : Finset TetEdge) =
    {TetEdge.join 0 1, TetEdge.join 2 3, TetEdge.join 0 2, TetEdge.join 1 3, TetEdge.join 0 3,
      TetEdge.join 1 2} := by
  decide

/-- The sum over a pair of opposite edges. -/
theorem pairSum_eq (g : X.Edge → ℝ) (t : X.Tet) :
    X.pairSum g t 0 = tetValue g t 0 1 + tetValue g t 2 3 ∧
      X.pairSum g t 1 = tetValue g t 0 2 + tetValue g t 1 3 ∧
      X.pairSum g t 2 = tetValue g t 0 3 + tetValue g t 1 2 := by
  have h0 : (TetEdge.join 0 1).parameterIndex = 0 ∧ (TetEdge.join 2 3).parameterIndex = 0 ∧
      (TetEdge.join 0 2).parameterIndex = 1 ∧ (TetEdge.join 1 3).parameterIndex = 1 ∧
      (TetEdge.join 0 3).parameterIndex = 2 ∧ (TetEdge.join 1 2).parameterIndex = 2 := by decide
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h0
  refine ⟨?_, ?_, ?_⟩ <;>
    · rw [pairSum, univ_tetEdge, sum_insert (by decide), sum_insert (by decide),
        sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
      simp [h1, h2, h3, h4, h5, h6, tetValue]

/-- The differences of the shift across the pair of sides `2`, `3`, and at the side `0`. -/
theorem faceShift_sub (g : X.Edge → ℝ) (t : X.Tet) :
    faceShift g (X.face t 3) - faceShift g (X.face t 2) =
        X.pairSum g t 2 - X.pairSum g t 1 ∧
      faceShift g (X.face t 0) = tetValue g t 2 3 - tetValue g t 1 3 := by
  obtain ⟨-, h1, h2⟩ := pairSum_eq g t
  simp only [faceShift_face, sideShift, sideValue_eq, h1, h2,
    show (0 : Fin 4).succAbove 0 = 1 by decide, show (0 : Fin 4).succAbove 1 = 2 by decide,
    show (0 : Fin 4).succAbove 2 = 3 by decide, show (2 : Fin 4).succAbove 0 = 0 by decide,
    show (2 : Fin 4).succAbove 1 = 1 by decide, show (2 : Fin 4).succAbove 2 = 3 by decide,
    show (3 : Fin 4).succAbove 0 = 0 by decide, show (3 : Fin 4).succAbove 1 = 1 by decide,
    show (3 : Fin 4).succAbove 2 = 2 by decide]
  exact ⟨by ring, trivial⟩

/-- The real exponent of the translated weight of a tetrahedron is a signed sum of charges, on
the zero set of its form. -/
theorem sum_charge_tet (g : X.Edge → ℝ) (t : X.Tet) (x : Fin 4 → ℝ) (hx : x 0 - x 1 + x 2 = 0) :
    ∑ i : Fin 4, (-1) ^ (i : ℕ) * x i * sideCharge g (t, i) =
      (tetValue g t 0 2 - tetValue g t 0 1) * (x 3 - x 2) +
        (tetValue g t 0 3 + tetValue g t 1 2 - tetValue g t 0 2 - tetValue g t 1 3) * x 0 := by
  have e : x 1 = x 0 + x 2 := by linarith
  simp only [Fin.sum_univ_four, sideCharge, sideValue_eq,
    show (0 : Fin 4).succAbove 0 = 1 by decide, show (0 : Fin 4).succAbove 1 = 2 by decide,
    show (0 : Fin 4).succAbove 2 = 3 by decide, show (1 : Fin 4).succAbove 0 = 0 by decide,
    show (1 : Fin 4).succAbove 1 = 2 by decide, show (1 : Fin 4).succAbove 2 = 3 by decide,
    show (2 : Fin 4).succAbove 0 = 0 by decide, show (2 : Fin 4).succAbove 1 = 1 by decide,
    show (2 : Fin 4).succAbove 2 = 3 by decide, show (3 : Fin 4).succAbove 0 = 0 by decide,
    show (3 : Fin 4).succAbove 1 = 1 by decide, show (3 : Fin 4).succAbove 2 = 2 by decide,
    Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl]
  rw [e]
  ring

/-- The signed sum of the charges times face variables over all sides vanishes. -/
theorem sum_sideCharge_eq_zero {g : X.Edge → ℝ} (hg : ∀ d, ¬ X.IsInternalEdge d → g d = 0)
    (x : X.Face → ℝ) :
    ∑ t : X.Tet, ((X.sign t : ℤ) : ℝ) *
      ∑ i : Fin 4, (-1) ^ (i : ℕ) * x (X.face t i) * sideCharge g (t, i) = 0 := by
  set F : X.Tet × Fin 4 → ℝ := fun s =>
    ((X.sideSign s : ℤ) : ℝ) * x (X.face s.1 s.2) * sideCharge g s with hF
  have hsum : ∑ t : X.Tet, ((X.sign t : ℤ) : ℝ) *
      ∑ i : Fin 4, (-1) ^ (i : ℕ) * x (X.face t i) * sideCharge g (t, i) = ∑ s, F s := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun t _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [hF, sideSign]
    push_cast
    ring
  have hneg : ∀ s, F (X.partner s) = -F s := fun s => by
    rcases eq_or_ne (X.partner s) s with h | h
    · simp only [hF, h, sideCharge, sideValue_eq_zero hg h (show (0 : Fin 3) ≠ 1 by decide),
        sideValue_eq_zero hg h (show (0 : Fin 3) ≠ 2 by decide), sub_zero, mul_zero, neg_zero]
    · have hface : X.face (X.partner s).1 (X.partner s).2 = X.face s.1 s.2 :=
        (Quot.sound (r := fun u u' => X.partner u = u') (a := s) rfl).symm
      have hsign : X.sideSign (X.partner s) = -X.sideSign s := X.sign_partner s h
      simp only [hF, hface, hsign, sideCharge, sideValue_partner g s (show (0 : Fin 3) ≠ 1 by decide),
        sideValue_partner g s (show (0 : Fin 3) ≠ 2 by decide)]
      push_cast
      ring
  rw [hsum]
  have h := (Equiv.sum_comp X.partner_involutive.toPerm F).symm
  simp only [Function.Involutive.coe_toPerm, hneg, sum_neg_distrib] at h
  linarith

end OrderedTriangulation

end QuantumTeichmuller

end
