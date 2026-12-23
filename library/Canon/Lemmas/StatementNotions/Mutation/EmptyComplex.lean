/-
Complexes of shifted empty smoothings with constant entries.
-/
import Canon.BarNatan.ElementaryCobordism
import Canon.Khovanov.Mutation
import Canon.Lemmas.StatementNotions.Mutation.BasedField

/-!
# Constant complexes of empty smoothings

A based graded complex over `𝔽₂` with the trivial grading gives a complex in the formal direct
sums of shifted empty smoothings of Wehrli's category: one summand for each generator, shifted by
its degree, and the entries of the matrix times the identity.  Homotopy equivalent based
complexes give homotopy equivalent complexes.

## Main results

* `KhovanovB.Wehrli.emptyComplex`: the complex of a based complex.
* `KhovanovB.Wehrli.nonempty_homotopyEquiv_emptyComplex`: invariance under homotopy equivalence.
-/

open CategoryTheory BarNatan GradedModule GradedMatrix

noncomputable section

namespace KhovanovB.Wehrli

variable {G G' G'' : Type} [Fintype G] [Fintype G'] [Fintype G'']
  {gr : G → ℤ × ℤ} {gr' : G' → ℤ × ℤ} {gr'' : G'' → ℤ × ℤ}

/-- The empty smoothing once for each generator of height `i`, shifted by its degree. -/
def emptyObj (gr : G → ℤ × ℤ) (i : ℤ) : Mat_ (ShiftedEll 0) :=
  ⟨{x : G // (gr x).1 = i}, fun x => ⟨Smoothing.circles 0, (gr x.1).2⟩⟩

/-- The block of a homogeneous matrix from height `i` to height `j`, as multiples of the
identity. -/
def emptyBlock {k : ℤ} {P : Matrix G G' (ZMod 2)}
    (hP : IsHomogeneous (trivialGrading (ZMod 2)) gr gr' k P) (i j : ℤ) :
    emptyObj gr i ⟶ emptyObj gr' j :=
  fun x y => ⟨P x.1 y.1 • 𝟙 (CobEll.of (Smoothing.circles 0)), by
    by_cases h : P x.1 y.1 = 0
    · rw [h, zero_smul]
      exact zero_mem _
    · rw [show ((emptyObj gr i).X x).shift - ((emptyObj gr' j).X y).shift = 0 from ?_]
      · exact Submodule.smul_mem _ _ (CobEll.id_mem_homogeneous _)
      · change (gr x.1).2 - (gr' y.1).2 = 0
        rw [isHomogeneous_trivialGrading_iff.1 hP _ _ h, sub_self]⟩

/-- The underlying morphism of a sum. -/
theorem ShiftedEll.val_sum {k : ℕ} {X Y : ShiftedEll k} {ι : Type*} (s : Finset ι)
    (f : ι → (X ⟶ Y)) : (∑ i ∈ s, f i).1 = ∑ i ∈ s, (f i).1 :=
  (ShiftedEll.forget k).map_sum f s

/-- Multiples of the identity of the empty smoothing multiply. -/
theorem sum_smul_id_comp {ι : Type*} [Fintype ι] (a b : ι → ZMod 2) :
    ∑ y, (a y • 𝟙 (CobEll.of (Smoothing.circles 0))) ≫
        (b y • 𝟙 (CobEll.of (Smoothing.circles 0))) =
      (∑ y, a y * b y) • 𝟙 (CobEll.of (Smoothing.circles 0)) := by
  simp only [Finset.sum_smul, Linear.smul_comp, Category.id_comp, smul_smul]

/-- The blocks of a product are the composites of the blocks. -/
theorem emptyBlock_comp {k l m : ℤ} {P : Matrix G G' (ZMod 2)} {Q : Matrix G' G'' (ZMod 2)}
    (hP : IsHomogeneous (trivialGrading (ZMod 2)) gr gr' k P)
    (hQ : IsHomogeneous (trivialGrading (ZMod 2)) gr' gr'' l Q)
    (hPQ : IsHomogeneous (trivialGrading (ZMod 2)) gr gr'' m (P * Q)) {i j n : ℤ}
    (hij : i + k = j) : emptyBlock hP i j ≫ emptyBlock hQ j n = emptyBlock hPQ i n := by
  funext x z
  refine Subtype.ext ((ShiftedEll.val_sum _ _).trans ?_)
  have hsum : ∑ y : {y : G' // (gr' y).1 = j}, P x.1 y.1 * Q y.1 z.1 = (P * Q) x.1 z.1 :=
    (Cancellation.sum_subtype_of_zero (fun y => (gr' y).1 = j)
      (fun y => P x.1 y * Q y z.1) fun y hy => by
        by_cases h0 : P x.1 y = 0
        · rw [h0, zero_mul]
        · exact absurd (((hP x.1 y).2 h0).trans (by rw [x.2, hij])) hy).trans Matrix.mul_apply.symm
  exact (sum_smul_id_comp (ι := {y : G' // (gr' y).1 = j})
    (fun y => P x.1 y.1) fun y => Q y.1 z.1).trans
      (congrArg (fun a : ZMod 2 => a • 𝟙 (CobEll.of (Smoothing.circles 0))) hsum)

omit [Fintype G] [Fintype G'] in
/-- Equal matrices have equal blocks. -/
theorem emptyBlock_congr [Fintype G] [Fintype G'] {k l : ℤ} {P Q : Matrix G G' (ZMod 2)}
    (hP : IsHomogeneous (trivialGrading (ZMod 2)) gr gr' k P)
    (hQ : IsHomogeneous (trivialGrading (ZMod 2)) gr gr' l Q) (h : P = Q) (i j : ℤ) :
    emptyBlock hP i j = emptyBlock hQ i j := by
  subst h
  rfl

/-- A block off the height of its matrix is zero. -/
theorem emptyBlock_eq_zero {k : ℤ} {P : Matrix G G' (ZMod 2)}
    (hP : IsHomogeneous (trivialGrading (ZMod 2)) gr gr' k P) {i j : ℤ} (hij : i + k ≠ j) :
    emptyBlock hP i j = 0 := by
  funext x y
  refine Subtype.ext ?_
  change P x.1 y.1 • 𝟙 _ = 0
  rw [show P x.1 y.1 = 0 from by_contra fun h0 => hij (by rw [← y.2, (hP x.1 y.1).2 h0, x.2]),
    zero_smul]
  rfl

/-- The blocks of the zero matrix are zero. -/
theorem emptyBlock_zero {k : ℤ} {P : Matrix G G' (ZMod 2)}
    (hP : IsHomogeneous (trivialGrading (ZMod 2)) gr gr' k P) (h : P = 0) (i j : ℤ) :
    emptyBlock hP i j = 0 := by
  subst h
  funext x y
  exact Subtype.ext (zero_smul _ _)

/-- The blocks of a sum are the sums of the blocks. -/
theorem emptyBlock_add {k l m : ℤ} {P Q : Matrix G G' (ZMod 2)}
    (hP : IsHomogeneous (trivialGrading (ZMod 2)) gr gr' k P)
    (hQ : IsHomogeneous (trivialGrading (ZMod 2)) gr gr' l Q)
    (hPQ : IsHomogeneous (trivialGrading (ZMod 2)) gr gr' m (P + Q)) (i j : ℤ) :
    emptyBlock hPQ i j = emptyBlock hP i j + emptyBlock hQ i j := by
  funext x y
  exact Subtype.ext (add_smul _ _ _)

/-- The diagonal blocks of the identity matrix are identities. -/
theorem emptyBlock_one [DecidableEq G] {k : ℤ}
    (h : IsHomogeneous (trivialGrading (ZMod 2)) gr gr k (1 : Matrix G G (ZMod 2))) (i : ℤ) :
    emptyBlock h i i = 𝟙 _ := by
  classical
  funext x y
  by_cases hxy : x = y
  · subst hxy
    rw [Mat_.id_apply_self]
    refine Subtype.ext ?_
    change (1 : Matrix G G (ZMod 2)) x.1 x.1 • 𝟙 _ = 𝟙 _
    rw [Matrix.one_apply_eq, one_smul]
  · rw [Mat_.id_apply_of_ne _ _ _ hxy]
    refine Subtype.ext ?_
    change (1 : Matrix G G (ZMod 2)) x.1 y.1 • 𝟙 _ = 0
    rw [Matrix.one_apply_ne fun h => hxy (Subtype.ext h), zero_smul]
    rfl

/-- The complex of shifted empty smoothings of a based graded complex. -/
def emptyComplex (gr : G → ℤ × ℤ) (M : Matrix G G (ZMod 2))
    (hM : IsHomogeneous (trivialGrading (ZMod 2)) gr gr 1 M) (hsq : M * M = 0) :
    CochainComplex (Mat_ (ShiftedEll 0)) ℤ where
  X := emptyObj gr
  d := emptyBlock hM
  shape i j hij := emptyBlock_eq_zero hM hij
  d_comp_d' i j n hij _ := by
    rw [emptyBlock_comp hM hM (hM.mul hM rfl) hij]
    exact emptyBlock_zero _ hsq i n

variable {M : Matrix G G (ZMod 2)} {hM : IsHomogeneous (trivialGrading (ZMod 2)) gr gr 1 M}
  {hsq : M * M = 0} {M' : Matrix G' G' (ZMod 2)}
  {hM' : IsHomogeneous (trivialGrading (ZMod 2)) gr' gr' 1 M'} {hsq' : M' * M' = 0}

/-- The chain map of a homogeneous matrix that commutes with the differentials. -/
def emptyMap {P : Matrix G G' (ZMod 2)}
    (hP : IsHomogeneous (trivialGrading (ZMod 2)) gr gr' 0 P) (h : M * P = P * M') :
    emptyComplex gr M hM hsq ⟶ emptyComplex gr' M' hM' hsq' where
  f i := emptyBlock hP i i
  comm' i j hij := by
    change emptyBlock hP i i ≫ emptyBlock hM' i j = emptyBlock hM i j ≫ emptyBlock hP j j
    rw [emptyBlock_comp hP hM' (hP.mul hM' (zero_add 1)) (add_zero i),
      emptyBlock_comp hM hP (hM.mul hP (add_zero 1)) hij]
    exact emptyBlock_congr _ _ h.symm i j

/-- The homotopy of a matrix of height `-1`. -/
def emptyHomotopy [DecidableEq G] {P : Matrix G G' (ZMod 2)} {Q : Matrix G' G (ZMod 2)}
    (hP : IsHomogeneous (trivialGrading (ZMod 2)) gr gr' 0 P) (hPc : M * P = P * M')
    (hQ : IsHomogeneous (trivialGrading (ZMod 2)) gr' gr 0 Q) (hQc : M' * Q = Q * M)
    {H : Matrix G G (ZMod 2)} (hH : IsHomogeneous (trivialGrading (ZMod 2)) gr gr (-1) H)
    (h : P * Q = 1 + (M * H + H * M)) :
    Homotopy (emptyMap (hM := hM) (hsq := hsq) (hM' := hM') (hsq' := hsq') hP hPc ≫
      emptyMap hQ hQc) (𝟙 (emptyComplex gr M hM hsq)) where
  hom i j := emptyBlock hH i j
  zero i j hij := emptyBlock_eq_zero hH fun h0 => hij (show j + 1 = i by omega)
  comm i := by
    erw [dNext_eq _ (show (ComplexShape.up ℤ).Rel i (i + 1) from rfl),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (i - 1) i from sub_add_cancel i 1)]
    change emptyBlock hP i i ≫ emptyBlock hQ i i =
      emptyBlock hM i (i + 1) ≫ emptyBlock hH (i + 1) i +
      emptyBlock hH i (i - 1) ≫ emptyBlock hM (i - 1) i + 𝟙 (emptyObj gr i)
    have hMH : IsHomogeneous (trivialGrading (ZMod 2)) gr gr 0 (M * H) :=
      hM.mul hH (add_neg_cancel 1)
    have hHM : IsHomogeneous (trivialGrading (ZMod 2)) gr gr 0 (H * M) :=
      hH.mul hM (neg_add_cancel 1)
    rw [emptyBlock_comp hP hQ (hP.mul hQ (add_zero 0)) (add_zero i),
      emptyBlock_comp hM hH hMH rfl, emptyBlock_comp hH hM hHM (sub_eq_add_neg i 1).symm,
      ← emptyBlock_one isHomogeneous_one i, ← emptyBlock_add hMH hHM (hMH.add hHM),
      ← emptyBlock_add (hMH.add hHM) isHomogeneous_one ((hMH.add hHM).add isHomogeneous_one)]
    exact emptyBlock_congr _ _ (h.trans (add_comm _ _)) i i

/-- Homotopy equivalent based complexes give homotopy equivalent complexes of empty
smoothings. -/
theorem nonempty_homotopyEquiv_emptyComplex [DecidableEq G] [DecidableEq G']
    (h : IsHomotopyEquivalent (trivialGrading (ZMod 2)) gr M gr' M') :
    Nonempty (HomotopyEquiv (emptyComplex gr M hM hsq) (emptyComplex gr' M' hM' hsq')) := by
  obtain ⟨P, Q, H, H', hP, hQ, hH, hH', h1, h2, h3, h4⟩ := h
  exact ⟨⟨emptyMap hP h1, emptyMap hQ h2, emptyHomotopy hP h1 hQ h2 hH h3,
    emptyHomotopy hQ h2 hP h1 hH' h4⟩⟩

end KhovanovB.Wehrli
