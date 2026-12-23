import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.AntiparallelBigon.Generators
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.CubeMorphism
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.RootExclusion
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.VariableExclusion
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.WideEdgePolynomial

/-!
# The models of the resolutions of an antiparallel bigon

In each resolution `u` is excluded by a row whose second entry is `± (u - p)`, and then a row
whose first entry is, up to a scalar, a monic polynomial in `v`: `vⁿ` for two pairs of arcs and of
degree `n - 1` in the three other resolutions. Two rows are left, over the algebra of the root.
-/

noncomputable section

open CategoryTheory MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky

namespace MatrixFactorization

variable {σ : Type} {n : ℕ} {w : MvPolynomial σ ℚ}

/-- A map of factorizations bijective on the modules is a homotopy equivalence. -/
theorem isHomotopyEquiv_of_bijective {M N : MatrixFactorization n w} (f : M ⟶ N)
    (hf : Function.Bijective f.1) : IsHomotopyEquiv f := by
  let e := LinearEquiv.ofBijective f.1 hf
  have h₁ : ∀ x, e.symm (f.1 x) = x := e.symm_apply_apply
  have h₂ : ∀ y, f.1 (e.symm y) = y := e.apply_symm_apply
  obtain ⟨g, -, hg₁, hg₂⟩ := exists_homotopy_inverse_of_linear f e.symm.toLinearMap
    (LinearMap.ext fun y => hf.1 (by
      have h := LinearMap.congr_fun f.2.2 (e.symm y)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h ⊢
      rw [← h, h₂, h₂])) 0 (fun x => by simp [h₁]) 0 (fun y => by simp [h₂])
  exact ⟨g, hg₁, hg₂⟩

end MatrixFactorization

open MatrixFactorization

namespace AntiparallelBigon

/-- `u` is the variable excluded first, `v` the one that is left. -/
def elimSide : Option PUnit ≃ Fin 2 where
  toFun o := o.elim 0 fun _ => 1
  invFun i := if i = 0 then none else some PUnit.unit
  left_inv := by rintro (_ | ⟨⟩) <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

/-- A non-zero rational multiple of a homogeneous first entry keeps its degree. -/
lemma hasUnivariateDegree_of_scaled {u : OneMarkRing (Fin 4)}
    {M : Polynomial (MvPolynomial (Fin 4) ℚ)} {c : ℚ} {D : ℤ} (hu : HasTotalDegree u D)
    (hM : Polynomial.C (C c) * uniqueAlgEquiv (MvPolynomial (Fin 4) ℚ) PUnit u = M) :
    HasUnivariateDegree M D := by
  have h := hasTotalDegree_iff_toUnivariate.1 hu
  intro i
  rw [← hM, Polynomial.coeff_C_mul]
  refine ((show HasDegree (C c : MvPolynomial (Fin 4) ℚ) 0 from fun m hm => ?_).mul (h i)).congr
    (by ring)
  classical
  rw [coeff_C] at hm
  split at hm
  · next hm' => simp [← hm']
  · exact absurd rfl hm

/-- A non-zero rational multiple is associated. -/
lemma associated_of_scaled {u M : Polynomial (MvPolynomial (Fin 4) ℚ)} {c : ℚ} (hc : c ≠ 0)
    (hM : Polynomial.C (C c) * u = M) : Associated u M := by
  subst hM
  exact (associated_unit_mul_left u _ (Polynomial.isUnit_C.2
    ((isUnit_iff_ne_zero.2 hc).map C))).symm

variable (ρ : Bool) (n : ℕ)

/-- The two exclusions in a resolution: the rows, the value `p` for `u` and the polynomial for
`v`, a multiple of the first entry of the second row. -/
structure Elimination (s : Finset (Fin 2)) where
  /-- The row that excludes `u`. -/
  firstRow : Fin (3 + 1)
  /-- The row that excludes `v`, among those left. -/
  lastRow : Fin (2 + 1)
  /-- The value of `u`. -/
  value : OneMarkRing (Fin 4)
  /-- The polynomial in `v`. -/
  modulus : Polynomial (MvPolynomial (Fin 4) ℚ)
  /-- The factor that makes the first entry monic. -/
  scale : ℚ
  monic : modulus.Monic
  value_degree : HasTotalDegree value 2
  second_firstRow : second ρ s firstRow = exclusionForm elimSide value ∨
    second ρ s firstRow = -exclusionForm elimSide value
  rowDegree_firstRow : rowDegree n s firstRow = 1 - (n : ℤ)
  scale_ne_zero : scale ≠ 0
  natDegree_modulus :
    2 * (modulus.natDegree : ℤ) = n + 1 - rowDegree n s (firstRow.succAbove lastRow)
  scaled : Polynomial.C (C scale) * uniqueAlgEquiv (MvPolynomial (Fin 4) ℚ) PUnit
    (rowRest (substitution elimSide value) firstRow (first ρ n s) lastRow) = modulus

namespace Elimination

variable {ρ n} {s : Finset (Fin 2)} (E : Elimination ρ n s)

lemma first_lastRow : Associated (uniqueAlgEquiv (MvPolynomial (Fin 4) ℚ) PUnit
    (rowRest (substitution elimSide E.value) E.firstRow (first ρ n s) E.lastRow)) E.modulus :=
  associated_of_scaled E.scale_ne_zero E.scaled

lemma modulus_degree : HasUnivariateDegree E.modulus (2 * E.modulus.natDegree) := by
  rw [E.natDegree_modulus]
  exact hasUnivariateDegree_of_scaled
    (hasTotalDegree_substitution E.value_degree (hasTotalDegree_rows ρ n s _).1) E.scaled

/-- The factorization left after both exclusions. -/
def model : MatrixFactorization n (boundaryPotential n (inward ρ)) :=
  rootExcluded (hM := E.monic) (offset := offset n s)
    (shift := fun i => rowDegree n s ((E.firstRow).succAbove i)) E.modulus_degree E.first_lastRow
    (sum_rowRest E.second_firstRow (sum_first_mul_second ρ n s))
    (fun _ => hasTotalDegree_substitution E.value_degree (hasTotalDegree_rows ρ n s _).1)
    fun _ => hasTotalDegree_substitution E.value_degree (hasTotalDegree_rows ρ n s _).2

/-- The projection onto the model. -/
def hom : state ρ n s ⟶ E.model :=
  exclusionHom (r := E.firstRow) (offset := offset n s) E.second_firstRow E.value_degree
      (sum_first_mul_second ρ n s) (fun r => (hasTotalDegree_rows ρ n s r).1)
      (fun r => (hasTotalDegree_rows ρ n s r).2) ≫
    rootExclusionHom E.modulus_degree E.first_lastRow _ _ _

/-- The projection is a homotopy equivalence. -/
theorem isHomotopyEquiv_hom : IsHomotopyEquiv E.hom := by
  refine IsHomotopyEquiv.comp ⟨exclusionInv E.second_firstRow E.value_degree E.rowDegree_firstRow
    (sum_first_mul_second ρ n s) _ _, homotopic_exclusionHom_comp_exclusionInv _ _ _ _ _ _, ?_⟩ ?_
  · exact Eq.mpr (congrArg (homotopic n _ · (𝟙 _))
      (exclusionInv_comp_exclusionHom _ _ _ _ _ _)) ((homotopic_equivalence n _ _ _).refl _)
  · obtain ⟨g, h₁, h₂⟩ := exists_rootExclusion_inverse (hM := E.monic) (offset := offset n s)
      (shift := fun i => rowDegree n s ((E.firstRow).succAbove i)) E.modulus_degree E.first_lastRow
      (sum_rowRest E.second_firstRow (sum_first_mul_second ρ n s))
      (fun _ => hasTotalDegree_substitution E.value_degree (hasTotalDegree_rows ρ n s _).1)
      fun _ => hasTotalDegree_substitution E.value_degree (hasTotalDegree_rows ρ n s _).2
    exact ⟨g, h₁, h₂⟩

/-- The substitution of `p` for `u` and of the root for `v`. -/
def evaluation : Ring →ₐ[MvPolynomial (Fin 4) ℚ] AdjoinRoot E.modulus :=
  (rootMap PUnit E.modulus).comp (substitution elimSide E.value)

lemma evaluation_side_one : E.evaluation (side 1) = AdjoinRoot.root E.modulus := by
  show rootMap PUnit E.modulus (substitution elimSide E.value (X (elimSide (some PUnit.unit)))) = _
  rw [substitution_X_some, rootMap, aeval_X]

lemma evaluation_side_zero : E.evaluation (side 0) = rootMap PUnit E.modulus E.value := by
  show rootMap PUnit E.modulus (substitution elimSide E.value (X (elimSide none))) = _
  rw [substitution_X_none]

lemma evaluation_endVariable (i : Fin 4) : E.evaluation (endVariable ρ i) =
    algebraMap (MvPolynomial (Fin 4) ℚ) (AdjoinRoot E.modulus) (X (ends ρ i)) :=
  E.evaluation.commutes _

/-- The set of all rows that a set of rows of the model reads. -/
def readSet (T : Finset (Fin 2)) : Finset (Fin (2 * 2 + 0)) :=
  withRow E.firstRow (insert E.lastRow (withRow E.lastRow T))

/-- The value of the projection at a set of rows of the model. -/
lemma hom_apply (f : Finset (Fin (2 * 2 + 0)) → Ring) (T : Finset (Fin 2)) :
    (E.hom.1 f : Finset (Fin 2) → AdjoinRoot E.modulus) T =
      leadingSign (withRow E.lastRow T) E.lastRow * E.evaluation (f (E.readSet T)) := by
  show rootProjection PUnit E.modulus E.lastRow
    (rowProjection (substitution elimSide E.value) E.firstRow f) T = _
  rw [rootProjection_apply]
  rfl

end Elimination

/-- The monic multiple of `u₂` of the affine sums and products at a crossing, for `n = k + 1`. -/
def wideModulus (k : ℕ) (t p₁ q₀ q₁ : MvPolynomial (Fin 4) ℚ) :
    Polynomial (MvPolynomial (Fin 4) ℚ) :=
  Polynomial.C (C (-((k : ℚ) + 2)⁻¹)) *
    powerSumDiffProd (Polynomial.C t + Polynomial.C 1 * Polynomial.X)
      (Polynomial.C 0 + Polynomial.C p₁ * Polynomial.X)
      (Polynomial.C q₀ + Polynomial.C q₁ * Polynomial.X) (k + 2)

/-- The coefficient variable of one of `a`, `d`, `b`, `c`. -/
def endCoeff (i : Fin 4) : MvPolynomial (Fin 4) ℚ := X (ends ρ i)

variable {ρ}

lemma endVariable_eq (i : Fin 4) : endVariable ρ i = C (endCoeff ρ i) := rfl

/-- The loop row at a crossing. -/
def loopRow (ρ : Bool) (c : Fin 2) : Fin (3 + 1) :=
  (PairMap.row (K := 0) c (loopSlot ρ) :)

/-- The row of the loop at the other crossing, after a loop row is gone. -/
def loopRest (ρ : Bool) : Fin (2 + 1) := if ρ then 0 else 1

/-- What is left of the two rows excluded in each resolution. -/
lemma succAbove_rows : ∀ ρ : Bool,
    (loopRow ρ 1).succAbove (loopRest ρ) = (PairMap.row (K := 0) (0 : Fin 2) (loopSlot ρ) :) ∧
      (loopRow ρ 1).succAbove 1 = (PairMap.row (K := 0) (0 : Fin 2) 1 :) ∧
      (loopRow ρ 0).succAbove 2 = (PairMap.row (K := 0) (1 : Fin 2) 1 :) ∧
      ((PairMap.row (K := 0) (0 : Fin 2) 0 :) : Fin (3 + 1)).succAbove 2 =
        (PairMap.row (K := 0) (1 : Fin 2) 1 :) := by
  decide +kernel

lemma substitution_side (p : OneMarkRing (Fin 4)) :
    substitution elimSide p (side 0) = p ∧
      substitution elimSide p (side 1) = X PUnit.unit :=
  ⟨substitution_X_none _ _, substitution_X_some _ _ PUnit.unit⟩

lemma exclusionForm_elimSide (p : OneMarkRing (Fin 4)) :
    exclusionForm elimSide p = side 0 - rename (fun _ => 1) p := rfl

lemma scaled_arcs (k : ℕ) : Polynomial.C (C ((k : ℚ) + 2)⁻¹) *
    uniqueAlgEquiv (MvPolynomial (Fin 4) ℚ) PUnit (rowRest (substitution elimSide
      (X PUnit.unit : OneMarkRing (Fin 4))) (loopRow ρ 1) (first ρ (k + 1) ∅) (loopRest ρ)) =
    Polynomial.X ^ (k + 1) := by
  obtain ⟨hv, hv'⟩ := substitution_side (X PUnit.unit : OneMarkRing (Fin 4))
  rw [rowRest, (succAbove_rows ρ).1, first_row]
  cases ρ <;> simp [loopSlot, corners, map_arcPolynomial, hv, hv', arcPolynomial_self] <;>
    rw [← mul_assoc, show ((k : Polynomial (MvPolynomial (Fin 4) ℚ)) + 1 + 1) =
        Polynomial.C (C ((k : ℚ) + 2)) by simp [map_ofNat]; ring, ← map_mul, ← map_mul,
      inv_mul_cancel₀ (by positivity), map_one, map_one, one_mul]

/-- The two exclusions where both crossings are smoothed: `u = v`, then the loop. -/
def elimArcs (k : ℕ) : Elimination ρ (k + 1) ∅ where
  firstRow := loopRow ρ 1
  lastRow := loopRest ρ
  value := X PUnit.unit
  modulus := Polynomial.X ^ (k + 1)
  scale := ((k : ℚ) + 2)⁻¹
  monic := Polynomial.monic_X_pow _
  value_degree := hasTotalDegree_X _
  second_firstRow := Or.inr <| by
    rw [loopRow, second_row, exclusionForm_elimSide]
    cases ρ <;> simp [loopSlot, corners, side]
  rowDegree_firstRow := by rw [loopRow, rowDegree_row]; simp
  scale_ne_zero := inv_ne_zero (by positivity)
  natDegree_modulus := by
    rw [(succAbove_rows ρ).1, rowDegree_row, Polynomial.natDegree_X_pow]
    simp; ring
  scaled := scaled_arcs k

lemma scaled_left (k : ℕ) : Polynomial.C (C (-((k : ℚ) + 2)⁻¹)) *
    uniqueAlgEquiv (MvPolynomial (Fin 4) ℚ) PUnit (rowRest (substitution elimSide
      (X PUnit.unit : OneMarkRing (Fin 4))) (loopRow ρ 1) (first ρ (k + 1) {0}) 1) =
    wideModulus k (endCoeff ρ 1) (endCoeff ρ 0) 0 (endCoeff ρ 1) := by
  obtain ⟨hv, hv'⟩ := substitution_side (X PUnit.unit : OneMarkRing (Fin 4))
  rw [rowRest, (succAbove_rows ρ).2.1, first_row]
  rw [wideModulus]
  congr 1
  cases ρ <;>
    simp [corners, endVariable_eq, wideEdgeSecond, map_powerSumDiffProd, hv, hv']
  congr 1; ring

/-- The two exclusions where the first crossing is wide: `u = v`, then its second row. -/
def elimLeft (k : ℕ) : Elimination ρ (k + 1) {0} where
  firstRow := loopRow ρ 1
  lastRow := 1
  value := X PUnit.unit
  modulus := wideModulus k (endCoeff ρ 1) (endCoeff ρ 0) 0 (endCoeff ρ 1)
  scale := -((k : ℚ) + 2)⁻¹
  monic := (monic_scaled_powerSumDiffProd _ _ _ _ _ k).1
  value_degree := hasTotalDegree_X _
  second_firstRow := Or.inr <| by
    rw [loopRow, second_row, exclusionForm_elimSide]
    cases ρ <;> simp [loopSlot, corners, side]
  rowDegree_firstRow := by rw [loopRow, rowDegree_row]; simp
  scale_ne_zero := neg_ne_zero.2 (inv_ne_zero (by positivity))
  natDegree_modulus := by
    rw [(succAbove_rows ρ).2.1, rowDegree_row, wideModulus,
      (monic_scaled_powerSumDiffProd _ _ _ _ _ k).2]
    simp; ring
  scaled := scaled_left k

lemma scaled_right (k : ℕ) : Polynomial.C (C (-((k : ℚ) + 2)⁻¹)) *
    uniqueAlgEquiv (MvPolynomial (Fin 4) ℚ) PUnit (rowRest (substitution elimSide
      (X PUnit.unit : OneMarkRing (Fin 4))) (loopRow ρ 0) (first ρ (k + 1) {1}) 2) =
    wideModulus k (endCoeff ρ 3) (endCoeff ρ 2) 0 (endCoeff ρ 3) := by
  obtain ⟨hv, hv'⟩ := substitution_side (X PUnit.unit : OneMarkRing (Fin 4))
  rw [rowRest, (succAbove_rows ρ).2.2.1, first_row]
  rw [wideModulus]
  congr 1
  cases ρ <;>
    simp [corners, endVariable_eq, wideEdgeSecond, map_powerSumDiffProd, hv, hv']
  congr 1; ring

/-- The two exclusions where the second crossing is wide: `u = v`, then its second row. -/
def elimRight (k : ℕ) : Elimination ρ (k + 1) {1} where
  firstRow := loopRow ρ 0
  lastRow := 2
  value := X PUnit.unit
  modulus := wideModulus k (endCoeff ρ 3) (endCoeff ρ 2) 0 (endCoeff ρ 3)
  scale := -((k : ℚ) + 2)⁻¹
  monic := (monic_scaled_powerSumDiffProd _ _ _ _ _ k).1
  value_degree := hasTotalDegree_X _
  second_firstRow := Or.inl <| by
    rw [loopRow, second_row, exclusionForm_elimSide]
    cases ρ <;> simp [loopSlot, corners, side]
  rowDegree_firstRow := by rw [loopRow, rowDegree_row]; simp
  scale_ne_zero := neg_ne_zero.2 (inv_ne_zero (by positivity))
  natDegree_modulus := by
    rw [(succAbove_rows ρ).2.2.1, rowDegree_row, wideModulus,
      (monic_scaled_powerSumDiffProd _ _ _ _ _ k).2]
    simp; ring
  scaled := scaled_right k

variable (ρ) in
/-- The value of `u` where both crossings are wide: `v + d - a`. -/
def bothValue : OneMarkRing (Fin 4) := X PUnit.unit + C (endCoeff ρ 1 - endCoeff ρ 0)

lemma scaled_both (k : ℕ) : Polynomial.C (C (-((k : ℚ) + 2)⁻¹)) *
    uniqueAlgEquiv (MvPolynomial (Fin 4) ℚ) PUnit (rowRest (substitution elimSide
      (bothValue ρ)) ((PairMap.row (K := 0) (0 : Fin 2) 0 :) : Fin (3 + 1))
        (first ρ (k + 1) Finset.univ) 2) =
    wideModulus k (endCoeff ρ 1 - endCoeff ρ 0 + endCoeff ρ 3) (endCoeff ρ 2)
      (endCoeff ρ 3 * (endCoeff ρ 1 - endCoeff ρ 0)) (endCoeff ρ 3) := by
  obtain ⟨hv, hv'⟩ := substitution_side (bothValue ρ)
  rw [rowRest, (succAbove_rows ρ).2.2.2, first_row]
  rw [wideModulus]
  congr 1
  cases ρ <;>
    simp [corners, endVariable_eq, wideEdgeSecond, map_powerSumDiffProd, hv, hv'] <;>
    simp [bothValue] <;> congr 1 <;> ring

/-- The two exclusions where both crossings are wide. -/
def elimBoth (k : ℕ) : Elimination ρ (k + 1) Finset.univ where
  firstRow := (PairMap.row (K := 0) (0 : Fin 2) 0 :)
  lastRow := 2
  value := bothValue ρ
  modulus := wideModulus k (endCoeff ρ 1 - endCoeff ρ 0 + endCoeff ρ 3) (endCoeff ρ 2)
    (endCoeff ρ 3 * (endCoeff ρ 1 - endCoeff ρ 0)) (endCoeff ρ 3)
  scale := -((k : ℚ) + 2)⁻¹
  monic := (monic_scaled_powerSumDiffProd _ _ _ _ _ k).1
  value_degree := (hasTotalDegree_X _).add (hasTotalDegree_C_of_forall
    ((HasDegree.var _).sub (HasDegree.var _)))
  second_firstRow := Or.inl <| by
    rw [second_row, exclusionForm_elimSide]
    cases ρ <;> simp [corners, side, bothValue, endVariable_eq] <;> ring
  rowDegree_firstRow := by rw [rowDegree_row]; simp
  scale_ne_zero := neg_ne_zero.2 (inv_ne_zero (by positivity))
  natDegree_modulus := by
    rw [(succAbove_rows ρ).2.2.2, rowDegree_row, wideModulus,
      (monic_scaled_powerSumDiffProd _ _ _ _ _ k).2]
    simp; ring
  scaled := scaled_both k

end AntiparallelBigon

end Canon.LinkHomology.KhovanovRozansky
