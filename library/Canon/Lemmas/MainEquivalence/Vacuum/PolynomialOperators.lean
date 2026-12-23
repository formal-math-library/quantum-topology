import Canon.Lemmas.MainEquivalence.Frame.WeightedOperators
import Canon.Lemmas.MainEquivalence.Koszul.LowAcyclic
import Canon.Lemmas.MainEquivalence.Koszul.PolynomialAcyclic
import Canon.Lemmas.MainEquivalence.Koszul.ShiftedVariables

/-!
# Operators of weighted coordinates on polynomials

Let some of the coordinates `x_i` of weight at most zero be chosen. On the polynomials over a module
in as many variables `t_l` act the operators `x_i + ∂/∂t_l` and `∂_i + t_l`, which commute.
-/

noncomputable section

namespace MvPolynomialModule

variable {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M] {n d : ℕ} (ι : Fin d ↪ Fin n)

variable (A M) in
/-- The derivative with respect to the variable that belongs to an index. -/
def indexDer (i : Fin n) : Module.End A (MvPolynomialModule (Fin d) M) :=
  ∑ l, if ι l = i then der A M l else 0

theorem indexDer_apply (l : Fin d) : indexDer A M ι (ι l) = der A M l := by
  simp [indexDer, ι.injective.eq_iff]

variable {ι} in
theorem indexDer_eq_zero {i : Fin n} (h : ∀ l, ι l ≠ i) : indexDer A M ι i = 0 := by
  simp [indexDer, h]

theorem commute_coeffs_indexDer (f : Module.End A M) (i : Fin n) :
    Commute (coeffs f) (indexDer A M ι i) :=
  Commute.sum_right _ _ _ fun l _ => by
    split_ifs
    exacts [commute_coeffs_der f l, Commute.zero_right _]

theorem commute_indexDer (i j : Fin n) : Commute (indexDer A M ι i) (indexDer A M ι j) :=
  Commute.sum_left _ _ _ fun l _ => Commute.sum_right _ _ _ fun l' _ => by
    split_ifs
    exacts [commute_der l l', Commute.zero_right _, Commute.zero_left _, Commute.zero_left _]

theorem indexDer_mul_var (i : Fin n) (l : Fin d) :
    indexDer A M ι i * var A M l = var A M l * indexDer A M ι i + if ι l = i then 1 else 0 := by
  by_cases h : ∃ l', ι l' = i
  · obtain ⟨l', rfl⟩ := h
    simp only [indexDer_apply, der_mul_var, ι.injective.eq_iff, eq_comm (a := l)]
  · rw [not_exists] at h
    rw [indexDer_eq_zero h, if_neg (h l), zero_mul, mul_zero, add_zero]

end MvPolynomialModule

namespace DifferentialFrame.WeightedCoordinates

open MvPolynomialModule

variable {A R D : Type*} [CommRing A] [CommRing R] [Ring D] [Algebra A R] [Algebra A D] {n d : ℕ}
  {Φ : DifferentialFrame R D n} (W : Φ.WeightedCoordinates A) (ι : Fin d ↪ Fin n)
  (M : Type*) [AddCommGroup M] [Module A M] [Module D M] [IsScalarTower A D M]

/-- The operators of the coordinates on polynomials. -/
def polyOperator (i : Fin n) : Module.End A (MvPolynomialModule (Fin d) M) :=
  coeffs (W.toEnd M i) + indexDer A M ι i

variable (A Φ) in
/-- The sums of variables and derivations on polynomials. -/
abbrev shiftedOp : Fin d → Module.End A (MvPolynomialModule (Fin d) M) :=
  shiftedVar fun l => Algebra.lsmul A A M (Φ.op (ι l))

variable {W} in
theorem op_mul_operator {i : Fin n} (hi : W.weight i ≤ 0) (j : Fin n) :
    Φ.op i * W.operator j = W.operator j * Φ.op i + if i = j then 1 else 0 := by
  have h := W.operator_mul_partner j i
  rw [W.partner_of_nonpos hi.not_gt, mul_neg, neg_mul, if_congr eq_comm rfl rfl] at h
  rw [← neg_add_eq_iff_eq_add, add_comm, ← sub_eq_add_neg, sub_eq_iff_eq_add', add_comm,
    ← sub_eq_iff_eq_add, sub_eq_add_neg, h]
  abel

theorem commute_polyOperator (i j : Fin n) :
    Commute (W.polyOperator ι M i) (W.polyOperator ι M j) :=
  ((W.commute_toEnd M i j).map coeffs |>.add_right (commute_coeffs_indexDer ι _ j)).add_left
    ((commute_coeffs_indexDer ι _ i).symm.add_right (commute_indexDer ι i j))

omit [Algebra A R] in
variable (A Φ) in
theorem commute_shiftedOp (l l' : Fin d) :
    Commute (shiftedOp A Φ ι M l) (shiftedOp A Φ ι M l') :=
  ((commute_var l l').add_right (commute_coeffs_var _ l).symm).add_left
    ((commute_coeffs_var _ l').add_right
      (((Φ.op_commute _ _).map (Algebra.lsmul A A M)).map coeffs))

variable {W ι} in
theorem commute_shiftedOp_polyOperator (hι : ∀ l, W.weight (ι l) ≤ 0) (l : Fin d) (i : Fin n) :
    Commute (shiftedOp A Φ ι M l) (W.polyOperator ι M i) := by
  have h := congrArg (coeffs (ι := Fin d))
    (congrArg (Algebra.lsmul A A M) (op_mul_operator (hι l) i))
  have h' := indexDer_mul_var (A := A) (M := M) ι i l
  have e : coeffs (ι := Fin d) (Algebra.lsmul A A M (if ι l = i then 1 else 0 : D)) =
      if ι l = i then 1 else 0 := by split_ifs <;> simp
  rw [map_mul, map_add, map_mul, map_mul, map_add, map_mul, e] at h
  simp only [Commute, SemiconjBy, shiftedOp, shiftedVar, polyOperator, mul_add, add_mul, h, h',
    (commute_coeffs_indexDer ι (Algebra.lsmul A A M (Φ.op (ι l))) i).eq,
    (commute_coeffs_var (W.toEnd M i) l).eq]
  abel

/-- The sums `∂_i + t_l` and the operators of the coordinates. -/
def cleanOperator : Fin (d + n) → Module.End A (MvPolynomialModule (Fin d) M) :=
  Fin.append (shiftedOp A Φ ι M) (W.polyOperator ι M)

variable {W ι} in
theorem commute_cleanOperator (hι : ∀ l, W.weight (ι l) ≤ 0) (i j : Fin (d + n)) :
    Commute (W.cleanOperator ι M i) (W.cleanOperator ι M j) := by
  induction i using Fin.addCases with
  | left i =>
    induction j using Fin.addCases with
    | left j => simpa [cleanOperator] using commute_shiftedOp A Φ ι M i j
    | right j => simpa [cleanOperator] using commute_shiftedOp_polyOperator M hι i j
  | right i =>
    induction j using Fin.addCases with
    | left j => simpa [cleanOperator] using (commute_shiftedOp_polyOperator M hι j i).symm
    | right j => simpa [cleanOperator] using commute_polyOperator W ι M i j

section Symbols

open Koszul MvPolynomial

variable {M} {W ι} {G : Type*} [AddCommGroup G] [Module A G] [Module (MvPolynomial (Fin n) R) G]
  [IsScalarTower A (MvPolynomial (Fin n) R) G]
  {F : ℤ → Submodule A M} {p : ℤ → Module.End A G} {σ : ∀ m, F m →ₗ[A] G}

theorem isSymbolOf_shiftedOp (h : IsGraded F p σ) (hι : ∀ l, W.weight (ι l) ≤ 0)
    (hop : ∀ i, IsSymbolOf F p σ (W.weight i - 1) (Algebra.lsmul A A M (Φ.op i))
      (Algebra.lsmul A A G (X i : MvPolynomial (Fin n) R))) (l : Fin d) :
    IsSymbolOf (polyLevel F fun l => W.drop (ι l)) (polyProj p fun l => W.drop (ι l))
      (polySymbol σ fun l => W.drop (ι l)) (W.weight (ι l) - 1) (shiftedOp A Φ ι M l)
        (coeffs (Algebra.lsmul A A G (X (ι l) : MvPolynomial (Fin n) R))) := by
  rw [shiftedOp, shiftedVar, add_comm]
  refine (isSymbolOf_coeffs (hop (ι l))).add_of_mem h.polynomial fun m x hx => ?_
  convert var_mem_polyLevel l hx using 2
  rw [W.drop_of_nonpos (hι l).not_gt]
  ring

theorem isSymbolOf_polyOperator (hop : ∀ i, IsSymbolOf F p σ (W.drop i) (W.toEnd M i)
      (Algebra.lsmul A A G (W.symbol i))) (i : Fin n) :
    IsSymbolOf (polyLevel F fun l => W.drop (ι l)) (polyProj p fun l => W.drop (ι l))
      (polySymbol σ fun l => W.drop (ι l)) (W.drop i) (W.polyOperator ι M i)
        (coeffs (Algebra.lsmul A A G (W.symbol i)) + indexDer A G ι i) := by
  refine (isSymbolOf_coeffs (hop i)).add ?_
  by_cases hi : ∃ l, ι l = i
  · obtain ⟨l, rfl⟩ := hi
    rw [indexDer_apply, indexDer_apply]
    exact isSymbolOf_der l
  · rw [not_exists] at hi
    rw [indexDer_eq_zero hi, indexDer_eq_zero hi]
    exact .zero

theorem isLowAcyclic_polyOperator (hop : ∀ i, IsSymbolOf F p σ (W.drop i) (W.toEnd M i)
      (Algebra.lsmul A A G (W.symbol i)))
    (h : IsLowAcyclic F (fun i => W.drop i) (W.toEnd M)) :
    IsLowAcyclic (polyLevel F fun l => W.drop (ι l)) (fun i => W.drop i) (W.polyOperator ι M) := by
  refine h.polynomial (fun m i => (hop i).apply_mem m) (fun m i x hx => ?_)
    (fun i k x hx β hβ => ?_) (commute_polyOperator W ι M)
  · by_cases hi : ∃ l, ι l = i
    · obtain ⟨l, rfl⟩ := hi
      rw [indexDer_apply]
      exact (isSymbolOf_der (p := p) (σ := σ) (w := fun l => W.drop (ι l)) l).apply_mem m x hx
    · rw [indexDer_eq_zero (not_exists.1 hi)]
      exact zero_mem _
  · by_cases hi : ∃ l, ι l = i
    · obtain ⟨l, rfl⟩ := hi
      rw [indexDer_apply, der_apply, hx, smul_zero]
      rw [map_add, Finsupp.degree_single]
      omega
    · rw [indexDer_eq_zero (not_exists.1 hi)]
      rfl

end Symbols

end DifferentialFrame.WeightedCoordinates

end
