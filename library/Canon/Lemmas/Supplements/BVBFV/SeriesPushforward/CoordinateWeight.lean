/-
Gaussian weights on residual coordinates.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.Weights
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Quadratic
import Canon.Lemmas.FieldTheoryResults.BVBFV.ResidualFrame

/-!
# Gaussian weights on residual coordinates

A graded symmetric matrix on some of the residual coordinates gives a quadratic action, the
exponential of which is a weight on formal functions.  Restricted to these coordinates as lines, it is
the Gaussian weight of the matrix.

## Main results

* `Supplements.CoordinateWeight.action_mem`: the action is a formal function.
* `Supplements.CoordinateWeight.comap_weight`: the restriction of the weight to the lines.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Supplements.CoordinateWeight

open BVBFV QuantisationTheory.BVBFV FieldTheoryResults.BVBFV

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {aPart : Set N} {ι ρ : Type} {deg : ρ → ℕ} {m : ℕ}
  {c : Fin m → Bool × ι × ρ} {de : Fin m → ℤ} {A : Matrix (Fin m) (Fin m) ℝ}

open Classical in
/-- The coefficients, on all coordinates, of the form with the matrix `A` on the coordinates `c`. -/
def coefficient (c : Fin m → Bool × ι × ρ) (A : Matrix (Fin m) (Fin m) ℝ)
    (x y : Bool × ι × ρ) : ℝ :=
  ∑ r, ∑ s, if c r = x ∧ c s = y then A r s else 0

/-- The action `(i/ħ) · ½ ∑ A r s t_r t_s` of the coordinates `t_r = c r`, for a graded symmetric
matrix `A`: its value on the unit vectors of `t_r` and `t_s` is then `(i/ħ) A r s` (`action_line`).
Another matrix is not made symmetric here, and its values are those of no function. -/
def action (c : Fin m → Bool × ι × ρ) (A : Matrix (Fin m) (Fin m) ℝ) :
    List (compositeSpace n N ι ρ aPart deg).Point → StateRing
  | [⟨Sum.inl x, v⟩, ⟨Sum.inl y, w⟩] => PowerSeries.C (hbarMonomial
      (Complex.I * ((show ℝ from v) * (show ℝ from w) * coefficient c A x y : ℝ)) (-1))
  | _ => 0

theorem coefficient_line (hc : Function.Injective c) (r s : Fin m) :
    coefficient c A (c r) (c s) = A r s := by
  simp [coefficient, hc.eq_iff, ite_and]

/-- The coefficients are graded symmetric of degree zero. -/
theorem coefficient_spec (hc : Function.Injective c) (hde : ∀ r, coordinateDegree deg (c r) = de r)
    (hA : ∀ r s, A r s = koszulSign ℝ (de r) (de s) * A s r ∧ (de r + de s ≠ 0 → A r s = 0))
    (x y : Bool × ι × ρ) :
    coefficient c A x y = koszulSign ℝ (coordinateDegree deg x) (coordinateDegree deg y) *
        coefficient c A y x ∧
      (coordinateDegree deg x + coordinateDegree deg y ≠ 0 → coefficient c A x y = 0) := by
  by_cases h : ∃ r s, c r = x ∧ c s = y
  · obtain ⟨r, s, rfl, rfl⟩ := h
    simpa only [coefficient_line hc, hde] using hA r s
  · have h0 : coefficient c A x y = 0 := Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ =>
      if_neg fun hh => h ⟨r, s, hh⟩
    have h1 : coefficient c A y x = 0 := Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ =>
      if_neg fun hh => h ⟨s, r, hh.symm⟩
    rw [h0, h1, mul_zero]
    exact ⟨rfl, fun _ => rfl⟩

theorem action_eq_zero (l : List (compositeSpace n N ι ρ aPart deg).Point) (hl : l.length ≠ 2) :
    action c A l = 0 := by
  unfold action
  split
  · simp at hl
  · rfl

variable (c A) in
theorem action_nil :
    action c A ([] : List (compositeSpace n N ι ρ aPart deg).Point) = 0 := rfl

/-- The values of the action on the lines. -/
theorem action_line (hc : Function.Injective c) (r s : Fin m) : action c A
    [(⟨Sum.inl (c r), (1 : ℝ)⟩ : (compositeSpace n N ι ρ aPart deg).Point),
      ⟨Sum.inl (c s), (1 : ℝ)⟩] = PowerSeries.C (hbarMonomial (Complex.I * (A r s : ℝ)) (-1)) := by
  show PowerSeries.C (hbarMonomial
    (Complex.I * ((1 : ℝ) * 1 * coefficient c A (c r) (c s) : ℝ)) (-1)) = _
  rw [coefficient_line hc, mul_one, one_mul]

section Membership

variable (hc : Function.Injective c) (hde : ∀ r, coordinateDegree deg (c r) = de r)
  (hA : ∀ r s, A r s = koszulSign ℝ (de r) (de s) * A s r ∧ (de r + de s ≠ 0 → A r s = 0))

include hc hde hA

/-- **The action is a formal function.** -/
theorem action_mem :
    action c A ∈ formalFunctions (compositeSpace n N ι ρ aPart deg) StateRing := by
  have h : ∀ x y (v w : ℝ), action (n := n) (aPart := aPart) (deg := deg) c A
      [⟨Sum.inl x, v⟩, ⟨Sum.inl y, w⟩] = actionCoeff (v * w * coefficient c A x y) :=
    fun x y v w => (actionCoeff_apply _).symm
  have hadd : ∀ x y (v v' w : ℝ), action (n := n) (aPart := aPart) (deg := deg) c A
      [⟨Sum.inl x, (v + v' : ℝ)⟩, ⟨Sum.inl y, w⟩] = action c A [⟨Sum.inl x, v⟩, ⟨Sum.inl y, w⟩] +
        action c A [⟨Sum.inl x, v'⟩, ⟨Sum.inl y, w⟩] := fun x y v v' w => by
    rw [h, h, h, ← map_add]
    ring_nf
  have hsmul : ∀ x y (a v w : ℝ), action (n := n) (aPart := aPart) (deg := deg) c A
      [⟨Sum.inl x, (a * v : ℝ)⟩, ⟨Sum.inl y, w⟩] =
        a • action c A [⟨Sum.inl x, v⟩, ⟨Sum.inl y, w⟩] := fun x y a v w => by
    rw [h, h, ← map_smul, smul_eq_mul]
    ring_nf
  have hswap : ∀ x y (v w : ℝ), action (n := n) (aPart := aPart) (deg := deg) c A
      [⟨Sum.inl x, v⟩, ⟨Sum.inl y, w⟩] =
        koszulSign StateRing (coordinateDegree deg x) (coordinateDegree deg y) *
          action c A [⟨Sum.inl y, w⟩, ⟨Sum.inl x, v⟩] := fun x y v w => by
    rw [h, h, ← koszulSign_smul_actionCoeff]
    congr 1
    rw [(coefficient_spec hc hde hA x y).1]
    ring
  refine mem_formalFunctionals_of_pairs action_eq_zero ?_ ?_ ?_
  · rintro (x | x) v v' ⟨y | y, w⟩
    · exact hadd x y v v' w
    all_goals exact (add_zero (0 : StateRing)).symm
  · rintro (x | x) a v ⟨y | y, w⟩
    · exact hsmul x y a v w
    all_goals exact (smul_zero (M := ℝ) (A := StateRing) a).symm
  · rintro ⟨x | x, v⟩ ⟨y | y, w⟩
    · exact hswap x y v w
    all_goals exact (mul_zero _).symm

theorem twist_action (b : ℤ) :
    twist b (action (n := n) (N := N) (aPart := aPart) (deg := deg) c A) = action c A := by
  refine twist_eq_self_of_hasDegree (hasDegree_zero_of_pairs
    (action_eq_zero (n := n) (N := N) (aPart := aPart) (deg := deg)) ?_) b
  rintro ⟨x | x, v⟩ ⟨y | y, w⟩ h
  · show PowerSeries.C (hbarMonomial (Complex.I * (_ * coefficient c A x y : ℝ)) (-1)) = 0
    rw [(coefficient_spec hc hde hA x y).2 h]
    simp [hbarMonomial]
  all_goals rfl

end Membership

/-- The factor `1 + λ (i/ħ) · ½ ∑ B r s t_r t_s`, with the vertex variable `λ`. -/
def factor (c : Fin m → Bool × ι × ρ) (B : Matrix (Fin m) (Fin m) ℝ) :
    List (compositeSpace n N ι ρ aPart deg).Point → StateRing :=
  one + (PowerSeries.X : StateRing) • action c B

/-- The weight `exp ((i/ħ) · ½ ∑ A r s t_r t_s)` times the factor. -/
def weight (c : Fin m → Bool × ι × ρ) (A B : Matrix (Fin m) (Fin m) ℝ) :
    List (compositeSpace n N ι ρ aPart deg).Point → StateRing :=
  mul (exponential (action c A) (action_nil c A)) (factor c B)

/-- Its constant is one. -/
theorem weight_nil (B : Matrix (Fin m) (Fin m) ℝ) :
    weight c A B ([] : List (compositeSpace n N ι ρ aPart deg).Point) = 1 := by
  simp [weight, factor, exponential, action_nil, one, pow]

variable {B : Matrix (Fin m) (Fin m) ℝ}

theorem factor_mem (hc : Function.Injective c) (hde : ∀ r, coordinateDegree deg (c r) = de r)
    (hB : ∀ r s, B r s = koszulSign ℝ (de r) (de s) * B s r ∧ (de r + de s ≠ 0 → B r s = 0)) :
    factor c B ∈ formalFunctions (compositeSpace n N ι ρ aPart deg) StateRing :=
  add_mem one_mem (Submodule.smul_mem _ _ (action_mem hc hde hB))

theorem weight_mem (hc : Function.Injective c) (hde : ∀ r, coordinateDegree deg (c r) = de r)
    (hA : ∀ r s, A r s = koszulSign ℝ (de r) (de s) * A s r ∧ (de r + de s ≠ 0 → A r s = 0))
    (hB : ∀ r s, B r s = koszulSign ℝ (de r) (de s) * B s r ∧ (de r + de s ≠ 0 → B r s = 0)) :
    weight c A B ∈ formalFunctions (compositeSpace n N ι ρ aPart deg) StateRing :=
  mul_mem (by rw [exponential_eq_exp]; exact exp_mem (action_mem hc hde hA)) (factor_mem hc hde hB)

/-! ### The restriction to the lines -/

section Restriction

variable {ρ' : Type} {deg' : ρ' → ℕ} {κ : (Bool × ι × ρ') ⊕ Fin m → Bool × ι × ρ}

/-- The restriction of the action. -/
theorem action_frameVariable (hκ : Function.Injective κ)
    (l : List ((compositeSpace n N ι ρ' aPart deg').prod (lineSpace de)).Point) :
    action (deg := deg) (fun r => κ (Sum.inr r)) A (l.map (frameVariable κ)) =
      quadraticExponent de A _ l := by
  have h0 : ∀ x y, (∀ r, κ (Sum.inr r) ≠ x) ∨ (∀ r, κ (Sum.inr r) ≠ y) →
      coefficient (fun r => κ (Sum.inr r)) A x y = 0 := fun x y h =>
    Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ => if_neg fun hh =>
      h.elim (fun h => h r hh.1) fun h => h s hh.2
  have h1 : ∀ x y (v w : ℝ), (∀ r, κ (Sum.inr r) ≠ x) ∨ (∀ r, κ (Sum.inr r) ≠ y) →
      action (n := n) (N := N) (aPart := aPart) (deg := deg) (fun r => κ (Sum.inr r)) A
        [⟨Sum.inl x, v⟩, ⟨Sum.inl y, w⟩] = 0 := fun x y v w h => by
    show PowerSeries.C (hbarMonomial (Complex.I * (v * w * coefficient _ A x y : ℝ)) (-1)) = 0
    rw [h0 x y h]
    simp [hbarMonomial]
  by_cases hl : l.length = 2
  · obtain ⟨⟨(x | x) | r, v⟩, ⟨(y | y) | s, w⟩, rfl⟩ := List.length_eq_two.1 hl
    · exact h1 _ _ _ _ (Or.inl fun r h => Sum.inr_ne_inl (hκ h))
    · rfl
    · exact h1 _ _ _ _ (Or.inl fun r h => Sum.inr_ne_inl (hκ h))
    · rfl
    · rfl
    · rfl
    · exact h1 _ _ _ _ (Or.inr fun r h => Sum.inr_ne_inl (hκ h))
    · rfl
    · exact congrArg (fun t : ℝ => PowerSeries.C (hbarMonomial
        (Complex.I * ((show ℝ from v) * (show ℝ from w) * t : ℝ)) (-1)))
          (coefficient_line (hκ.comp Sum.inr_injective) r s)
  · rw [action_eq_zero _ (by simpa using hl)]
    unfold quadraticExponent
    split
    · simp at hl
    · rfl

/-- The restriction of the factor. -/
def lineFactor (deg : ρ → ℕ) (κ : (Bool × ι × ρ') ⊕ Fin m → Bool × ι × ρ)
    (B : Matrix (Fin m) (Fin m) ℝ) :
    List ((compositeSpace n N ι ρ' aPart deg').prod (lineSpace de)).Point → StateRing :=
  fun l => factor (deg := deg) (fun r => κ (Sum.inr r)) B (l.map (frameVariable κ))

/-- At order zero it has no quadratic terms. -/
theorem coeff_lineFactor (r s : Fin m) :
    PowerSeries.coeff 0 (lineFactor deg κ B [(⟨Sum.inr r, (1 : ℝ)⟩ : ((compositeSpace n N ι ρ' aPart
      deg').prod (lineSpace de)).Point), ⟨Sum.inr s, (1 : ℝ)⟩]) = 0 := by
  rw [lineFactor, factor, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add,
    PowerSeries.coeff_zero_X_mul]
  simp [one]

section Frame

variable [Fintype ι] [Fintype ρ] {M : Bool × ι × ρ' → Bool × ι × ρ → ℝ}
  {e : Fin m → Bool × ι × ρ → ℝ} (hκ : Function.Injective κ)
  (hdM : ∀ x, coordinateDegree deg (κ (Sum.inl x)) = coordinateDegree deg' x)
  (hde : ∀ r, coordinateDegree deg (κ (Sum.inr r)) = de r)
  (hB : ∀ r s, B r s = koszulSign ℝ (de r) (de s) * B s r ∧ (de r + de s ≠ 0 → B r s = 0))

include hκ hdM hde hB

theorem lineFactor_mem [DecidableEq ι] [DecidableEq ρ]
    (hM : ∀ x, M x = Pi.single (κ (Sum.inl x)) 1) (he : ∀ r, e r = Pi.single (κ (Sum.inr r)) 1) :
    lineFactor deg κ B ∈
      formalFunctions ((compositeSpace n N ι ρ' aPart deg').prod (lineSpace de)) StateRing := by
  have h := factor_mem (n := n) (N := N) (aPart := aPart) (hκ.comp Sum.inr_injective) hde hB
  rw [show lineFactor deg κ B = _ from (funext (comap_frameMap_single (fun x => (hM x).trans (by
      congr; exact Subsingleton.elim _ _)) (fun r => (he r).trans (by
      congr; exact Subsingleton.elim _ _)) hdM hde h)).symm, comap_frameMap _ _ _ h]
  exact comap_mem _ h

/-- **The weight restricts to the Gaussian weight times the factor.** -/
theorem comap_weight [DecidableEq ι] [DecidableEq ρ]
    (hM : ∀ x, M x = Pi.single (κ (Sum.inl x)) 1) (he : ∀ r, e r = Pi.single (κ (Sum.inr r)) 1)
    (hA : ∀ r s, A r s = koszulSign ℝ (de r) (de s) * A s r ∧ (de r + de s ≠ 0 → A r s = 0)) :
    (frameMap n aPart deg deg' M de e).comap (weight (fun r => κ (Sum.inr r)) A B) =
      mul (exponential (quadraticExponent de A _) (quadraticExponent_nil _ _ _))
        (lineFactor deg κ B) := by
  have hc : Function.Injective fun r => κ (Sum.inr r) := hκ.comp Sum.inr_injective
  funext l
  rw [comap_frameMap_single (fun x => (hM x).trans (by congr; exact Subsingleton.elim _ _))
      (fun r => (he r).trans (by congr; exact Subsingleton.elim _ _)) hdM hde
      (weight_mem hc hde hA hB), weight,
    mul_comp_map _ (degree_frameVariable hdM hde), exponential_eq_exp, exponential_eq_exp]
  refine congrArg (fun E => mul E (lineFactor deg κ B) l) (funext fun m => ?_)
  rw [exp_comp_map _ (degree_frameVariable hdM hde) (twist_action hc hde hA)]
  exact congrArg (fun S => exp S m) (funext fun m => action_frameVariable hκ m)

end Frame

/-! ### The expectation value -/

/-- Multiples of a term with one vertex. -/
theorem smul_vertexTerm (a z : ℂ) (d : ℤ) :
    a • (PowerSeries.X * PowerSeries.C (hbarMonomial z d) : StateRing) =
      PowerSeries.X * PowerSeries.C (hbarMonomial (a * z) d) := by
  rw [← mul_smul_comm]
  refine congrArg (PowerSeries.X * ·) (PowerSeries.ext fun k => ?_)
  rw [PowerSeries.coeff_smul, PowerSeries.coeff_C, PowerSeries.coeff_C]
  split
  · simp [hbarMonomial, LaurentPolynomial.smul_eq_C_mul, mul_assoc]
  · exact smul_zero _

/-- The contraction of the factor. -/
theorem wickContraction_lineFactor (hκ : Function.Injective κ) (q : Matrix (Fin m) (Fin m) ℝ)
    (l : List ((compositeSpace n N ι ρ' aPart deg').prod (lineSpace de)).Point) :
    wickContraction de q (compositeSpace n N ι ρ' aPart deg') (lineFactor deg κ B) l =
      PowerSeries.X * PowerSeries.C (hbarMonomial
        (Complex.I * (∑ r, ∑ s, q⁻¹ r s * B r s : ℝ)) (-1)) * one l := by
  have hc : Function.Injective fun r => κ (Sum.inr r) := hκ.comp Sum.inr_injective
  rcases l with _ | ⟨x, l⟩
  · have h : ∀ r s, factor (fun r => κ (Sum.inr r)) B
        [(⟨Sum.inl (κ (Sum.inr r)), (1 : ℝ)⟩ : (compositeSpace n N ι ρ aPart deg).Point),
          ⟨Sum.inl (κ (Sum.inr s)), (1 : ℝ)⟩] =
        PowerSeries.X * PowerSeries.C (hbarMonomial (Complex.I * (B r s : ℝ)) (-1)) :=
      fun r s => by
        rw [factor, Pi.add_apply, Pi.smul_apply, action_line hc]
        simp [one]
    refine (Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
      (congrArg ((q⁻¹ r s : ℂ) • ·) (h r s)).trans (smul_vertexTerm _ _ _)).trans ?_
    simp only [← Finset.mul_sum, ← map_sum, ← hbarMonomial_sum]
    rw [show (one ([] : List ((compositeSpace n N ι ρ' aPart deg').prod
      (lineSpace de)).Point) : StateRing) = 1 from rfl, mul_one]
    refine congrArg (fun z => PowerSeries.X * PowerSeries.C (hbarMonomial z (-1))) ?_
    push_cast
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
  · have h0 : ∀ r s, factor (deg := deg) (fun r => κ (Sum.inr r)) B
        (((⟨Sum.inr r, (1 : ℝ)⟩ : ((compositeSpace n N ι ρ' aPart
          deg').prod (lineSpace de)).Point) :: ⟨Sum.inr s, (1 : ℝ)⟩ :: x :: l).map
            (frameVariable κ)) = 0 := fun r s => by
      rw [factor, Pi.add_apply, Pi.smul_apply, action_eq_zero _ (by simp)]
      simp [one]
    refine (Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ =>
      (congrArg (_ • ·) (h0 r s)).trans (smul_zero _)).trans ?_
    simp [one]

/-- Without lines the factor is one. -/
theorem lineFactor_composite (hκ : Function.Injective κ)
    (l : List (compositeSpace n N ι ρ' aPart deg').Point) :
    lineFactor deg κ B (l.map fun x => (⟨Sum.inl x.1, x.2⟩ : ((compositeSpace n N ι ρ' aPart
      deg').prod (lineSpace de)).Point)) = one l := by
  have h : quadraticExponent de B _ (l.map fun x => (⟨Sum.inl x.1, x.2⟩ : ((compositeSpace n N ι ρ'
      aPart deg').prod (lineSpace de)).Point)) = 0 := by
    rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, l⟩⟩⟩ <;> rfl
  rw [lineFactor, factor, Pi.add_apply, Pi.smul_apply, action_frameVariable hκ, h, smul_zero,
    add_zero]
  simp [one]

/-- The expectation value is a polynomial of degree one. -/
theorem coeff_expectationValue_lineFactor (hκ : Function.Injective κ) (q : GL (Fin m) ℝ)
    (l : List (compositeSpace n N ι ρ' aPart deg').Point) (k : ℕ) :
    PowerSeries.coeff k (expectationValue de q _ (lineFactor deg κ B) l) =
      if k = 0 then one l
      else if k = 1 then PowerSeries.X * PowerSeries.C (hbarMonomial
        (-(∑ r, ∑ s, q.1⁻¹ r s * B r s) / 2 : ℝ) (-1)) * one l
      else 0 := by
  have h1 := funext (wickContraction_lineFactor (n := n) (N := N) (aPart := aPart) (deg := deg)
    (deg' := deg') (de := de) (B := B) hκ q.1)
  have h2 : ∀ (a : StateRing) k,
      (wickContraction de q.1 (compositeSpace n N ι ρ' aPart deg'))^[k + 1]
        (fun l => a * one l : _ → StateRing) = 0 := by
    intro a k
    induction k with
    | zero =>
      funext l
      simp [wickContraction, one]
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      funext l
      simp [wickContraction]
  rw [expectationValue, PowerSeries.coeff_mk]
  rcases k with _ | _ | k
  · simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul, Function.iterate_zero,
      id_eq, if_true]
    exact lineFactor_composite hκ l
  · rw [zero_add, Function.iterate_one, h1, if_neg one_ne_zero, if_pos rfl]
    show _ • (_ * one (l.map _)) = _
    rw [← smul_mul_assoc, smul_vertexTerm]
    refine congrArg₂ (· * ·) (congrArg
      (fun z => PowerSeries.X * PowerSeries.C (hbarMonomial z (-1))) ?_) (by simp [one])
    push_cast
    linear_combination ((∑ r, ∑ s, (q.1⁻¹ r s : ℂ) * B r s) / 2) * Complex.I_sq
  · rw [Function.iterate_succ_apply, h1, h2]
    simp

/-- **The expectation value of `1 + λ (i/ħ) · ½ ∑ B r s t_r t_s`** is `1 - (λ/2) ∑ A⁻¹ r s B r s`
for the weight `exp ((i/ħ) · ½ ∑ A r s t_r t_s)`. -/
theorem isValueAtHbar_lineFactor (hκ : Function.Injective κ) (q : GL (Fin m) ℝ)
    (l : List (compositeSpace n N ι ρ' aPart deg').Point) :
    IsValueAtHbar (expectationValue de q _ (lineFactor deg κ B) l)
      ((1 + PowerSeries.X * PowerSeries.C (hbarMonomial
        (-(∑ r, ∑ s, q.1⁻¹ r s * B r s) / 2 : ℝ) 0)) * one l) := by
  have h := isValueAtHbar_sum 2 fun j hj =>
    (coeff_expectationValue_lineFactor (B := B) (deg := deg) (de := de) hκ q l j).trans
      ((if_neg (by omega)).trans (if_neg (by omega)))
  rw [Finset.sum_range_succ, Finset.sum_range_one, coeff_expectationValue_lineFactor hκ,
    coeff_expectationValue_lineFactor hκ, if_pos rfl, if_neg one_ne_zero, if_pos rfl] at h
  convert h using 1
  rw [add_mul]
  refine congrArg₂ (· + ·) (congrArg (· * one l) ?_) ?_
  · simp [hbarMonomial]
  · rw [← mul_assoc]
    refine congrArg (· * one l) ?_
    rw [mul_left_comm, ← map_mul]
    simp [hbarMonomial]

end Restriction

end Supplements.CoordinateWeight
