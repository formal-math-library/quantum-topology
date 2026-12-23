/-
One even residual coordinate.
-/
import Canon.Lemmas.Inertia.Basic
import Canon.Lemmas.Supplements.BVBFV.SeriesPushforward.CoordinateWeight

/-!
# One even residual coordinate

A residual field of form degree one has an even coordinate `t` of degree zero, with an odd
conjugate.  The line of `t` is a Lagrangian subspace.  The Gaussian integral of `exp ((i/ħ) a t²/2)`
over it has the factor `√ħ`.

## Main results

* `Supplements.EvenLine.gaussianIntegral_line`: the Gaussian integral.
* `Supplements.EvenLine.comap_weight`: the restriction of the weight to the line.
* `Supplements.EvenLine.isValueAtHbar_factor`: the expectation value of `1 + λ (i/ħ) b t²/2`.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Supplements.EvenLine

open BVBFV FieldTheoryResults.BVBFV

/-- The form degree of the residual field. -/
abbrev deg : Unit → ℕ := fun _ => 1

/-- The coordinate `t`. -/
def line : Fin 1 → Bool × Unit × Unit := fun _ => (true, (), ())

/-- Its conjugate. -/
def conjugate : Fin 1 → Bool × Unit × Unit := fun _ => (false, (), ())

/-- The degree of `t`. -/
def lineDegree : Fin 1 → ℤ := fun _ => 0

/-- The line as a vector. -/
def e (r : Fin 1) : Bool × Unit × Unit → ℝ := Pi.single (line r) 1

/-- The conjugate vector. -/
def f (r : Fin 1) : Bool × Unit × Unit → ℝ := Pi.single (conjugate r) (-1)

section Frame

variable {ρ' : Type} [IsEmpty ρ']

/-- The image of a space without residual coordinates. -/
def noImage : Bool × Unit × ρ' → Bool × Unit × Unit → ℝ := fun x => isEmptyElim x.2.2

/-- The two coordinates as a line and its conjugate. -/
def frame : (Bool × Unit × ρ') ⊕ Fin 1 ⊕ Fin 1 ≃ Bool × Unit × Unit where
  toFun := Sum.elim (fun x => isEmptyElim x.2.2) (Sum.elim line conjugate)
  invFun y := Sum.inr (if y.1 then Sum.inl 0 else Sum.inr 0)
  left_inv := by
    rintro (x | r | r)
    · exact isEmptyElim x.2.2
    all_goals simp [line, conjugate, Subsingleton.elim r 0]
  right_inv := by
    rintro ⟨b, ⟨⟩, ⟨⟩⟩
    cases b <;> rfl

/-- The line is a Lagrangian subspace. -/
theorem isLagrangianFrame (n : ℕ) : IsLagrangianFrame n deg (noImage (ρ' := ρ'))
    (Submodule.span ℝ (Set.range e)) lineDegree e f := by
  refine ⟨rfl, fun r y => ⟨fun h => ?_, fun h => ?_⟩, fun r x => isEmptyElim x.2.2,
    fun r s => ?_, ?_⟩
  · exact Pi.single_eq_of_ne (fun hy => h (by rw [hy]; rfl)) _
  · exact Pi.single_eq_of_ne (fun hy => h (by rw [hy]; rfl)) _
  · simp [coordinatePairing, e, f, line, conjugate, koszulSign, Subsingleton.elim r s]
  · rw [eq_top_iff, ← (Pi.basisFun ℝ (Bool × Unit × Unit)).span_eq, Submodule.span_le]
    rintro _ ⟨⟨b, ⟨⟩, ⟨⟩⟩, rfl⟩
    rw [Pi.basisFun_apply]
    cases b
    · rw [show (Pi.single (false, (), ()) 1 : Bool × Unit × Unit → ℝ) = (-1 : ℝ) • f 0 by
        rw [f, ← Pi.single_smul, smul_eq_mul, neg_mul_neg, one_mul]; rfl]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨0, rfl⟩))
    · exact Submodule.subset_span (Or.inl (Or.inr ⟨0, rfl⟩))

theorem even_frame (deg' : ρ' → ℕ) (x : (Bool × Unit × ρ') ⊕ Fin 1 ⊕ Fin 1) :
    Even (coordinateDegree deg (frame x)) ↔ Even (frameDegree deg' lineDegree x) := by
  rcases x with x | r | r
  · exact isEmptyElim x.2.2
  · rfl
  · rfl

/-- The frame has the Berezinian one. -/
theorem frameBerezinian_eq_one [Fintype ρ'] (deg' : ρ' → ℕ) :
    frameBerezinian deg' lineDegree frame noImage e f = 1 := by
  rw [frameBerezinian_diagonal (c := Sum.elim (fun _ => 1) (Sum.elim (fun _ => 1) fun _ => -1))]
  · simp
  · rintro (x | r | r)
    · exact isEmptyElim x.2.2
    · show e r (line r) = 1
      simp [e]
    · show f r (conjugate r) = -1
      simp [f]
  · rintro (x | r | r) y h
    · exact isEmptyElim x.2.2
    · exact Pi.single_eq_of_ne
        (fun h' => h (frame.injective (h'.symm : frame (Sum.inr (Sum.inl r)) = _))) _
    · exact Pi.single_eq_of_ne
        (fun h' => h (frame.injective (h'.symm : frame (Sum.inr (Sum.inr r)) = _))) _

end Frame

/-- The matrix of the form `a t²`. -/
def matrix (a : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal fun _ => a

theorem det_matrix (a : ℝ) : (matrix a).det = a := by
  simp [matrix]

/-- The matrix is graded symmetric of degree zero. -/
theorem matrix_spec (a : ℝ) (r s : Fin 1) :
    matrix a r s = koszulSign ℝ (lineDegree r) (lineDegree s) * matrix a s r ∧
      (lineDegree r + lineDegree s ≠ 0 → matrix a r s = 0) := by
  rw [Subsingleton.elim r s]
  simp [lineDegree, koszulSign]

/-- **The Gaussian integral** of `exp ((i/ħ) a t²/2)` is `√(2πħ/|a|)` times a phase. -/
theorem gaussianIntegral_line {a ħ : ℝ} (ha : a ≠ 0) (hħ : 0 < ħ) :
    gaussianIntegral lineDegree (matrix a) ħ = Real.sqrt (2 * Real.pi * ħ / |a|) *
      Complex.exp (Complex.I * Real.pi / 4 * (SignType.sign a : ℤ)) := by
  have h0 : ∀ r : Fin 1, Even (lineDegree r) := fun _ => Even.zero
  have : IsEmpty {r : Fin 1 // Odd (lineDegree r)} :=
    ⟨fun r => Int.not_odd_iff_even.2 (h0 r.1) r.2⟩
  set σ : {r : Fin 1 // Even (lineDegree r)} ≃ Fin 1 := Equiv.subtypeUnivEquiv h0
  have hs : (matrix a).signature = (SignType.sign a : ℤ) := by
    rw [matrix, Matrix.signature, Matrix.posInertia_diagonal, Matrix.negInertia_diagonal]
    rcases ha.lt_or_gt with h | h
    · have : IsEmpty {_r : Fin 1 // 0 < a} := ⟨fun r => h.not_gt r.2⟩
      simp [h, sign_neg h]
    · have : IsEmpty {_r : Fin 1 // a < 0} := ⟨fun r => h.not_gt r.2⟩
      simp [h, sign_pos h]
  rw [gaussianIntegral_eq_of_det_ne_zero hħ (fun r s _ => ?_) (fun r s => (matrix_spec a r s).1)
    (by rwa [det_matrix]), gaussianNormalisation,
    show (fun r : {r : Fin 1 // Even (lineDegree r)} => r.1) = σ from rfl,
    signature_submatrix_equiv, Matrix.det_submatrix_equiv_self, Fintype.card_congr σ, hs,
    det_matrix]
  · have h1 : ((2 * Real.pi * ħ : ℝ) : ℂ) ^ ((1 : ℂ) / 2) = Real.sqrt (2 * Real.pi * ħ) := by
      rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
      push_cast
      rfl
    rw [Fintype.card_fin, Nat.cast_one, h1, Real.sqrt_div (by positivity), Fintype.card_of_isEmpty,
      Nat.zero_div, pow_zero, Matrix.det_isEmpty, abs_one, Real.sqrt_one]
    push_cast
    ring
  · exact Even.zero

theorem inv_matrix {a : ℝ} (ha : a ≠ 0) : (matrix a)⁻¹ = matrix a⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [matrix, matrix, Matrix.diagonal_mul_diagonal, mul_inv_cancel₀ ha, Matrix.diagonal_one]

/-- The matrix as an invertible one. -/
def unitMatrix {a : ℝ} (ha : a ≠ 0) : GL (Fin 1) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (matrix a) (by rwa [det_matrix])

section Weight

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {aPart : Set N} {ρ' : Type} [IsEmpty ρ'] {deg' : ρ' → ℕ}

/-- The weight `exp ((i/ħ) a t²/2)` times the factor `1 + λ (i/ħ) b t²/2`. -/
def weight (a b : ℝ) : List (compositeSpace n N Unit Unit aPart deg).Point → StateRing :=
  CoordinateWeight.weight line (matrix a) (matrix b)

theorem weight_mem (a b : ℝ) : weight a b ∈
    formalFunctions (compositeSpace n N Unit Unit aPart deg) StateRing :=
  CoordinateWeight.weight_mem (fun r s _ => Subsingleton.elim r s) (fun _ => rfl) (matrix_spec a)
    (matrix_spec b)

/-- Its constant is one. -/
theorem weight_nil (a b : ℝ) :
    weight a b ([] : List (compositeSpace n N Unit Unit aPart deg).Point) = 1 :=
  CoordinateWeight.weight_nil _

/-- The residual coordinate of the line. -/
def lineIndex : (Bool × Unit × ρ') ⊕ Fin 1 → Bool × Unit × Unit
  | Sum.inl x => isEmptyElim x.2.2
  | Sum.inr r => line r

theorem lineIndex_injective : Function.Injective (lineIndex (ρ' := ρ')) := by
  rintro (x | r) (y | s) h
  · exact isEmptyElim x.2.2
  · exact isEmptyElim x.2.2
  · exact isEmptyElim y.2.2
  · rw [Subsingleton.elim r s]

/-- The restriction of the factor. -/
def lineFactor (b : ℝ) : List ((compositeSpace n N Unit ρ' aPart deg').prod
    (lineSpace lineDegree)).Point → StateRing :=
  CoordinateWeight.lineFactor deg lineIndex (matrix b)

theorem lineFactor_mem (b : ℝ) : lineFactor b ∈ formalFunctions
    ((compositeSpace n N Unit ρ' aPart deg').prod (lineSpace lineDegree)) StateRing :=
  CoordinateWeight.lineFactor_mem (M := noImage) (e := e) lineIndex_injective
    (fun x => isEmptyElim x.2.2) (fun _ => rfl) (matrix_spec b) (fun x => isEmptyElim x.2.2)
    fun _ => rfl

/-- **The weight restricts to the Gaussian weight times the factor.** -/
theorem comap_weight (a b : ℝ) :
    (frameMap n aPart deg deg' noImage lineDegree e).comap (weight a b) =
      mul (exponential (quadraticExponent lineDegree (matrix a) _) (quadraticExponent_nil _ _ _))
        (lineFactor b) :=
  Eq.trans (congrArg _ (congrArg (fun c => CoordinateWeight.weight c (matrix a) (matrix b))
    (funext fun _ => rfl))) (CoordinateWeight.comap_weight (κ := lineIndex) lineIndex_injective
      (fun x => isEmptyElim x.2.2) (fun _ => rfl) (matrix_spec b) (fun x => isEmptyElim x.2.2)
      (fun _ => rfl) (matrix_spec a))

/-- At order zero it has no quadratic terms. -/
theorem coeff_lineFactor (b : ℝ) (r s : Fin 1) :
    PowerSeries.coeff 0 (lineFactor b [(⟨Sum.inr r, (1 : ℝ)⟩ : ((compositeSpace n N Unit ρ' aPart
      deg').prod (lineSpace lineDegree)).Point), ⟨Sum.inr s, (1 : ℝ)⟩]) = 0 :=
  CoordinateWeight.coeff_lineFactor r s

/-- **The expectation value of `1 + λ (i/ħ) b t²/2` is `1 - λ b / (2 a)`**, as `a + λ b` takes the
place of `a` in the Gaussian integral. -/
theorem isValueAtHbar_factor {a : ℝ} (ha : a ≠ 0) (b : ℝ)
    (l : List (compositeSpace n N Unit ρ' aPart deg').Point) :
    IsValueAtHbar (expectationValue lineDegree (unitMatrix ha) _ (lineFactor b) l)
      ((1 + PowerSeries.X * PowerSeries.C (hbarMonomial (-(b / (2 * a)) : ℝ) 0)) * one l) := by
  have h := CoordinateWeight.isValueAtHbar_lineFactor (n := n) (N := N) (aPart := aPart)
    (deg := deg) (deg' := deg') (de := lineDegree) (B := matrix b) lineIndex_injective
    (unitMatrix ha) l
  rwa [show -(∑ r, ∑ s, (unitMatrix ha).1⁻¹ r s * matrix b r s) / 2 = -(b / (2 * a)) by
    rw [show (unitMatrix ha).1⁻¹ = _ from inv_matrix ha]
    simp [matrix]
    ring] at h

end Weight

end Supplements.EvenLine
