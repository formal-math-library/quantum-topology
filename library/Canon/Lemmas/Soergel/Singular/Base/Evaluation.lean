import Canon.Lemmas.Soergel.Singular.Base.Composite
import Canon.Lemmas.Soergel.Singular.Base.Merged
import Canon.Lemmas.Soergel.Singular.Base.NegativeMaps

/-!
# The terms of the composite and of the crossing read as quotients of polynomial rings

The terms of the composite of two crossings with a strand of colour one map to the vertices of
the square, and those of the crossing of colours `c + 1` and one to its two targets, compatibly
with the polynomials in `α`, `β` and the variables at the end.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `Soergel.Singular.Base.exists_vertexLift_neither`, `exists_vertexLift_fst`,
  `exists_vertexLift_snd`, `Soergel.Singular.Base.exists_mergedLift`.
-/

open Polynomial TensorProduct

noncomputable section

namespace Soergel.Singular.Base

open GradedBimoduleComplex

variable (k : Type) [CommRing k] (c : ℕ)

/-- The vertex with neither smaller term, over `γ`, `δ` and the polynomial at the end. -/
abbrev NeitherTerm : Type := Neither (firstRoot k c) (secondRoot k c) (restPoly k c)

/-- The vertex with the smaller term second. -/
abbrev FstTerm : Type := Fst (secondRoot k c) (restPoly k c)

/-- The vertex with the smaller term first. -/
abbrev SndTerm : Type := Snd (firstRoot k c) (secondRoot k c) (restPoly k c)

/-- The plane at the vertex with neither smaller term. -/
def neitherHom : Plane k c →ₐ[k] NeitherTerm k c :=
  (Ideal.Quotient.mkₐ k _).comp
    ((AdjoinRoot.mkₐ (middlePoly (firstRoot k c) (secondRoot k c))).restrictScalars k)

/-- The plane at the vertex with the smaller term second: `α` becomes `γ`. -/
def fstHom : Plane k c →ₐ[k] FstTerm k c :=
  (Ideal.Quotient.mkₐ k _).comp
    ((Polynomial.aeval (R := (EndRing k c)[X]) (C (firstRoot k c))).restrictScalars k)

/-- The plane at the vertex with the smaller term first. -/
def sndHom : Plane k c →ₐ[k] SndTerm k c :=
  (Ideal.Quotient.mkₐ k _).comp
    ((AdjoinRoot.mkₐ (middlePoly (firstRoot k c) (secondRoot k c))).restrictScalars k)

theorem neitherHom_apply (t : Plane k c) :
    neitherHom k c t =
      neitherMk (firstRoot k c) (secondRoot k c) (restPoly k c) (AdjoinRoot.mk _ t) := rfl

theorem sndHom_apply (t : Plane k c) :
    sndHom k c t =
      sndMk (firstRoot k c) (secondRoot k c) (restPoly k c) (AdjoinRoot.mk _ t) := rfl

theorem fstHom_apply (t : Plane k c) :
    fstHom k c t = Ideal.Quotient.mk _ (aeval (C (firstRoot k c)) t) := rfl

theorem evalMiddle_mk (t : Plane k c) :
    evalMiddle (firstRoot k c) (secondRoot k c) (AdjoinRoot.mk _ t) =
      aeval (C (firstRoot k c)) t := by
  have h : (evalMiddle (firstRoot k c) (secondRoot k c)).comp
      (AdjoinRoot.mkₐ (middlePoly (firstRoot k c) (secondRoot k c))) =
      aeval (C (firstRoot k c)) :=
    Polynomial.algHom_ext (by
      rw [AlgHom.comp_apply, aeval_X, AdjoinRoot.coe_mkₐ, AdjoinRoot.mk_X]
      exact evalMiddle_middle _ _)
  exact AlgHom.congr_fun h t

/-- The root `γ + δ - α` in `W`. -/
theorem mk_betweenRoot :
    AdjoinRoot.mk (middlePoly (firstRoot k c) (secondRoot k c)) (betweenRoot k c) =
      middle' (firstRoot k c) (secondRoot k c) := by
  rw [betweenRoot, middle', map_sub, AdjoinRoot.mk_C, AdjoinRoot.mk_X, C_add]
  rfl

/-- Multiplied by `α - δ`, only the value at `α = γ` counts. -/
theorem mul_middle_sub_eq {Q : Type*} [CommRing Q] (γ δ : Q) (x : TwoValued γ δ) :
    (middle γ δ - algebraMap Q[X] _ (C δ)) * x =
      algebraMap Q[X] _ (evalMiddle γ δ x) * (middle γ δ - algebraMap Q[X] _ (C δ)) := by
  obtain ⟨p, q, rfl⟩ := exists_eq_algebraMap_add_mul_middle γ δ x
  simp only [map_add, map_mul, evalMiddle_algebraMap, evalMiddle_middle]
  linear_combination algebraMap Q[X] _ q * middle_sub_mul_middle_sub γ δ

variable {k c} {i : Fin (min c 1 + 1)} {j : Fin (min 1 1 + 1)}

section Lift

variable {U : Type} [CommRing U] [Algebra k U] (π : Plane k c →ₐ[k] U)

/-- Homomorphisms out of the terms of the two crossings with the values of the plane give one out
of the term of the composite. -/
theorem exists_vertexLift (φ : SquareRing k c 1 i →ₐ[k] U) (ψ : SquareRing k 1 1 j →ₐ[k] U)
    (hβ : φ (leftValue k c 1 i (.inr 0)) = -π (C X))
    (hμ : φ (rightValue k c 1 i (.inl 0)) = -π (betweenRoot k c))
    (hD : ∀ r : Fin c, φ (rightValue k c 1 i (.inr r)) = π (C (C (MvPolynomial.X (.inr r)))))
    (hμ' : ψ (leftValue k 1 1 j (.inr 0)) = -π (betweenRoot k c))
    (hγ : ψ (rightValue k 1 1 j (.inl 0)) = -π (C (C (firstRoot k c))))
    (hδ : ψ (rightValue k 1 1 j (.inr 0)) = -π (C (C (secondRoot k c)))) :
    ∃ F : Vertex k c i j →ₐ[k] U, ∀ t, F (planeEval k c i j t) = π t := by
  let f₁ : FirstRing k c i →ₐ[k] U := Algebra.TensorProduct.lift φ
    (MvPolynomial.aeval fun _ : Fin 1 => -π X) fun _ _ => Commute.all _ _
  let f₂ : SecondRing k c j →ₐ[k] U := Algebra.TensorProduct.lift ψ
    (MvPolynomial.aeval fun r : Fin c => π (C (C (MvPolynomial.X (.inr r)))))
    fun _ _ => Commute.all _ _
  have hj : (j : ℕ) ≤ 1 := by omega
  have hα : ψ (leftValue k 1 1 j (.inl 0)) = -π X := by
    have h := congrArg (Polynomial.map ψ.toRingHom)
      (strand_relation (k := k) (n := 1) (i := (j : ℕ)) hj hj)
    rw [leftBlock, rightBlock, monicOf_one, monicOf_one] at h
    simp only [Polynomial.map_mul, Polynomial.map_add, map_X, map_C, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, hμ', hγ, hδ] at h
    have h0 := congrArg (fun F => F.eval 0) h
    have h1 := congrArg (fun F => F.eval 1) h
    simp only [eval_mul, eval_add, eval_X, eval_C] at h0 h1
    rw [betweenRoot, map_sub π, map_add, map_add, map_add] at h0 h1
    linear_combination h1 - h0
  have hbal : ∀ y, f₁ (betweenFirst k c i y) = f₂ (betweenSecond k c j y) := by
    rintro ((r | r) | r)
    · obtain rfl := Subsingleton.elim r 0
      show f₁ (1 ⊗ₜ MvPolynomial.X 0) = f₂ (leftValue k 1 1 j (.inl 0) ⊗ₜ 1)
      simp [f₁, f₂, hα]
    · obtain rfl := Subsingleton.elim r 0
      show f₁ (rightValue k c 1 i (.inl 0) ⊗ₜ 1) = f₂ (leftValue k 1 1 j (.inr 0) ⊗ₜ 1)
      simp [f₁, f₂, hμ, hμ']
    · show f₁ (rightValue k c 1 i (.inr r) ⊗ₜ 1) = f₂ (1 ⊗ₜ MvPolynomial.X r)
      simp [f₁, f₂, hD]
  suffices h : (Balanced.lift _ _ f₁ f₂ hbal).comp (planeEval k c i j) = π from
    ⟨Balanced.lift _ _ f₁ f₂ hbal, fun t => AlgHom.congr_fun h t⟩
  refine Polynomial.algHom_ext' (Polynomial.algHom_ext' (MvPolynomial.algHom_ext fun y => ?_) ?_) ?_
  · simp only [AlgHom.comp_apply, CAlgHom_apply]
    rw [planeEval_C_C_X, Balanced.lift_right]
    rcases y with (r | r) | r
    · obtain rfl := Subsingleton.elim r 0
      rw [extValue_inl]
      simp [f₂, hγ, firstRoot]
    · obtain rfl := Subsingleton.elim r 0
      rw [extValue_inl]
      simp [f₂, hδ, secondRoot]
    · rw [extValue_inr]
      simp [f₂]
  · simp only [AlgHom.comp_apply, CAlgHom_apply]
    rw [planeEval_C_X, map_neg, startValue, Balanced.lift_left, extValue_inl]
    simp [f₁, hβ]
  · simp only [AlgHom.comp_apply]
    rw [planeEval_X, map_neg, startValue, Balanced.lift_left, extValue_inr]
    simp [f₁]

/-- The polynomial of colour `c` in the target. -/
theorem eval_map_restPoly :
    ((restPoly k c).map (π.toRingHom.comp (C.comp C))).eval (π (C X)) = π (C (restPoly k c)) := by
  rw [← RingHom.comp_assoc]
  exact eval_map_C k c (π.toRingHom.comp C) _

/-- A homomorphism out of the first larger term with the values of the plane. -/
theorem exists_firstZero (h : π ((C X - betweenRoot k c) * C (restPoly k c)) = 0) :
    ∃ φ : SquareRing k c 1 0 →ₐ[k] U, φ (leftValue k c 1 0 (.inr 0)) = -π (C X) ∧
      φ (rightValue k c 1 0 (.inl 0)) = -π (betweenRoot k c) ∧
      ∀ r : Fin c, φ (rightValue k c 1 0 (.inr r)) = π (C (C (MvPolynomial.X (.inr r)))) := by
  obtain ⟨φ, h₁, h₂, h₃⟩ := exists_strandHomZero (k := k) (β := π (C X))
    (γ := π (betweenRoot k c))
    ((hasTop_restPoly k c).map (π.toRingHom.comp (C.comp C))) (by
      rw [eval_mul, eval_sub, eval_X, eval_C, eval_map_restPoly, ← map_sub, ← map_mul]
      exact h)
  exact ⟨φ, h₁, h₂, fun r => (h₃ r).trans (by rw [coeff_map, coeff_restPoly]; rfl)⟩

/-- A homomorphism out of the first smaller term with the values of the plane. -/
theorem exists_firstOne (hc : 1 ≤ c) (h : π (C (restPoly k c)) = 0) :
    ∃ φ : SquareRing k c 1 1 →ₐ[k] U, φ (leftValue k c 1 1 (.inr 0)) = -π (C X) ∧
      φ (rightValue k c 1 1 (.inl 0)) = -π (betweenRoot k c) ∧
      ∀ r : Fin c, φ (rightValue k c 1 1 (.inr r)) = π (C (C (MvPolynomial.X (.inr r)))) := by
  obtain ⟨φ, h₁, h₂, h₃⟩ := exists_strandHomOne (k := k) (β := π (C X))
    (γ := π (betweenRoot k c)) hc
    ((hasTop_restPoly k c).map (π.toRingHom.comp (C.comp C))) (by rw [eval_map_restPoly]; exact h)
  exact ⟨φ, h₁, h₂, fun r => (h₃ r).trans (by rw [coeff_map, coeff_restPoly]; rfl)⟩

/-- A homomorphism out of the second larger term with the values of the plane. -/
theorem exists_secondZero (h : π (middlePoly (firstRoot k c) (secondRoot k c)) = 0) :
    ∃ ψ : SquareRing k 1 1 0 →ₐ[k] U, ψ (leftValue k 1 1 0 (.inr 0)) = -π (betweenRoot k c) ∧
      ψ (rightValue k 1 1 0 (.inl 0)) = -π (C (C (firstRoot k c))) ∧
      ψ (rightValue k 1 1 0 (.inr 0)) = -π (C (C (secondRoot k c))) := by
  obtain ⟨ψ, h₁, h₂, h₃⟩ := exists_strandHomZero (k := k) (β := π (betweenRoot k c))
    (γ := π (C (C (firstRoot k c)))) (hasTop_X_sub_C (π (C (C (secondRoot k c))))) (by
      rw [eval_mul, eval_sub, eval_X, eval_C, eval_sub, eval_X, eval_C, ← h, middlePoly, map_mul,
        map_sub π, map_sub π, betweenRoot, map_sub π, map_add, map_add, map_add]
      ring)
  exact ⟨ψ, h₁, h₂, (h₃ 0).trans (by simp)⟩

/-- A homomorphism out of the second smaller term with the values of the plane. -/
theorem exists_secondOne (h : π (X - C (C (firstRoot k c))) = 0) :
    ∃ ψ : SquareRing k 1 1 1 →ₐ[k] U, ψ (leftValue k 1 1 1 (.inr 0)) = -π (betweenRoot k c) ∧
      ψ (rightValue k 1 1 1 (.inl 0)) = -π (C (C (firstRoot k c))) ∧
      ψ (rightValue k 1 1 1 (.inr 0)) = -π (C (C (secondRoot k c))) := by
  obtain ⟨ψ, h₁, h₂, h₃⟩ := exists_strandHomOne (k := k) (β := π (betweenRoot k c))
    (γ := π (C (C (firstRoot k c)))) le_rfl (hasTop_X_sub_C (π (C (C (secondRoot k c))))) (by
      rw [map_sub π] at h
      rw [eval_sub, eval_X, eval_C, betweenRoot, map_sub π, map_add, map_add, map_add]
      linear_combination -h)
  exact ⟨ψ, h₁, h₂, (h₃ 0).trans (by simp)⟩

end Lift

theorem neitherHom_middlePoly :
    neitherHom k c (middlePoly (firstRoot k c) (secondRoot k c)) = 0 := by
  rw [neitherHom_apply, AdjoinRoot.mk_self, map_zero]

theorem sndHom_middlePoly : sndHom k c (middlePoly (firstRoot k c) (secondRoot k c)) = 0 := by
  rw [sndHom_apply, AdjoinRoot.mk_self, map_zero]

variable (k c) in
/-- The term with neither smaller term at its vertex. -/
theorem exists_vertexLift_neither :
    ∃ F : Vertex k c (termZero c) (termZero 1) →ₐ[k] NeitherTerm k c,
      ∀ t, F (planeEval k c _ _ t) = neitherHom k c t := by
  obtain ⟨φ, a₁, a₂, a₃⟩ := exists_firstZero (neitherHom k c) (by
    rw [neitherHom_apply, map_mul (AdjoinRoot.mk _), map_sub, mk_betweenRoot, AdjoinRoot.mk_C,
      AdjoinRoot.mk_C]
    exact neitherMk_eq_zero_of_dvd _ _ _ dvd_rfl)
  obtain ⟨ψ, b₁, b₂, b₃⟩ := exists_secondZero (neitherHom k c) neitherHom_middlePoly
  exact exists_vertexLift (i := termZero c) (j := termZero 1) _ φ ψ a₁ a₂ a₃ b₁ b₂ b₃

variable (k c) in
/-- The term with the smaller term second at its vertex. -/
theorem exists_vertexLift_fst :
    ∃ F : Vertex k c (termZero c) (termOne le_rfl) →ₐ[k] FstTerm k c,
      ∀ t, F (planeEval k c _ _ t) = fstHom k c t := by
  obtain ⟨φ, a₁, a₂, a₃⟩ := exists_firstZero (fstHom k c) (by
    rw [fstHom_apply, map_mul (aeval (C (firstRoot k c))), map_sub (aeval (R := (EndRing k c)[X])
        (C (firstRoot k c))),
      betweenRoot, map_sub (aeval (R := (EndRing k c)[X]) (C (firstRoot k c))), aeval_C,
      aeval_C, aeval_C, aeval_X, map_add]
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    exact mk_eq_zero_of_dvd ⟨1, by rw [highTarget]; ring⟩)
  obtain ⟨ψ, b₁, b₂, b₃⟩ := exists_secondOne (fstHom k c) (by
    rw [fstHom_apply, map_sub (aeval (R := (EndRing k c)[X]) (C (firstRoot k c))), aeval_X, aeval_C,
        Algebra.algebraMap_self, RingHom.id_apply,
      sub_self, map_zero])
  exact exists_vertexLift (i := termZero c) (j := termOne le_rfl) _ φ ψ a₁ a₂ a₃ b₁ b₂ b₃

variable (k c) in
/-- The term with the smaller term first at its vertex. -/
theorem exists_vertexLift_snd (hc : 1 ≤ c) :
    ∃ F : Vertex k c (termOne hc) (termZero 1) →ₐ[k] SndTerm k c,
      ∀ t, F (planeEval k c _ _ t) = sndHom k c t := by
  obtain ⟨φ, a₁, a₂, a₃⟩ := exists_firstOne (sndHom k c) hc (by
    rw [sndHom_apply, AdjoinRoot.mk_C]
    exact sndMk_eq_zero_of_dvd _ _ _ dvd_rfl)
  obtain ⟨ψ, b₁, b₂, b₃⟩ := exists_secondZero (sndHom k c) sndHom_middlePoly
  exact exists_vertexLift (i := termOne hc) (j := termZero 1) _ φ ψ a₁ a₂ a₃ b₁ b₂ b₃

/-- A homomorphism out of a term of the crossing with the values of `Q[β]`. -/
theorem exists_mergedLift {i : Fin (min (c + 1) 1 + 1)} {U : Type} [CommRing U] [Algebra k U]
    (π : (EndRing k c)[X] →ₐ[k] U) (φ : SquareRing k (c + 1) 1 i →ₐ[k] U)
    (hβ : φ (leftValue k (c + 1) 1 i (.inr 0)) = -π X)
    (hγ : φ (rightValue k (c + 1) 1 i (.inl 0)) = -π (C (firstRoot k c)))
    (hD : ∀ r : Fin (c + 1), φ (rightValue k (c + 1) 1 i (.inr r)) =
      ((mergedPoly k c).map (π.toRingHom.comp C)).coeff r) :
    ∃ F : MergedTerm k c i →ₐ[k] U, ∀ P, F (mergedEval k c i P) = π P := by
  have hbal : ∀ y, φ (rightValue k (c + 1) 1 i y) = π.comp CAlgHom (endVar k c y) := by
    rintro (r | r)
    · obtain rfl := Subsingleton.elim r 0
      rw [hγ, firstRoot, C_neg, map_neg π, neg_neg]
      rfl
    · rw [hD, coeff_map]
      rfl
  refine ⟨Balanced.lift _ _ φ (π.comp CAlgHom) hbal, fun P => AlgHom.congr_fun (φ₁ :=
    (Balanced.lift _ _ φ (π.comp CAlgHom) hbal).comp (mergedEval k c i)) ?_ P⟩
  refine Polynomial.algHom_ext' (MvPolynomial.algHom_ext fun y => ?_) ?_
  · show Balanced.lift _ _ φ (π.comp CAlgHom) hbal (mergedEval k c i (C (MvPolynomial.X y))) = _
    rw [mergedEval_C, Balanced.lift_right]
  · show Balanced.lift _ _ φ (π.comp CAlgHom) hbal (mergedEval k c i X) = π X
    rw [mergedEval_X, map_neg, Balanced.lift_left, hβ, neg_neg]

variable (k c) in
/-- The larger term of the crossing as `Q[β] / (lowTarget)`. -/
theorem exists_mergedLift_low :
    ∃ F : MergedTerm k c (termZero (c + 1)) →ₐ[k]
        Low (firstRoot k c) (secondRoot k c) (restPoly k c),
      ∀ P, F (mergedEval k c _ P) = Ideal.Quotient.mk _ P := by
  set π : (EndRing k c)[X] →ₐ[k] Low (firstRoot k c) (secondRoot k c) (restPoly k c) :=
    Ideal.Quotient.mkₐ k _
  obtain ⟨φ, h₁, h₂, h₃⟩ := exists_strandHomZero (k := k) (β := π X)
    (γ := π (C (firstRoot k c))) ((hasTop_mergedPoly k c).map (π.toRingHom.comp C)) (by
      rw [eval_mul, eval_sub, eval_X, eval_C,
        show eval (π X) ((mergedPoly k c).map (π.toRingHom.comp C)) = π (mergedPoly k c) from
          eval_map_C k c π.toRingHom _, ← map_sub, ← map_mul]
      exact mk_eq_zero_of_dvd dvd_rfl)
  exact exists_mergedLift (i := termZero (c + 1)) π φ h₁ h₂ h₃

variable (k c) in
/-- The smaller term of the crossing as `Q[β] / (highTarget)`. -/
theorem exists_mergedLift_high :
    ∃ F : MergedTerm k c (mergedOne c) →ₐ[k] High (secondRoot k c) (restPoly k c),
      ∀ P, F (mergedEval k c _ P) = Ideal.Quotient.mk _ P := by
  set π : (EndRing k c)[X] →ₐ[k] High (secondRoot k c) (restPoly k c) := Ideal.Quotient.mkₐ k _
  obtain ⟨φ, h₁, h₂, h₃⟩ := exists_strandHomOne (k := k) (β := π X)
    (γ := π (C (firstRoot k c))) (Nat.le_add_left 1 c)
    ((hasTop_mergedPoly k c).map (π.toRingHom.comp C)) (by
      rw [show eval (π X) ((mergedPoly k c).map (π.toRingHom.comp C)) = π (mergedPoly k c) from
          eval_map_C k c π.toRingHom _]
      exact mk_eq_zero_of_dvd dvd_rfl)
  exact exists_mergedLift (i := mergedOne c) π φ h₁ h₂ h₃

end Soergel.Singular.Base
