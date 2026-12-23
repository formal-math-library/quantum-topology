import Canon.Lemmas.MainEquivalence.OpenCell.Minors
import Canon.MainEquivalence.SliceDatum
import Canon.MainEquivalence.WeightMatrices

/-!
# The conditions of a slice, weight by weight

Let a connection under the centraliser of a cocharacter `l` have no horizontal matrices of weights
other than zero. Two matrices of weights `1` and `-1` that are not exact among the matrices of their
weight give a slice.

## Main result

* `MainEquivalence.isSliceDatum_of_forall_ne`
-/

noncomputable section

universe u

open AlgebraicGeometry HopfAlgebra PositiveGradedBialgebra SatakeTheory.Parabolic TrivSqZeroExt Matrix

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ} {n : ℕ}
  (V : WeightRep P.torus n) {l : Λ →+ ℤ} {F : Type u} [Field F] [Algebra k F] {d : Derivation k F F}

/-- A multiple of a matrix of weight `w` that is not exact is exact only if it is zero. -/
theorem eq_zero_of_matrixDerivative {C : Matrix (Fin n) (Fin n) F} (hC : C ∈ V.weightMatrices l F 0)
    (h0 : ∀ w ≠ 0, ∀ Y ∈ V.weightMatrices l F w, matrixDerivative d C Y = 0 → Y = 0) {w : ℤ}
    {A : Matrix (Fin n) (Fin n) F} (hA : A ∈ V.weightMatrices l F w)
    (hA' : ∀ Y ∈ V.weightMatrices l F w, matrixDerivative d C Y ≠ A) {Y : Matrix (Fin n) (Fin n) F}
    {a : F} (ha : d a = 0) (hY : ∀ i j, l (V.χ i) = l (V.χ j) → Y i j = 0)
    (h : Y.map d = C * Y - Y * C + a • A) : Y = 0 ∧ a = 0 := by
  let p (v : ℤ) (Z : Matrix (Fin n) (Fin n) F) : Matrix (Fin n) (Fin n) F :=
    of fun i j ↦ if l (V.χ i) = l (V.χ j) + v then Z i j else 0
  have hp v Z : p v Z ∈ V.weightMatrices l F v := fun i j hij ↦ if_neg hij
  have hpd v : matrixDerivative d C (p v Y) = p v (a • A) := by
    ext i j
    have h₁ m : C i m * p v Y m j = if l (V.χ i) = l (V.χ j) + v then C i m * Y m j else 0 := by
      by_cases hm : l (V.χ i) = l (V.χ m)
      · simp [p, hm]
      · simp [hC i m (by simpa using hm)]
    have h₂ m : p v Y i m * C m j = if l (V.χ i) = l (V.χ j) + v then Y i m * C m j else 0 := by
      by_cases hm : l (V.χ m) = l (V.χ j)
      · simp [p, hm]
      · simp [hC m j (by simpa using hm)]
    have h₃ := congrFun (congrFun h i) j
    simp only [Matrix.add_apply, Matrix.sub_apply, map_apply, mul_apply] at h₃
    change d (p v Y i j) - ((∑ m, C i m * p v Y m j) - ∑ m, p v Y i m * C m j) = p v (a • A) i j
    rw [Finset.sum_congr rfl fun m _ ↦ h₁ m, Finset.sum_congr rfl fun m _ ↦ h₂ m]
    by_cases hij : l (V.χ i) = l (V.χ j) + v
    · simp [p, hij, h₃]
    · simp [p, hij]
  have hv {v} (hv : v ≠ 0) (h' : v ≠ w ∨ a = 0) : p v Y = 0 := by
    refine h0 v hv _ (hp v Y) ((hpd v).trans (Matrix.ext fun i j ↦ ite_eq_right_iff.2 fun hij ↦ ?_))
    refine h'.elim (fun h' ↦ ?_) fun h' ↦ by simp [h']
    simp [hA i j (by simpa [hij] using h')]
  have ha0 : a = 0 := by
    by_contra ha0
    refine hA' (a⁻¹ • p w Y) (Submodule.smul_mem _ _ (hp w Y)) ?_
    have h₁ : matrixDerivative d C (a⁻¹ • p w Y) = a⁻¹ • matrixDerivative d C (p w Y) := by
      ext i j
      simp [matrixDerivative, Derivation.leibniz, Derivation.leibniz_inv, ha, mul_sub]
    rw [h₁, hpd]
    ext i j
    by_cases hij : l (V.χ i) = l (V.χ j) + w
    · simp [p, hij, ha0]
    · simp [p, hij, hA i j hij]
  refine ⟨Matrix.ext fun i j ↦ ?_, ha0⟩
  by_cases hij : l (V.χ i) = l (V.χ j)
  · exact hY i j hij
  · simpa [p] using congrFun (congrFun (hv (sub_ne_zero.2 hij) (.inr ha0)) i) j

/-- **The conditions of a slice**, weight by weight. -/
theorem isSliceDatum_of_forall_ne {c : Points k H (DualNumber F)}
    (hc : pointsMap k H (fstHom k F F) c = 1)
    (hc' : ∀ f ∈ fixedIdeal (innerAction P.torus) l, pointHom c f = 0)
    (hle : ∀ m : Points k H F, (∀ f ∈ fixedIdeal (innerAction P.torus) l, pointHom m f = 0) →
      ∀ x : Λ →+ ℤ, (∀ f ∈ attractorIdeal (innerAction P.torus) x, pointHom (gauge d c m) f = 0) →
        attractorIdeal (innerAction P.torus) x ≤ fixedIdeal (innerAction P.torus) l)
    (h0 : ∀ w ≠ 0, ∀ Y ∈ V.weightMatrices l F w,
      matrixDerivative d ((V.mat c).map snd) Y = 0 → Y = 0)
    {A B : Matrix (Fin n) (Fin n) F} (hA : A ∈ V.weightMatrices l F 1)
    (hA' : ∀ Y ∈ V.weightMatrices l F 1, matrixDerivative d ((V.mat c).map snd) Y ≠ A)
    (hB : B ∈ V.weightMatrices l F (-1))
    (hB' : ∀ Y ∈ V.weightMatrices l F (-1), matrixDerivative d ((V.mat c).map snd) Y ≠ B) :
    IsSliceDatum V d l c A B := by
  have hC : (V.mat c).map snd ∈ V.weightMatrices l F 0 := fun i j hij ↦ congrArg snd
    (hc' _ (Ideal.subset_span ⟨_, by rw [map_sub, sub_ne_zero]; simpa using hij,
      V.c_mem_grading i j⟩))
  exact
    { fst_eq_one := hc
      mem_levi := hc'
      weight_A := hA
      weight_B := fun i j hij ↦ hB i j (by omega)
      attractorIdeal_le := hle
      not_exact_A := fun Y a ha hY h ↦
        eq_zero_of_matrixDerivative V hC h0 hA hA' ha (fun i j hij ↦ hY i j hij.le) h
      not_exact_B := fun Y a ha hY h ↦
        eq_zero_of_matrixDerivative V hC h0 hB hB' ha (fun i j hij ↦ hY i j hij.ge) h }

end MainEquivalence
