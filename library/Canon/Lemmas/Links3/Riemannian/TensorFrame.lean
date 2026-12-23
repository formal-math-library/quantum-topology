/-
Contractions of tensors in an orthonormal frame, and Hamilton's estimate.
-/
import Canon.Lemmas.Links3.Riemannian.StarNotation
import Canon.Published3.Riemannian.TensorInner
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Matrix.Order

/-!
# Tensors in an orthonormal frame

Where the metric is positive definite the matrix `g^{ij}` is `P Pᵀ`, and the columns of `P` are an
orthonormal frame. In the components with respect to this frame the inner product of two tensors is
the sum of the products of their components, and contraction sums over equal indices. This gives
`|A ⊗ B| = |A| |B|` and the estimate `|C| ≤ c |A| |B|` for a tensor `C` of the form `A * B`, with a
constant `c` that depends neither on the point nor on the parameter
(`Published3.Riemannian.IsStarProduct.exists_le`).
-/

namespace Published3.Riemannian

section Frame

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- The components of a tensor with respect to the frame given by the columns of the matrix `P`. -/
def frameComponents (P : Matrix κ κ ℝ) (A : (ι → κ) → ℝ) (K : ι → κ) : ℝ :=
  ∑ I : ι → κ, (∏ i, P (I i) (K i)) * A I

/-- A sum over families of a product is the product of the sums. -/
theorem sum_prod_eq_prod_sum (f : ι → κ → ℝ) : ∑ K : ι → κ, ∏ i, f i (K i) = ∏ i, ∑ c, f i c := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

/-- The inner product of two tensors in an orthonormal frame. -/
theorem sum_sum_eq_sum_frameComponents {P H : Matrix κ κ ℝ} (h : H = P * P.transpose)
    (A B : (ι → κ) → ℝ) :
    ∑ I, ∑ J, (∏ i, H (I i) (J i)) * (A I * B J) =
      ∑ K, frameComponents P A K * frameComponents P B K := by
  have h1 : ∀ K, frameComponents P A K * frameComponents P B K =
      ∑ I, ∑ J, (∏ i, P (I i) (K i) * P (J i) (K i)) * (A I * B J) := by
    intro K
    rw [frameComponents, frameComponents, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
    rw [Finset.prod_mul_distrib]
    ring
  rw [Finset.sum_congr rfl fun K _ => h1 K]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [← Finset.sum_mul, sum_prod_eq_prod_sum fun i c => P (I i) c * P (J i) c]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [h, Matrix.mul_apply]
  rfl

end Frame

variable {n : ℕ}

section Point

variable {g : EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
  {y : EuclideanSpace ℝ (Fin n)} {P : Matrix (Fin n) (Fin n) ℝ}

/-- The matrix of the components of a positive definite metric is positive definite. -/
theorem posDef_gram (hs : ∀ u v, g y u v = g y v u) (hp : ∀ u, u ≠ 0 → 0 < g y u u) :
    (Matrix.of fun i j => g y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · ext i j
    exact hs _ _
  · have hx' : WithLp.toLp 2 x ≠ 0 := fun h => hx (by simpa using congrArg WithLp.ofLp h)
    have hsum : WithLp.toLp 2 x = ∑ i, x i • EuclideanSpace.single i (1 : ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    have := hp _ hx'
    rw [hsum] at this
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul] at this
    simp only [Finset.mul_sum] at this
    rw [Finset.sum_comm] at this
    simpa [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_comm, mul_left_comm] using this

/-- Where the metric is positive definite there is an orthonormal frame. -/
theorem exists_inverseMetric_eq (hs : ∀ u v, g y u v = g y v u)
    (hp : ∀ u, u ≠ 0 → 0 < g y u u) :
    ∃ P : Matrix (Fin n) (Fin n) ℝ, inverseMetric g y = P * P.transpose := by
  open scoped MatrixOrder in
  obtain ⟨B, hB⟩ :=
    CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (posDef_gram hs hp).inv.posSemidef.nonneg
  exact ⟨B.transpose, by simpa [inverseMetric, Matrix.star_eq_conjTranspose] using hB⟩

/-- In an orthonormal frame a contraction is a sum over equal indices. -/
theorem frameComponents_contraction (h : inverseMetric g y = P * P.transpose) {m k r : ℕ}
    (σ : Fin m ≃ Fin k ⊕ Fin r ⊕ Fin r) (A : CovariantTensor n m) (K : Fin k → Fin n) :
    frameComponents P (fun I => contraction g σ A I y) K =
      ∑ u : Fin r → Fin n,
        frameComponents P (fun I => A I y) fun i => Sum.elim K (Sum.elim u u) (σ i) := by
  have e : ∀ u : Fin r → Fin n,
      frameComponents P (fun I => A I y) (fun i => Sum.elim K (Sum.elim u u) (σ i)) =
      ∑ I : Fin k → Fin n, ∑ p : Fin r → Fin n, ∑ q : Fin r → Fin n,
        ((∏ i, P (I i) (K i)) * ∏ s, (P (p s) (u s) * P (q s) (u s))) *
          A (fun i => Sum.elim I (Sum.elim p q) (σ i)) y := by
    intro u
    rw [frameComponents, ← (Equiv.arrowCongr σ (Equiv.refl (Fin n))).symm.sum_comp,
      ← (Equiv.sumArrowEquivProdArrow (Fin k) (Fin r ⊕ Fin r) (Fin n)).symm.sum_comp,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [← (Equiv.sumArrowEquivProdArrow (Fin r) (Fin r) (Fin n)).symm.sum_comp,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    have hf : ∀ i, ((Equiv.arrowCongr σ (Equiv.refl (Fin n))).symm
        ((Equiv.sumArrowEquivProdArrow (Fin k) (Fin r ⊕ Fin r) (Fin n)).symm
          (I, (Equiv.sumArrowEquivProdArrow (Fin r) (Fin r) (Fin n)).symm (p, q)))) i =
        Sum.elim I (Sum.elim p q) (σ i) := fun i => rfl
    simp only [hf]
    congr 1
    rw [σ.prod_comp fun x => P (Sum.elim I (Sum.elim p q) x) (Sum.elim K (Sum.elim u u) x),
      Fintype.prod_sum_type, Fintype.prod_sum_type, Finset.prod_mul_distrib]
    rfl
  rw [Finset.sum_congr rfl fun u _ => e u, frameComponents, Finset.sum_comm]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [contraction, Finset.mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← Finset.sum_mul, ← Finset.mul_sum,
    sum_prod_eq_prod_sum fun s c => P (p s) c * P (q s) c, mul_assoc]
  congr 2
  refine Finset.prod_congr rfl fun s _ => ?_
  rw [h, Matrix.mul_apply]
  rfl

/-- The components of a tensor product in a frame are the products of the components. -/
theorem frameComponents_tensorProduct (P : Matrix (Fin n) (Fin n) ℝ) {a b : ℕ}
    (A : CovariantTensor n a) (B : CovariantTensor n b) (y : EuclideanSpace ℝ (Fin n))
    (K : Fin (a + b) → Fin n) :
    frameComponents P (fun I => tensorProduct A B I y) K =
      frameComponents P (fun I => A I y) (fun i => K (Fin.castAdd b i)) *
        frameComponents P (fun I => B I y) fun i => K (Fin.natAdd a i) := by
  rw [frameComponents, frameComponents, frameComponents, Finset.sum_mul_sum,
    ← (Fin.appendEquiv a b).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
  change (∏ i, P (Fin.append I J i) (K i)) * (A (fun s => Fin.append I J (Fin.castAdd b s)) y *
    B (fun s => Fin.append I J (Fin.natAdd a s)) y) = _
  simp only [Fin.prod_univ_add, Fin.append_left, Fin.append_right]
  ring

/-- The sum of the squares of the components in a frame. -/
def frameNormSq (P : Matrix (Fin n) (Fin n) ℝ) {m : ℕ} (A : CovariantTensor n m)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ K, frameComponents P (fun I => A I y) K ^ 2

/-- In an orthonormal frame the square of the norm of a tensor is the sum of the squares of its
components. -/
theorem tensorNormSq_eq_frameNormSq (h : inverseMetric g y = P * P.transpose) {m : ℕ}
    (A : CovariantTensor n m) : tensorNormSq g A y = frameNormSq P A y := by
  rw [tensorNormSq, tensorInner, sum_sum_eq_sum_frameComponents h, frameNormSq]
  simp only [sq]

/-- The contraction in `r` pairs of indices enlarges the square of the norm at most by the factor
`n ^ r`. -/
theorem frameNormSq_contraction_le (h : inverseMetric g y = P * P.transpose) {m k r : ℕ}
    (σ : Fin m ≃ Fin k ⊕ Fin r ⊕ Fin r) (A : CovariantTensor n m) :
    frameNormSq P (contraction g σ A) y ≤ (n : ℝ) ^ r * frameNormSq P A y := by
  have hinj : Function.Injective fun x : (Fin k → Fin n) × (Fin r → Fin n) =>
      fun i => Sum.elim x.1 (Sum.elim x.2 x.2) (σ i) := by
    rintro ⟨K, u⟩ ⟨K', u'⟩ h
    have h' : ∀ x, Sum.elim K (Sum.elim u u) x = Sum.elim K' (Sum.elim u' u') x := fun x => by
      simpa using congrFun h (σ.symm x)
    exact Prod.ext (funext fun i => h' (Sum.inl i)) (funext fun i => h' (Sum.inr (Sum.inl i)))
  calc ∑ K, frameComponents P (fun I => contraction g σ A I y) K ^ 2
      ≤ ∑ K : Fin k → Fin n, (n : ℝ) ^ r * ∑ u : Fin r → Fin n,
          frameComponents P (fun I => A I y) (fun i => Sum.elim K (Sum.elim u u) (σ i)) ^ 2 := by
        refine Finset.sum_le_sum fun K _ => ?_
        rw [frameComponents_contraction h]
        have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin r → Fin n)))
          (f := fun u => frameComponents P (fun I => A I y)
            fun i => Sum.elim K (Sum.elim u u) (σ i))
        simpa using this
    _ = (n : ℝ) ^ r * ∑ x : (Fin k → Fin n) × (Fin r → Fin n), frameComponents P
          (fun I => A I y) (fun i => Sum.elim x.1 (Sum.elim x.2 x.2) (σ i)) ^ 2 := by
        rw [← Finset.mul_sum, Fintype.sum_prod_type]
    _ ≤ (n : ℝ) ^ r * ∑ K, frameComponents P (fun I => A I y) K ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← Finset.sum_image (f := fun K => frameComponents P (fun I => A I y) K ^ 2)
          (fun x _ x' _ h => hinj h)]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _

/-- The norm of a tensor product is the product of the norms. -/
theorem frameNormSq_tensorProduct (P : Matrix (Fin n) (Fin n) ℝ) {a b : ℕ}
    (A : CovariantTensor n a) (B : CovariantTensor n b) (y : EuclideanSpace ℝ (Fin n)) :
    frameNormSq P (tensorProduct A B) y = frameNormSq P A y * frameNormSq P B y := by
  rw [frameNormSq, frameNormSq, frameNormSq, Finset.sum_mul_sum, ← (Fin.appendEquiv a b).sum_comp,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
  rw [frameComponents_tensorProduct, mul_pow]
  congr 3
  · funext i
    exact Fin.append_left I J i
  · funext i
    exact Fin.append_right I J i

end Point

variable {T : Type*} {g : T → EuclideanSpace ℝ (Fin n) →
  EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}

/-- A linear combination of contractions of `A` is bounded by a constant times `A`. -/
theorem IsContractionOf.exists_frameNormSq_le {m k : ℕ} {A : T → CovariantTensor n m}
    {C : T → CovariantTensor n k} (hC : IsContractionOf g A C) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ t y P, inverseMetric (g t) y = P * P.transpose →
      frameNormSq P (C t) y ≤ c * frameNormSq P (A t) y := by
  refine Submodule.span_induction (p := fun C _ => ∃ c : ℝ, 0 ≤ c ∧ ∀ t y P,
    inverseMetric (g t) y = P * P.transpose →
      frameNormSq P (C t) y ≤ c * frameNormSq P (A t) y) ?_ ?_ ?_ ?_ hC
  · rintro _ ⟨r, σ, rfl⟩
    exact ⟨(n : ℝ) ^ r, by positivity, fun t y P h => frameNormSq_contraction_le h σ (A t)⟩
  · refine ⟨0, le_rfl, fun t y P _ => ?_⟩
    simp [frameNormSq, frameComponents]
  · rintro B C _ _ ⟨b, hb, hB⟩ ⟨c, hc, hC⟩
    refine ⟨2 * (b + c), by positivity, fun t y P h => ?_⟩
    have h1 : frameNormSq P ((B + C) t) y ≤
        2 * (frameNormSq P (B t) y + frameNormSq P (C t) y) := by
      rw [frameNormSq, frameNormSq, frameNormSq, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun K _ => ?_
      have : frameComponents P (fun I => (B + C) t I y) K =
          frameComponents P (fun I => B t I y) K + frameComponents P (fun I => C t I y) K := by
        simp only [frameComponents, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      rw [this]
      exact add_sq_le
    linarith [hB t y P h, hC t y P h]
  · rintro a B _ ⟨b, hb, hB⟩
    refine ⟨a ^ 2 * b, by positivity, fun t y P h => ?_⟩
    have h1 : frameNormSq P ((a • B) t) y = a ^ 2 * frameNormSq P (B t) y := by
      rw [frameNormSq, frameNormSq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun K _ => ?_
      have : frameComponents P (fun I => (a • B) t I y) K =
          a * frameComponents P (fun I => B t I y) K := by
        simp only [frameComponents, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun I _ => by ring
      rw [this, mul_pow]
    rw [h1, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hB t y P h) (sq_nonneg a)

/-- **Hamilton's estimate**: for a tensor `C` of the form `A * B` there is a constant `c` with
`|C|² ≤ c |A|² |B|²` at all points and for all parameters at which the metric is positive
definite. -/
theorem IsStarProduct.exists_le {a b k : ℕ} {A : T → CovariantTensor n a}
    {B : T → CovariantTensor n b} {C : T → CovariantTensor n k} (hC : IsStarProduct g A B C) :
    ∃ c : ℝ, ∀ t y, (∀ u v, g t y u v = g t y v u) → (∀ u, u ≠ 0 → 0 < g t y u u) →
      tensorNormSq (g t) (C t) y ≤
        c * tensorNormSq (g t) (A t) y * tensorNormSq (g t) (B t) y := by
  obtain ⟨c, _, h⟩ := IsContractionOf.exists_frameNormSq_le hC
  refine ⟨c, fun t y hs hp => ?_⟩
  obtain ⟨P, hP⟩ := exists_inverseMetric_eq hs hp
  rw [tensorNormSq_eq_frameNormSq hP, tensorNormSq_eq_frameNormSq hP,
    tensorNormSq_eq_frameNormSq hP, mul_assoc, ← frameNormSq_tensorProduct]
  exact h t y P hP

end Published3.Riemannian
