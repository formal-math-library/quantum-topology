/-
The inner product of covariant tensors in an orthonormal basis.
-/
import Canon.Lemmas.Links3.Riemannian.CovariantDerivative
import Canon.Published3.Riemannian.TensorInner
import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-!
# The inner product of tensors in an orthonormal basis

* `Published3.Riemannian.CovariantTensor.exists_orthonormal`: a positive definite symmetric form has
  an orthonormal basis.
* `Published3.Riemannian.CovariantTensor.tensorInner_eq_sum`: the inner product of two tensors is
  the sum of the products of their components in an orthonormal basis.
* `Published3.Riemannian.CovariantTensor.tensorNormSq_nonneg`, `tensorNormSq_eq_zero_iff`: it is
  positive definite.
-/

namespace Published3.Riemannian.CovariantTensor

variable {n m : ℕ}
  {g : EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
  {y : EuclideanSpace ℝ (Fin n)}

/-- A bilinear form in terms of the coordinates of both vectors. -/
theorem form_eq_sum (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    B u v = ∑ i, ∑ j, u i * v j * B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  conv_lhs => rw [← sum_smul_single u, ← sum_smul_single v]
  simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The inverse metric in terms of an orthonormal basis. -/
theorem inverseMetric_eq_sum {b : Fin n → EuclideanSpace ℝ (Fin n)}
    (hb : ∀ i j, g y (b i) (b j) = if i = j then 1 else 0) (i j : Fin n) :
    inverseMetric g y i j = ∑ k, b k i * b k j := by
  set G : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j => g y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) with hG
  set B : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun k i => b k i with hB
  have h1 : B * (G * B.transpose) = 1 := by
    ext k l
    rw [Matrix.one_apply, ← hb k l, form_eq_sum]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, hG, hB, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h2 : G * (B.transpose * B) = 1 := by
    rw [← mul_assoc]
    exact mul_eq_one_comm.1 h1
  rw [inverseMetric, ← hG, Matrix.inv_eq_right_inv h2, Matrix.mul_apply]
  rfl

/-- A positive definite symmetric form has an orthonormal basis. -/
theorem exists_orthonormal (hs : ∀ u v, g y u v = g y v u) (hp : ∀ u, u ≠ 0 → 0 < g y u u) :
    ∃ b : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)),
      ∀ i j, g y (b i) (b j) = if i = j then 1 else 0 := by
  let B : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin n)) :=
    LinearMap.mk₂ ℝ (fun u v => g y u v) (by simp) (by simp) (by simp) (by simp)
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis (B := B) ⟨fun u v => hs u v⟩
  let w := v.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)))
  have hw : ∀ i j, i ≠ j → g y (w i) (w j) = 0 := fun i j hij => by
    have := hv (i := (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n))).symm i)
      (j := (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n))).symm j) (by simpa using hij)
    simpa [w, B] using this
  have hpos : ∀ i, 0 < g y (w i) (w i) := fun i => hp _ (w.ne_zero i)
  refine ⟨w.unitsSMul fun i => Units.mk0 (√(g y (w i) (w i)))⁻¹
    (inv_ne_zero (Real.sqrt_pos.2 (hpos i)).ne'), fun i j => ?_⟩
  rw [Module.Basis.unitsSMul_apply, Module.Basis.unitsSMul_apply, Units.smul_def, Units.smul_def,
    Units.val_mk0, Units.val_mk0, map_smul, map_smul, _root_.smul_apply, smul_eq_mul, smul_eq_mul]
  rcases eq_or_ne i j with rfl | hij
  · rw [if_pos rfl]
    have h := Real.mul_self_sqrt (hpos i).le
    have h0 := (Real.sqrt_pos.2 (hpos i)).ne'
    field_simp
    rw [sq, h]
  · rw [if_neg hij, hw i j hij, mul_zero, mul_zero]

/-- In an orthonormal basis the inner product of tensors is the sum of the products of all
components. -/
theorem tensorInner_eq_sum {b : Fin n → EuclideanSpace ℝ (Fin n)}
    (hb : ∀ i j, g y (b i) (b j) = if i = j then 1 else 0) (S T : CovariantTensor n m) :
    tensorInner g S T y =
      ∑ K : Fin m → Fin n, S.toForm y (fun s => b (K s)) * T.toForm y fun s => b (K s) := by
  have h1 : ∀ I J : Fin m → Fin n, ∏ s, inverseMetric g y (I s) (J s) =
      ∑ K : Fin m → Fin n, (∏ s, b (K s) (I s)) * ∏ s, b (K s) (J s) := fun I J => by
    simp only [inverseMetric_eq_sum hb, Finset.prod_univ_sum, Fintype.piFinset_univ,
      Finset.prod_mul_distrib]
  calc tensorInner g S T y
      = ∑ I : Fin m → Fin n, ∑ K : Fin m → Fin n, ∑ J : Fin m → Fin n,
          (S I y * ∏ s, b (K s) (I s)) * (T J y * ∏ s, b (K s) (J s)) := by
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun J _ => ?_
        rw [h1, Finset.sum_mul]
        exact Finset.sum_congr rfl fun K _ => by ring
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun K _ => ?_
        rw [toForm_apply, toForm_apply, Finset.sum_mul_sum]

/-- A positive definite symmetric form in terms of its products with the standard basis. -/
theorem sum_inverseMetric_form (hs : ∀ u v, g y u v = g y v u) (hp : ∀ u, u ≠ 0 → 0 < g y u u)
    (w w' : EuclideanSpace ℝ (Fin n)) :
    ∑ l, ∑ d, inverseMetric g y l d *
      (g y w (EuclideanSpace.single l 1) * g y w' (EuclideanSpace.single d 1)) = g y w w' := by
  obtain ⟨b, hb⟩ := exists_orthonormal hs hp
  have hr : g y w w' = ∑ k, g y w (b k) * g y w' (b k) := by
    have h : ∀ k, g y w' (b k) = b.repr w' k := fun k => by
      conv_lhs => rw [← b.sum_repr w', map_sum]
      simp [hb]
    conv_lhs => rw [← b.sum_repr w', map_sum]
    simp [h, mul_comm]
  have he : ∀ w k, g y w (b k) = ∑ l, b k l * g y w (EuclideanSpace.single l 1) := fun w k => by
    conv_lhs => rw [← sum_smul_single (b k), map_sum]
    simp
  rw [hr]
  simp only [inverseMetric_eq_sum hb, he, Finset.sum_mul]
  rw [Finset.sum_comm]
  calc _ = ∑ d, ∑ l, ∑ k, b k l * g y w (EuclideanSpace.single l 1) *
        (b k d * g y w' (EuclideanSpace.single d 1)) :=
        Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun l _ =>
          Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ k, ∑ l, ∑ d, b k l * g y w (EuclideanSpace.single l 1) *
        (b k d * g y w' (EuclideanSpace.single d 1)) := by
        rw [Finset.sum_comm]
        conv_rhs => rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ => Finset.sum_comm
    _ = _ := by simp only [Finset.mul_sum]

/-- The squared norm of a tensor is not negative. -/
theorem tensorNormSq_nonneg (hs : ∀ u v, g y u v = g y v u) (hp : ∀ u, u ≠ 0 → 0 < g y u u)
    (S : CovariantTensor n m) : 0 ≤ tensorNormSq g S y := by
  obtain ⟨b, hb⟩ := exists_orthonormal hs hp
  rw [tensorNormSq, tensorInner_eq_sum hb]
  exact Finset.sum_nonneg fun K _ => mul_self_nonneg _

/-- The norm of a tensor is zero only for the tensor zero. -/
theorem tensorNormSq_eq_zero_iff (hs : ∀ u v, g y u v = g y v u)
    (hp : ∀ u, u ≠ 0 → 0 < g y u u) (S : CovariantTensor n m) :
    tensorNormSq g S y = 0 ↔ ∀ I, S I y = 0 := by
  obtain ⟨b, hb⟩ := exists_orthonormal hs hp
  rw [tensorNormSq, tensorInner_eq_sum hb, Finset.sum_eq_zero_iff_of_nonneg fun K _ =>
    mul_self_nonneg _]
  refine ⟨fun h I => ?_, fun h K _ => by simp [toForm_apply, h]⟩
  have h0 : S.toForm y = 0 :=
    Module.Basis.ext_multilinear (fun _ => b) fun K => mul_self_eq_zero.1 (h K (Finset.mem_univ K))
  rw [← toForm_single S, h0, _root_.zero_apply]

/-- The inner product of two four-tensors as a sum over eight indices. -/
theorem tensorInner_four (S T : CovariantTensor n 4) :
    tensorInner g S T y = ∑ i, ∑ j, ∑ k, ∑ l, ∑ a, ∑ b, ∑ c, ∑ d,
      inverseMetric g y i a * (inverseMetric g y j b * (inverseMetric g y k c *
        (inverseMetric g y l d * (S ![i, j, k, l] y * T ![a, b, c, d] y)))) := by
  have h0 : (default : Fin 0 → Fin n) = ![] := Subsingleton.elim _ _
  simp only [tensorInner, sum_cons, Fin.prod_univ_succ,
    Fin.cons_zero, Fin.cons_succ, Finset.univ_unique, Finset.sum_singleton, h0,
    Finset.prod_singleton, Fin.default_eq_zero, mul_assoc]
  rfl

/-- A sum over five indices in which the first is taken after the three next ones. -/
theorem sum_comm_five (F : Fin n → Fin n → Fin n → Fin n → Fin n → ℝ) :
    ∑ l, ∑ a, ∑ b, ∑ c, ∑ d, F l a b c d = ∑ a, ∑ b, ∑ c, ∑ l, ∑ d, F l a b c d := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_comm

/-- A sum over five indices in which the third and the fourth are taken after the first and second.
-/
theorem sum_comm_five' (F : Fin n → Fin n → Fin n → Fin n → Fin n → ℝ) :
    ∑ j, ∑ k, ∑ a, ∑ b, ∑ c, F j k a b c = ∑ a, ∑ j, ∑ b, ∑ k, ∑ c, F j k a b c := by
  rw [Finset.sum_congr rfl fun j _ => Finset.sum_comm, Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm

end Published3.Riemannian.CovariantTensor
