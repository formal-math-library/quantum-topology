/-
A positive eigenvector of a symmetric matrix with entries `≥ 0` gives the norm.
-/
import Canon.Lemmas.Matrix.FinsuppOpNorm

/-!
# The eigenvalue of a positive eigenvector

If a real symmetric matrix with entries `≥ 0` on a finite nonempty index type has a strictly
positive eigenvector with eigenvalue `δ`, then `δ` is not negative, it bounds the absolute value
of every real and complex eigenvalue, it is the Perron root and it is the `ℓ²` operator norm.
This is how the loop parameter of a planar algebra is recognised as the norm of its principal
graph.  When the graph of the matrix is connected, such an eigenvector exists and is unique up to
a positive factor.
-/

open Matrix

namespace PlanarEmbedding

variable {V : Type*} [Fintype V] [Nonempty V] {A : Matrix V V ℝ} {d : V → ℝ} {δ : ℝ}

/-- The eigenvalue of a strictly positive eigenvector of a matrix with entries `≥ 0` is not
negative. -/
theorem eigenvalue_nonneg_of_pos_eigenvector (hA : ∀ i j, 0 ≤ A i j) (hd : ∀ i, 0 < d i)
    (h : A *ᵥ d = δ • d) : 0 ≤ δ := by
  obtain ⟨i⟩ := ‹Nonempty V›
  have h2 : 0 ≤ (A *ᵥ d) i := Finset.sum_nonneg fun j _ => mul_nonneg (hA i j) (hd j).le
  rw [h, Pi.smul_apply, smul_eq_mul] at h2
  exact nonneg_of_mul_nonneg_left h2 (hd i)

/-- The eigenvalue of a strictly positive eigenvector bounds the absolute value of every real
eigenvalue. -/
theorem abs_eigenvalue_le_of_pos_eigenvector (hA : ∀ i j, 0 ≤ A i j) (hd : ∀ i, 0 < d i)
    (h : A *ᵥ d = δ • d) {μ : ℝ} {w : V → ℝ} (hw : w ≠ 0) (hμ : A *ᵥ w = μ • w) : |μ| ≤ δ := by
  rw [PerronFrobenius.eq_perronRoot_of_pos_eigenvector hA hd h]
  exact PerronFrobenius.abs_le_perronRoot hA hw hμ

open scoped Matrix.Norms.L2Operator in
/-- For a symmetric matrix with entries `≥ 0` the eigenvalue of a strictly positive eigenvector
is the `ℓ²` operator norm. -/
theorem l2_opNorm_eq_of_pos_eigenvector [DecidableEq V] (hA : ∀ i j, 0 ≤ A i j)
    (hs : A.IsSymm) (hd : ∀ i, 0 < d i) (h : A *ᵥ d = δ • d) : ‖A‖ = δ := by
  have hH : A.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hs
  refine le_antisymm
    (FinsuppOpNorm.l2_opNorm_le_of_abs_eigenvalues_le A hH
      (eigenvalue_nonneg_of_pos_eigenvector hA hd h) fun i => ?_)
    ((le_abs_self δ).trans (FinsuppOpNorm.abs_le_l2_opNorm A d ?_ δ h))
  · exact abs_eigenvalue_le_of_pos_eigenvector hA hd h
      (fun h0 => hH.eigenvectorBasis.orthonormal.ne_zero i (by ext k; exact congrFun h0 k))
      (hH.mulVec_eigenvectorBasis i)
  · obtain ⟨i⟩ := ‹Nonempty V›
    exact fun h0 => (hd i).ne' (congrFun h0 i)

omit [Nonempty V] in
/-- For a matrix with entries `≥ 0` whose graph is connected, an eigenvector with entries `≥ 0`
that is zero at one index is zero everywhere. -/
theorem eigenvector_apply_eq_zero_of_connected (hA : ∀ i j, 0 ≤ A i j)
    (hconn : ∀ i j, Relation.ReflTransGen (fun a b => 0 < A a b) i j) {μ : ℝ} {w : V → ℝ}
    (hw : ∀ i, 0 ≤ w i) (h : A *ᵥ w = μ • w) {i : V} (hi : w i = 0) (j : V) : w j = 0 := by
  induction hconn i j with
  | refl => exact hi
  | @tail a b _ hab ih =>
    have h1 : ∑ c, A a c * w c = 0 := by
      show (A *ᵥ w) a = 0
      rw [h, Pi.smul_apply, ih, smul_zero]
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun c _ => mul_nonneg (hA a c) (hw c)).1 h1 b
      (Finset.mem_univ b)
    exact (mul_eq_zero.1 h2).resolve_left hab.ne'

/-- A matrix with entries `≥ 0` whose graph is connected has a strictly positive eigenvector. -/
theorem exists_pos_eigenvector_of_connected (hA : ∀ i j, 0 ≤ A i j)
    (hconn : ∀ i j, Relation.ReflTransGen (fun a b => 0 < A a b) i j) :
    ∃ (δ : ℝ) (d : V → ℝ), (∀ i, 0 < d i) ∧ A *ᵥ d = δ • d := by
  obtain ⟨x, hx, hxeq⟩ := PerronFrobenius.exists_eigenvector_mem_stdSimplex hA
  refine ⟨_, x, fun i => lt_of_le_of_ne (hx.1 i) fun h0 => ?_, hxeq⟩
  obtain ⟨j, hj⟩ := PerronFrobenius.exists_pos_of_mem_stdSimplex hx
  exact hj.ne' (eigenvector_apply_eq_zero_of_connected hA hconn hx.1 hxeq h0.symm j)

/-- Two strictly positive eigenvectors of a matrix with entries `≥ 0` and connected graph have
the same eigenvalue and differ by a positive factor. -/
theorem pos_eigenvector_unique_of_connected (hA : ∀ i j, 0 ≤ A i j)
    (hconn : ∀ i j, Relation.ReflTransGen (fun a b => 0 < A a b) i j) (hd : ∀ i, 0 < d i)
    (h : A *ᵥ d = δ • d) {δ' : ℝ} {d' : V → ℝ} (hd' : ∀ i, 0 < d' i) (h' : A *ᵥ d' = δ' • d') :
    δ' = δ ∧ ∃ c : ℝ, 0 < c ∧ d' = c • d := by
  have hδ : δ' = δ := (PerronFrobenius.eq_perronRoot_of_pos_eigenvector hA hd' h').trans
    (PerronFrobenius.eq_perronRoot_of_pos_eigenvector hA hd h).symm
  subst hδ
  obtain ⟨i₁, -, hi₁⟩ := Finset.exists_min_image Finset.univ (fun i => d' i / d i)
    Finset.univ_nonempty
  refine ⟨rfl, d' i₁ / d i₁, div_pos (hd' i₁) (hd i₁), funext fun j => sub_eq_zero.1 ?_⟩
  refine eigenvector_apply_eq_zero_of_connected hA hconn (μ := δ')
    (w := d' - (d' i₁ / d i₁) • d) (fun i => ?_) ?_ (i := i₁) ?_ j
  · have h1 := (le_div_iff₀ (hd i)).1 (hi₁ i (Finset.mem_univ i))
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  · rw [Matrix.mulVec_sub, Matrix.mulVec_smul, h, h', smul_sub, smul_comm]
  · simp [div_mul_cancel₀ _ (hd i₁).ne']

end PlanarEmbedding
