import Canon.Other.Proofs.Lemmas.Category.Modular.Orthogonality
import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# The characters of the fusion rules given by the S-matrix

The ratios `S X Y / d X` form, for fixed `X`, a common eigenvector of the fusion matrices. Hence
they are algebraic integers, and in every complex embedding the value at the dual class is the
complex conjugate of the value at the class.
-/

open CategoryTheory MonoidalCategory

namespace Canon

universe w v u

/-- An eigenvalue with a nonzero eigenvector of an integer matrix is an algebraic integer. -/
theorem isIntegral_of_mulVec_eq_smul {n : Type*} [Fintype n] [DecidableEq n] {K : Type*} [Field K]
    (M : Matrix n n ℤ) {v : n → K} (hv : v ≠ 0) {c : K}
    (h : (M.map (Int.castRingHom K)).mulVec v = c • v) : IsIntegral ℤ c := by
  refine ⟨M.charpoly, M.charpoly_monic, ?_⟩
  rw [Polynomial.eval₂_eq_eval_map, show (algebraMap ℤ K) = Int.castRingHom K from rfl,
    ← Matrix.charpoly_map, Matrix.eval_charpoly]
  refine (Matrix.exists_mulVec_eq_zero_iff).1 ⟨v, hv, ?_⟩
  rw [Matrix.sub_mulVec, h, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal,
    Matrix.smul_mulVec, Matrix.one_mulVec, sub_self]

/-- If a nonzero complex vector is an eigenvector both of a matrix of natural numbers and of its
transpose, the eigenvalues are complex conjugate. -/
theorem eigenvalue_transpose_eq_conj {n : Type*} [Fintype n] (M : n → n → ℕ) {v : n → ℂ}
    (hv : v ≠ 0) {a b : ℂ} (ha : ∀ i, ∑ j, (M i j : ℂ) * v j = a * v i)
    (hb : ∀ i, ∑ j, (M j i : ℂ) * v j = b * v i) : b = (starRingEnd ℂ) a := by
  have hne : ∑ i, (starRingEnd ℂ) (v i) * v i ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
    have hpos : 0 < ∑ j, Complex.normSq (v j) :=
      Finset.sum_pos' (fun j _ => Complex.normSq_nonneg _)
        ⟨i, Finset.mem_univ i, Complex.normSq_pos.2 hi⟩
    rw [show ∑ j, (starRingEnd ℂ) (v j) * v j = ((∑ j, Complex.normSq (v j) : ℝ) : ℂ) by
      simp [Complex.normSq_eq_conj_mul_self]]
    exact_mod_cast hpos.ne'
  refine mul_right_cancel₀ hne ?_
  calc b * ∑ i, (starRingEnd ℂ) (v i) * v i
      = ∑ i, (starRingEnd ℂ) (v i) * ∑ j, (M j i : ℂ) * v j := by
        simp only [hb, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ j, (starRingEnd ℂ) (∑ i, (M j i : ℂ) * v i) * v j := by
        simp only [Finset.mul_sum, map_sum, map_mul, map_natCast, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    _ = (starRingEnd ℂ) a * ∑ i, (starRingEnd ℂ) (v i) * v i := by
        simp only [ha, map_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsFusionCategory k C]

omit [BraidedCategory C] [RibbonCategory C] in
/-- The fusion matrix of a dual class is the transpose. -/
theorem multiplicity_dualClass_tensor (Y Z W : SimpleClass C) :
    multiplicity k ((GrothendieckRing.dualClass k Y).rep ⊗ Z.rep) W =
      multiplicity k (Y.rep ⊗ W.rep) Z := by
  obtain ⟨a⟩ := (GrothendieckRing.dualClass_eq_iff k Y _).1 rfl
  rw [multiplicity_eq_finrank_hom, multiplicity_eq_finrank_hom,
      GrothendieckRing.finrank_hom_comm k W.rep,
    HomFinrank.finrank_hom_congr (a.symm ⊗ᵢ Iso.refl Z.rep) (Iso.refl W.rep),
    (HomFinrank.tensorLeftLinearEquiv k Z.rep Y.rep (Y.repᘁ) W.rep).finrank_eq]

variable [Finite (SimpleClass C)]

/-- The ratios in a row of the S-matrix form an eigenvector of every fusion matrix. -/
theorem sum_multiplicity_mul_sMatrix_div (X Y Z : SimpleClass C) :
    ∑ W, (multiplicity k (Y.rep ⊗ Z.rep) W : k) * (sMatrix k C X W / qdim k X.rep) =
      sMatrix k C X Y / qdim k X.rep * (sMatrix k C X Z / qdim k X.rep) := by
  have hX : qdim k X.rep ≠ 0 := qdim_simple_ne_zero X.rep
  rw [div_mul_div_comm, sMatrix_mul_eq_sum, mul_div_mul_left _ _ hX, Finset.sum_div]
  exact Finset.sum_congr rfl fun W _ => by rw [mul_div_assoc]

lemma sMatrix_div_unitClass (X : SimpleClass C) :
    sMatrix k C X (unitClass k C) / qdim k X.rep = 1 := by
  rw [sMatrix_unitClass_right, div_self (qdim_simple_ne_zero X.rep)]

/-- The ratios `S X Y / d X` are algebraic integers. -/
theorem isIntegral_sMatrix_div (X Y : SimpleClass C) :
    IsIntegral ℤ (sMatrix k C X Y / qdim k X.rep) := by
  classical
  refine isIntegral_of_mulVec_eq_smul
    (Matrix.of fun Z W : SimpleClass C => (multiplicity k (Y.rep ⊗ Z.rep) W : ℤ))
    (v := fun W => sMatrix k C X W / qdim k X.rep) ?_ ?_
  · intro h
    simpa [sMatrix_div_unitClass] using congrFun h (unitClass k C)
  · ext Z
    simp [Matrix.mulVec, dotProduct, sum_multiplicity_mul_sMatrix_div]

/-- Dimensions of simple objects are algebraic integers. -/
theorem isIntegral_qdim (X : SimpleClass C) : IsIntegral ℤ (qdim k X.rep) := by
  simpa [sMatrix_unitClass_left, qdim_unitClass] using
    isIntegral_sMatrix_div (k := k) (unitClass k C) X

/-- The entries of the S-matrix are algebraic integers. -/
theorem isIntegral_sMatrix (X Y : SimpleClass C) : IsIntegral ℤ (sMatrix k C X Y) := by
  have h := (isIntegral_sMatrix_div (k := k) X Y).mul (isIntegral_qdim (k := k) X)
  rwa [div_mul_cancel₀ _ (qdim_simple_ne_zero X.rep)] at h

variable {K : Type*} [Field K] (ι : K →+* k) (φ : K →+* ℂ)

/-- In a complex embedding the ratio at the dual class is the complex conjugate. -/
theorem map_ratio_dualClass_eq_conj (X : SimpleClass C) (u : SimpleClass C → K)
    (hu : ∀ W, ι (u W) = sMatrix k C X W / qdim k X.rep) (Y : SimpleClass C) :
    φ (u (GrothendieckRing.dualClass k Y)) = (starRingEnd ℂ) (φ (u Y)) := by
  have eig : ∀ Y Z : SimpleClass C,
      ∑ W, (multiplicity k (Y.rep ⊗ Z.rep) W : ℂ) * φ (u W) = φ (u Y) * φ (u Z) := fun Y Z => by
    have h : ∑ W, (multiplicity k (Y.rep ⊗ Z.rep) W : K) * u W = u Y * u Z := by
      refine ι.injective ?_
      simp [hu, sum_multiplicity_mul_sMatrix_div]
    simpa using congrArg φ h
  refine eigenvalue_transpose_eq_conj
    (fun Z W : SimpleClass C => multiplicity k (Y.rep ⊗ Z.rep) W)
    (v := fun W => φ (u W)) ?_ (eig Y) fun Z => ?_
  · intro h
    have h1 : u (unitClass k C) = 1 := ι.injective (by rw [hu, sMatrix_div_unitClass, map_one])
    simpa [h1] using congrFun h (unitClass k C)
  · rw [← eig]
    exact Finset.sum_congr rfl fun W _ => by rw [multiplicity_dualClass_tensor]

/-- In a complex embedding the dimensions are real. -/
theorem map_qdim_conj (d : SimpleClass C → K) (hd : ∀ W, ι (d W) = qdim k W.rep)
    (Y : SimpleClass C) : (starRingEnd ℂ) (φ (d Y)) = φ (d Y) := by
  rw [← map_ratio_dualClass_eq_conj ι φ (unitClass k C) d
    (fun W => by rw [hd, sMatrix_unitClass_left, qdim_unitClass, div_one]) Y]
  exact congrArg φ (ι.injective (by rw [hd, hd, qdim_dualClass]))

/-- In a complex embedding the sum of the squared dimensions is a positive real number. -/
theorem exists_pos_map_sum_qdim_sq (d : SimpleClass C → K) (hd : ∀ W, ι (d W) = qdim k W.rep) :
    ∃ r : ℝ, 0 < r ∧ φ (∑ W, d W ^ 2) = (r : ℂ) := by
  have hre : ∀ W, ((φ (d W)).re : ℂ) = φ (d W) := fun W =>
    Complex.conj_eq_iff_re.1 (map_qdim_conj ι φ d hd W)
  refine ⟨∑ W, (φ (d W)).re ^ 2, ?_, by simp [hre]⟩
  refine Finset.sum_pos' (fun W _ => sq_nonneg _) ⟨unitClass k C, Finset.mem_univ _, ?_⟩
  have h1 : d (unitClass k C) = 1 := ι.injective (by rw [hd, qdim_unitClass, map_one])
  simp [h1]

/-- In a complex embedding, conjugation dualises the column index of the S-matrix. -/
theorem map_sMatrix_conj (s : SimpleClass C → SimpleClass C → K)
    (hs : ∀ X Y, ι (s X Y) = sMatrix k C X Y) (X Y : SimpleClass C) :
    (starRingEnd ℂ) (φ (s X Y)) = φ (s X (GrothendieckRing.dualClass k Y)) := by
  set d := fun W => s (unitClass k C) W
  have hd : ∀ W, ι (d W) = qdim k W.rep := fun W => (hs _ W).trans (sMatrix_unitClass_left W)
  have hd0 : d X ≠ 0 := fun h =>
    qdim_simple_ne_zero (k := k) X.rep (by rw [← hd X, h, map_zero])
  have key := map_ratio_dualClass_eq_conj ι φ X (fun W => s X W / d X)
    (fun W => by rw [map_div₀, hs, hd]) Y
  rw [map_div₀, map_div₀, map_div₀, map_qdim_conj ι φ d hd X,
    div_left_inj' ((map_ne_zero φ).2 hd0)] at key
  exact key.symm

end Canon
