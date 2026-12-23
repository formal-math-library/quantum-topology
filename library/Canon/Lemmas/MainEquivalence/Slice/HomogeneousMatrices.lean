import Canon.Lemmas.ClassicalLanglands.SquareRoot.Tangent
import Canon.Lemmas.MainEquivalence.OpenCell.Minors
import Canon.Lemmas.MainEquivalence.Parabolic.NormalMatrix
import Canon.Lemmas.FurtherProofs.SemistableCriterion.AdjointRows
import Canon.MainEquivalence.WeightMatrices

/-!
# The matrices of homogeneous vectors of the Lie algebra

A faithful representation with a basis of weight vectors of a torus carries a homogeneous basis of
the Lie algebra to matrices of one weight each.  They are linearly independent over every extension
of the field, and a connection acts on them by the coefficients of the adjoint representation.

## Main definition

* `HopfAlgebra.WeightRep.lieMatrix`: the matrix of a vector of the Lie algebra.

## Main results

* `MainEquivalence.exists_weight_eq`: the weights of a homogeneous basis.
* `HopfAlgebra.WeightRep.linearIndependent_lieMatrix`
* `HopfAlgebra.WeightRep.exists_eq_sum_lieMatrix`: the matrices of the Lie algebra of one weight.
* `HopfAlgebra.WeightRep.commutator_lieMatrix`: the action of a connection.
-/

noncomputable section

open HopfAlgebra Matrix Module PositiveGradedBialgebra SatakeTheory.Parabolic TrivSqZeroExt

universe u

variable {k H X F : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X] [Field F]
  [Algebra k F]

/-- The tangent vector of the inverse of a point that lies over the unit. -/
theorem HopfAlgebra.snd_pointHom_antipode {c : Points k H (DualNumber F)}
    (hc : pointsMap k H (fstHom k F F) c = 1) (a : H) :
    (pointHom c (antipode k a)).snd = -(pointHom c a).snd := by
  obtain ⟨D, rfl⟩ := exists_tangentPoint_eq hc
  have h : (tangentPoint D)⁻¹ = tangentPoint (-D) := inv_eq_of_mul_eq_one_right
    ((tangentPoint_add D (-D)).symm.trans ((congrArg tangentPoint
      (Subtype.ext (add_neg_cancel (D : H →ₗ[k] F)))).trans tangentPoint_zero))
  rw [← pointHom_inv, h]
  exact (snd_tangentAlgHom (-D) a).trans (congrArg Neg.neg (snd_tangentAlgHom D a).symm)

/-- A homogeneous basis of the Lie algebra has a vector of the weight of each homogeneous vector. -/
theorem MainEquivalence.exists_weight_eq {r : ℕ} {b : Basis (Fin r) k (PointDerivation k H)}
    {x : Fin r → X} {T : CharacterAction k H X} (hb : ∀ j, IsHomogeneous T (b j) (x j))
    {ξ : PointDerivation k H} {β : X} (hξ : IsHomogeneous T ξ β) (h0 : ξ ≠ 0) (l : X →+ ℤ) :
    ∃ i, l (x i) = l β := by
  by_contra! h
  refine h0 (PointDerivation.ext fun a ↦ ?_)
  rw [map_zero, LinearMap.zero_apply, ← T.sum_coaction a, Finsupp.sum, map_sum]
  refine Finset.sum_eq_zero fun y _ ↦ ?_
  by_cases hy : y = β
  · subst hy
    rw [← b.sum_repr ξ, map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [map_smul, LinearMap.smul_apply, hb i y (fun e ↦ h i (e ▸ rfl)) _ (T.coeff_coaction_mem a y),
      smul_zero]
  · exact hξ y hy _ (T.coeff_coaction_mem a y)

namespace HopfAlgebra.WeightRep

variable {φ : H →ₐc[k] AddMonoidAlgebra k X} {n : ℕ} (V : WeightRep φ n)

variable (F) in
/-- The matrix of a vector of the Lie algebra. -/
def lieMatrix : PointDerivation k H →ₗ[k] Matrix (Fin n) (Fin n) F where
  toFun ξ := of fun i j ↦ algebraMap k F (PointDerivation.toForm k H ξ (V.c i j))
  map_add' ξ η := by ext; simp
  map_smul' r ξ := by ext; simp [Algebra.smul_def]

theorem lieMatrix_apply (ξ : PointDerivation k H) (i j : Fin n) :
    V.lieMatrix F ξ i j = algebraMap k F (PointDerivation.toForm k H ξ (V.c i j)) :=
  rfl

/-- The matrix of a homogeneous vector has one weight. -/
theorem lieMatrix_mem_weightMatrices {ξ : PointDerivation k H} {x : X}
    (h : IsHomogeneous (innerAction φ) ξ x) (l : X →+ ℤ) :
    V.lieMatrix F ξ ∈ V.weightMatrices l F (l x) := fun i j hij ↦ by
  rw [lieMatrix_apply, h _ (fun e ↦ hij ?_) _ (V.c_mem_grading i j), map_zero]
  rw [← e, map_sub, add_sub_cancel]

/-- The values of the vectors of the Lie algebra on a function are linear combinations of the
entries of their matrices. -/
theorem exists_toForm_eq_sum (a : H) : ∃ A : Matrix (Fin n) (Fin n) k, ∀ ξ : PointDerivation k H,
    PointDerivation.toForm k H ξ a =
      ∑ i, ∑ j, A i j * PointDerivation.toForm k H ξ (V.c i j) := by
  classical
  have h (i j) (ξ : PointDerivation k H) :
      ∑ i', ∑ j', Matrix.single i j (1 : k) i' j' * PointDerivation.toForm k H ξ (V.c i' j') =
        PointDerivation.toForm k H ξ (V.c i j) := by
    rw [Finset.sum_eq_single i (fun i' _ hi ↦ by simp [Matrix.single, hi.symm]) (by simp),
      Finset.sum_eq_single j (fun j' _ hj ↦ by simp [Matrix.single, hj.symm]) (by simp)]
    simp
  induction (V.adjoin_eq_top ▸ Algebra.mem_top : a ∈ Algebra.adjoin k
      ((Set.range fun p : Fin n × Fin n ↦ V.c p.1 p.2) ∪
        Set.range fun p : Fin n × Fin n ↦ antipode k (V.c p.1 p.2))) using
      Algebra.adjoin_induction with
  | mem a ha =>
    obtain ⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩ := ha
    · exact ⟨Matrix.single i j 1, fun ξ ↦ (h i j ξ).symm⟩
    · refine ⟨-Matrix.single i j 1, fun ξ ↦ (PointDerivation.toForm_antipode ξ _).trans ?_⟩
      simp only [Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib]
      exact congrArg Neg.neg (h i j ξ).symm
  | algebraMap r => exact ⟨0, fun ξ ↦ by
      simp [Algebra.algebraMap_eq_smul_one, PointDerivation.toForm_one]⟩
  | add a a' _ _ ha ha' =>
    obtain ⟨A, hA⟩ := ha
    obtain ⟨A', hA'⟩ := ha'
    exact ⟨A + A', fun ξ ↦ by simp [hA, hA', add_mul, Finset.sum_add_distrib]⟩
  | mul a a' _ _ ha ha' =>
    obtain ⟨A, hA⟩ := ha
    obtain ⟨A', hA'⟩ := ha'
    exact ⟨Coalgebra.counit (R := k) a • A' + Coalgebra.counit (R := k) a' • A, fun ξ ↦ by
      simp [PointDerivation.toForm_mul, hA, hA', add_mul, Finset.sum_add_distrib, Finset.mul_sum,
        mul_assoc, mul_comm, mul_left_comm]⟩

variable [Algebra.FiniteType k H] {r : ℕ} {b : Basis (Fin r) k (PointDerivation k H)}

/-- **The matrices of a basis of the Lie algebra** are linearly independent over extensions of the
field. -/
theorem linearIndependent_lieMatrix : LinearIndependent F fun i ↦ V.lieMatrix F (b i) := by
  obtain ⟨a, ha⟩ := exists_dual_elements_fin b
  refine Fintype.linearIndependent_iff.2 fun u hu m ↦ ?_
  obtain ⟨A, hA⟩ := V.exists_toForm_eq_sum (a m)
  have h (i) : algebraMap k F (PointDerivation.toForm k H (b i) (a m)) =
      ∑ s, ∑ t, algebraMap k F (A s t) * V.lieMatrix F (b i) s t := by
    simp [hA, lieMatrix_apply]
  calc u m = ∑ i, u i * algebraMap k F (PointDerivation.toForm k H (b i) (a m)) := by simp [ha]
    _ = ∑ s, ∑ t, algebraMap k F (A s t) * (∑ i, u i • V.lieMatrix F (b i)) s t := by
      simp only [h, Finset.mul_sum, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    _ = 0 := by simp [hu]

/-- The coordinates of a matrix of the Lie algebra are unique. -/
theorem injective_sum_lieMatrix {m : ℕ} {s : Fin m → Fin r} (hs : Function.Injective s) :
    Function.Injective fun u : Fin m → F ↦ ∑ i, u i • V.lieMatrix F (b (s i)) := by
  have h : LinearIndependent F fun i ↦ V.lieMatrix F (b (s i)) :=
    V.linearIndependent_lieMatrix.comp s hs
  exact linearIndependent_iff_injective_fintypeLinearCombination.1 h

omit [Algebra.FiniteType k H] in
/-- The matrices of the Lie algebra of one weight. -/
theorem exists_eq_sum_lieMatrix {x : Fin r → X}
    (hb : ∀ j, IsHomogeneous (innerAction φ) (b j) (x j)) {l : X →+ ℤ} {w : ℤ}
    {Y : Matrix (Fin n) (Fin n) F} (hY : Y ∈ V.lieMatrices F) (hw : Y ∈ V.weightMatrices l F w) :
    ∃ u : Fin r → F, (∀ i, l (x i) ≠ w → u i = 0) ∧ Y = ∑ i, u i • V.lieMatrix F (b i) := by
  obtain ⟨u, rfl⟩ : ∃ u : Fin r → F, ∑ i, u i • V.lieMatrix F (b i) = Y := by
    refine (Submodule.mem_span_range_iff_exists_fun F).1 (Submodule.span_le.2 ?_ hY)
    rintro _ ⟨ξ, rfl⟩
    change V.lieMatrix F ξ ∈ _
    rw [← b.sum_repr ξ, map_sum]
    refine sum_mem fun i _ ↦ ?_
    rw [map_smul, ← algebraMap_smul F]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  refine ⟨fun i ↦ if l (x i) = w then u i else 0, fun i hi ↦ if_neg hi, Matrix.ext fun i j ↦ ?_⟩
  have h (m) (hm : l (V.χ i) ≠ l (V.χ j) + l (x m)) : V.lieMatrix F (b m) i j = 0 :=
    V.lieMatrix_mem_weightMatrices (hb m) l i j hm
  by_cases hij : l (V.χ i) = l (V.χ j) + w
  · rw [Matrix.sum_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hm : l (x m) = w
    · simp [hm]
    · simp [hm, h m (by omega)]
  · rw [hw i j hij, Matrix.sum_apply]
    refine (Finset.sum_eq_zero fun m _ ↦ ?_).symm
    by_cases hm : l (x m) = w
    · simp [hm, h m (by omega)]
    · simp [hm]

/-- **The action of a connection** on the matrices of the Lie algebra. -/
theorem commutator_lieMatrix {c : Points k H (DualNumber F)}
    (hc : pointsMap k H (fstHom k F F) c = 1) (m : Fin r) :
    (V.mat c).map snd * V.lieMatrix F (b m) - V.lieMatrix F (b m) * (V.mat c).map snd =
      ∑ i, (pointHom c (FDComod.coeff (adjointComodule k H) b i m)).snd • V.lieMatrix F (b i) := by
  have hfst (a : H) : (pointHom c a).fst = algebraMap k F (Coalgebra.counit (R := k) a) :=
    (congrArg (pointHom · a) hc).trans (pointHom_one a)
  ext i j
  have h : ∑ l, PointDerivation.toForm k H (b l) (V.c i j) •
      FDComod.coeff (adjointComodule k H) b l m = ∑ s, ∑ t,
        PointDerivation.toForm k H (b m) (V.c s t) • (V.c i s * antipode k (V.c t j)) :=
    sum_toForm_smul_coeff (e := b) V.isComatrix m i j
  have h' := congrArg (fun a ↦ (pointHom c a).snd) h
  simp only [map_sum, map_smul, map_mul, snd_sum, snd_smul] at h'
  have hs (a : Fin n → Fin n → F) : ∑ s, ∑ t, (if i = s then a s t else 0) = ∑ t, a i t := by
    rw [Finset.sum_comm]
    simp
  simp only [DualNumber.snd_mul, hfst, snd_pointHom_antipode hc, V.isComatrix.2, counit_antipode,
    apply_ite (algebraMap k F), map_one, map_zero, Algebra.smul_def, ite_mul, one_mul, zero_mul,
    mul_ite, mul_one, mul_zero, mul_add, Finset.sum_add_distrib, hs, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, mul_neg, Finset.sum_neg_distrib] at h'
  rw [Matrix.sub_apply, mul_apply, mul_apply, Matrix.sum_apply]
  refine Eq.trans ?_ (h'.symm.trans (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _))
  rw [neg_add_eq_sub]
  exact congrArg (· - _) (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)

end HopfAlgebra.WeightRep

end
