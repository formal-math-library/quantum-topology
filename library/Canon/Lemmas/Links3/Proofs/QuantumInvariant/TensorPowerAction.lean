import Canon.Lemmas.QuantumGroup.IntegrableWeightLattice
import Canon.Lemmas.QuantumInvariant.LongKnotAction
import Canon.QuantumGroup.IntegrableTensor

/-!
# The generators `F_i` on the tensor powers of a module

`QuantumInvariant.slotF` gives the matrix of `F_i` on the `m`-th tensor power of a module of a
quantum group in matrix form.  It is the matrix, in the basis of the tensor products of basis
vectors, of the operator of the iterated coproduct `QuantumGroup.Uq.iteratedComulF`; for an
integrable highest weight module `V(λ)` over `ℚ(q)` it is the matrix of the operator
`QuantumGroup.IntegrableModule.piTensorF`.

## Main definitions and results

* `slotF_eq_toMatrix`: for every module with a finite basis.
* `matrixForm`: the module `V(λ)` in matrix form, over every extension `K` of `ℚ(q)`.
* `slotF_matrixForm`: its `slotF` is the matrix of `piTensorF`.
-/

open scoped TensorProduct

namespace Published3.Links.TensorPower

open QuantumGroup SiteMatrix Module

section TensorOperator

variable {k A V ι : Type*} [CommRing k] [Ring A] [Algebra k A] [AddCommGroup V] [Module k V]
  [Module A V] [IsScalarTower k A V] [Fintype ι] [DecidableEq ι]

/-- The matrix of the operator of a pure tensor of elements of an algebra on the tensor power of a
module: the entries are the products of the entries of the matrices of the factors. -/
theorem toMatrix_tprod (b : Basis ι k V) {m : ℕ} (u : Fin m → A) (f g : Fin m → ι) :
    LinearMap.toMatrix (Basis.piTensorProduct fun _ => b) (Basis.piTensorProduct fun _ => b)
        (PiTensorProduct.piTensorHomMap₂
          (PiTensorProduct.tprod k fun _ => (Algebra.lsmul k k V).toLinearMap)
          (PiTensorProduct.tprod k u)) f g =
      ∏ l, LinearMap.toMatrix b b (Algebra.lsmul k k V (u l)) (f l) (g l) := by
  rw [LinearMap.toMatrix_apply, Basis.piTensorProduct_apply,
    PiTensorProduct.piTensorHomMap₂_tprod_tprod_tprod, Basis.piTensorProduct_repr_tprod_apply]
  exact Finset.prod_congr rfl fun l _ => (LinearMap.toMatrix_apply ..).symm

end TensorOperator

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {K : Type*} [Field K]
  (s : Kˣ) {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The entries of `slotF`: the sum over the factors `j` of the products of the entries of the
identity before `j`, of `F_i` at `j` and of `K_i⁻¹` after `j`. -/
theorem slotF_apply (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K) (i : I)
    (m : ℕ) (f g : Fin m → ι) :
    QuantumInvariant.slotF C s ρ i m f g = ∑ j : Fin m, ∏ l : Fin m, ρ (if l < j then 1 else
      if l = j then Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i
      else Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-(RootDatum.rootLattice C).root i))
        (f l) (g l) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [QuantumInvariant.slotF_succ, Matrix.add_apply, extend_mul_single_last_apply, ih,
      Finset.sum_mul, Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Fin.prod_univ_castSucc, if_neg (Fin.castSucc_lt_last j).not_gt,
        if_neg (Fin.castSucc_lt_last j).ne']
      simp only [Fin.castSucc_lt_castSucc_iff, Fin.castSucc_inj]
      rfl
    · rw [single_apply, Fin.prod_univ_castSucc, if_neg (lt_irrefl _), if_pos rfl]
      simp only [Fin.castSucc_lt_last, if_true, map_one, Matrix.one_apply, Finset.prod_ite_zero,
        Finset.prod_const_one]
      split_ifs with h1 h2 h2
      · rw [one_mul]
      · exact absurd (fun l _ => h1 _ (Fin.castSucc_lt_last l).ne) h2
      · refine absurd (fun l hl => ?_) h1
        obtain ⟨l, rfl⟩ := Fin.exists_castSucc_eq.2 hl
        exact h2 l (Finset.mem_univ l)
      · rw [zero_mul]

/-- **Every module.**  In a basis of a module of the quantum group, `slotF` of its matrix form is
the matrix of the operator by which the iterated coproduct `Δ^(m)(F_i)` acts on the `m`-th tensor
power. -/
theorem slotF_eq_toMatrix {V : Type*} [AddCommGroup V] [Module K V]
    [Module (Uq K (s ^ C.index) (RootDatum.rootLattice C)) V]
    [IsScalarTower K (Uq K (s ^ C.index) (RootDatum.rootLattice C)) V] (b : Basis ι K V) (i : I)
    (m : ℕ) :
    QuantumInvariant.slotF C s
        ((LinearMap.toMatrixAlgEquiv b).toAlgHom.comp (Algebra.lsmul K K V)) i m =
      LinearMap.toMatrix (Basis.piTensorProduct fun _ => b) (Basis.piTensorProduct fun _ => b)
        (PiTensorProduct.piTensorHomMap₂
          (PiTensorProduct.tprod K fun _ => (Algebra.lsmul K K V).toLinearMap)
          (Uq.iteratedComulF K (s ^ C.index) (RootDatum.rootLattice C) m i)) := by
  ext f g
  rw [slotF_apply, Uq.iteratedComulF, map_sum, map_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [toMatrix_tprod]
  rfl

/-! ### The integrable highest weight modules -/

section Extension

variable {J Λ k : Type*} [AddCommGroup Λ] {D : CartanDatum J} [Field k] (φ : k →+* K)

omit [Fintype ι] [DecidableEq ι] in
/-- A map of fields, applied to the entries of matrices, is semilinear. -/
theorem map_smul_matrix (a : k) (M : Matrix ι ι k) : (a • M).map φ = φ a • M.map φ :=
  Matrix.map_smul' _ _ _ (map_mul φ)

/-- A map of fields, applied to the entries of matrices, takes quantum Serre elements to quantum
Serre elements. -/
theorem map_qSerre_matrix (v : kˣ) (n : ℕ) (x y : Matrix ι ι k) :
    φ.mapMatrix (qSerre k v n x y) =
      qSerre K (Units.map φ v) n (φ.mapMatrix x) (φ.mapMatrix y) := by
  simp only [qSerre, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [RingHom.mapMatrix_apply, map_smul_matrix, ← RingHom.mapMatrix_apply, map_mul, map_mul,
    map_pow, map_pow, map_mul, map_pow, map_neg, map_one, map_qBinomial]

/-- A module of a quantum group in matrix form, over an extension of the ground field: the
generators act by the same matrices. -/
noncomputable def extendScalars {q : kˣ} {q' : Kˣ} (hq : Units.map φ q = q')
    {R : LatticeDatum D Λ} (ρ : Uq k q R →ₐ[k] Matrix ι ι k) : Uq K q' R →ₐ[K] Matrix ι ι K :=
  Uq.lift (fun i => φ.mapMatrix (ρ (Uq.E k q R i))) (fun i => φ.mapMatrix (ρ (Uq.F k q R i)))
    (fun μ => φ.mapMatrix (ρ (Uq.K k q R μ)))
    (by rw [Uq.K_zero, map_one, map_one])
    (fun μ ν => by rw [← map_mul, ← map_mul, Uq.K_mul_K])
    (fun μ i => by
      rw [← map_mul, ← map_mul, Uq.K_mul_E, map_smul, RingHom.mapMatrix_apply, map_smul_matrix,
        map_val_zpow, hq, ← RingHom.mapMatrix_apply, map_mul, map_mul])
    (fun μ i => by
      rw [← map_mul, ← map_mul, Uq.K_mul_F, map_smul, RingHom.mapMatrix_apply, map_smul_matrix,
        map_val_zpow, hq, ← RingHom.mapMatrix_apply, map_mul, map_mul])
    (fun i => by
      rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_sub, ← map_sub, Uq.E_mul_F_sub,
        map_smul, RingHom.mapMatrix_apply, map_smul_matrix, map_inv₀, map_sub, ← hq, map_sub,
        ← RingHom.mapMatrix_apply, map_sub, ← map_pow, ← map_inv]
      rfl)
    (fun i j h => by rw [← map_mul, ← map_mul, Uq.E_mul_F_comm h, map_mul, map_mul])
    (fun i j h => by
      rw [← hq, ← map_pow]
      exact (map_qSerre_matrix φ _ _ _ _).symm.trans
        ((congrArg φ.mapMatrix ((map_qSerre ρ _ _ _ _).symm.trans (by
          rw [Uq.qSerre_E h, map_zero]))).trans (map_zero _)))
    (fun i j h => by
      rw [← hq, ← map_pow]
      exact (map_qSerre_matrix φ _ _ _ _).symm.trans
        ((congrArg φ.mapMatrix ((map_qSerre ρ _ _ _ _).symm.trans (by
          rw [Uq.qSerre_F h, map_zero]))).trans (map_zero _)))

/-- The generator `F_i` of an extended module acts by the same matrix. -/
theorem extendScalars_F {q : kˣ} {q' : Kˣ} (hq : Units.map φ q = q') {R : LatticeDatum D Λ}
    (ρ : Uq k q R →ₐ[k] Matrix ι ι k) (i : J) :
    extendScalars φ hq ρ (Uq.F K q' R i) = (ρ (Uq.F k q R i)).map φ := by
  rw [extendScalars, Uq.lift_F, RingHom.mapMatrix_apply]

/-- The generator `K_μ` of an extended module acts by the same matrix. -/
theorem extendScalars_K {q : kˣ} {q' : Kˣ} (hq : Units.map φ q = q') {R : LatticeDatum D Λ}
    (ρ : Uq k q R →ₐ[k] Matrix ι ι k) (μ : Λ) :
    extendScalars φ hq ρ (Uq.K K q' R μ) = (ρ (Uq.K k q R μ)).map φ := by
  rw [extendScalars, Uq.lift_K, RingHom.mapMatrix_apply]

end Extension

variable {P : Type*} [AddCommGroup P] {C s} {W : WeightLattice C P} {lam : P}
  {hlam : W.IsDominant lam} (φ : RatFunc ℚ →+* K)
  (hφ : φ RatFunc.X = ((s ^ C.index : Kˣ) : K))
  (b : Basis ι (RatFunc ℚ) (IntegrableModule W lam hlam))

/-- The integrable module `V(λ)` with a finite basis, in matrix form over an extension `K` of
`ℚ(q)` in which `q = s ^ D`. -/
noncomputable def matrixForm :
    Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K :=
  extendScalars φ (q := Units.mk0 RatFunc.X RatFunc.X_ne_zero) (Units.ext hφ)
    ((LinearMap.toMatrixAlgEquiv b).toAlgHom.comp (Algebra.lsmul _ _ _))

/-- The matrix of `F_i` is that of the generator `F_i` of the quantum group with torus `P*`. -/
theorem matrixForm_F (i : I) :
    matrixForm φ hφ b (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i) =
      (LinearMap.toMatrix b b (Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) _ (Uq.F (RatFunc ℚ)
        (Units.mk0 RatFunc.X RatFunc.X_ne_zero) W.torusDatum i))).map φ := by
  refine (extendScalars_F ..).trans (congrArg (fun T => (LinearMap.toMatrix b b T).map φ) ?_)
  exact LinearMap.ext (IntegrableModule.rootLattice_F_smul W lam hlam i)

/-- The matrix of `K_i⁻¹` is that of the generator `q ^ (-d_i h_i)` of the quantum group with torus
`P*`. -/
theorem matrixForm_K (i : I) :
    matrixForm φ hφ b (Uq.K K (s ^ C.index) (RootDatum.rootLattice C)
        (-(RootDatum.rootLattice C).root i)) =
      (LinearMap.toMatrix b b (Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) _ (Uq.K (RatFunc ℚ)
        (Units.mk0 RatFunc.X RatFunc.X_ne_zero) W.torusDatum (-W.torusDatum.root i)))).map φ := by
  refine (extendScalars_K ..).trans (congrArg (fun T => (LinearMap.toMatrix b b T).map φ) ?_)
  refine LinearMap.ext fun x => (IntegrableModule.rootLattice_K_smul W lam hlam _ x).trans ?_
  refine congrArg (fun h => Uq.K (RatFunc ℚ) _ W.torusDatum h • x) ?_
  change (-Finsupp.single i (1 : ℤ)).sum (fun i m => m • C.d i • W.coroot i) = -(C.d i • W.coroot i)
  rw [← Finsupp.single_neg, Finsupp.sum_single_index (by rw [zero_smul]), neg_smul, one_smul]

/-- **The integrable modules.**  For the module `V(λ)` in matrix form, `slotF` is the matrix of
the operator `piTensorF` of `F_i` on `V(λ) ⊗ ⋯ ⊗ V(λ)`. -/
theorem slotF_matrixForm (i : I) (m : ℕ) :
    QuantumInvariant.slotF C s (matrixForm φ hφ b) i m =
      (LinearMap.toMatrix (Basis.piTensorProduct fun _ => b) (Basis.piTensorProduct fun _ => b)
        (IntegrableModule.piTensorF W (fun _ : Fin m => lam) (fun _ => hlam) i)).map φ := by
  ext f g
  rw [slotF_apply, IntegrableModule.piTensorF, Uq.iteratedComulF, map_sum, map_sum,
    Matrix.map_apply, Matrix.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Eq.trans ?_ (congrArg φ (toMatrix_tprod b _ f g).symm)
  rw [map_prod]
  refine Finset.prod_congr rfl fun l _ => ?_
  split_ifs with h1 h2
  · rw [map_one, map_one, LinearMap.toMatrix_one]
    exact (congrFun₂ (Matrix.map_one φ (map_zero φ) (map_one φ)) _ _).symm
  · exact congrFun₂ (matrixForm_F φ hφ b i) _ _
  · exact congrFun₂ (matrixForm_K φ hφ b i) _ _

end Published3.Links.TensorPower
