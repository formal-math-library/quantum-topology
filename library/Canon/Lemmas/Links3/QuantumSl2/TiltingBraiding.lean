/-
The R-matrix braiding of quantum `sl₂` on modules given by matrices.
-/
import Canon.Lemmas.Links3.QuantumSl2.LusztigAction
import Canon.Lemmas.Links3.QuantumSl2.WeightRep
import Canon.Lemmas.QuantumSl2.TiltingBasic
import Canon.Lemmas.Tilting.RankOneBraid
import Canon.QuantumSl2.RMatrix

/-!
# The braiding of tilting modules given by matrices

The braiding of weight modules of quantum `sl₂` is a matrix, a truncated exponential in `E ⊗ F`
times a diagonal factor.  On modules with genuine divided powers it is the map given by the formula
of the R-matrix of the restricted quantum group, which uses divided powers.

## Main results

* `Published3.QuantumSl2.eq_of_isRankOneBraiding`: the formula determines the map.
* `Published3.QuantumSl2.isRankOneBraiding_braidingMatrix`: the formula of the R-matrix.
-/

noncomputable section

namespace Published3.QuantumSl2

open QuantumGroup _root_.QuantumSl2 CategoryTheory MonoidalCategory

open scoped Kronecker TensorProduct

universe u

variable {k : Type u} [Field k] {s : kˣ}

/-- The values of the R-matrix on a tensor of two vectors. -/
theorem braidingMatrix_mulVec_tmul (X Y : WeightModuleB (s ^ 2)) (v : X.ι → k) (w : Y.ι → k)
    (j : Y.ι) (i : X.ι) : (X.braidingMatrix Y).mulVec (tensorEquivFun X Y (v ⊗ₜ w)) (j, i) =
      (s ^ (X.wt i * Y.wt j) : kˣ) * ∑ n ∈ Finset.range (Fintype.card X.ι),
        qExpCoeff (s ^ 2) n * (((s ^ 2 : kˣ) : k) - (((s ^ 2)⁻¹ : kˣ) : k)) ^ n *
          ((X.E ^ n).mulVec v i * (Y.F ^ n).mulVec w j) := by
  have h (n : ℕ) : ((X.E ⊗ₖ Y.F) ^ n).mulVec (tensorEquivFun X Y (v ⊗ₜ w)) (i, j) =
      (X.E ^ n).mulVec v i * (Y.F ^ n).mulVec w j := by
    rw [kronecker_pow]
    exact (congrFun (LinearMap.congr_fun (tensorEquivFun_comp_map X X Y Y (X.E ^ n) (Y.F ^ n))
      (v ⊗ₜ[k] w)) (i, j)).symm.trans (tensorEquivFun_tmul X Y _ _ _)
  change (X.rMatrix Y).mulVec _ (i, j) = _
  rw [WeightModuleB.rMatrix, ← Matrix.mulVec_mulVec, WeightModuleB.cartan, Matrix.mulVec_diagonal,
    WeightModuleB.theta, qExp, Matrix.sum_mulVec, Finset.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [smul_pow, Matrix.smul_mulVec, Matrix.smul_mulVec, Pi.smul_apply, Pi.smul_apply, h, smul_eq_mul,
    smul_eq_mul, mul_assoc]

/-- The coefficients of the R-matrix in closed form. -/
theorem quasiCoeff_eq_sub_pow {R : Type*} [CommRing R] (q : Rˣ) (t : ℕ) :
    Sl2RMatrix.quasiCoeff q t = (q : R) ^ (t * (t - 1) / 2) * ((q : R) - ((q⁻¹ : Rˣ) : R)) ^ t := by
  induction t with
  | zero => simp [Sl2RMatrix.quasiCoeff]
  | succ t ih =>
    have h : (q : R) * ((q⁻¹ : Rˣ) : R) = 1 := q.mul_inv
    rw [Sl2RMatrix.quasiCoeff, ih, Nat.triangle_succ, pow_add, pow_succ, pow_succ]
    linear_combination (-(q : R) ^ (t * (t - 1) / 2) * ((q : R) - ((q⁻¹ : Rˣ) : R)) ^ t * q ^ t *
      ((q⁻¹ : Rˣ) : R)) * h

/-- The formula of the R-matrix determines a map. -/
theorem eq_of_isRankOneBraiding {I : Type*} [Unique I] {C : CartanDatum I} {ζ : kˣ} {V W : Type*}
    [AddCommGroup V] [Module k V] [Module.Finite k V] [AddCommGroup W] [Module k W]
    {ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V}
    {σ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k W}
    {c c' : V ⊗[k] W →ₗ[k] W ⊗[k] V} (h : RestrictedUq.IsRankOneBraiding s ρ σ c)
    (h' : RestrictedUq.IsRankOneBraiding s ρ σ c') (hρ : RestrictedUq.IsTypeOne ρ)
    (hσ : RestrictedUq.IsTypeOne σ) : c = c' := by
  have := h'.natural h hρ hσ hρ.exists_forall_E_eq_zero (f := LinearMap.id) (g := LinearMap.id)
    (fun _ => rfl) fun _ => rfl
  rwa [TensorProduct.map_id, TensorProduct.map_id, LinearMap.comp_id, LinearMap.id_comp] at this

/-- **The R-matrix.** The braiding matrix of two modules with genuine divided powers acts by the
formula of the R-matrix. -/
theorem isRankOneBraiding_braidingMatrix {X Y : LusztigModule (s ^ 2)}
    {ρ : Restricted (s ^ 2) →ₐ[k] Module.End k (X.obj.ι → k)}
    {σ : Restricted (s ^ 2) →ₐ[k] Module.End k (Y.obj.ι → k)} (hX : IsLusztigAction X ρ)
    (hY : IsLusztigAction Y σ) (gX : X.IsGenuine) (gY : Y.IsGenuine) :
    RestrictedUq.IsRankOneBraiding s ρ σ ((tensorEquivFun Y.obj X.obj).symm.toLinearMap ∘ₗ
      (X.obj.braidingMatrix Y.obj).toLin' ∘ₗ (tensorEquivFun X.obj Y.obj).toLinearMap) := by
  intro x y v w N hv hw hN
  have hd : (s ^ 2) ^ (CartanDatum.typeA 1).d default = s ^ 2 := pow_one _
  refine (LinearEquiv.symm_apply_eq _).2 (funext fun ⟨j, i⟩ => ?_)
  refine (braidingMatrix_mulVec_tmul X.obj Y.obj v w j i).trans ?_
  rw [map_sum, Finset.sum_apply, hd]
  have key (t : ℕ) : ((s ^ (X.obj.wt i * Y.obj.wt j) : kˣ) : k) * (qExpCoeff (s ^ 2) t *
      (((s ^ 2 : kˣ) : k) - (((s ^ 2)⁻¹ : kˣ) : k)) ^ t *
        ((X.obj.E ^ t).mulVec v i * (Y.obj.F ^ t).mulVec w j)) =
      Sl2RMatrix.quasiCoeff (s ^ 2) t * qFactorial (s ^ 2) t *
        ((s ^ ((x default + 2 * (t : ℤ)) * (y default - 2 * (t : ℤ))) : kˣ) : k) *
          ((Y.divF t).mulVec w j * (X.divE t).mulVec v i) := by
    rw [← gX.1 t, ← gY.2.1 t, Matrix.smul_mulVec, Matrix.smul_mulVec, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, quasiCoeff_eq_sub_pow, qExpCoeff]
    by_cases h1 : (X.divE t).mulVec v i = 0
    · simp [h1]
    by_cases h2 : (Y.divF t).mulVec w j = 0
    · simp [h2]
    have hE := RestrictedUq.E_apply_mem_weightSpace hv t
    have hF := RestrictedUq.F_apply_mem_weightSpace hw t
    rw [show (default : Fin 1) = 0 from rfl, hX.E] at hE
    rw [show (default : Fin 1) = 0 from rfl, hY.F] at hF
    rw [hX.mem_weightSpace_iff.1 hE i h1, hY.mem_weightSpace_iff.1 hF j h2]
    by_cases h0 : qFactorial (s ^ 2) t = 0
    · simp [h0]
    · change _ = _ * _ * ((s ^ ((x 0 + 2 * (t : ℤ)) * (y 0 - 2 * (t : ℤ))) : kˣ) : k) * _
      field_simp
  rw [Finset.mul_sum, Finset.sum_congr rfl fun t _ => key t]
  refine ((Finset.sum_subset (Finset.range_subset_range.2 (le_max_left _ N)) fun t _ ht => ?_).trans
    (Finset.sum_subset (Finset.range_subset_range.2 (le_max_right _ N)) fun t _ ht => ?_).symm).trans
      (Finset.sum_congr rfl fun t _ => ?_)
  · rw [← key, WeightModuleB.E_pow_eq_zero X.obj (not_lt.1 fun h => ht (Finset.mem_range.2 h))]
    simp
  · have h := hN t (not_lt.1 fun h => ht (Finset.mem_range.2 h))
    rw [show (default : Fin 1) = 0 from rfl, hX.E] at h
    have h' : (X.divE t).mulVec v i = 0 := congrFun h i
    rw [h', mul_zero, mul_zero]
  · rw [show (default : Fin 1) = 0 from rfl, hX.E, hY.F, map_smul]
    exact (congrArg (_ * ·) (tensorEquivFun_tmul Y.obj X.obj _ _ (j, i))).symm

end Published3.QuantumSl2
