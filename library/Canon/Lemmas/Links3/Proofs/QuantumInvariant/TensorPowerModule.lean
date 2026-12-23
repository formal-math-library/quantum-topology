import Canon.Hopf.TensorPowerRep
import Canon.Lemmas.Hopf.TensorPowerRep
import Canon.Lemmas.QuantumInvariant.TorusKnot.TensorPowerRep
import Canon.Lemmas.QuantumInvariant.TypeACabling.PairMatrix
import Canon.QuantumGroup.Hopf
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-!
# Tensor powers of a matrix module of a quantum group

`QuantumInvariant.tensorPowRep` is the tensor power of a module of a quantum group, written in
matrices.  It numbers the tensor factors from the other side than the official tensor power
`Hopf.tensorPowerRep`: in the basis of pure tensors read backwards the two have the same matrices.
The operators that `QuantumInvariant.IsIntertwiner` singles out are the official homomorphisms of
representations.

## Main results

* `Published3.Links.TensorPowerModule.toMatrix_tensorPowerRep`
* `Published3.Links.TensorPowerModule.isIntertwiner_iff_isRepHom`
-/

namespace Published3.Links.TensorPowerModule

open QuantumGroup QuantumInvariant QuantumInvariant.IsLinkValue
open scoped TensorProduct

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

variable (K ι) in
/-- The basis of a tensor power that consists of the pure tensors of basis vectors, the tensor
factors being numbered from the right. -/
noncomputable def backwardBasis (m : ℕ) : Module.Basis (Fin m → ι) K (⨂[K]^m (ι → K)) :=
  (Basis.piTensorProduct fun _ : Fin m => Pi.basisFun K ι).reindex
    (Fin.revPerm.arrowCongr (Equiv.refl ι))

/-- The matrix of a tensor product of operators. -/
theorem toMatrix_map {m : ℕ} (f : Fin m → Module.End K (ι → K)) (p q : Fin m → ι) :
    LinearMap.toMatrix (backwardBasis K ι m) (backwardBasis K ι m) (PiTensorProduct.map f) p q =
      ∏ j, LinearMap.toMatrix' (f j.rev) (p j) (q j) := by
  rw [← Equiv.prod_comp Fin.revPerm]
  simp [backwardBasis, LinearMap.toMatrix_apply, LinearMap.toMatrix'_apply]

omit [Fintype ι] [DecidableEq ι] in
/-- The sum over the factors `j` of the operators with `A` before `j`, `B` at `j` and `D` after `j`,
with the last factor split off. -/
theorem sum_prod_snoc (A B D : Matrix ι ι K) {m : ℕ} (u v : Fin m → ι) (x y : ι) :
    ∑ j, ∏ k, (if k < j then A else if k = j then B else D)
        ((Fin.snoc u x : Fin (m + 1) → ι) k) ((Fin.snoc v y : Fin (m + 1) → ι) k) =
      (∑ j, ∏ k, (if k < j then A else if k = j then B else D) (u k) (v k)) * D x y +
        (∏ k, A (u k) (v k)) * B x y := by
  simp [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc, (Fin.castSucc_lt_last _).not_gt,
    (Fin.castSucc_lt_last _).ne', Finset.sum_mul]

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) (s : Kˣ)
  (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K)

/-- `E_i` acts as a sum over the factors, with `K_i` on the factors before. -/
theorem slotE_eq_sum (i : I) {m : ℕ} (p q : Fin m → ι) :
    slotE C s ρ i m p q = ∑ j, ∏ k, (if k < j then
        ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (Finsupp.single i 1))
      else if k = j then ρ (Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i) else 1)
        (p k) (q k) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    obtain ⟨u, x, rfl⟩ : ∃ u x, p = Fin.snoc u x := ⟨_, _, (Fin.snoc_init_self p).symm⟩
    obtain ⟨v, y, rfl⟩ : ∃ u x, q = Fin.snoc u x := ⟨_, _, (Fin.snoc_init_self q).symm⟩
    rw [slotE_snoc, ih, sum_prod_snoc, Matrix.one_apply, mul_ite, mul_one, mul_zero]
    rfl

/-- `F_i` acts as a sum over the factors, with `K_i⁻¹` on the factors after. -/
theorem slotF_eq_sum (i : I) {m : ℕ} (p q : Fin m → ι) :
    slotF C s ρ i m p q = ∑ j, ∏ k, (if k < j then 1
      else if k = j then ρ (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i)
      else ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-Finsupp.single i 1)))
        (p k) (q k) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    obtain ⟨u, x, rfl⟩ : ∃ u x, p = Fin.snoc u x := ⟨_, _, (Fin.snoc_init_self p).symm⟩
    obtain ⟨v, y, rfl⟩ : ∃ u x, q = Fin.snoc u x := ⟨_, _, (Fin.snoc_init_self q).symm⟩
    rw [slotF_snoc, ih, sum_prod_snoc]
    congr 1
    have h : ∏ k, (1 : Matrix ι ι K) (u k) (v k) = if u = v then 1 else 0 := by
      simp [Matrix.one_apply, Finset.prod_ite_zero, funext_iff]
    rw [h, ite_mul, one_mul, zero_mul]

/-- The matrix of a sum of tensor products of operators, with `A` before the factor `j`, `B` at `j`
and `D` after `j`: the factors change their order. -/
theorem toMatrix_sum_map (A B D : Module.End K (ι → K)) {m : ℕ} (p q : Fin m → ι) :
    LinearMap.toMatrix (backwardBasis K ι m) (backwardBasis K ι m) (∑ j, PiTensorProduct.map
        fun k => if k < j then A else if k = j then B else D) p q =
      ∑ j, ∏ k, (if k < j then LinearMap.toMatrix' D else if k = j then LinearMap.toMatrix' B
        else LinearMap.toMatrix' A) (p k) (q k) := by
  rw [map_sum, Matrix.sum_apply, ← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [toMatrix_map]
  refine Finset.prod_congr rfl fun k _ => ?_
  simp only [Fin.revPerm_apply, Fin.rev_lt_rev, Fin.rev_inj]
  rcases lt_trichotomy k j with h | h | h
  · rw [if_neg h.not_gt, if_neg h.ne, if_pos h]
  · subst h
    simp
  · rw [if_pos h, if_neg h.not_gt, if_neg h.ne']

/-- **The tensor powers of a module agree**: the official tensor power has the matrices of
`QuantumInvariant.tensorPowRep` in the basis of pure tensors read backwards. -/
theorem toMatrix_tensorPowerRep (m : ℕ) (a : Uq K (s ^ C.index) (RootDatum.rootLattice C)) :
    LinearMap.toMatrix (backwardBasis K ι m) (backwardBasis K ι m)
        (Hopf.tensorPowerRep (Matrix.toLinAlgEquiv'.toAlgHom.comp ρ) m a) =
      tensorPowRep C s ρ m a := by
  suffices h : (LinearMap.toMatrixAlgEquiv (backwardBasis K ι m)).toAlgHom.comp
      (Hopf.tensorPowerRep (Matrix.toLinAlgEquiv'.toAlgHom.comp ρ) m) = tensorPowRep C s ρ m from
    DFunLike.congr_fun h a
  have hM (M : Matrix ι ι K) : LinearMap.toMatrix' (Matrix.toLinAlgEquiv' M) = M :=
    LinearMap.toMatrix'_toLin' M
  refine Uq.hom_ext (fun i => ?_) (fun i => ?_) fun γ => ?_
  · rw [tensorPowRep_E]
    ext p q
    rw [slotE_eq_sum]
    refine (congrArg (fun f => LinearMap.toMatrix _ _ f p q) (Hopf.tensorPowerRep_eq_sum_right _
      (Uq.counit_E i) (Uq.comul_E i))).trans ((toMatrix_sum_map _ _ _ p q).trans ?_)
    simp [hM]
  · rw [tensorPowRep_F]
    ext p q
    rw [slotF_eq_sum]
    refine (congrArg (fun f => LinearMap.toMatrix _ _ f p q) (Hopf.tensorPowerRep_eq_sum_left _
      (Uq.counit_F i) (Uq.comul_F i) (Uq.counit_K _) (Uq.comul_K _))).trans
        ((toMatrix_sum_map _ _ _ p q).trans ?_)
    simp [hM]
  · rw [tensorPowRep_K]
    ext p q
    refine (congrArg (fun f => LinearMap.toMatrix _ _ f p q) (Hopf.tensorPowerRep_eq_map _
      (Uq.counit_K γ) (Uq.comul_K γ))).trans ((toMatrix_map _ p q).trans ?_)
    simp [powOp_apply]

/-- **Intertwiners are the official homomorphisms of representations**: a matrix commutes with the
action of the generators on the tensor power exactly when the operator with this matrix, in the
basis of pure tensors read backwards, is an endomorphism of the official tensor power. -/
theorem isIntertwiner_iff_isRepHom (m : ℕ) (Z : Matrix (Fin m → ι) (Fin m → ι) K) :
    IsIntertwiner C s ρ m Z ↔
      Hopf.IsRepHom (Hopf.tensorPowerRep (Matrix.toLinAlgEquiv'.toAlgHom.comp ρ) m)
        (Hopf.tensorPowerRep (Matrix.toLinAlgEquiv'.toAlgHom.comp ρ) m)
        (Matrix.toLin (backwardBasis K ι m) (backwardBasis K ι m) Z) := by
  have h (a) : Commute Z (tensorPowRep C s ρ m a) ↔
      Matrix.toLin (backwardBasis K ι m) (backwardBasis K ι m) Z ∘ₗ
          Hopf.tensorPowerRep (Matrix.toLinAlgEquiv'.toAlgHom.comp ρ) m a =
        Hopf.tensorPowerRep (Matrix.toLinAlgEquiv'.toAlgHom.comp ρ) m a ∘ₗ
          Matrix.toLin (backwardBasis K ι m) (backwardBasis K ι m) Z := by
    rw [← (LinearMap.toMatrix (backwardBasis K ι m) (backwardBasis K ι m)).injective.eq_iff,
      LinearMap.toMatrix_comp _ (backwardBasis K ι m),
      LinearMap.toMatrix_comp _ (backwardBasis K ι m), LinearMap.toMatrix_toLin,
      toMatrix_tensorPowerRep]
    rfl
  refine ⟨fun hZ a => (h a).1 (hZ.commute_tensorPowRep a), fun hZ => ⟨fun i => ?_, fun i => ?_,
    fun γ => ?_⟩⟩
  · exact tensorPowRep_E C s ρ m i ▸ (h _).2 (hZ _)
  · exact tensorPowRep_F C s ρ m i ▸ (h _).2 (hZ _)
  · exact tensorPowRep_K C s ρ m γ ▸ (h _).2 (hZ _)

end Published3.Links.TensorPowerModule
