import Canon.Lemmas.MainEquivalence.Groups.PointMatrix
import Canon.Lemmas.MainEquivalence.Groups.SpecialLinear
import Canon.Lemmas.SatakeTheory.Parabolic.Levi
import Canon.MainEquivalence.GeneralLinear

/-!
# The general linear groups are reductive

The matrices of determinant one with an invertible block and one more entry on the diagonal are a
Levi subgroup of a special linear group.  The block determines the matrix, so this subgroup is the
general linear group.

## Main results

* `MainEquivalence.forall_fixedIdeal_diagonalTorus_iff`: centralisers of cocharacters.
* `MainEquivalence.exists_isGeneralLinear`: the general linear groups.
-/

noncomputable section

universe u

open HopfAlgebra HopfAlgebra.SpecialLinearFunctions Matrix Module SatakeTheory.Parabolic

namespace MainEquivalence

variable {k : Type u} [Field k] {m : ℕ}

/-- **The centraliser of a cocharacter** of the diagonal matrices: entries with different weights in
their row and column are zero. -/
theorem forall_fixedIdeal_diagonalTorus_iff (l : Dual ℤ (sumZero (ULift.{u} (Fin (m + 1)))) →+ ℤ)
    {R : Type u} [CommRing R] [Algebra k R] (g : Points k (SpecialLinearFunctions k (m + 1)) R) :
    (∀ a ∈ fixedIdeal (innerAction (diagonalTorus k m)) l, g.toAlgHom a = 0) ↔
      ∀ i j, l (coordinate ⟨i⟩) ≠ l (coordinate ⟨j⟩) →
        g.toAlgHom (entry k (m + 1) i j) = 0 := by
  let e := BialgEquiv.refl k (SpecialLinearFunctions k (m + 1))
  let t : Multiplicative (Dual ℤ (sumZero (ULift.{u} (Fin (m + 1))))) →* LaurentPolynomial R :=
    SatakeTheory.Parabolic.cocharacterPoint l R
  let P : Points k (SpecialLinearFunctions k (m + 1)) (LaurentPolynomial R) :=
    torusPoint (diagonalTorus k m : _ →ₐ[k] _) t
  let g' := pointsMap k (SpecialLinearFunctions k (m + 1))
    (IsScalarTower.toAlgHom k R (LaurentPolynomial R)) g
  have hP : pointMatrix e P = diagonal fun i => LaurentPolynomial.T (l (coordinate ⟨i⟩)) := by
    refine Matrix.ext fun i j => (congrArg (AddMonoidAlgebra.lift k (LaurentPolynomial R) _ t)
      (diagonalTorus_entry k m i j)).trans ?_
    rcases eq_or_ne i j with rfl | h
    · rw [diagonal_apply_eq, diagonal_apply_eq, AddMonoidAlgebra.lift_single, one_smul]
      rfl
    · simp [h]
  have h : (∀ a ∈ fixedIdeal (innerAction (diagonalTorus k m)) l, g.toAlgHom a = 0) ↔
      P * g' * P⁻¹ = g' := (forall_fixedIdeal_iff _ l g).trans
    ⟨fun h => Units.ext (WithConv.ext (AlgHom.ext h)), fun h a => congrArg (Points.toAlgHom · a) h⟩
  rw [h, mul_inv_eq_iff_eq_mul, ← (pointMatrix_injective e).eq_iff, pointMatrix_mul,
    pointMatrix_mul, hP, ← Matrix.ext_iff]
  refine forall₂_congr fun i j => ?_
  rw [diagonal_mul, mul_diagonal, mul_comm]
  change LaurentPolynomial.C (g.toAlgHom (entry k (m + 1) i j)) * _ =
    LaurentPolynomial.C (g.toAlgHom (entry k (m + 1) i j)) * _ ↔ _
  rw [← LaurentPolynomial.single_eq_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T]
  refine ⟨fun h h' => ?_, fun h => ?_⟩
  · have := congr(AddMonoidAlgebra.coeff $h (l (coordinate ⟨i⟩)))
    rwa [AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne h'] at this
  · by_cases h' : l (coordinate (ULift.up.{u} i)) = l (coordinate ⟨j⟩)
    · rw [h']
    · rw [h h', AddMonoidAlgebra.single_zero, AddMonoidAlgebra.single_zero]

/-- The determinant of a matrix whose last row has one entry, the last. -/
theorem det_eq_det_mul_last {R : Type*} [CommRing R] {M : Matrix (Fin (m + 1)) (Fin (m + 1)) R}
    (h : ∀ j : Fin m, M (Fin.last m) j.castSucc = 0) :
    M.det = (M.submatrix Fin.castSucc Fin.castSucc).det * M (Fin.last m) (Fin.last m) := by
  rw [det_succ_row M (Fin.last m), Fin.sum_univ_castSucc]
  simp [h, mul_comm]

/-- **The matrices with an invertible block and one more entry** on the diagonal are the general
linear group. They are the centraliser of a cocharacter of the diagonal matrices of determinant one
with one value on the block and another one on the last entry. -/
theorem isGeneralLinear_fixedIdeal {φ : SpecialLinearFunctions k (m + 1) →ₐc[k]
      AddMonoidAlgebra k (Dual ℤ (sumZero (ULift.{u} (Fin (m + 1)))))} (hφ : φ = diagonalTorus k m)
    {l : Dual ℤ (sumZero (ULift.{u} (Fin (m + 1)))) →+ ℤ} (hl : ∀ i j, l (coordinate ⟨i⟩) =
      l (coordinate ⟨j⟩) ↔ (i = Fin.last m ↔ j = Fin.last m)) :
    IsGeneralLinear (k := k) fun i j : Fin m => Ideal.Quotient.mk (fixedIdeal (innerAction φ) l)
      (entry k (m + 1) i.castSucc j.castSucc) := by
  subst hφ
  let I := fixedIdeal (innerAction (diagonalTorus k m)) l
  let π := Ideal.Quotient.mkₐ k I
  have key {A : Type u} [CommRing A] [Algebra k A] (f : SpecialLinearFunctions k (m + 1) →ₐ[k] A) :
      (∀ a ∈ I, f a = 0) ↔ ∀ i : Fin m, f (entry k _ i.castSucc (Fin.last m)) = 0 ∧
        f (entry k _ (Fin.last m) i.castSucc) = 0 := by
    refine (forall_fixedIdeal_diagonalTorus_iff l (.ofAlgHom k _ f)).trans ?_
    rw [Points.toAlgHom_ofAlgHom]
    simp [Fin.forall_fin_succ', hl, Fin.castSucc_ne_last, forall_and, and_comm]
  have hπ := (key π).1 fun a ha => Ideal.Quotient.eq_zero_iff_mem.2 ha
  refine ⟨⟨fun i j => ?_, fun i j => ?_⟩, fun {A _ _ g} hg => ?_⟩
  · refine (CoalgHomClass.map_comp_comul_apply (Bialgebra.Quotient.mkBialgHom (R := k) I)
      _).symm.trans ?_
    rw [show Coalgebra.comul (R := k) (entry k (m + 1) i.castSucc j.castSucc) = _ from
      comulAlg_entry k _ _ _, map_sum, Fin.sum_univ_castSucc]
    exact add_eq_left.2 ((congrArg (· ⊗ₜ[k] _) (hπ i).1).trans (TensorProduct.zero_tmul _ _))
  · refine (counitAlg_entry k (m + 1) i.castSucc j.castSucc).trans ?_
    simp [one_apply]
  · have hd := (isUnit_iff_isUnit_det g).1 hg
    let N : Matrix (Fin (m + 1)) (Fin (m + 1)) A := of fun i j =>
      Fin.lastCases (Fin.lastCases (hd.unit⁻¹ : Aˣ).1 (fun _ => 0) j)
        (fun i => Fin.lastCases 0 (g i) j) i
    have hg' : N.submatrix Fin.castSucc Fin.castSucc = g := by
      ext i j
      simp [N]
    have hN : N.det = 1 := by
      rw [det_eq_det_mul_last fun j => by simp [N], hg']
      simp [N]
    refine ⟨Ideal.Quotient.liftₐ I (lift N hN) ((key _).2 fun i => by simp [N]),
      Matrix.ext fun i j => (lift_entry N hN _ _).trans (congrFun (congrFun hg' i) j),
      fun f hf => Ideal.Quotient.algHom_ext _ (algHom_ext fun i j =>
        Eq.trans (b := N i j) ?_ (lift_entry N hN i j).symm)⟩
    have h : ((f.comp π).mapMatrix (generic k (m + 1))).det = 1 := by
      rw [← AlgHom.map_det, det_generic, map_one]
    rw [det_eq_det_mul_last fun j => (congrArg f (hπ j).2).trans (map_zero f), show
      ((f.comp π).mapMatrix (generic k (m + 1))).submatrix Fin.castSucc Fin.castSucc = g from hf]
      at h
    change f (π (entry k (m + 1) i j)) = _
    induction i using Fin.lastCases <;> induction j using Fin.lastCases
    · exact (hd.mul_left_cancel (h.trans hd.mul_val_inv.symm)).trans (by simp [N])
    · simp [N, hπ]
    · simp [N, hπ]
    · exact (congrFun (congrFun hf _) _).trans (by simp [N])

/-- A cocharacter of the diagonal matrices with determinant one that is not constant. -/
theorem exists_coordinate_last (m : ℕ) :
    ∃ l : Dual ℤ (sumZero (ULift.{u} (Fin (m + 1)))) →+ ℤ, ∀ i,
      l (coordinate ⟨i⟩) = 1 - if i = Fin.last m then (m + 1 : ℤ) else 0 :=
  ⟨(LinearMap.applyₗ (R := ℤ) (M₂ := ℤ) (⟨fun a => 1 - if a = ⟨Fin.last m⟩ then (m + 1 : ℤ) else 0,
    by simp [sumZero]⟩ : sumZero (ULift.{u} (Fin (m + 1))))).toAddMonoidHom, fun i => by
      simp [coordinate, ULift.ext_iff]⟩

variable (k) in
/-- **The general linear groups** exist and are connected reductive. -/
theorem exists_isGeneralLinear [CharZero k] [IsAlgClosed k] (n : ℕ) :
    ∃ (C : Type u) (_ : CommRing C) (_ : HopfAlgebra k C) (u : Fin n → Fin n → C),
      IsGeneralLinear (k := k) u ∧ Algebra.FiniteType k C ∧ ConnectedSpace (PrimeSpectrum C) ∧
        IsReductive k C := by
  have := isDomain_specialLinearFunctions k n
  obtain ⟨l, hl⟩ := exists_coordinate_last.{u} n
  let I := fixedIdeal (innerAction (diagonalTorus k n)) l
  exact ⟨SpecialLinearFunctions k (n + 1) ⧸ I, inferInstance, inferInstance, _,
    isGeneralLinear_fixedIdeal rfl fun i j => by rw [hl, hl]; split_ifs <;> simp [*] <;> omega,
    .of_surjective (Ideal.Quotient.mkₐ k I) (Ideal.Quotient.mkₐ_surjective k I), inferInstance,
    isReductive_fixed (specialLinearRootDecomposition k n) l⟩

end MainEquivalence

end
