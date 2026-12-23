/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Geometry.Manifold.FlatConnection.RepresentationVariety.SemistableModuli
import Canon.Lemmas.MainEquivalence.Groups.PointMatrix
import Canon.Lemmas.MainEquivalence.Groups.SpecialLinear
import Canon.Lemmas.FurtherNotions.VacuumVerlinde.SlDatum
import Canon.Lemmas.FurtherProofs.AffineModules.ModuleTransport
import Canon.Lemmas.FurtherProofs.BasicBundle.VacuumModule
import Canon.Lemmas.FurtherProofs.ThetaMetric.AlgebraicTraceForm
import Canon.Lemmas.StatementNotions.GenusOne.ClassicalCell
import Canon.QuantumRep.SUn.Vacua

/-!
# The big cell of the special linear group and its vacuum modules

The root subgroups of the big cell of `SL(N)` consist of transvections, and the tangent vectors at
the unit are the matrices of trace zero.  So the vacuum modules of the cell are those of `sl(N)`.

## Main definitions

* `QuantumRep.SUn.SlCell.datum`: the big cell.
* `QuantumRep.SUn.SlCell.tangent`: the matrices of trace zero as tangent vectors.
* `QuantumRep.SUn.SlCell.affineDatum`: the affine data of the tangent vectors.

## Main results

* `QuantumRep.SUn.SlCell.pointMatrix_x`: the root subgroups.
* `QuantumRep.SUn.SlCell.exists_vacuumModule`: **the vacuum modules.**
-/

noncomputable section

open HopfAlgebra HopfAlgebra.SpecialLinearFunctions LieAlgebra MainEquivalence Module
open LieAlgebra.SpecialLinear (sl single val_single)
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace QuantumRep.SUn.SlCell

/-- The matrices of tangent vectors of the special linear group, of trace zero. -/
def tangentHom (N : ℕ) : PointDerivation ℂ (SpecialLinearFunctions ℂ N) →ₗ⁅ℂ⁆ sl (Fin N) ℂ where
  toLinearMap := tangentMatrix.codRestrict (sl (Fin N) ℂ).toSubmodule trace_tangentMatrix
  map_lie' := Subtype.ext (tangentMatrix_lie _ _)

/-- The matrices of trace zero are the tangent vectors of the special linear group. -/
def tangent (N : ℕ) : sl (Fin N) ℂ ≃ₗ⁅ℂ⁆ PointDerivation ℂ (SpecialLinearFunctions ℂ N) :=
  (LieEquiv.ofBijective (tangentHom N)
    ⟨fun _ _ h => tangentMatrix_injective (congrArg Subtype.val h), fun x =>
      (exists_tangentMatrix_eq x.2).imp fun _ h => Subtype.ext h⟩).symm

/-- The matrix of a tangent vector. -/
theorem tangentMatrix_tangent {N : ℕ} (x : sl (Fin N) ℂ) :
    tangentMatrix (tangent N x) = x.1 :=
  congrArg Subtype.val ((tangent N).symm_apply_apply x)

/-- The values of the powers of a tangent vector at the entries. -/
theorem ofConv_pow_entry {N : ℕ} (ξ : PointDerivation ℂ (SpecialLinearFunctions ℂ N)) (m : ℕ)
    (i j : Fin N) : (WithConv.toConv (PointDerivation.toForm ℂ _ ξ) ^ m).ofConv (entry ℂ N i j) =
      (tangentMatrix ξ ^ m) i j := by
  induction m generalizing i j with
  | zero =>
    rw [pow_zero, pow_zero, Matrix.one_apply]
    exact counitAlg_entry ℂ N i j
  | succ m ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply]
    refine (LinearMap.convMul_apply ..).trans ?_
    rw [show Coalgebra.comul (R := ℂ) (entry ℂ N i j) = _ from comulAlg_entry ℂ N i j]
    simp only [map_sum, TensorProduct.map_tmul, LinearMap.mul'_apply]
    exact Finset.sum_congr rfl fun l _ => congrArg₂ (· * ·) (ih i l) rfl

variable (n : ℕ)

/-- The big cell of the special linear group. -/
def datum : CellDatum ℂ (SpecialLinearFunctions ℂ (n + 2)) (DistinctPair (ULift (Fin (n + 2))))
    (Dual ℤ (sumZero (ULift (Fin (n + 2))))) (sumZero (ULift (Fin (n + 2)))) :=
  haveI := isDomain_specialLinearFunctions ℂ (n + 1)
  (specialLinearRootDecomposition ℂ (n + 1)).cellDatum (specialLinearBase (n + 1))

variable {n}

/-- The place of a root. -/
def place (a : DistinctPair (ULift (Fin (n + 2)))) :
    {p : Fin (n + 2) × Fin (n + 2) // p.1 ≠ p.2} :=
  ⟨(a.1.1.down, a.1.2.down), fun h => a.2 (ULift.down_injective h)⟩

/-- The coordinates of a root subgroup. -/
theorem root_entry (a : DistinctPair (ULift (Fin (n + 2)))) (i j : Fin (n + 2)) :
    (datum n).root a (entry ℂ (n + 2) i j) = Polynomial.C ((1 : Matrix _ _ ℂ) i j) +
      Polynomial.C (Matrix.single (place a).1.1 (place a).1.2 (1 : ℂ) i j) * Polynomial.X := by
  ext m
  refine (coeff_expCurve _ _ _ _).trans ?_
  rw [ofConv_pow_entry]
  have h : tangentMatrix ((specialLinearRootDecomposition ℂ (n + 1)).rootVec a) =
    Matrix.single (place a).1.1 (place a).1.2 (1 : ℂ) := tangentMatrix_offDiagonal ℂ (n + 1) a
  rw [h]
  rcases m with _ | _ | m
  · simp
  · simp
  · rw [pow_succ, pow_succ, mul_assoc, Matrix.single_mul_single_of_ne _ _ _ _ (place a).2.symm]
    simp

/-- **The root subgroups** consist of transvections. -/
theorem pointMatrix_x {S : Type*} [CommRing S] [Algebra ℂ S]
    (a : DistinctPair (ULift (Fin (n + 2)))) (c : S) :
    pointMatrix (BialgEquiv.refl ℂ _) ((datum n).x a c) =
      Matrix.transvection (place a).1.1 (place a).1.2 c := by
  ext i j
  have h : pointMatrix (BialgEquiv.refl ℂ _) ((datum n).x a c) i j =
    Polynomial.aeval c ((datum n).root a (entry ℂ (n + 2) i j)) := rfl
  rw [h, root_entry, Matrix.transvection, Matrix.add_apply]
  simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Matrix.one_apply,
    Matrix.single_apply, apply_ite (algebraMap ℂ S), map_one, map_zero, ite_mul, one_mul, zero_mul]

/-- The root vectors are matrices with one entry. -/
theorem rootVector_eq (a : DistinctPair (ULift (Fin (n + 2)))) :
    (datum n).rootVector a = tangent (n + 2)
      (single (place a).1.1 (place a).1.2 (place a).2 1) := by
  refine tangentMatrix_injective (Eq.trans ?_ (tangentMatrix_tangent _).symm)
  ext i j
  have h : tangentMatrix ((datum n).rootVector a) i j =
    ((datum n).root a (entry ℂ (n + 2) i j)).coeff 1 := rfl
  rw [h, root_entry, val_single]
  simp [Polynomial.coeff_C]

variable (n) in
/-- The affine data of the tangent vectors. -/
def affineDatum : AffineDatum (Fin (n + 1)) (PointDerivation ℂ (SpecialLinearFunctions ℂ (n + 2))) :=
  (FurtherNotions.slDatum n).map (tangent (n + 2))

variable (n) in
/-- The invariant form is the trace form of the standard representation. -/
theorem affineDatum_form :
    (affineDatum n).form = (ComplementaryLemmas.specialLinearStandard (n + 2)).traceForm := by
  refine LinearMap.ext₂ fun ξ η => ?_
  obtain ⟨x, rfl⟩ := (tangent (n + 2)).surjective ξ
  obtain ⟨y, rfl⟩ := (tangent (n + 2)).surjective η
  refine ((FurtherNotions.slDatum n).map_form_apply _ x y).trans (Eq.trans ?_
    (BundleQuotient.traceForm_ofMatrix ⟨comulAlg_entry ℂ _, fun i j =>
      (counitAlg_entry ℂ _ i j).trans (Matrix.one_apply ..)⟩ _ _).symm)
  exact congrArg Matrix.trace (congrArg₂ (· * ·) (tangentMatrix_tangent x).symm
    (tangentMatrix_tangent y).symm)

/-- The root vectors are common eigenvectors of the coroots. -/
theorem exists_lie_rootVector (a : DistinctPair (ULift (Fin (n + 2)))) :
    ∃ c : Fin (n + 1) → ℤ, c ≠ 0 ∧ ∀ i, ⁅(affineDatum n).gen.h i, (datum n).rootVector a⁆ =
      c i • (datum n).rootVector a := by
  let c (i : Fin (n + 1)) : ℤ := ((if i.castSucc = (place a).1.1 then 1 else 0) -
    if i.castSucc = (place a).1.2 then 1 else 0) - ((if i.succ = (place a).1.1 then 1 else 0) -
      if i.succ = (place a).1.2 then 1 else 0)
  refine ⟨c, fun h => ?_, fun i => ?_⟩
  · rcases lt_or_gt_of_ne (place a).2 with hlt | hlt <;> have h2 := Fin.lt_def.1 hlt
    · have h1 := congrFun h ⟨(place a).1.1, by omega⟩
      simp only [c, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, Pi.zero_apply] at h1
      split_ifs at h1 <;> omega
    · have h1 := congrFun h ⟨(place a).1.2, by omega⟩
      simp only [c, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, Pi.zero_apply] at h1
      split_ifs at h1 <;> omega
  · rw [rootVector_eq, ← map_zsmul, ← FurtherNotions.lie_coroot_single n i (place a).2 rfl,
      LieEquiv.map_lie]
    rfl

variable (n) in
/-- The coroots generate the cocharacters. -/
theorem span_coroot : Submodule.span ℤ (Set.range (datum n).P.coroot) = ⊤ := by
  refine eq_top_iff.2 fun y _ => ?_
  have h : ∑ a, y.1 a = 0 := by simpa [sumZero] using y.2
  have h1 : y = ∑ b, y.1 b • coordinateDifference b ⟨0⟩ := Subtype.ext (funext fun c => by
    simp only [coordinateDifference, AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul,
      Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul, h, Pi.single_apply]
    simp)
  rw [h1]
  refine Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ ?_
  rcases eq_or_ne b ⟨0⟩ with rfl | hb
  · rw [show coordinateDifference (ULift.up (0 : Fin (n + 2))) ⟨0⟩ = 0 from
      Subtype.ext (sub_self _)]
    exact zero_mem _
  · rw [← specialLinear_coroot ⟨(b, ⟨0⟩), hb⟩]
    exact Submodule.subset_span ⟨_, rfl⟩

/-- The Lie algebra is simple. -/
theorem isSimple_pointDerivation (n : ℕ) :
    IsSimple ℂ (PointDerivation ℂ (SpecialLinearFunctions ℂ (n + 2))) :=
  AffineDatum.isSimple_of_lieEquiv (SlTrace.isSimple_sl n) (tangent (n + 2))

/-- An integrable module of weight zero is the vacuum module. -/
theorem exists_linearEquiv_vacuumModule (hN : 2 ≤ n + 2) {K : ℕ} {M : Type} [AddCommGroup M]
    [Module ℂ M] {ρ : (FurtherNotions.slDatum n).LevelModule (K : ℂ) M} {v : M}
    (h : (FurtherNotions.slDatum n).IsIntegrable ρ 0 v) :
    ∃ e : vacuumModule hN K ≃ₗ[ℂ] M, (∀ u w, e ((vacuumRep hN K).toLieHom u w) =
      ρ.toLieHom u (e w)) ∧ e (CFT.slHighestVector hN (vacuumWeight hN K)) = v := by
  obtain ⟨-, hv0, hp, hu, hH, hS⟩ := CFT.isIntegrableHighestWeight_slRep hN (vacuumWeight hN K)
  obtain ⟨-, hv0', hp', hu', hH', hS'⟩ := FurtherNotions.isIntegrableHighestWeight_of_isIntegrable h
  exact AffineLaurent.exists_linearEquiv_highestWeight_sl (vacuumRep hN K) ρ
    (fun _ _ => rfl) (by exact_mod_cast Nat.succ_ne_zero (K + (n + 1))) (fun _ => (0 : ℂ)) hv0 hv0'
    (fun f x hf => hp f hf x) (fun f x hf => hp' f hf x) (fun i j _ hij => hu i j hij)
    (fun i j _ hij => hu' i j hij) (fun i => (hH i).trans (congrArg (· • _) Int.cast_zero))
    (fun i => (hH' i).trans (congrArg (· • _) Int.cast_zero)) hS hS'

variable (n) in
/-- **The vacuum modules** of the special linear group are those of `sl(N)`. -/
theorem exists_vacuumModule (hN : 2 ≤ n + 2) (K : ℕ) :
    ∃ (V : (datum n).VacuumModule (affineDatum n).form_inv (affineDatum n).form_symm K)
      (G : vacuumModule hN K ≃ₗ[ℂ] V.V),
      G (CFT.slHighestVector hN (vacuumWeight hN K)) = V.v₀ ∧ ∀ f x u,
        G ((vacuumRep hN K).toLieHom (AffineLaurent.loop _ _ (f ⊗ₜ x)) u) =
          V.ρ.toLieHom (AffineLaurent.loop _ _ (f ⊗ₜ tangent (n + 2) x)) (G u) := by
  have := isSimple_pointDerivation n
  have : FiniteDimensional ℂ (PointDerivation ℂ (SpecialLinearFunctions ℂ (n + 2))) :=
    (tangent (n + 2)).toLinearEquiv.finiteDimensional
  obtain ⟨M, _, _, ρ, v, hv⟩ := (affineDatum n).exists_isIntegrable K ⟨0, by simp⟩
  have h : (affineDatum n).IsIntegrable ρ 0 v := by
    convert hv using 1
    funext i
    simp
  obtain ⟨e, he, hev⟩ := exists_linearEquiv_vacuumModule hN (h.comap _ _)
  refine ⟨h.vacuumModule (datum n) exists_lie_rootVector, e, hev, fun f x u => ?_⟩
  exact (he _ _).trans (congrArg (· (e u)) (AffineDatum.LevelModule.comap_loop _ _ ρ f x))

end QuantumRep.SUn.SlCell
