import Canon.Lemmas.MainEquivalence.Chart.RootWeights
import Canon.Lemmas.MainEquivalence.Regular.UnipotentMatrices

/-!
# Automorphisms of positive weight

The opposite of the sum of the positive coroots grades the functions on a torsor with a
trivialisation. Derivations with coordinates at the positive roots have positive weight. An
automorphism that is the identity up to terms of positive weight translates the trivialisation by a
product of root elements of positive roots.

## Main results

* `SatakeTheory.CoarseFunctor.cellDerivation_mem_raising`: derivations.
* `SatakeTheory.CoarseFunctor.mem_rootSubgroup_of_mapTrivialisation`: automorphisms.
-/

noncomputable section

universe u

open HopfAlgebra TensorProduct WithConv
open HopfAlgebra.AffineTorsor (homPoint translateLeft unit)

namespace SatakeTheory.CoarseFunctor

variable {k H B : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  {P : AffineTorsor k H B} {σ : AffineTorsor.Hom (Algebra.ofId k B) (unit k H) P} {ι X Y : Type u}
  [Fintype ι] [AddCommGroup X] [AddCommGroup Y] {D : CellDatum k H ι X Y} {e : Module.End k P}

/-- Derivations with coordinates at the positive roots have weight at least 2. -/
theorem cellDerivation_mem_raising {b : D.P.Base}
    (he : e = (cellDerivation D σ ((Int.castAddHom B).comp (-D.level b), 0)).1) {a : ι → B}
    (ha : ∀ i, ¬ b.IsPos i → a i = 0) : (cellDerivation D σ (0, a)).1 ∈ e.raising 2 := by
  classical
  have h : (cellDerivation D σ (0, a)).1 = ∑ i, (cellDerivation D σ (0, Pi.single i (a i))).1 := by
    rw [← AddSubmonoidClass.coe_finsetSum, ← map_sum]
    congr 2
    refine Prod.ext ?_ ?_
    · simp [Prod.fst_sum]
    · simp [Prod.snd_sum, Finset.univ_sum_single]
  rw [h]
  refine sum_mem fun i _ ↦ ?_
  by_cases hi : b.IsPos i
  · refine Module.End.raising_anti (show 2 ≤ 2 * b.height i from ?_)
      (mem_raising_of_mem_weightDerivations
        ((cellDerivation_mem_weightDerivations_iff D σ he _ _ _).2 ⟨smul_zero _, fun j ↦ ?_⟩))
    · have hi : 0 < b.height i := hi
      omega
    · rcases eq_or_ne j i with rfl | hij
      · rw [AddMonoidHom.neg_apply, D.level_root, add_neg_cancel, Int.cast_zero, zero_smul]
      · rw [Pi.single_eq_of_ne hij, smul_zero]
  · rw [ha i hi, Pi.single_zero, ← Prod.zero_eq_mk, map_zero]
    exact zero_mem _

variable {n : ℕ} (V : WeightRep D.torus n) {ν : X →+ ℤ}

omit [Fintype ι] in
/-- Products of maps on the coefficients of a representation. -/
theorem convMap_mul_coeff (f : WithConv (H →ₗ[k] B)) (i j : Fin n) :
    (convMap P.baseMap f * toConv σ.toAlgHom.toLinearMap).ofConv (V.c i j) =
      ∑ l, algebraMap B P (f.ofConv (V.c i l)) * σ.toAlgHom (V.c l j) := by
  rw [LinearMap.convMul_apply, V.isComatrix.1, map_sum, map_sum]
  rfl

/-- The coefficients of a representation are eigenvectors of a cocharacter. -/
theorem mul_coeff_mem_eigenspace
    (he : e = (cellDerivation D σ ((Int.castAddHom B).comp ν, 0)).1) (b : B) (i j : Fin n) :
    algebraMap B P b * σ.toAlgHom (V.c i j) ∈ e.eigenspace ((ν (V.χ i) : ℤ) : k) := by
  have hv : e ∈ verticalDerivations P := he ▸ Subtype.property _
  have h : e (σ.toAlgHom (V.c i j)) = algebraMap B P (ν (V.χ i) : ℤ) * σ.toAlgHom (V.c i j) := by
    have h₁ := LinearMap.congr_fun (congrArg ofConv
      (toConv_leftDerivation_comp σ (D.tangent B ((Int.castAddHom B).comp ν, 0)))) (V.c i j)
    rw [convMap_mul_coeff] at h₁
    have h₂ (l) : (D.tangent B ((Int.castAddHom B).comp ν, 0)).1 (V.c i l) =
        Matrix.diagonal (fun i ↦ ((ν (V.χ i) : ℤ) : B)) i l := by
      rw [show D.tangent B ((Int.castAddHom B).comp ν, 0) =
        torusTangent D.torus ((Int.castAddHom B).comp ν) by simp [D.tangent_apply]]
      exact congrFun (congrFun (V.tangentMat_torusTangent _) i) l
    rw [he]
    refine h₁.trans ?_
    rw [Finset.sum_eq_single i (fun l _ hl ↦ ?_) (by simp)]
    · exact congrArg (algebraMap B P · * _) ((h₂ i).trans (Matrix.diagonal_apply_eq _ _))
    · refine (congrArg (algebraMap B P · * _)
        ((h₂ l).trans (Matrix.diagonal_apply_ne _ hl.symm))).trans ?_
      rw [map_zero, zero_mul]
  rw [Module.End.mem_eigenspace_iff, hv.leibniz, hv.apply_algebraMap, h, Int.cast_smul_eq_zsmul,
    zsmul_eq_mul]
  simp [AffineTorsor.Hom.id]
  ring

variable [CharZero k] {θ : AffineTorsor.Hom (AlgHom.id k B) P P}
  (hθ : θ.toAlgHom.toLinearMap - 1 ∈ e.raising 1) {u : Points k H B}
  (hu : θ.mapTrivialisation σ = translateLeft u σ)

include hθ hu

/-- An automorphism that is the identity up to terms of positive weight translates a trivialisation
by a point with a unipotent matrix. -/
theorem mat_sub_one_mem_raising
    (he : e = (cellDerivation D σ ((Int.castAddHom B).comp ν, 0)).1) :
    V.mat u - 1 ∈ Matrix.raising B (fun i ↦ -ν (V.χ i)) 1 := by
  classical
  intro i l hil
  by_contra hlt
  have hlt : ν (V.χ l) ≤ ν (V.χ i) := by
    dsimp only at hlt
    omega
  let t (j l : Fin n) : P := algebraMap B P ((V.mat u - 1) i l) * σ.toAlgHom (V.c l j)
  have ht (j l : Fin n) : t j l ∈ e.eigenspace ((ν (V.χ l) : ℤ) : k) :=
    mul_coeff_mem_eigenspace V he _ l j
  -- the difference on the coefficients
  have h₁ (j : Fin n) : (θ.toAlgHom.toLinearMap - 1) (σ.toAlgHom (V.c i j)) = ∑ l, t j l := by
    have h : θ.toAlgHom (σ.toAlgHom (V.c i j)) =
        ∑ l, algebraMap B P (V.mat u i l) * σ.toAlgHom (V.c l j) :=
      (DFunLike.congr_fun (congrArg AffineTorsor.Hom.toAlgHom hu) (V.c i j)).trans
        (convMap_mul_coeff V u.toConvForm i j)
    simp only [t, Matrix.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib, ← h]
    simp [Matrix.one_apply]
  have h₂ (j : Fin n) : ∑ l' with ν (V.χ l') = ν (V.χ l), t j l' = 0 := by
    refine Submodule.disjoint_def.1 (e.eigenspaces_iSupIndep ((ν (V.χ l) : ℤ) : k)) _
      (sum_mem fun l' hl' ↦ (Finset.mem_filter.1 hl').2 ▸ ht j l') ?_
    have h := h₁ j
    rw [← Finset.sum_filter_add_sum_filter_not _ fun l' ↦ ν (V.χ l') = ν (V.χ l),
      ← sub_eq_iff_eq_add] at h
    rw [← h]
    refine sub_mem (?_ : _ ∈ ⨆ μ, ⨆ _ : μ ≠ _, e.eigenspace μ) (sum_mem fun l' hl' ↦ ?_)
    · refine (iSup_le fun m ↦ ?_ : e.eigenspaceGE (ν (V.χ i) + 1) ≤ _) (hθ (ν (V.χ i)) _
        (Module.End.eigenspace_le_eigenspaceGE le_rfl ?_))
      · refine le_iSup₂_of_le _ (fun h ↦ ?_) le_rfl
        have hm : ν (V.χ i) + 1 ≤ (m : ℤ) := m.2
        have := Int.cast_injective h
        omega
      · simpa using mul_coeff_mem_eigenspace V he 1 i j
    · exact le_iSup₂ (f := fun μ (_ : μ ≠ ((ν (V.χ l) : ℤ) : k)) ↦ e.eigenspace μ) _
        (fun h ↦ (Finset.mem_filter.1 hl').2 (Int.cast_injective h)) (ht j l')
  -- the coefficients are an invertible matrix
  let y (l' : Fin n) : P :=
    if ν (V.χ l') = ν (V.χ l) then algebraMap B P ((V.mat u - 1) i l') else 0
  have hy : Matrix.vecMul y (V.mat (homPoint σ)) = 0 := funext fun j ↦ by
    refine Eq.trans ?_ (h₂ j)
    rw [Finset.sum_filter]
    change ∑ l', y l' * σ.toAlgHom (V.c l' j) = _
    exact Finset.sum_congr rfl fun l' _ ↦ by simp only [y, t, ite_mul, zero_mul]
  have hy' : y = 0 := by
    rw [← Matrix.vecMul_one y, ← V.mat_mul_inv (homPoint σ), ← Matrix.vecMul_vecMul, hy,
      Matrix.zero_vecMul]
  have h := congrFun hy' l
  simp only [y, if_true, Pi.zero_apply] at h
  exact hil (P.injective_baseMap (h.trans (map_zero _).symm))

/-- **Automorphisms that are the identity up to terms of positive weight** translate a
trivialisation by a product of root elements of positive roots. -/
theorem mem_rootSubgroup_of_mapTrivialisation [Algebra.FiniteType k H] {b : D.P.Base}
    (he : e = (cellDerivation D σ ((Int.castAddHom B).comp (-D.level b), 0)).1) :
    u ∈ D.rootSubgroup {i | b.IsPos i} := by
  obtain ⟨n, -, V, -⟩ := exists_weightRep D.torus
  have h := mat_sub_one_mem_raising V hθ hu he
  simp only [AddMonoidHom.neg_apply, neg_neg] at h
  exact V.mem_rootSubgroup_of_mat_sub_one_mem b h

end SatakeTheory.CoarseFunctor
