/-
Cup values of the two-forms of the four-torus pulled back along integer matrices.
-/
import Canon.Lemmas.Manifold.TorusMatrixCohomology
import Canon.Lemmas.Manifold.TorusRealHomology
import Canon.Lemmas.RelativeCohomology.EvalChain
import Canon.Lemmas.SingularCohomology.Chains
import Mathlib.Data.Matrix.Mul

/-!
# Two-forms of the four-torus and integer matrices

An integer tensor `c` gives the cocycle `∑ c i j dxᵢ ∪ dxⱼ` of the four-torus.  Its cup product
with such a cocycle pulled back along an integer matrix is read off the permutations of the
coordinates, and the degree two cohomology has dimension at most six.

## Main definitions

* `Manifold.FlatTorus.pairForm`, `Manifold.FlatTorus.pairValue`.

## Main results

* `Manifold.FlatTorus.linearCombination_cup_pairForm_map`.
* `Manifold.FlatTorus.finiteDimensional_relativeCohomology_two_and_finrank_le`.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology Module
open scoped Manifold Matrix

noncomputable section

namespace Manifold.FlatTorus

/-- The cocycle of an integer tensor. -/
def pairForm {d : ℕ} (c : Matrix (Fin d) (Fin d) ℤ) : singularCochain (FlatTorus d) ℝ 2 :=
  ∑ i, ∑ j, (c i j : ℝ) • pairCochain i j

theorem pairForm_mem_singularCocycles {d : ℕ} (c : Matrix (Fin d) (Fin d) ℤ) :
    pairForm c ∈ singularCocyclesB ℝ (FlatTorus d) ℝ 2 :=
  Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (pairCochain_mem_singularCocycles i j)

theorem pairForm_mem_relativeCocycles {d : ℕ} (c : Matrix (Fin d) (Fin d) ℤ) :
    pairForm c ∈ relativeCocycles ℝ (FlatTorus d) ℝ ∅ 2 :=
  ⟨mem_relativeCochains_iff_forall.2 fun _ h =>
    (h stdSimplex.barycenter).elim, pairForm_mem_singularCocycles c⟩

/-- The value on the cube of the cup product of two tensors. -/
def pairValue (c e : Matrix (Fin 4) (Fin 4) ℤ) : ℤ :=
  ∑ π : Equiv.Perm (Fin 4),
    ((Equiv.Perm.sign π : ℤˣ) : ℤ) * (c (π 0) (π 1) * e (π 2) (π 3))

/-- An integer matrix carries an affine simplex read in the torus to the affine simplex of the
images. -/
theorem map_matrixContinuousMap_affineSimplex {d n : ℕ} (M : Matrix (Fin d) (Fin d) ℤ)
    (p : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) :
    singularSimplexMap n (matrixContinuousMap M) (SingularSimplex.affineSimplex (projMap d) p) =
      SingularSimplex.affineSimplex (projMap d) (fun k => latticeMap M (p k)) := by
  refine SingularSimplex.ext_toMap fun s => ?_
  rw [toMap_singularSimplexMap, SingularSimplex.affineSimplex, SingularSimplex.toMap_ofMap,
    SingularSimplex.affineSimplex, SingularSimplex.toMap_ofMap]
  change matrixMap M (proj (SingularSimplex.affine p s)) =
    proj (SingularSimplex.affine (fun k => latticeMap M (p k)) s)
  rw [matrixMap_proj, SingularSimplex.affine_apply, SingularSimplex.affine_apply, map_sum]
  exact congrArg proj (Finset.sum_congr rfl fun k _ => map_smul _ _ _)

/-- The value on two consecutive edges of the cube of a pulled back coordinate cocycle. -/
theorem pairCochain_matrix_cubeVertex (M : Matrix (Fin 4) (Fin 4) ℤ) (π : Equiv.Perm (Fin 4))
    (i j a b : Fin 4) (hab : (b : ℕ) = (a : ℕ) + 1) :
    pairCochain i j (SingularSimplex.affineSimplex (projMap 4)
        ![latticeMap M (cubeVertex π a.castSucc), latticeMap M (cubeVertex π a.succ),
          latticeMap M (cubeVertex π b.succ)]) =
      ((M i (π a) * M j (π b) : ℤ) : ℝ) := by
  let u : Fin 5 → Fin 4 → ℤ := fun k l => if ((π.symm l : Fin 4) : ℕ) < (k : ℕ) then 1 else 0
  have hu : ∀ k l, latticeMap M (cubeVertex π k) l = ((∑ q, M l q * u k q : ℤ) : ℝ) := by
    intro k l
    rw [latticeMap_apply, Int.cast_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp [u, cubeVertex_apply, apply_ite (Int.cast : ℤ → ℝ)]
  have key : ∀ (c : Fin 4) (l : Fin 4),
      ∑ q, M l q * u c.succ q - ∑ q, M l q * u c.castSucc q = M l (π c) := by
    intro c l
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single (π c)]
    · simp [u]
    · intro q _ hq
      have h : ((π.symm q : Fin 4) : ℕ) ≠ (c : ℕ) := fun h =>
        hq (by rw [← Fin.ext h, Equiv.apply_symm_apply])
      simp only [u, Fin.val_succ, Fin.val_castSucc]
      by_cases h2 : ((π.symm q : Fin 4) : ℕ) < (c : ℕ)
      · rw [if_pos (by omega), if_pos h2, sub_self]
      · rw [if_neg (by omega), if_neg h2, sub_self]
    · simp
  have hb : (a.succ : Fin 5) = b.castSucc := Fin.ext (by simp [hab])
  rw [pairCochain_affineSimplex i j _ _ _ _ _ _ (hu _) (hu _) (hu _), key a i, hb, key b j]
  push_cast
  rfl

/-- **Cup values of pulled back tensors on the cube.** -/
theorem linearCombination_cup_pairForm_map (M : Matrix (Fin 4) (Fin 4) ℤ)
    (c e : Matrix (Fin 4) (Fin 4) ℤ) :
    Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 (pairForm c)
        (singularCochainMap ℝ ℝ 2 (matrixContinuousMap M) (pairForm e))) (cubeCycle 4) =
      (pairValue c (Mᵀ * e * M) : ℝ) := by
  rw [linearCombination_cubeCycle_four, pairValue, Int.cast_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  have hback : singularCochainMap ℝ ℝ 2 (matrixContinuousMap M) (pairForm e)
      (SingularSimplex.affineSimplex (projMap 4)
        ![cubeVertex π 2, cubeVertex π 3, cubeVertex π 4]) =
      (((Mᵀ * e * M) (π 2) (π 3) : ℤ) : ℝ) := by
    change pairForm e (singularSimplexMap 2 (matrixContinuousMap M) _) = _
    rw [map_matrixContinuousMap_affineSimplex,
      show (fun k => latticeMap M (![cubeVertex π 2, cubeVertex π 3, cubeVertex π 4] k)) =
        ![latticeMap M (cubeVertex π (2 : Fin 4).castSucc),
          latticeMap M (cubeVertex π (2 : Fin 4).succ),
          latticeMap M (cubeVertex π (3 : Fin 4).succ)] from by funext k; fin_cases k <;> rfl]
    simp only [pairForm, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      pairCochain_matrix_cubeVertex M π _ _ 2 3 rfl, Matrix.mul_apply, Matrix.transpose_apply,
      Finset.sum_mul]
    push_cast
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hfront : pairForm c (SingularSimplex.affineSimplex (projMap 4)
      ![cubeVertex π 0, cubeVertex π 1, cubeVertex π 2]) = ((c (π 0) (π 1) : ℤ) : ℝ) := by
    have h : ∀ i j, pairCochain i j (SingularSimplex.affineSimplex (projMap 4)
        ![cubeVertex π 0, cubeVertex π 1, cubeVertex π 2]) =
        (if i = π 0 then 1 else 0) * (if j = π 1 then 1 else 0) :=
      fun i j => pairCochain_cubeVertex π i j 0 1 rfl
    simp [pairForm, h]
  rw [cochainCup_two_two_affineSimplex, hfront, hback, zsmul_eq_mul]
  push_cast
  ring

/-- The real cohomology of degree two has dimension at most six. -/
theorem finiteDimensional_relativeCohomology_two_and_finrank_le :
    FiniteDimensional ℝ (relativeCohomology ℝ (FlatTorus 4) ℝ ∅ 2) ∧
      finrank ℝ (relativeCohomology ℝ (FlatTorus 4) ℝ ∅ 2) ≤ 6 := by
  obtain ⟨hfin, hle⟩ := finite_homology_and_finrank_le 4 2
  have hfin' : FiniteDimensional ℝ (((singularHomologyFunctor (ModuleCat ℝ) 2).obj
      (ModuleCat.of ℝ (ULift.{0} ℝ))).obj (TopCat.of (FlatTorus 4))) := hfin
  let K := LinearEquiv.ofBijective (singularCohomologyB.kronecker ℝ (FlatTorus 4) ℝ 2)
    (singularCohomologyB.kronecker_bijective_of_field ℝ (FlatTorus 4) ℝ 2)
  have hc : relativeCocycles ℝ (FlatTorus 4) ℝ ∅ 2 ≤ singularCocyclesB ℝ (FlatTorus 4) ℝ 2 :=
    inf_le_right
  let f : relativeCohomology ℝ (FlatTorus 4) ℝ ∅ 2 →ₗ[ℝ]
      singularCohomologyB ℝ (FlatTorus 4) ℝ 2 :=
    Submodule.mapQ _ _ (Submodule.inclusion hc) fun φ hφ => by
      obtain ⟨θ, -, hθ⟩ := hφ
      exact mem_singularCoboundaries_succ_iff.2 ⟨θ, hθ⟩
  have hf : Function.Injective f := by
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    refine (Submodule.Quotient.mk_eq_zero _).2 ?_
    obtain ⟨θ, hθ⟩ := mem_singularCoboundaries_succ_iff.1 ((Submodule.Quotient.mk_eq_zero _).1 hx)
    refine ⟨θ, mem_relativeCochains_iff_forall.2 fun _ h =>
      (h stdSimplex.barycenter).elim, hθ⟩
  have h1 : FiniteDimensional ℝ (singularCohomologyB ℝ (FlatTorus 4) ℝ 2) :=
    Module.Finite.equiv K.symm
  refine ⟨FiniteDimensional.of_injective f hf,
    ((LinearMap.finrank_le_finrank_of_injective hf).trans K.finrank_eq.le).trans ?_⟩
  exact Subspace.dual_finrank_eq.trans_le (hle.trans (by decide))

end Manifold.FlatTorus

end
