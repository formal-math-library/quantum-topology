/-
A fundamental cycle of the flat torus of every dimension: the unit cube cut into simplices.
-/
import Canon.Manifold.FundamentalCycle
import Canon.Lemmas.Manifold.FlatTorus
import Canon.Lemmas.Manifold.TorusFundamentalCycle
import Canon.Lemmas.AlgebraicTopology.Prism
import Canon.Lemmas.SingularHomology.ChainModule
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Order.Preorder.Finite

/-!
# The cube as a fundamental cycle of the flat torus

The unit cube of `ℝᵈ` is the union of the `d!` simplices
`1 ≥ x_{π 0} ≥ x_{π 1} ≥ ⋯ ≥ x_{π (d - 1)} ≥ 0`, one for every permutation `π` of the
coordinates; the simplex of `π` has the vertices `0, e_{π 0}, e_{π 0} + e_{π 1}, …`, and its
orientation is the sign of `π`.  The sum of these simplices with the signs of the permutations,
read in the torus `ℝᵈ / ℤᵈ`, is a fundamental cycle of the torus for every `d ≥ 1`.

## Main definitions

* `Manifold.FlatTorus.cubeVertex π k`: the vertices of the simplex of the permutation `π`.
* `Manifold.FlatTorus.cubeCycle d`: the cube as a singular `d`-chain of the torus.

## Main results

* `AlgebraicTopology.exists_boundary_eq_mapDomain_sub_of_homotopy`: homotopic maps carry a cycle
  to homologous cycles, for chains as finitely supported functions (from the chain homotopy of
  Mathlib's singular chain complex).
* `Manifold.FlatTorus.singularChainBoundary_cubeCycle`: the cube is a cycle.  A face opposite
  to an inner vertex is shared by the simplices of `π` and of `π` composed with a transposition
  of two consecutive indices; the face opposite to the first vertex of the simplex of `π` is the
  translate by a vector of the lattice of the face opposite to the last vertex of the simplex
  of `π` composed with the rotation of the indices.
* `Manifold.FlatTorus.isFundamentalCycle_cubeCycle`: the cube is a fundamental cycle for the
  standard orientation.  The translations of the torus are homotopic to the identity, so the
  cube may be translated until the given point is the barycentre of the simplex of the identity;
  the other simplices then miss the point, and the simplex of the identity shrinks towards it.
-/

open CategoryTheory Simplicial Opposite

universe u

namespace AlgebraicTopology

section ChainHomotopy

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- The boundary of finitely supported chains is the differential of Mathlib's integral singular
chain complex, read through `singularChainLinearEquivFinsupp`. -/
theorem singularChainBoundary_comp_singularChainLinearEquivFinsupp (n : ℕ) :
    (singularChainBoundary X (n + 1)).comp
        (singularChainLinearEquivFinsupp ℤ X (n + 1)).toLinearMap =
      (singularChainLinearEquivFinsupp ℤ X n).toLinearMap.comp
        ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).d (n + 1) n).hom := by
  refine singularChain_linearMap_ext ℤ fun σ => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, d_singularSimplexChain, map_sum,
    map_zsmul, singularChainLinearEquivFinsupp_singularSimplexChain, singularChainBoundary,
    LinearMap.sum_apply, LinearMap.smul_apply, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single]

/-- The push-forward of finitely supported chains along a continuous map is the chain map of
Mathlib's integral singular chain complex, read through `singularChainLinearEquivFinsupp`. -/
theorem lmapDomain_comp_singularChainLinearEquivFinsupp (f : C(X, Y)) (n : ℕ) :
    (Finsupp.lmapDomain ℤ ℤ ((TopCat.toSSet.map (TopCat.ofHom f)).app (op ⦋n⦌))).comp
        (singularChainLinearEquivFinsupp ℤ X n).toLinearMap =
      (singularChainLinearEquivFinsupp ℤ Y n).toLinearMap.comp
        ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom f)).f n).hom := by
  refine singularChain_linearMap_ext ℤ fun σ => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, map_singularSimplexChain,
    singularChainLinearEquivFinsupp_singularSimplexChain, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single]

/-- **Homotopic maps carry a cycle to homologous cycles.**  If `f` and `g` are homotopic and the
chain `z` of positive degree is a cycle, the push-forwards of `z` along `g` and along `f` differ
by a boundary. -/
theorem exists_boundary_eq_mapDomain_sub_of_homotopy {f g : C(X, Y)} (H : f.Homotopy g) {n : ℕ}
    (z : singularChain X (n + 1)) (hz : singularChainBoundary X (n + 1) z = 0) :
    ∃ w : singularChain Y (n + 2), singularChainBoundary Y (n + 2) w =
      Finsupp.lmapDomain ℤ ℤ ((TopCat.toSSet.map (TopCat.ofHom g)).app (op ⦋n + 1⦌)) z -
        Finsupp.lmapDomain ℤ ℤ ((TopCat.toSSet.map (TopCat.ofHom f)).app (op ⦋n + 1⦌)) z := by
  have H' : TopCat.Homotopy (TopCat.ofHom f) (TopCat.ofHom g) := H
  let h := H'.singularChainComplexFunctorObjMap (ModuleCat.of ℤ (ULift.{u} ℤ))
      (C := ModuleCat.{u} ℤ)
  have hcomm := h.comm (n + 1)
  rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex] at hcomm
  let c := (singularChainLinearEquivFinsupp ℤ X (n + 1)).symm z
  have hc : singularChainLinearEquivFinsupp ℤ X (n + 1) c = z := LinearEquiv.apply_symm_apply _ _
  have hdc : ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).d (n + 1) n).hom c = 0 := by
    apply (singularChainLinearEquivFinsupp ℤ X n).injective
    have h1 := congrArg (fun k => k c) (singularChainBoundary_comp_singularChainLinearEquivFinsupp
      (X := X) n)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h1
    rw [← h1, hc, hz, map_zero]
  have h2 := congrArg (fun k => k.hom c) hcomm
  simp only [ModuleCat.hom_add, ModuleCat.hom_comp, LinearMap.add_apply,
    LinearMap.comp_apply] at h2
  rw [hdc, map_zero, zero_add] at h2
  refine ⟨-(singularChainLinearEquivFinsupp ℤ Y (n + 2) ((h.hom (n + 1) (n + 2)).hom c)), ?_⟩
  have h3 := congrArg (fun k => k ((h.hom (n + 1) (n + 2)).hom c))
    (singularChainBoundary_comp_singularChainLinearEquivFinsupp (X := Y) (n + 1))
  have hf := congrArg (fun k => k c) (lmapDomain_comp_singularChainLinearEquivFinsupp f (n + 1))
  have hg := congrArg (fun k => k c) (lmapDomain_comp_singularChainLinearEquivFinsupp g (n + 1))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h3 hf hg
  rw [hc] at hf hg
  rw [map_neg, h3, hf, hg, h2, map_add]
  abel

end ChainHomotopy

end AlgebraicTopology

namespace Manifold

namespace FlatTorus

open scoped Manifold
open AlgebraicTopology Module

section Cube

variable {d : ℕ}

/-- The vertices of the simplex of the unit cube of `ℝᵈ` that belongs to the permutation `π`:
the vertex `k` is `e_{π 0} + ⋯ + e_{π (k - 1)}`, so its coordinate `j` is `1` if `π⁻¹ j < k` and
`0` otherwise.  The simplex is the set of the points with
`1 ≥ x_{π 0} ≥ x_{π 1} ≥ ⋯ ≥ x_{π (d - 1)} ≥ 0`. -/
def cubeVertex (π : Equiv.Perm (Fin d)) (k : Fin (d + 1)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j => if ((π.symm j : Fin d) : ℕ) < (k : ℕ) then (1 : ℝ) else 0

/-- The coordinates of the vertices. -/
theorem cubeVertex_apply (π : Equiv.Perm (Fin d)) (k : Fin (d + 1)) (j : Fin d) :
    cubeVertex π k j = if ((π.symm j : Fin d) : ℕ) < (k : ℕ) then (1 : ℝ) else 0 :=
  rfl

/-- The unit cube of `ℝᵈ`, cut into its `d!` simplices `1 ≥ x_{π 0} ≥ ⋯ ≥ x_{π (d - 1)} ≥ 0`
with the signs of the permutations `π`, read in the torus: a singular `d`-chain of the torus of
dimension `d`. -/
noncomputable def cubeCycle (d : ℕ) : singularChain (FlatTorus d) d :=
  ∑ π : Equiv.Perm (Fin d), ((Equiv.Perm.sign π : ℤˣ) : ℤ) • affineChain (projMap d) (cubeVertex π)

/-- A transposition of two consecutive indices does not change whether an index is below a
bound other than the larger of the two. -/
theorem swap_castSucc_succ_lt_iff {m : ℕ} (i : Fin m) (y : Fin (m + 1)) {l : ℕ}
    (hl : l ≠ (i : ℕ) + 1) :
    ((Equiv.swap i.castSucc i.succ y : Fin (m + 1)) : ℕ) < l ↔ (y : ℕ) < l := by
  by_cases h1 : y = i.castSucc
  · subst h1
    rw [Equiv.swap_apply_left]
    simp only [Fin.val_succ, Fin.val_castSucc]
    omega
  · by_cases h2 : y = i.succ
    · subst h2
      rw [Equiv.swap_apply_right]
      simp only [Fin.val_succ, Fin.val_castSucc]
      omega
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- The face of the simplex of `π` opposite to an inner vertex is also a face of the simplex of
`π` composed with the transposition of the two neighbouring indices. -/
theorem cubeVertex_mul_swap_comp_succAbove {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) (i : Fin m) :
    cubeVertex (π * Equiv.swap i.castSucc i.succ) ∘ (i.castSucc.succ : Fin (m + 2)).succAbove =
      cubeVertex π ∘ (i.castSucc.succ : Fin (m + 2)).succAbove := by
  funext k
  ext j
  have hl : (((i.castSucc.succ : Fin (m + 2)).succAbove k : Fin (m + 2)) : ℕ) ≠ (i : ℕ) + 1 := by
    intro h
    exact Fin.succAbove_ne (i.castSucc.succ : Fin (m + 2)) k (Fin.ext (by simpa using h))
  simp only [Function.comp_apply, cubeVertex_apply]
  have h := swap_castSucc_succ_lt_iff i (π.symm j) hl
  have hs : (π * Equiv.swap i.castSucc i.succ).symm j =
      Equiv.swap i.castSucc i.succ (π.symm j) := by
    change (π * Equiv.swap i.castSucc i.succ)⁻¹ j = _
    rw [mul_inv_rev, Equiv.swap_inv]
    rfl
  rw [hs]
  simp only [h]

/-- The chains of the faces opposite to an inner vertex cancel in pairs. -/
theorem sum_sign_smul_affineChain_inner {m : ℕ} (i : Fin m) :
    ∑ π : Equiv.Perm (Fin (m + 1)), ((Equiv.Perm.sign π : ℤˣ) : ℤ) •
      affineChain (projMap (m + 1))
        (cubeVertex π ∘ (i.castSucc.succ : Fin (m + 2)).succAbove) = 0 := by
  have hne : (i.castSucc : Fin (m + 1)) ≠ i.succ := (Fin.castSucc_lt_succ (i := i)).ne
  have h1 := Equiv.sum_comp (Equiv.mulRight (Equiv.swap i.castSucc i.succ))
    (fun π : Equiv.Perm (Fin (m + 1)) => ((Equiv.Perm.sign π : ℤˣ) : ℤ) •
      affineChain (projMap (m + 1))
        (cubeVertex π ∘ (i.castSucc.succ : Fin (m + 2)).succAbove))
  have h2 : ∀ π : Equiv.Perm (Fin (m + 1)),
      ((Equiv.Perm.sign (Equiv.mulRight (Equiv.swap i.castSucc i.succ) π) : ℤˣ) : ℤ) •
        affineChain (projMap (m + 1))
          (cubeVertex (Equiv.mulRight (Equiv.swap i.castSucc i.succ) π) ∘
            (i.castSucc.succ : Fin (m + 2)).succAbove) =
      -(((Equiv.Perm.sign π : ℤˣ) : ℤ) • affineChain (projMap (m + 1))
        (cubeVertex π ∘ (i.castSucc.succ : Fin (m + 2)).succAbove)) := by
    intro π
    rw [Equiv.coe_mulRight, cubeVertex_mul_swap_comp_succAbove, Equiv.Perm.sign_mul,
      Equiv.Perm.sign_swap hne]
    simp
  rw [Finset.sum_congr rfl fun π _ => h2 π, Finset.sum_neg_distrib] at h1
  exact self_eq_neg.1 h1.symm

/-- A vector of the standard basis goes to the neutral element of the torus. -/
theorem proj_single_one (j : Fin d) : proj (EuclideanSpace.single j (1 : ℝ)) = 0 := by
  have h := proj_add_single_one (0 : EuclideanSpace ℝ (Fin d)) j
  rwa [zero_add, proj_zero] at h

/-- The face of the simplex of `π` opposite to its first vertex is the translate by `e_{π 0}` of
the face opposite to the last vertex of the simplex of `π` composed with the rotation of the
indices. -/
theorem cubeVertex_comp_succAbove_zero {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) :
    cubeVertex π ∘ (0 : Fin (m + 2)).succAbove =
      fun k => (cubeVertex (π * finRotate (m + 1)) ∘ (Fin.last (m + 1)).succAbove) k +
        EuclideanSpace.single (π 0) (1 : ℝ) := by
  funext k
  ext j
  have hs : (π * finRotate (m + 1)).symm j = (finRotate (m + 1)).symm (π.symm j) := by
    change (π * finRotate (m + 1))⁻¹ j = _
    rw [mul_inv_rev]
    rfl
  obtain ⟨y, hy⟩ : ∃ y, (finRotate (m + 1)).symm (π.symm j) = y := ⟨_, rfl⟩
  have hy' : π.symm j = finRotate (m + 1) y := by
    rw [← hy, Equiv.apply_symm_apply]
  have hk : (k : ℕ) < m + 1 := k.2
  simp only [Function.comp_apply, Fin.succAbove_zero, Fin.succAbove_last, PiLp.add_apply,
    cubeVertex_apply, hs, hy', Equiv.symm_apply_apply, Fin.val_succ, Fin.val_castSucc,
    PiLp.single_apply]
  by_cases hlast : y = Fin.last m
  · have hj : j = π 0 := by
      rw [← finRotate_last, ← hlast, ← hy', Equiv.apply_symm_apply]
    rw [hlast, finRotate_last, if_pos (by simp), if_neg (by simp; omega), if_pos hj]
    norm_num
  · have hj : j ≠ π 0 := by
      intro hj
      apply hlast
      apply (finRotate (m + 1)).injective
      rw [finRotate_last, ← hy', hj, Equiv.symm_apply_apply]
    rw [coe_finRotate_of_ne_last hlast, if_neg hj, add_zero]
    simp only [Nat.add_lt_add_iff_right]

/-- The chain of the first face of the simplex of `π` is the chain of the last face of the
simplex of `π` composed with the rotation of the indices. -/
theorem affineChain_cubeVertex_comp_succAbove_zero {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) :
    affineChain (projMap (m + 1)) (cubeVertex π ∘ (0 : Fin (m + 2)).succAbove) =
      affineChain (projMap (m + 1))
        (cubeVertex (π * finRotate (m + 1)) ∘ (Fin.last (m + 1)).succAbove) := by
  rw [cubeVertex_comp_succAbove_zero, affineChain, affineSimplex_projMap_add _ (proj_single_one _)]
  rfl

/-- The chains of the first faces and of the last faces cancel. -/
theorem sum_sign_smul_affineChain_outer (m : ℕ) :
    ∑ π : Equiv.Perm (Fin (m + 1)), ((Equiv.Perm.sign π : ℤˣ) : ℤ) •
        affineChain (projMap (m + 1)) (cubeVertex π ∘ (0 : Fin (m + 2)).succAbove) =
      (-1 : ℤ) ^ m • ∑ π : Equiv.Perm (Fin (m + 1)), ((Equiv.Perm.sign π : ℤˣ) : ℤ) •
        affineChain (projMap (m + 1)) (cubeVertex π ∘ (Fin.last (m + 1)).succAbove) := by
  have h1 := Equiv.sum_comp (Equiv.mulRight (finRotate (m + 1)))
    (fun π : Equiv.Perm (Fin (m + 1)) => ((Equiv.Perm.sign π : ℤˣ) : ℤ) •
      affineChain (projMap (m + 1)) (cubeVertex π ∘ (Fin.last (m + 1)).succAbove))
  rw [← h1, Finset.smul_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [affineChain_cubeVertex_comp_succAbove_zero, Equiv.coe_mulRight, Equiv.Perm.sign_mul,
    sign_finRotate, smul_smul]
  congr 1
  have e : (-1 : ℤ) ^ m * (-1) ^ m = 1 := by
    rw [← pow_add]
    exact Even.neg_one_pow ⟨m, rfl⟩
  simp only [Nat.add_sub_cancel, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg,
    Units.val_one]
  rw [mul_left_comm, e, mul_one]

/-- **The cube is a cycle of the torus.**  The faces inside the cube cancel in pairs, and the
faces on opposite sides of the cube are the same singular simplices of the torus. -/
theorem singularChainBoundary_cubeCycle (m : ℕ) :
    singularChainBoundary (FlatTorus (m + 1)) (m + 1) (cubeCycle (m + 1)) = 0 := by
  have hb : singularChainBoundary (FlatTorus (m + 1)) (m + 1) (cubeCycle (m + 1)) =
      ∑ j : Fin (m + 2), (-1 : ℤ) ^ (j : ℕ) • ∑ π : Equiv.Perm (Fin (m + 1)),
        ((Equiv.Perm.sign π : ℤˣ) : ℤ) •
          affineChain (projMap (m + 1)) (cubeVertex π ∘ j.succAbove) := by
    rw [cubeCycle, map_sum]
    simp only [map_zsmul, singularChainBoundary_affineChain, Finset.smul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun π _ => smul_comm _ _ _
  rw [hb, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have hinner : ∑ i : Fin m, (-1 : ℤ) ^ ((i.castSucc.succ : Fin (m + 2)) : ℕ) •
      ∑ π : Equiv.Perm (Fin (m + 1)), ((Equiv.Perm.sign π : ℤˣ) : ℤ) •
        affineChain (projMap (m + 1))
          (cubeVertex π ∘ (i.castSucc.succ : Fin (m + 2)).succAbove) = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [sum_sign_smul_affineChain_inner, smul_zero]
  rw [hinner, zero_add, Fin.succ_last, sum_sign_smul_affineChain_outer, smul_smul]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_last]
  rw [← add_smul]
  have : (-1 : ℤ) ^ m + (-1) ^ (m + 1) = 0 := by ring
  rw [this, zero_smul]

end Cube

section TailSum

variable {n : ℕ}

/-- The sum of the entries of `t` with index above `a`. -/
def tailSum (t : Fin (n + 1) → ℝ) (a : ℕ) : ℝ :=
  ∑ k : Fin (n + 1), if a < (k : ℕ) then t k else 0

/-- The tail sums of non-negative entries are non-negative. -/
theorem tailSum_nonneg {t : Fin (n + 1) → ℝ} (ht : ∀ k, 0 ≤ t k) (a : ℕ) : 0 ≤ tailSum t a :=
  Finset.sum_nonneg fun k _ => by split_ifs; exacts [ht k, le_rfl]

/-- A tail sum of non-negative entries is at most the sum of all entries. -/
theorem tailSum_le_sum {t : Fin (n + 1) → ℝ} (ht : ∀ k, 0 ≤ t k) (a : ℕ) :
    tailSum t a ≤ ∑ k, t k :=
  Finset.sum_le_sum fun k _ => by split_ifs; exacts [le_rfl, ht k]

/-- The tail sums of non-negative entries decrease with the index. -/
theorem tailSum_anti {t : Fin (n + 1) → ℝ} (ht : ∀ k, 0 ≤ t k) {a b : ℕ} (hab : a ≤ b) :
    tailSum t b ≤ tailSum t a :=
  Finset.sum_le_sum fun k _ => by
    by_cases hb : b < (k : ℕ)
    · rw [if_pos hb, if_pos (lt_of_le_of_lt hab hb)]
    · rw [if_neg hb]
      split_ifs
      exacts [ht k, le_rfl]

/-- The tail sum above the last index is zero. -/
theorem tailSum_of_le (t : Fin (n + 1) → ℝ) {a : ℕ} (ha : n ≤ a) : tailSum t a = 0 :=
  Finset.sum_eq_zero fun k _ => if_neg (by have := k.2; omega)

/-- The tail sums telescope. -/
theorem tailSum_eq_add (t : Fin (n + 1) → ℝ) (k : Fin (n + 1)) {a : ℕ} (hk : (k : ℕ) = a + 1) :
    tailSum t a = t k + tailSum t (a + 1) := by
  classical
  have h : ∀ k' : Fin (n + 1), (if a < (k' : ℕ) then t k' else 0) =
      (if k' = k then t k' else 0) + if a + 1 < (k' : ℕ) then t k' else 0 := by
    intro k'
    by_cases hkk : k' = k
    · subst hkk
      rw [if_pos rfl, if_pos (by omega), if_neg (by omega), add_zero]
    · have hne : (k' : ℕ) ≠ a + 1 := fun h' => hkk (Fin.ext (h'.trans hk.symm))
      rw [if_neg hkk, zero_add]
      by_cases h1 : a < (k' : ℕ)
      · rw [if_pos h1, if_pos (by omega)]
      · rw [if_neg h1, if_neg (by omega)]
  rw [tailSum, Finset.sum_congr rfl fun k' _ => h k', Finset.sum_add_distrib,
    Finset.sum_ite_eq' Finset.univ k t, if_pos (Finset.mem_univ _)]
  rfl

/-- The sum of all entries is the first entry plus the first tail sum. -/
theorem sum_eq_add_tailSum (t : Fin (n + 1) → ℝ) : ∑ k, t k = t 0 + tailSum t 0 := by
  classical
  have h : ∀ k' : Fin (n + 1), t k' =
      (if k' = 0 then t k' else 0) + if 0 < (k' : ℕ) then t k' else 0 := by
    intro k'
    by_cases hkk : k' = 0
    · subst hkk
      simp
    · have : 0 < (k' : ℕ) := Nat.pos_of_ne_zero fun h' => hkk (Fin.ext h')
      rw [if_neg hkk, zero_add, if_pos this]
  rw [Finset.sum_congr rfl fun k' _ => h k', Finset.sum_add_distrib,
    Finset.sum_ite_eq' Finset.univ (0 : Fin (n + 1)) t, if_pos (Finset.mem_univ _)]
  rfl

/-- If the entries sum to `1` and the tail sums are `(n - a) / (n + 1)`, every entry is
`1 / (n + 1)`. -/
theorem apply_eq_of_tailSum_eq (t : Fin (n + 1) → ℝ) (h1 : ∑ k, t k = 1)
    (h : ∀ j : Fin n, tailSum t j = ((n : ℝ) - (j : ℕ)) / ((n : ℝ) + 1)) (k : Fin (n + 1)) :
    t k = 1 / ((n : ℝ) + 1) := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have h' : ∀ a : ℕ, a ≤ n → tailSum t a = ((n : ℝ) - a) / ((n : ℝ) + 1) := by
    intro a ha
    rcases ha.lt_or_eq with h2 | h2
    · exact h ⟨a, h2⟩
    · rw [tailSum_of_le t h2.ge, h2, sub_self, zero_div]
  rcases Nat.eq_zero_or_pos (k : ℕ) with hk | hk
  · have hk0 : k = 0 := Fin.ext hk
    have h2 := sum_eq_add_tailSum t
    rw [h1, h' 0 (Nat.zero_le n), ← hk0] at h2
    field_simp at h2 ⊢
    push_cast at h2
    linarith
  · obtain ⟨a, ha⟩ : ∃ a, (k : ℕ) = a + 1 := ⟨(k : ℕ) - 1, by omega⟩
    have h2 := tailSum_eq_add t k ha
    have hk' := k.2
    rw [h' a (by omega), h' (a + 1) (by omega)] at h2
    field_simp at h2 ⊢
    push_cast at h2
    linarith

/-- The tail sums of the constant family. -/
theorem tailSum_const (c : ℝ) {a : ℕ} (ha : a ≤ n) :
    tailSum (fun _ : Fin (n + 1) => c) a = ((n : ℝ) - a) * c := by
  induction ha using Nat.decreasingInduction with
  | self => rw [tailSum_of_le _ le_rfl, sub_self, zero_mul]
  | of_succ b hb ih =>
    rw [tailSum_eq_add _ (⟨b + 1, by omega⟩ : Fin (n + 1)) rfl, ih]
    push_cast
    ring

end TailSum

section Centre

variable {d : ℕ}

/-- The coordinates of a point of the simplex of `π` are tail sums of its barycentric
coordinates. -/
theorem affine_cubeVertex_apply (π : Equiv.Perm (Fin d)) (s : stdSimplex ℝ (Fin (d + 1)))
    (j : Fin d) :
    SingularSimplex.affine (cubeVertex π) s j = tailSum s ((π.symm j : Fin d) : ℕ) := by
  rw [affine_apply_coord, tailSum]
  exact Finset.sum_congr rfl fun k _ => by rw [cubeVertex_apply, mul_ite, mul_one, mul_zero]

/-- The barycentre of the simplex of the identity permutation: the point with coordinates
`(d - j) / (d + 1)`. -/
noncomputable def cubeCentre (d : ℕ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j => ((d : ℝ) - ((j : ℕ) : ℝ)) / ((d : ℝ) + 1)

/-- The coordinates of the barycentre. -/
theorem cubeCentre_apply (j : Fin d) :
    cubeCentre d j = ((d : ℝ) - ((j : ℕ) : ℝ)) / ((d : ℝ) + 1) :=
  rfl

/-- The coordinates of the barycentre are positive. -/
theorem cubeCentre_pos (j : Fin d) : 0 < cubeCentre d j := by
  rw [cubeCentre_apply]
  have : ((j : ℕ) : ℝ) < d := by exact_mod_cast j.2
  exact div_pos (by linarith) (by positivity)

/-- The coordinates of the barycentre are less than one. -/
theorem cubeCentre_lt_one (j : Fin d) : cubeCentre d j < 1 := by
  rw [cubeCentre_apply, div_lt_one (by positivity)]
  have : (0 : ℝ) ≤ ((j : ℕ) : ℝ) := Nat.cast_nonneg _
  linarith

/-- The barycentre of the simplex of the identity is the image of the barycentre of the standard
simplex. -/
theorem affine_cubeVertex_one_barycenter :
    SingularSimplex.affine (cubeVertex (1 : Equiv.Perm (Fin d)))
      (stdSimplex.barycenter : stdSimplex ℝ (Fin (d + 1))) = cubeCentre d := by
  ext j
  rw [affine_cubeVertex_apply, cubeCentre_apply]
  have h : ((stdSimplex.barycenter : stdSimplex ℝ (Fin (d + 1))) : Fin (d + 1) → ℝ) =
      fun _ => ((d : ℝ) + 1)⁻¹ := by
    funext k
    refine (stdSimplex.barycenter_apply k).trans ?_
    simp
  have hj : (1 : Equiv.Perm (Fin d)).symm j = j := rfl
  change tailSum ((stdSimplex.barycenter : stdSimplex ℝ (Fin (d + 1))) : Fin (d + 1) → ℝ) _ = _
  rw [h, hj, tailSum_const _ j.2.le, div_eq_mul_inv]

/-- A real number of absolute value less than one which is an integer is zero. -/
theorem eq_zero_of_abs_lt_one_of_eq_intCast {r : ℝ} (hr : |r| < 1) {n : ℤ} (h : r = n) : r = 0 := by
  have h1 : |(n : ℝ)| < 1 := h ▸ hr
  have h2 : |n| < 1 := by exact_mod_cast h1
  rw [h, Int.abs_lt_one_iff.1 h2, Int.cast_zero]

/-- A monotone permutation of `Fin d` is the identity. -/
theorem perm_eq_one_of_monotone (π : Equiv.Perm (Fin d)) (h : Monotone π) : π = 1 :=
  Equiv.ext fun i => congrFun (h.strictMono_of_injective π.injective).eq_id i

/-- A point of the simplex of `π` whose coordinates differ from those of the barycentre of the
simplex of the identity by integers: then `π` is the identity and the point is the image of the
barycentre. -/
theorem tailSum_eq_of_forall_exists_intCast {π : Equiv.Perm (Fin d)}
    {s : stdSimplex ℝ (Fin (d + 1))} {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (h : ∀ i, ∃ n : ℤ, c * (SingularSimplex.affine (cubeVertex π) s i - cubeCentre d i) = n)
    (j : Fin d) :
    tailSum s ((π.symm j : Fin d) : ℕ) = cubeCentre d j := by
  obtain ⟨n, hn⟩ := h j
  have h0 : 0 ≤ tailSum s ((π.symm j : Fin d) : ℕ) := tailSum_nonneg s.2.1 _
  have h1 : tailSum s ((π.symm j : Fin d) : ℕ) ≤ 1 :=
    (tailSum_le_sum s.2.1 _).trans_eq s.2.2
  have h2 := cubeCentre_pos j
  have h3 := cubeCentre_lt_one j
  rw [affine_cubeVertex_apply] at hn
  have habs : |c * (tailSum s ((π.symm j : Fin d) : ℕ) - cubeCentre d j)| < 1 := by
    rw [abs_mul, abs_of_pos hc]
    have h4 : |tailSum s ((π.symm j : Fin d) : ℕ) - cubeCentre d j| < 1 := by
      rw [abs_lt]
      constructor <;> linarith
    calc c * |tailSum s ((π.symm j : Fin d) : ℕ) - cubeCentre d j|
        ≤ 1 * |tailSum s ((π.symm j : Fin d) : ℕ) - cubeCentre d j| :=
          mul_le_mul_of_nonneg_right hc1 (abs_nonneg _)
      _ < 1 := by rwa [one_mul]
  have h5 := eq_zero_of_abs_lt_one_of_eq_intCast habs hn
  rcases mul_eq_zero.1 h5 with h6 | h6
  · exact absurd h6 hc.ne'
  · linarith

/-- Only the simplex of the identity contains, modulo the lattice, the barycentre of the simplex
of the identity. -/
theorem eq_one_of_forall_tailSum_eq {π : Equiv.Perm (Fin d)} {s : stdSimplex ℝ (Fin (d + 1))}
    (h : ∀ j, tailSum s ((π.symm j : Fin d) : ℕ) = cubeCentre d j) : π = 1 := by
  refine perm_eq_one_of_monotone π fun a b hab => ?_
  have ha := h (π a)
  have hb := h (π b)
  rw [Equiv.symm_apply_apply] at ha hb
  have h1 : tailSum s (b : ℕ) ≤ tailSum s (a : ℕ) := tailSum_anti s.2.1 (by exact_mod_cast hab)
  rw [ha, hb, cubeCentre_apply, cubeCentre_apply, div_le_div_iff_of_pos_right (by positivity)] at h1
  have h2 : ((π a : ℕ) : ℝ) ≤ ((π b : ℕ) : ℝ) := by linarith
  exact_mod_cast h2

end Centre

section Local

variable {d : ℕ}

/-- The translation of the torus by the image of a vector of `ℝᵈ`. -/
def translate (v : EuclideanSpace ℝ (Fin d)) : C(FlatTorus d, FlatTorus d) :=
  ⟨fun q => q + proj v, continuous_add_const _⟩

/-- Every translation of the torus is homotopic to the identity. -/
def translateHomotopy (v : EuclideanSpace ℝ (Fin d)) :
    (ContinuousMap.id (FlatTorus d)).Homotopy (translate v) where
  toFun p := p.2 + proj ((p.1 : ℝ) • v)
  continuous_toFun := continuous_snd.add (continuous_proj.comp
    ((continuous_subtype_val.comp continuous_fst).smul continuous_const))
  map_zero_left q := by simp [proj_zero]
  map_one_left q := by simp [translate]

/-- A translation of the torus carries an affine simplex read in the torus to the translated
affine simplex. -/
theorem map_translate_affineSimplex (v : EuclideanSpace ℝ (Fin d)) {n : ℕ}
    (p : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) :
    (TopCat.toSSet.map (TopCat.ofHom (translate v))).app (op ⦋n⦌)
        (SingularSimplex.affineSimplex (projMap d) p) =
      SingularSimplex.affineSimplex (projMap d) (fun k => p k + v) := by
  refine SingularSimplex.ext_toMap fun s => ?_
  change translate v (SingularSimplex.toMap (SingularSimplex.affineSimplex (projMap d) p) s) =
    SingularSimplex.toMap (SingularSimplex.affineSimplex (projMap d) (fun k => p k + v)) s
  rw [SingularSimplex.affineSimplex, SingularSimplex.toMap_ofMap, SingularSimplex.affineSimplex,
    SingularSimplex.toMap_ofMap]
  change proj (SingularSimplex.affine p s) + proj v =
    proj (SingularSimplex.affine (fun k => p k + v) s)
  rw [affine_add, proj_add]

/-- The translate of the cube differs from the cube by a boundary. -/
theorem exists_boundary_eq_translate_sub_cubeCycle (m : ℕ) (v : EuclideanSpace ℝ (Fin (m + 1))) :
    ∃ w : singularChain (FlatTorus (m + 1)) (m + 2),
      singularChainBoundary (FlatTorus (m + 1)) (m + 2) w =
        ∑ π : Equiv.Perm (Fin (m + 1)), ((Equiv.Perm.sign π : ℤˣ) : ℤ) •
          affineChain (projMap (m + 1)) (fun k => cubeVertex π k + v) - cubeCycle (m + 1) := by
  obtain ⟨w, hw⟩ := exists_boundary_eq_mapDomain_sub_of_homotopy (translateHomotopy v)
    (cubeCycle (m + 1)) (singularChainBoundary_cubeCycle m)
  refine ⟨w, ?_⟩
  have hid : ∀ σ, (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.id (FlatTorus (m + 1))))).app
      (op ⦋m + 1⦌) σ = σ := fun σ => SingularSimplex.ext_toMap fun s => rfl
  have hid' : Finsupp.lmapDomain ℤ ℤ
      ((TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.id (FlatTorus (m + 1))))).app
        (op ⦋m + 1⦌)) (cubeCycle (m + 1)) = cubeCycle (m + 1) := by
    rw [Finsupp.lmapDomain_apply]
    exact (Finsupp.mapDomain_congr (g := id) fun σ _ => hid σ).trans Finsupp.mapDomain_id
  rw [hw, hid']
  congr 1
  rw [cubeCycle, map_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [map_zsmul, affineChain, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
    map_translate_affineSimplex]
  rfl

/-- After the translation that moves the barycentre of the simplex of the identity to `y`, the
simplices of the other permutations miss the image of `y` in the torus. -/
theorem affineChain_cubeVertex_add_mem_compl {π : Equiv.Perm (Fin d)} (hπ : π ≠ 1)
    (y : EuclideanSpace ℝ (Fin d)) :
    affineChain (projMap d) (fun k => cubeVertex π k + (y - cubeCentre d)) ∈
      singularChainsIn (FlatTorus d) {proj y}ᶜ d := by
  refine affineChain_mem_singularChainsIn _ _ fun s hs => hπ ?_
  have h1 : proj (SingularSimplex.affine (cubeVertex π) s + (y - cubeCentre d)) = proj y := by
    rw [← affine_add]
    exact hs
  have h2 := proj_eq_proj_iff.1 h1
  refine eq_one_of_forall_tailSum_eq (s := s)
    (tailSum_eq_of_forall_exists_intCast (c := 1) one_pos le_rfl fun i => ?_)
  obtain ⟨n, hn⟩ := h2 i
  refine ⟨-n, ?_⟩
  simp only [PiLp.add_apply, PiLp.sub_apply] at hn
  push_cast
  linarith

/-- The image of an affine simplex under a homothety. -/
theorem affine_add_smul_sub {n : ℕ} (p : Fin (n + 1) → EuclideanSpace ℝ (Fin d))
    (y c : EuclideanSpace ℝ (Fin d)) (ε : ℝ) (s : stdSimplex ℝ (Fin (n + 1))) :
    SingularSimplex.affine (fun k => y + ε • (p k - c)) s =
      y + ε • (SingularSimplex.affine p s - c) := by
  have h1 : ∑ k, (s : Fin (n + 1) → ℝ) k = 1 := s.2.2
  simp only [SingularSimplex.affine_apply, smul_add, smul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.sum_smul, h1, one_smul, Finset.smul_sum]
  congr 2
  exact Finset.sum_congr rfl fun k _ => smul_comm _ _ _

/-- **Shrinking the simplex of the identity.**  The simplex of the identity, translated so that
its barycentre is `y`, differs from its image under the homothety of ratio `0 < ε ≤ 1` centred
at `y`, read in the torus, by a boundary and a chain that misses the image of `y`. -/
theorem exists_boundary_eq_affineChain_sub_small (y : EuclideanSpace ℝ (Fin d)) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ (w : singularChain (FlatTorus d) (d + 1)) (u : singularChain (FlatTorus d) d),
      u ∈ singularChainsIn (FlatTorus d) {proj y}ᶜ d ∧
        singularChainBoundary (FlatTorus d) (d + 1) w =
          affineChain (projMap d)
              (fun k => cubeVertex (1 : Equiv.Perm (Fin d)) k + (y - cubeCentre d)) -
            affineChain (projMap d)
              (fun k => y + ε • (cubeVertex (1 : Equiv.Perm (Fin d)) k - cubeCentre d)) - u := by
  let H : C(stdSimplex ℝ (Fin (d + 1)) × unitInterval, FlatTorus d) :=
    ⟨fun p => proj (y + (ε + (p.2 : ℝ) * (1 - ε)) •
      (SingularSimplex.affine (cubeVertex (1 : Equiv.Perm (Fin d))) p.1 - cubeCentre d)),
      continuous_proj.comp (continuous_const.add
        ((continuous_const.add ((continuous_subtype_val.comp continuous_snd).mul
          continuous_const)).smul
          (((SingularSimplex.affine _).continuous.comp continuous_fst).sub continuous_const)))⟩
  have hH : ∀ t : stdSimplex ℝ (Fin (d + 1)), (∃ i, (t : Fin (d + 1) → ℝ) i = 0) →
      ∀ s, H (t, s) ∈ ({proj y}ᶜ : Set (FlatTorus d)) := by
    rintro t ⟨i, hi⟩ s hmem
    have hc : 0 < ε + (s : ℝ) * (1 - ε) :=
      add_pos_of_pos_of_nonneg hε (mul_nonneg s.2.1 (sub_nonneg.2 hε1))
    have hc1 : ε + (s : ℝ) * (1 - ε) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right s.2.2 (sub_nonneg.2 hε1)
      linarith
    have h2 := proj_eq_proj_iff.1 (Set.mem_singleton_iff.1 hmem)
    have h3 : ∀ j : Fin d, tailSum t (((1 : Equiv.Perm (Fin d)).symm j : Fin d) : ℕ) =
        cubeCentre d j :=
      tailSum_eq_of_forall_exists_intCast hc hc1 fun j => by
        obtain ⟨n, hn⟩ := h2 j
        refine ⟨-n, ?_⟩
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hn
        push_cast
        linarith
    have h4 := apply_eq_of_tailSum_eq t t.2.2 (fun j => (h3 j).trans (cubeCentre_apply j)) i
    rw [hi] at h4
    have : (0 : ℝ) < 1 / ((d : ℝ) + 1) := by positivity
    linarith
  obtain ⟨w, u, hu, hw⟩ := exists_boundary_eq_sub_of_homotopy ({proj y}ᶜ : Set (FlatTorus d)) H hH
  refine ⟨w, u, hu, ?_⟩
  rw [hw, affineChain, affineChain]
  congr 2
  · refine congrArg (fun σ => Finsupp.single (SingularSimplex.ofMap σ) (1 : ℤ))
      (ContinuousMap.ext fun t => ?_)
    change proj (y + (ε + ((1 : unitInterval) : ℝ) * (1 - ε)) •
      (SingularSimplex.affine (cubeVertex (1 : Equiv.Perm (Fin d))) t - cubeCentre d)) =
      proj (SingularSimplex.affine (fun k => cubeVertex (1 : Equiv.Perm (Fin d)) k +
        (y - cubeCentre d)) t)
    rw [affine_add, Set.Icc.coe_one, one_mul, add_sub_cancel, one_smul]
    congr 1
    abel
  · refine congrArg (fun σ => Finsupp.single (SingularSimplex.ofMap σ) (1 : ℤ))
      (ContinuousMap.ext fun t => ?_)
    change proj (y + (ε + ((0 : unitInterval) : ℝ) * (1 - ε)) •
      (SingularSimplex.affine (cubeVertex (1 : Equiv.Perm (Fin d))) t - cubeCentre d)) =
      proj (SingularSimplex.affine (fun k => y + ε • (cubeVertex (1 : Equiv.Perm (Fin d)) k -
        cubeCentre d)) t)
    rw [affine_add_smul_sub, Set.Icc.coe_zero, zero_mul, add_zero]

/-- The edge vectors at the first vertex of the simplex of the identity, multiplied by `ε > 0`,
form a basis of `ℝᵈ` with the standard orientation: in the standard basis they are
`ε (e_0 + ⋯ + e_i)`, a triangular family with diagonal `ε`. -/
theorem exists_basis_cubeVertex {ε : ℝ} (hε : 0 < ε) :
    ∃ B : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin d)))) ℝ (EuclideanSpace ℝ (Fin d)),
      (∀ (i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin d)))) (k : Fin (d + 1)),
        (k : ℕ) = (i : ℕ) + 1 →
          B i = ε • (cubeVertex (1 : Equiv.Perm (Fin d)) k - cubeVertex 1 0)) ∧
      B.orientation = (Orientation.euclidean d).toFun 0 := by
  classical
  have hfin : finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  let e : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin d)))) ℝ (EuclideanSpace ℝ (Fin d)) :=
    (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.reindex (finCongr hfin.symm)
  let v : Fin (finrank ℝ (EuclideanSpace ℝ (Fin d))) → EuclideanSpace ℝ (Fin d) := fun i =>
    ε • (cubeVertex (1 : Equiv.Perm (Fin d)) (finCongr hfin i).succ - cubeVertex 1 0)
  have hrepr : ∀ i j, e.repr (v j) i = if (i : ℕ) ≤ (j : ℕ) then ε else 0 := by
    intro i j
    have h1 : e.repr (v j) i = v j (finCongr hfin i) := by
      simp [e]
    have h2 : ∀ (k : Fin (d + 1)) (l : Fin d), cubeVertex (1 : Equiv.Perm (Fin d)) k l =
        if (l : ℕ) < (k : ℕ) then (1 : ℝ) else 0 := fun k l => rfl
    rw [h1]
    simp only [v, PiLp.smul_apply, PiLp.sub_apply, h2, smul_eq_mul,
      Fin.val_succ, Fin.val_zero, finCongr_apply, Fin.val_cast, Nat.not_lt_zero, if_false,
      sub_zero, Nat.lt_succ_iff]
    split_ifs <;> simp
  have hdet : e.det v = ε ^ finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    rw [Basis.det_apply, Matrix.det_of_isUpperTriangular]
    · simp [Basis.toMatrix_apply, hrepr]
    · intro i j hij
      rw [Basis.toMatrix_apply, hrepr, if_neg]
      exact not_le.2 hij
  have hunit : IsUnit (e.det v) := by
    rw [hdet]
    exact (pow_pos hε _).ne'.isUnit
  obtain ⟨hli, hsp⟩ := (Basis.is_basis_iff_det e).2 hunit
  refine ⟨Basis.mk hli hsp.ge, fun i k hk => ?_, ?_⟩
  · rw [Basis.mk_apply]
    have hk' : k = (finCongr hfin i).succ := Fin.ext (by simpa using hk)
    rw [hk']
  · refine Eq.trans ?_ (Basis.orientation_reindex _ _)
    symm
    rw [Basis.orientation_eq_iff_det_pos, Basis.coe_mk, hdet]
    exact pow_pos hε _

/-- **The cube is a fundamental cycle of the torus.**  For every `d ≥ 1` the unit cube of `ℝᵈ`,
cut into its `d!` simplices with the signs of the permutations and read in the torus `ℝᵈ / ℤᵈ`,
is a fundamental cycle of the torus with its standard orientation. -/
theorem isFundamentalCycle_cubeCycle (m : ℕ) :
    IsFundamentalCycle (orientation (m + 1)) (cubeCycle (m + 1)) := by
  classical
  refine ⟨finrank_euclideanSpace_fin, ?_, fun x _ => ?_⟩
  · rw [singularChainBoundary_cubeCycle]
    exact Submodule.zero_mem _
  · obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (isOpen_extChartAt_target (I := 𝓡 (m + 1)) x)
      (extChartAt (𝓡 (m + 1)) x x) (mem_extChartAt_target x)
    have hxy : proj (extChartAt (𝓡 (m + 1)) x x) = x :=
      proj_extChartAt x (mem_extChartAt_source x)
    -- the size of the small simplex
    have hC : 0 ≤ ∑ k, ‖cubeVertex (1 : Equiv.Perm (Fin (m + 1))) k - cubeCentre (m + 1)‖ :=
      Finset.sum_nonneg fun k _ => norm_nonneg _
    obtain ⟨ε, hε, hε1, hεδ⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
        ε * ∑ k, ‖cubeVertex (1 : Equiv.Perm (Fin (m + 1))) k - cubeCentre (m + 1)‖ < δ := by
      refine ⟨min 1 (δ / (2 * (∑ k, ‖cubeVertex (1 : Equiv.Perm (Fin (m + 1))) k -
        cubeCentre (m + 1)‖ + 1))), lt_min one_pos (by positivity), min_le_left _ _, ?_⟩
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (min_le_right _ _) hC) ?_
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    -- the vertices of the small simplex
    let a : Fin (m + 1 + 1) → EuclideanSpace ℝ (Fin (m + 1)) := fun k =>
      extChartAt (𝓡 (m + 1)) x x +
        ε • (cubeVertex (1 : Equiv.Perm (Fin (m + 1))) k - cubeCentre (m + 1))
    have hmem : ∀ k, a k ∈ Metric.ball (extChartAt (𝓡 (m + 1)) x x) δ := by
      intro k
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos hε]
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ hε.le) hεδ
      exact Finset.single_le_sum (f := fun k => ‖cubeVertex (1 : Equiv.Perm (Fin (m + 1))) k -
        cubeCentre (m + 1)‖) (fun k _ => norm_nonneg _) (Finset.mem_univ k)
    obtain ⟨w₁, hw₁⟩ := exists_boundary_eq_translate_sub_cubeCycle m
      (extChartAt (𝓡 (m + 1)) x x - cubeCentre (m + 1))
    obtain ⟨w₂, u₂, hu₂, hw₂⟩ :=
      exists_boundary_eq_affineChain_sub_small (extChartAt (𝓡 (m + 1)) x x) hε hε1
    rw [hxy] at hu₂
    obtain ⟨B, hB1, hB2⟩ := exists_basis_cubeVertex (d := m + 1) hε
    refine ⟨a, B, stdSimplex.barycenter, SingularSimplex.affineSimplex (projMap (m + 1)) a,
      w₂ - w₁, u₂ + ∑ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin (m + 1)))).erase 1,
        ((Equiv.Perm.sign π : ℤˣ) : ℤ) • affineChain (projMap (m + 1))
          (fun k => cubeVertex π k + (extChartAt (𝓡 (m + 1)) x x - cubeCentre (m + 1))),
      1, ?_, Or.inl ⟨hB2, rfl⟩, ?_, ?_, fun t => ⟨?_, ?_⟩, ?_, ?_⟩
    · intro i k hk
      refine (hB1 i k hk).trans ?_
      simp only [a, add_sub_add_left_eq_sub, ← smul_sub, sub_sub_sub_cancel_right]
    · intro k
      rw [stdSimplex.barycenter_apply]
      positivity
    · have h := affine_add_smul_sub (cubeVertex (1 : Equiv.Perm (Fin (m + 1))))
        (extChartAt (𝓡 (m + 1)) x x) (cubeCentre (m + 1)) ε
        (stdSimplex.barycenter : stdSimplex ℝ (Fin (m + 1 + 1)))
      rw [affine_cubeVertex_one_barycenter, sub_self, smul_zero, add_zero] at h
      exact h
    · exact hball ((convex_ball _ δ).sum_mem (fun k _ => t.2.1 k) t.2.2 fun k _ => hmem k)
    · change SingularSimplex.toMap (SingularSimplex.affineSimplex (projMap (m + 1)) a) t = _
      rw [SingularSimplex.affineSimplex, SingularSimplex.toMap_ofMap, extChartAt_symm_apply]
      rfl
    · refine Submodule.add_mem _ hu₂ (Submodule.sum_mem _ fun π hπ => Submodule.smul_mem _ _ ?_)
      have h := affineChain_cubeVertex_add_mem_compl (Finset.ne_of_mem_erase hπ)
        (extChartAt (𝓡 (m + 1)) x x)
      rwa [hxy] at h
    · have hsum := Finset.add_sum_erase (Finset.univ : Finset (Equiv.Perm (Fin (m + 1))))
        (fun π => ((Equiv.Perm.sign π : ℤˣ) : ℤ) • affineChain (projMap (m + 1))
          (fun k => cubeVertex π k + (extChartAt (𝓡 (m + 1)) x x - cubeCentre (m + 1))))
        (Finset.mem_univ 1)
      rw [map_sub, hw₂, hw₁, ← hsum]
      simp only [Equiv.Perm.sign_one, Units.val_one, one_smul]
      change _ = _ - affineChain (projMap (m + 1)) a - _
      abel

end Local

end FlatTorus

end Manifold
