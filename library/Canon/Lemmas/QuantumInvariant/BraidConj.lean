/-
Conjugation by Lusztig's braid elements of a matrix module is the braid automorphism.
-/
import Canon.Lemmas.QuantumGroup.BraidEltRep
import Canon.Lemmas.QuantumGroup.PBW.Braid
import Canon.Lemmas.QuantumInvariant.HighestWeightLattice

/-!
# Braid elements of a matrix module and the braid automorphisms

Let `ρ` be a module of finite dimension with a basis over the quantum group
`Uq K (s ^ D) (RootDatum.rootLattice C)`, given by matrices, at a parameter `v = s ^ D` which is
not a root of unity, and suppose that `ρ` is the sum of its weight spaces.  For each index `i`
Lusztig's braid element `T_i` of the module (`QuantumGroup.braidElt` on the divided powers of
`E_i`, `F_i` and the projections `coordProj (weightProj C s ρ) i`) implements the braid operator
`T_i` of the quantum group (Lusztig, Introduction to Quantum Groups, 37.1.2 and 37.2.3):

* `braidElt_mul_map_E`, `braidElt_mul_map_F`, `braidElt_mul_map_K`: `T_i ρ(E_j) = ρ(T_i E_j) T_i`,
  `T_i ρ(F_j) = ρ(T_i F_j) T_i` and `T_i ρ(K_μ) = ρ(K_(s_i μ)) T_i`, with the values
  `Uq.braidE`, `Uq.braidF` of the braid operator on the generators;
* `braidElt_mul_map_braid`: for a Cartan datum of finite type, `T_i ρ(u) = ρ(T_i u) T_i` for
  every element `u` of the quantum group, where `T_i u` is the value of the braid automorphism
  `Uq.braid`;
* `braidConj_map`: conjugation by the braid elements along a word is the composite of the braid
  automorphisms of its letters.
-/

namespace QuantumGroup

open QuantumInvariant Finsupp

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {K : Type*} [Field K]
  {s : Kˣ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K}

/-- The matrix module `ρ` as an algebra map to the endomorphisms of the space of vectors. -/
noncomputable def toEnd (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K) :
    Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Module.End K (ι → K) :=
  ((Matrix.toLinAlgEquiv' : Matrix ι ι K ≃ₐ[K] Module.End K (ι → K)) :
    Matrix ι ι K →ₐ[K] Module.End K (ι → K)).comp ρ

/-- The endomorphism of the space of vectors attached to an element of the quantum group is
that of its matrix. -/
theorem toEnd_apply (u : Uq K (s ^ C.index) (RootDatum.rootLattice C)) :
    toEnd ρ u = (Matrix.toLinAlgEquiv' : Matrix ι ι K ≃ₐ[K] Module.End K (ι → K)) (ρ u) :=
  rfl

/-- **The quantum `sl₂` of an index.**  A matrix module which is the sum of its weight spaces,
at a parameter which is not a root of unity, is for each index `i` a module over quantum `sl₂`
with finitely many weights, through `E_i`, `F_i`, `K_i`, `K_i⁻¹` and the projections onto the
vectors whose weight has a given `i`-th coordinate. -/
theorem isSl2WeightModule_toEnd (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) (i : I) :
    IsSl2WeightModule ((s ^ C.index) ^ C.d i)
      (toEnd ρ (Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i))
      (toEnd ρ (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i))
      (toEnd ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (single i 1)))
      (toEnd ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (single i (-1))))
      (fun n => (Matrix.toLinAlgEquiv' : Matrix ι ι K ≃ₐ[K] Module.End K (ι → K))
        (coordProj (weightProj C s ρ) i n)) where
  not_root := pow_d_pow_ne_one hq i
  K_mul_K' := by
    rw [← map_mul, Uq.K_mul_K, ← single_add, add_neg_cancel, single_zero, Uq.K_zero, map_one]
  K'_mul_K := by
    rw [← map_mul, Uq.K_mul_K, ← single_add, neg_add_cancel, single_zero, Uq.K_zero, map_one]
  K_mul_E := by
    rw [← map_mul, ← map_mul, ← map_smul]
    exact congrArg (toEnd ρ) (Uq.K_root_mul_E (s ^ C.index) (RootDatum.rootLattice C) i)
  K_mul_F := by
    rw [← map_mul, ← map_mul, ← map_smul]
    exact congrArg (toEnd ρ) (Uq.K_root_mul_F (s ^ C.index) (RootDatum.rootLattice C) i)
  E_mul_F := by
    rw [← map_mul, ← map_mul, ← map_sub, ← map_sub, ← map_smul]
    have h := Uq.E_mul_F_sub' (s ^ C.index) (RootDatum.rootLattice C) i
    have h1 : (RootDatum.rootLattice C).root i = single i 1 := rfl
    rw [h1, ← single_neg] at h
    exact congrArg (toEnd ρ) h
  proj_mul m n := by
    rw [← map_mul, coordProj_weightProj_mul hq hW i m n]
    split_ifs
    · rfl
    · exact map_zero _
  proj_finite := (finite_setOf_coordProj_weightProj_ne_zero (ρ := ρ) hq hW i).subset
    fun n hn h0 => hn (by rw [h0, map_zero])
  proj_sum := by
    rw [← AddEquivClass.map_finsum, finsum_coordProj_weightProj hq hW i, map_one]
  K_mul_proj n := by
    rw [toEnd_apply, ← map_mul, K_mul_coordProj_weightProj hq hW i n, map_smul,
      Units.val_zpow_eq_zpow_val]

/-- Lusztig's braid element of the index `i` of a matrix module, as an endomorphism of the
space of vectors. -/
theorem toLinAlgEquiv'_braidElt (i : I) :
    (Matrix.toLinAlgEquiv' : Matrix ι ι K ≃ₐ[K] Module.End K (ι → K))
        (braidElt ((s ^ C.index) ^ C.d i) (eDiv C s ρ i) (fDiv C s ρ i)
          (coordProj (weightProj C s ρ) i)) =
      braidElt ((s ^ C.index) ^ C.d i)
        (dividedPowerB ((s ^ C.index) ^ C.d i)
          (toEnd ρ (Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i)))
        (dividedPowerB ((s ^ C.index) ^ C.d i)
          (toEnd ρ (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i)))
        (fun n => (Matrix.toLinAlgEquiv' : Matrix ι ι K ≃ₐ[K] Module.End K (ι → K))
          (coordProj (weightProj C s ρ) i n)) := by
  rw [map_braidElt]
  congr 1
  · funext n
    rw [eDiv, ← toEnd_apply, map_dividedPower]
  · funext n
    rw [fDiv, ← toEnd_apply, map_dividedPower]

/-- A commutation relation of Lusztig's braid element of a matrix module with the matrices of
two elements of the quantum group may be checked on the endomorphisms of the space of vectors. -/
theorem braidElt_mul_map_of_toEnd (i : I)
    {u u' : Uq K (s ^ C.index) (RootDatum.rootLattice C)}
    (h : braidElt ((s ^ C.index) ^ C.d i)
        (dividedPowerB ((s ^ C.index) ^ C.d i)
          (toEnd ρ (Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i)))
        (dividedPowerB ((s ^ C.index) ^ C.d i)
          (toEnd ρ (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i)))
        (fun n => (Matrix.toLinAlgEquiv' : Matrix ι ι K ≃ₐ[K] Module.End K (ι → K))
          (coordProj (weightProj C s ρ) i n)) * toEnd ρ u =
      toEnd ρ u' * braidElt ((s ^ C.index) ^ C.d i)
        (dividedPowerB ((s ^ C.index) ^ C.d i)
          (toEnd ρ (Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i)))
        (dividedPowerB ((s ^ C.index) ^ C.d i)
          (toEnd ρ (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i)))
        (fun n => (Matrix.toLinAlgEquiv' : Matrix ι ι K ≃ₐ[K] Module.End K (ι → K))
          (coordProj (weightProj C s ρ) i n))) :
    braidElt ((s ^ C.index) ^ C.d i) (eDiv C s ρ i) (fDiv C s ρ i)
        (coordProj (weightProj C s ρ) i) * ρ u =
      ρ u' * braidElt ((s ^ C.index) ^ C.d i) (eDiv C s ρ i) (fDiv C s ρ i)
        (coordProj (weightProj C s ρ) i) := by
  apply (Matrix.toLinAlgEquiv' : Matrix ι ι K ≃ₐ[K] Module.End K (ι → K)).injective
  rw [map_mul, map_mul, toLinAlgEquiv'_braidElt, ← toEnd_apply, ← toEnd_apply]
  exact h

/-- **Lusztig's braid element and the raising generators** (Lusztig, 37.1.2 and 37.2.3): in a
matrix module which is the sum of its weight spaces, at a parameter which is not a root of
unity, `T_i E_j = T_i(E_j) T_i`, where `T_i(E_j)` is the value `Uq.braidE` of the braid operator
on `E_j`. -/
theorem braidElt_mul_map_E (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) (i j : I) :
    braidElt ((s ^ C.index) ^ C.d i) (eDiv C s ρ i) (fDiv C s ρ i)
        (coordProj (weightProj C s ρ) i) *
        ρ (Uq.E K (s ^ C.index) (RootDatum.rootLattice C) j) =
      ρ (Uq.braidE K (s ^ C.index) C i j) *
        braidElt ((s ^ C.index) ^ C.d i) (eDiv C s ρ i) (fDiv C s ρ i)
          (coordProj (weightProj C s ρ) i) := by
  exact braidElt_mul_map_of_toEnd i
    (Uq.braidElt_mul_map_E_of_isSl2WeightModule hq (isSl2WeightModule_toEnd hq hW i) j)

/-- **Lusztig's braid element and the lowering generators** (Lusztig, 37.1.2 and 37.2.3):
`T_i F_j = T_i(F_j) T_i`, where `T_i(F_j)` is the value `Uq.braidF` of the braid operator on
`F_j`. -/
theorem braidElt_mul_map_F (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) (i j : I) :
    braidElt ((s ^ C.index) ^ C.d i) (eDiv C s ρ i) (fDiv C s ρ i)
        (coordProj (weightProj C s ρ) i) *
        ρ (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) j) =
      ρ (Uq.braidF K (s ^ C.index) C i j) *
        braidElt ((s ^ C.index) ^ C.d i) (eDiv C s ρ i) (fDiv C s ρ i)
          (coordProj (weightProj C s ρ) i) := by
  exact braidElt_mul_map_of_toEnd i
    (Uq.braidElt_mul_map_F_of_isSl2WeightModule hq (isSl2WeightModule_toEnd hq hW i) j)

/-- **Lusztig's braid element and the torus** (Lusztig, 37.1.2 and 37.2.3):
`T_i K_μ = K_(s_i μ) T_i` for all `μ` in the root lattice. -/
theorem braidElt_mul_map_K (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) (i : I) (μ : I →₀ ℤ) :
    braidElt ((s ^ C.index) ^ C.d i) (eDiv C s ρ i) (fDiv C s ρ i)
        (coordProj (weightProj C s ρ) i) *
        ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) μ) =
      ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (C.rootLatticeReflection i μ)) *
        braidElt ((s ^ C.index) ^ C.d i) (eDiv C s ρ i) (fDiv C s ρ i)
          (coordProj (weightProj C s ρ) i) := by
  exact braidElt_mul_map_of_toEnd i
    (Uq.braidElt_mul_map_K_of_isSl2WeightModule (isSl2WeightModule_toEnd hq hW i) μ)

/-- **Lusztig's braid elements implement the braid automorphisms** (Lusztig, 37.1.2 and
39.4.3).  For a Cartan datum of finite type, in a matrix module which is the sum of its weight
spaces, at a parameter which is not a root of unity: `T_i ρ(u) = ρ(T_i u) T_i` for every element
`u` of the quantum group, where `T_i u` is the value of the braid automorphism `Uq.braid`. -/
theorem braidElt_mul_map_braid (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) (i : I)
    (u : Uq K (s ^ C.index) (RootDatum.rootLattice C)) :
    braidElt ((s ^ C.index) ^ C.d i) (eDiv C s ρ i) (fDiv C s ρ i)
        (coordProj (weightProj C s ρ) i) * ρ u =
      ρ (Uq.braid K (s ^ C.index) hC hq i u) *
        braidElt ((s ^ C.index) ^ C.d i) (eDiv C s ρ i) (fDiv C s ρ i)
          (coordProj (weightProj C s ρ) i) := by
  induction u using Uq.induction_on with
  | algebraMap c =>
    rw [AlgEquiv.commutes, AlgHom.commutes]
    exact (Algebra.commutes c _).symm
  | E j =>
    rw [Uq.braid_E]
    exact braidElt_mul_map_E hq hW i j
  | F j =>
    rw [Uq.braid_F]
    exact braidElt_mul_map_F hq hW i j
  | K μ =>
    rw [Uq.braid_K]
    exact braidElt_mul_map_K hq hW i μ
  | add a b ha hb => rw [map_add, mul_add, ha, hb, map_add, map_add, add_mul]
  | mul a b ha hb =>
    rw [map_mul, ← mul_assoc, ha, mul_assoc, hb, ← mul_assoc, map_mul, map_mul]

/-- **Conjugation by braid elements along a word** is the composite of the braid automorphisms:
for a Cartan datum of finite type, in a matrix module which is the sum of its weight spaces, at
a parameter which is not a root of unity, `T_{i₁} ⋯ T_{i_m} ρ(u) T_{i_m}⁻¹ ⋯ T_{i₁}⁻¹` is the
matrix of `T_{i₁}(⋯ T_{i_m}(u))`, for every element `u` of the quantum group. -/
theorem braidConj_map (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) (w : List I)
    (u : Uq K (s ^ C.index) (RootDatum.rootLattice C)) :
    braidConj (fun i => (s ^ C.index) ^ C.d i) (eDiv C s ρ) (fDiv C s ρ) (weightProj C s ρ) w
        (ρ u) =
      ρ (w.foldr (fun i y => (Uq.braid K (s ^ C.index) hC hq i :
        Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K]
          Uq K (s ^ C.index) (RootDatum.rootLattice C)) y) u) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    have h1 : braidConj (fun i => (s ^ C.index) ^ C.d i) (eDiv C s ρ) (fDiv C s ρ)
        (weightProj C s ρ) (i :: w) (ρ u) =
        braidElt ((s ^ C.index) ^ C.d i) (eDiv C s ρ i) (fDiv C s ρ i)
            (coordProj (weightProj C s ρ) i) *
          braidConj (fun i => (s ^ C.index) ^ C.d i) (eDiv C s ρ) (fDiv C s ρ)
            (weightProj C s ρ) w (ρ u) *
          braidElt ((s ^ C.index) ^ C.d i)⁻¹ (fDiv C s ρ i) (eDiv C s ρ i)
            (fun n => coordProj (weightProj C s ρ) i (-n)) := rfl
    rw [h1, ih, braidElt_mul_map_braid hC hq hW i, mul_assoc,
      (braidElt_mul_braidElt_inv_matrix hq hW i).1, mul_one, List.foldr_cons]
    rfl

end QuantumGroup
