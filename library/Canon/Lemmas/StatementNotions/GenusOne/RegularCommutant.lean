/-
Points that commute with a regular point of a maximal torus.
-/
import Canon.Lemmas.StatementNotions.CommutingPairs.PointMatrix
import Canon.Lemmas.StatementNotions.GenusOne.RegularNormaliser
import Canon.Lemmas.StatementNotions.GenusOne.TorusCosets
import Canon.Lemmas.StatementNotions.GenusOne.TorusEigenvalues

/-!
# Points that commute with a regular point of a torus

Such a point normalises the torus, so one of its powers is in the torus.  The matrices of the points
of a torus are diagonalisable, and so is a matrix whose power is invertible and diagonalisable.

## Main result

* `StatementNotions.GenusOne.isSemisimpleMatrix_of_commute`: what commutes with a regular point of a
  maximal torus is semisimple.
-/

noncomputable section

open AffineGroup Polynomial StatementNotions.CommutingPairs
open HopfAlgebra hiding Points

namespace StatementNotions.GenusOne

variable {N : ℕ} {H : Type} [CommRing H] [HopfAlgebra ℂ H] {c : Fin N → Fin N → H}
  {Λ : Type} [AddCommGroup Λ]

/-- A polynomial with roots at the values of finitely many characters kills the matrices of the
points of a torus. -/
theorem exists_finset_aeval_eq_zero (hc : FDComod.IsComatrix (k := ℂ) c)
    (φ₀ : H →ₐc[ℂ] AddMonoidAlgebra ℂ Λ) :
    ∃ S : Finset Λ, ∀ (τ : Points ℂ (AddMonoidAlgebra ℂ Λ) ℂ) (p : ℂ[X]),
      (∀ γ ∈ S, p.IsRoot (characterValue γ τ)) →
        aeval (pointMatrix c (torusPoints φ₀ τ)) p = 0 := by
  classical
  let P (γ : Λ) : Matrix (Fin N) (Fin N) ℂ := .of fun i j => (φ₀ (c i j)).coeff γ
  let S : Finset Λ := Finset.univ.biUnion fun q : Fin N × Fin N => (φ₀ (c q.1 q.2)).coeff.support
  have h1 : ∑ γ ∈ S, P γ = 1 := by
    ext i j
    rw [Matrix.sum_apply, Matrix.one_apply, ← hc.2, ← CoalgHomClass.counit_comp_apply φ₀]
    conv_rhs => rw [← AddMonoidAlgebra.sum_coeff_single (φ₀ (c i j))]
    rw [Finsupp.sum_of_support_subset _ (s := S) (Finset.subset_biUnion_of_mem
      (fun q : Fin N × Fin N => (φ₀ (c q.1 q.2)).coeff.support) (Finset.mem_univ (i, j))) _
        (by simp), map_sum]
    simp [P]
  refine ⟨S, fun τ p hp => ?_⟩
  have h2 (γ : Λ) : P γ * pointMatrix c (torusPoints φ₀ τ) = characterValue γ τ • P γ := by
    ext i j
    have h3 := lid_map_coeff_comul τ.hom γ (φ₀ (c i j))
    rw [← CoalgHomClass.map_comp_comul_apply, hc.1] at h3
    refine Eq.trans (Matrix.mul_apply.trans ?_) (h3.trans (mul_comm _ _))
    rw [map_sum, map_sum, map_sum]
    rfl
  rw [← one_mul (aeval _ p), ← h1, Finset.sum_mul]
  refine Finset.sum_eq_zero fun γ hγ => ?_
  obtain ⟨q, rfl⟩ := dvd_iff_isRoot.2 (hp γ hγ)
  rw [map_mul, ← mul_assoc, map_sub, aeval_X, aeval_C, mul_sub, h2,
    Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, sub_self, zero_mul]

variable [Algebra.FiniteType ℂ H] [ConnectedSpace (PrimeSpectrum H)] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {Y ι : Type} [AddCommGroup Y] [Finite ι] {R : RootDatum ι Λ Y} [R.IsReduced]
  {φ₀ : H →ₐc[ℂ] AddMonoidAlgebra ℂ Λ}

/-- **What commutes with a regular point** of a maximal torus is semisimple. -/
theorem isSemisimpleMatrix_of_commute (hc : FDComod.IsComatrix (k := ℂ) c)
    (F : RootDecomposition φ₀ R) {τ : Points ℂ (AddMonoidAlgebra ℂ Λ) ℂ}
    (hτ : ∀ i, characterValue (R.root i) τ ≠ 1) {x : Points ℂ H ℂ}
    (hx : Commute (torusPoints φ₀ τ) x) : IsSemisimpleMatrix (pointMatrix c x) := by
  classical
  have hxn : x ∈ torusNormaliser φ₀ := mem_torusNormaliser F hτ (mul_inv_eq_of_eq_mul hx.symm.eq)
  -- a power of the point is in the torus
  obtain ⟨n, hn, σ, hσ⟩ : ∃ n ≠ 0, ∃ σ, x ^ n = torusPoints φ₀ σ := by
    obtain ⟨s, -, hs⟩ := exists_finset_torusNormaliser F
    choose m hm using fun k : ℕ => (hs (x ^ k) (pow_mem hxn k)).exists
    obtain ⟨k, l, hkl, h⟩ := Finite.exists_ne_map_eq_of_infinite fun k : ℕ => (⟨m k, (hm k).1⟩ : s)
    wlog hlt : k < l generalizing k l
    · exact this l k hkl.symm h.symm (lt_of_le_of_ne (not_lt.1 hlt) hkl.symm)
    obtain ⟨σ, hσ⟩ := (hm k).2
    obtain ⟨σ', hσ'⟩ := (hm l).2
    refine ⟨l - k, (Nat.sub_pos_of_lt hlt).ne', σ⁻¹ * σ', ?_⟩
    have h1 : m k = m l := congrArg Subtype.val h
    refine mul_left_cancel (a := x ^ k) ?_
    rw [← pow_add, Nat.add_sub_cancel' hlt.le, hσ', ← h1, map_mul, map_inv, hσ]
    group
  -- its matrix is diagonalisable
  obtain ⟨S, hS⟩ := exists_finset_aeval_eq_zero hc φ₀
  let V := S.image fun γ => characterValue γ σ
  have hV : ∀ a ∈ V, a ≠ 0 := fun a ha => by
    obtain ⟨γ, -, rfl⟩ := Finset.mem_image.1 ha
    refine left_ne_zero_of_mul_eq_one (b := σ.hom (.single (-γ) 1)) ?_
    change σ.hom _ * _ = 1
    rw [← map_mul, AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one]
    exact map_one σ.hom
  refine isSemisimpleMatrix_iff.2 ⟨∏ a ∈ V, (X ^ n - C a), ?_, ?_⟩
  · refine (separable_prod' (fun a _ b _ hab => ?_) fun a ha =>
      separable_X_pow_sub_C a (Nat.cast_ne_zero.2 hn) (hV a ha)).squarefree
    simpa using (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 hab).isUnit).map
      (expand ℂ n : ℂ[X] →+* ℂ[X])
  · have h1 := hS σ (∏ a ∈ V, (X - C a)) fun γ hγ => by
      rw [IsRoot.def, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_image_of_mem _ hγ) (by simp)
    let P : Points ℂ H ℂ →* Matrix (Fin N) (Fin N) ℂ :=
      ⟨⟨pointMatrix c, pointMatrix_one hc⟩, pointMatrix_mul hc⟩
    have h2 : pointMatrix c (torusPoints φ₀ σ) = pointMatrix c x ^ n := by
      rw [← hσ]
      exact map_pow P x n
    rw [h2, ← expand_aeval] at h1
    simpa using h1

end StatementNotions.GenusOne

end
