import Canon.Lemmas.Soergel.Normalisation
import Canon.Lemmas.Soergel.RouquierBraid
import Canon.Lemmas.Braid.Torus

/-!
# Conjugate braids have the same triply graded homology

The triply graded homology of the Rouquier complex of a braid word, in the normalisation of
Hogancamp and Mellit, depends only on the conjugacy class of the braid: by the trace property a
tensor factor can be moved from one end of a tensor product to the other.

## Main results

* `Soergel.htpyEquiv_rouquierHM_append`: the complex of a concatenation is the tensor product.
* `Soergel.exists_rightFree_htpyEquiv_rouquierHM`: the complex of a word has a model that is free
  as a right module.
* `Soergel.HHH.nonempty_linearEquiv_rouquierHM_of_isConj`: the words of two conjugate braids have
  isomorphic triply graded homology, in every tridegree.
* `Braid.isConj_torusBraid_prod_reverse_pow`: the power `(σ_{n-2} ⋯ σ_0) ^ m` of the product of
  the generators in decreasing order is conjugate to the torus braid on `n` strands with `m`
  twists, and `Soergel.HHH.nonempty_linearEquiv_rouquierHM_prod_reverse_pow`: their words have
  isomorphic triply graded homology.
-/

namespace Braid

open BraidGroup

/-- The torus braid on `n` strands with `m` twists is conjugate, by the Garside element, to the
`m`-th power of the product `σ (n - 2) * ⋯ * σ 0` of all generators in decreasing order. -/
theorem isConj_torusBraid_prod_reverse_pow (n m : ℕ) :
    IsConj (torusBraid n m)
      (((List.finRange (n - 1)).reverse.map (σ : Fin (n - 1) → BraidGroup n)).prod ^ m) := by
  have h := isConj_torusBraid_dualGarside_zpow n m
  rwa [zpow_natCast, dualGarside_eq_prod] at h

end Braid

namespace Soergel

open BimoduleComplex

variable (k : Type) [CommRing k] (n : ℕ)

/-- The Rouquier complex, in the normalisation of Hogancamp and Mellit, of a concatenation of two
braid words is homotopy equivalent to the tensor product of the complexes of the two words. -/
theorem htpyEquiv_rouquierHM_append (w₁ w₂ : List (Fin (n - 1) × Bool)) :
    HtpyEquiv (rouquierHM k n (w₁ ++ w₂)) ((rouquierHM k n w₁).tensor (rouquierHM k n w₂)) := by
  induction w₁ with
  | nil => exact (HtpyEquiv.leftUnit (rouquierHM k n w₂)).symm
  | cons x w₁ ih =>
    exact ((HtpyEquiv.refl _).tensor ih).trans (HtpyEquiv.assoc _ _ _).symm

/-- The Rouquier complex of a braid word, in the normalisation of Hogancamp and Mellit, is
homotopy equivalent to a complex of graded bimodules that is free as a right module. -/
theorem exists_rightFree_htpyEquiv_rouquierHM (w : List (Fin (n - 1) × Bool)) :
    ∃ X : BimoduleComplex k n, X.RightFree ∧ HtpyEquiv (rouquierHM k n w) X := by
  obtain ⟨X, hX, h⟩ := exists_rightFree_htpyEquiv_rouquierEH (k := k) w
  exact ⟨_, hX.shift _ _, (rouquierHM_htpyEquiv_shift_rouquierEH k n w).trans (h.shift _ _)⟩

variable {k n}

/-- **Invariance under conjugation.** If the braids of two words are conjugate, then the triply
graded homologies of their Rouquier complexes, in the normalisation of Hogancamp and Mellit, are
isomorphic in every tridegree. -/
theorem HHH.nonempty_linearEquiv_rouquierHM_of_isConj {w w' : List (Fin (n - 1) × Bool)}
    (h : IsConj (Braid.BraidGroup.mk n (FreeGroup.mk w)) (Braid.BraidGroup.mk n (FreeGroup.mk w')))
    (a j b : ℤ) :
    Nonempty (HHH (rouquierHM k n w) a j b ≃ₗ[k] HHH (rouquierHM k n w') a j b) := by
  obtain ⟨g, hg⟩ := isConj_iff.1 h
  obtain ⟨u, rfl⟩ := exists_mk_mk_eq n g
  -- the word `u ++ w ++ u⁻¹` is a word of the braid of `w'`
  have hmk : Braid.BraidGroup.mk n (FreeGroup.mk (u ++ w ++ FreeGroup.invRev u)) =
      Braid.BraidGroup.mk n (FreeGroup.mk w') := by
    rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, map_mul, map_mul, ← FreeGroup.inv_mk, map_inv, hg]
  have e₁ : HtpyEquiv (rouquierHM k n w')
      (((rouquierHM k n u).tensor (rouquierHM k n w)).tensor
        (rouquierHM k n (FreeGroup.invRev u))) :=
    ((rouquierHM_htpyEquiv_of_mk_eq k n _ _ hmk).symm.trans
      (htpyEquiv_rouquierHM_append k n (u ++ w) (FreeGroup.invRev u))).trans
      ((htpyEquiv_rouquierHM_append k n u w).tensor (HtpyEquiv.refl _))
  -- the word `u⁻¹ ++ u` is a word of the trivial braid
  have hone : Braid.BraidGroup.mk n (FreeGroup.mk (FreeGroup.invRev u ++ u)) =
      Braid.BraidGroup.mk n (FreeGroup.mk []) := by
    rw [← FreeGroup.mul_mk, ← FreeGroup.inv_mk, inv_mul_cancel]
    rfl
  have e₂ : HtpyEquiv ((rouquierHM k n (FreeGroup.invRev u)).tensor
      ((rouquierHM k n u).tensor (rouquierHM k n w))) (rouquierHM k n w) :=
    ((HtpyEquiv.assoc _ _ _).symm.trans
      (((htpyEquiv_rouquierHM_append k n (FreeGroup.invRev u) u).symm.trans
        (rouquierHM_htpyEquiv_of_mk_eq k n _ [] hone)).tensor (HtpyEquiv.refl _))).trans
      (HtpyEquiv.leftUnit _)
  obtain ⟨X, hX, hwX⟩ := exists_rightFree_htpyEquiv_rouquierHM k n (u ++ w)
  obtain ⟨φ₁⟩ := e₁.homotopyEquivalent.nonempty_linearEquiv_HHH a j b
  obtain ⟨φ₂⟩ := HHH.nonempty_linearEquiv_tensor_comm
    (M := (rouquierHM k n u).tensor (rouquierHM k n w)) (N := rouquierHM k n (FreeGroup.invRev u))
    ⟨X, hX, (htpyEquiv_rouquierHM_append k n u w).symm.trans hwX⟩
    (exists_rightFree_htpyEquiv_rouquierHM k n (FreeGroup.invRev u)) a j b
  obtain ⟨φ₃⟩ := e₂.homotopyEquivalent.nonempty_linearEquiv_HHH a j b
  exact ⟨((φ₁.trans φ₂).trans φ₃).symm⟩

/-- A word of the power `(σ_{n-2} ⋯ σ_0) ^ m` of the product of the generators in decreasing
order and a word of the torus braid on `n` strands with `m` twists have isomorphic triply graded
homology, in every tridegree. -/
theorem HHH.nonempty_linearEquiv_rouquierHM_prod_reverse_pow {m : ℕ}
    {w w₀ : List (Fin (n - 1) × Bool)}
    (hw : Braid.BraidGroup.mk n (FreeGroup.mk w) =
      ((List.finRange (n - 1)).reverse.map Braid.BraidGroup.σ).prod ^ m)
    (hw₀ : Braid.BraidGroup.mk n (FreeGroup.mk w₀) = Braid.torusBraid n m) (a j b : ℤ) :
    Nonempty (HHH (rouquierHM k n w) a j b ≃ₗ[k] HHH (rouquierHM k n w₀) a j b) := by
  obtain ⟨φ⟩ := HHH.nonempty_linearEquiv_rouquierHM_of_isConj (k := k) (w := w₀) (w' := w)
    (by rw [hw, hw₀]; exact Braid.isConj_torusBraid_prod_reverse_pow n m) a j b
  exact ⟨φ.symm⟩

end Soergel
