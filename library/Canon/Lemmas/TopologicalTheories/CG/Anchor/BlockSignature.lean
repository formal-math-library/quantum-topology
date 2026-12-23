/-
The signature of a hermitian block matrix with a hyperbolic block.
-/
import Canon.Lemmas.LinearAlgebra.HermitianInertia
import Canon.Lemmas.Knot.AveragedSignature

/-!
# A hyperbolic block

A nonsingular hermitian matrix of even size with an isotropic subspace of half the size has as
many positive as negative eigenvalues.  So next to such a block the signature of a block diagonal
matrix is that of the other block.

## Main results

* `FarTopology.CG.Anchor.det_eq_mul_of_block`: the determinant.
* `FarTopology.CG.Anchor.hermitianSignature_eq_of_isotropic_block`: the signature.
-/

open Matrix
open Knot.IsCassonGordonSignature (hermitianSignature hermitianSignature_eq_card_sub)

noncomputable section

namespace FarTopology.CG.Anchor

/-- The determinant of a block triangular matrix. -/
theorem det_eq_mul_of_block {R : Type*} [CommRing R] {m n : ℕ}
    {M : Matrix (Fin (m + n)) (Fin (m + n)) R}
    (h : ∀ i j, M (Fin.castAdd n i) (Fin.natAdd m j) = 0) :
    M.det = (M.submatrix (Fin.castAdd n) (Fin.castAdd n)).det *
      (M.submatrix (Fin.natAdd m) (Fin.natAdd m)).det := by
  rw [← det_submatrix_equiv_self finSumFinEquiv M, ← fromBlocks_toBlocks (M.submatrix _ _),
    show (M.submatrix finSumFinEquiv finSumFinEquiv).toBlocks₁₂ = 0 from
      Matrix.ext fun i j => by simpa [toBlocks₁₂] using h i j, det_fromBlocks_zero₁₂]
  rfl

variable {b c : ℕ}

/-- A nonsingular hermitian matrix with an isotropic coordinate subspace of half the size has
`c` eigenvalues of either sign. -/
theorem card_pos_eq_of_isotropic {B : Matrix (Fin (c + c)) (Fin (c + c)) ℂ} (hB : B.IsHermitian)
    (hdet : B.det ≠ 0) (hiso : ∀ i j : Fin c, B (Fin.castAdd c i) (Fin.castAdd c j) = 0) :
    Fintype.card {i // 0 < 1 * hB.eigenvalues i} = c ∧
      Fintype.card {i // 0 < (-1) * hB.eigenvalues i} = c := by
  have hle : ∀ ε : ℝ, Fintype.card {i // 0 < ε * hB.eigenvalues i} ≤ c := fun ε => by
    obtain ⟨L, hL, hpos⟩ := hB.exists_finrank_eq_card_pos ε
    let J : (Fin c → ℂ) →ₗ[ℂ] (Fin (c + c) → ℂ) :=
      { toFun := fun y => Fin.append y 0
        map_add' := fun y y' => funext fun k => by
          induction k using Fin.addCases <;> simp [-Fin.natAdd_eq_addNat]
        map_smul' := fun r y => funext fun k => by
          induction k using Fin.addCases <;> simp [-Fin.natAdd_eq_addNat] }
    have hval : ∀ y, star (J y) ⬝ᵥ B *ᵥ J y = 0 := fun y => by
      simp [J, dotProduct, mulVec, Fin.sum_univ_add, hiso, -Fin.natAdd_eq_addNat]
    have hinj : Function.Injective (L.coprod J) := (injective_iff_map_eq_zero _).2 fun x hx => by
      rw [LinearMap.coprod_apply, add_eq_zero_iff_eq_neg, ← map_neg] at hx
      have hw : x.1 = 0 := by
        by_contra hw
        have h := hpos x.1 hw
        rw [hx, hval] at h
        simp at h
      refine Prod.ext hw (funext fun k => ?_)
      rw [hw, map_zero] at hx
      simpa [J] using (congrFun hx (Fin.castAdd c k)).symm
    have h := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
      Fintype.card_fin] at h
    omega
  have h := hB.card_pos_add_card_neg hdet
  rw [Fintype.card_fin] at h
  have h1 := hle 1
  have h2 := hle (-1)
  omega

/-- **A hyperbolic block does not count.** -/
theorem hermitianSignature_eq_of_isotropic_block
    {M : Matrix (Fin (b + (c + c))) (Fin (b + (c + c))) ℂ} (hM : M.IsHermitian)
    (h : ∀ i j, M (Fin.castAdd (c + c) i) (Fin.natAdd b j) = 0)
    (hiso : ∀ i j : Fin c,
      M (Fin.natAdd b (Fin.castAdd c i)) (Fin.natAdd b (Fin.castAdd c j)) = 0)
    (hA : (M.submatrix (Fin.castAdd (c + c)) (Fin.castAdd (c + c))).det ≠ 0)
    (hB : (M.submatrix (Fin.natAdd b) (Fin.natAdd b)).det ≠ 0) :
    hermitianSignature M =
      hermitianSignature (M.submatrix (Fin.castAdd (c + c)) (Fin.castAdd (c + c))) := by
  set A := M.submatrix (Fin.castAdd (c + c)) (Fin.castAdd (c + c))
  set B := M.submatrix (Fin.natAdd b) (Fin.natAdd b)
  have hAh : A.IsHermitian := hM.submatrix _
  have hBh : B.IsHermitian := hM.submatrix _
  have h' : ∀ i j, M (Fin.natAdd b j) (Fin.castAdd (c + c) i) = 0 := fun i j => by
    rw [← hM.apply, h, star_zero]
  have hge : ∀ ε : ℝ, Fintype.card {i // 0 < ε * hAh.eigenvalues i} +
      Fintype.card {i // 0 < ε * hBh.eigenvalues i} ≤
        Fintype.card {i // 0 < ε * hM.eigenvalues i} := fun ε => by
    obtain ⟨LA, hLA, hposA⟩ := hAh.exists_finrank_eq_card_pos ε
    obtain ⟨LB, hLB, hposB⟩ := hBh.exists_finrank_eq_card_pos ε
    let Φ : (({i // 0 < ε * hAh.eigenvalues i} → ℂ) × ({i // 0 < ε * hBh.eigenvalues i} → ℂ))
        →ₗ[ℂ] (Fin (b + (c + c)) → ℂ) :=
      { toFun := fun x => Fin.append (LA x.1) (LB x.2)
        map_add' := fun x y => funext fun k => by
          induction k using Fin.addCases <;> simp
        map_smul' := fun r x => funext fun k => by
          induction k using Fin.addCases <;> simp }
    have hval : ∀ x, star (Φ x) ⬝ᵥ M *ᵥ Φ x =
        star (LA x.1) ⬝ᵥ A *ᵥ LA x.1 + star (LB x.2) ⬝ᵥ B *ᵥ LB x.2 := fun x => by
      simp [Φ, A, B, dotProduct, mulVec, Fin.sum_univ_add, h, h']
    have hinj : Function.Injective Φ := fun x y hxy =>
      Prod.ext (hLA (funext fun k => by simpa [Φ] using congrFun hxy (Fin.castAdd _ k)))
        (hLB (funext fun k => by simpa [Φ] using congrFun hxy (Fin.natAdd b k)))
    refine le_trans ?_ (hM.finrank_le_card_pos ε (LinearMap.range Φ) fun v hv hne => ?_)
    · rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_prod,
        Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card]
    · obtain ⟨⟨u, w⟩, rfl⟩ := hv
      rw [hval, Complex.add_re, mul_add]
      rcases eq_or_ne u 0 with rfl | hu
      · have hw : w ≠ 0 := fun hw => hne (by rw [hw]; exact map_zero Φ)
        simpa using hposB w hw
      · refine add_pos_of_pos_of_nonneg (hposA u hu) ?_
        rcases eq_or_ne w 0 with rfl | hw
        · simp
        · exact (hposB w hw).le
  have hsum := hAh.card_pos_add_card_neg hA
  have hle := hM.card_pos_add_card_neg_le
  obtain ⟨hB₁, hB₂⟩ := card_pos_eq_of_isotropic hBh hB hiso
  rw [Fintype.card_fin] at hsum hle
  have h1 := hge 1
  have h2 := hge (-1)
  rw [hermitianSignature_eq_card_sub hM, hermitianSignature_eq_card_sub hAh]
  omega

end FarTopology.CG.Anchor

end
