/-
The order of the first homology of a group of deficiency one.
-/
import Canon.Lemmas.Gauge.SplittingTorsion.Fox
import Canon.Lemmas.GroupHomology.Fox
import Canon.Lemmas.RingTheory.ModuleOrder
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The order of the first homology in deficiency one

Let `π` have `m + 1` generators and `m` relators and act on a free module through matrices `X`.
When the image of the column of the `X xᵢ - 1` is free on the rows of a matrix `B` with non-zero
determinant, the first homology has a square presentation: the Fox Jacobian of the relators and
the rows that express `B`.  Its determinant `Δ` satisfies `Δ · det (X x - 1) = μ · det B`, where
`x` is the last generator and `μ` is the determinant of the Jacobian without the blocks of `x`.
This is Wada's formula.

## Main results

* `TwistedAlexanderB.Detection.map_fox_eq`: the two Fox calculi agree.
* `TwistedAlexanderB.Detection.exists_isOrderB_mul_det`: the order and its formula.
-/

noncomputable section

open Finsupp Matrix Gauge.SplittingTorsion

namespace TwistedAlexanderB.Detection

variable {R π : Type} [CommRing R] [Group π] {n : Type} [Fintype n] [DecidableEq n]
  (ρ : Representation R π (n →₀ R)) (X : π →* Matrix n n R)

/-- The coordinates of a translate are the product with the matrix. -/
theorem apply_eq_vecMul (hX : ∀ g a b, ρ g⁻¹ (single a 1) b = X g a b) (g : π) (v : n →₀ R)
    (b : n) : ρ g⁻¹ v b = (⇑v ᵥ* X g) b := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw =>
    rw [map_add, Finsupp.add_apply, hv, hw, coe_add, add_vecMul, Pi.add_apply]
  | single a c =>
    rw [show single a c = c • single a (1 : R) by rw [Finsupp.smul_single, smul_eq_mul, mul_one],
      map_smul, Finsupp.smul_apply, hX, smul_eq_mul, Finsupp.smul_single, smul_eq_mul, mul_one]
    simp [vecMul, dotProduct, Finsupp.single_apply]

variable {ι : Type} [Fintype ι] [DecidableEq ι] (x : ι → π)

/-- Chains on the generators as row vectors. -/
def chainEquiv : (ι →₀ n →₀ R) ≃ₗ[R] (ι × n → R) :=
  (Finsupp.curryLinearEquiv R).symm ≪≫ₗ Finsupp.linearEquivFunOnFinite R R (ι × n)

omit [DecidableEq n] [DecidableEq ι] in
theorem chainEquiv_apply (v : ι →₀ n →₀ R) (p : ι × n) : chainEquiv v p = v p.1 p.2 := by
  simp [chainEquiv, Finsupp.uncurry]

/-- **The two Fox calculi agree**: a value of the Fox derivative is a combination of the rows of
the matrix of derivatives. -/
theorem map_fox_eq (hX : ∀ g a b, ρ g⁻¹ (single a 1) b = X g a b) (w : FreeGroup ι)
    (v : n →₀ R) :
    chainEquiv (FoxHomology.fox (Rep.of ρ) x w v) = ⇑v ᵥ* fox (X.comp (FreeGroup.lift x)) w := by
  induction w using FreeGroup.induction_on generalizing v with
  | C1 => simp [FoxHomology.D_one]
  | of i =>
    funext p
    rw [chainEquiv_apply, fox_of]
    simp only [FoxHomology.fox, FoxHomology.D_of, LinearMap.id_coe, id_eq]
    rcases p with ⟨j, b⟩
    by_cases h : i = j
    · subst h
      simp [vecMul, dotProduct]
    · simp [vecMul, dotProduct, Ne.symm h, single_eq_of_ne (Ne.symm h)]
  | inv_of i h =>
    rw [FoxHomology.D_inv, map_neg, h, fox_inv]
    funext p
    simp only [Pi.neg_apply, vecMul_neg, ← vecMul_vecMul, MonoidHom.comp_apply]
    congr 2
    funext b
    rw [← apply_eq_vecMul ρ X hX, _root_.map_inv (FreeGroup.lift x), inv_inv]
  | mul u w hu hw =>
    rw [FoxHomology.D_mul, map_add, hu, hw, fox_mul, vecMul_add, ← vecMul_vecMul,
      MonoidHom.comp_apply]
    congr 2
    funext b
    exact apply_eq_vecMul ρ X hX _ v b

/-- The boundary on the generators is the product with the column of the `X xᵢ - 1`. -/
theorem d1_eq_vecMul (hX : ∀ g a b, ρ g⁻¹ (single a 1) b = X g a b) (v : ι →₀ n →₀ R) (b : n) :
    FoxHomology.d1 (Rep.of ρ) x v b =
      (chainEquiv v ᵥ* foxColumn (X.comp (FreeGroup.lift x))) b := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw =>
    rw [map_add, Finsupp.add_apply, hv, hw, map_add, add_vecMul, Pi.add_apply]
  | single i u =>
    rw [FoxHomology.d1_single, Finsupp.sub_apply]
    have e : (chainEquiv (single i u) ᵥ* foxColumn (X.comp (FreeGroup.lift x))) b =
        (⇑u ᵥ* (X (x i) - 1)) b := by
      simp [vecMul, dotProduct, foxColumn, Fintype.sum_prod_type, chainEquiv_apply,
        Finsupp.single_apply, Matrix.sub_apply]
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
      exact Finset.sum_congr rfl fun a _ => by simp
    rw [e, vecMul_sub, vecMul_one, Pi.sub_apply, ← apply_eq_vecMul ρ X hX]

/-- A surjection with kernel spanned by the rows of a square matrix gives the order. -/
private theorem isOrderB_det_of_ker_eq_range {M Z W : Type} [AddCommGroup M] [Module R M]
    [Fintype Z] [DecidableEq Z] [Fintype W] (F : (W → R) →ₗ[R] M) (hF : Function.Surjective F)
    (A : Matrix Z W R) (hker : LinearMap.ker F = LinearMap.range A.vecMulLinear) (σ : Z ≃ W) :
    Module.IsOrderB R M (A.submatrix id σ).det := by
  classical
  let e := Fintype.equivFin Z
  let L : (Fin (Fintype.card Z) → R) ≃ₗ[R] (W → R) :=
    LinearEquiv.funCongrLeft R R (σ.symm.trans e)
  have hL : ∀ u, L ((Matrix.reindex e e (A.submatrix id σ))ᵀ *ᵥ u) = (u ∘ e) ᵥ* A := fun u => by
    funext p
    show ∑ i, A (e.symm i) (σ (e.symm (e (σ.symm p)))) * u i = ∑ a, u (e a) * A a p
    rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply, ← e.sum_comp]
    simp only [Equiv.symm_apply_apply, mul_comm]
  have hpres : Module.IsPresentationMatrix R M (Matrix.reindex e e (A.submatrix id σ))ᵀ := by
    refine ⟨F ∘ₗ L.toLinearMap, hF.comp L.surjective, ?_⟩
    ext v
    rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe, ← LinearMap.mem_ker, hker]
    constructor
    · rintro ⟨u, hu⟩
      refine ⟨u ∘ e.symm, L.injective ?_⟩
      rw [Matrix.mulVecLin_apply, hL, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
      exact hu
    · rintro ⟨u, rfl⟩
      exact ⟨u ∘ e, by rw [Matrix.mulVecLin_apply, hL]; rfl⟩
  have h := Module.isOrder_det_of_isPresentationMatrix _ hpres
  rwa [Matrix.det_transpose, Matrix.det_reindex_self] at h

/-- **Deficiency one.**  The first homology has an order `Δ` with
`Δ · det (X x - 1) = μ · det B`. -/
theorem exists_isOrderB_mul_det [IsDomain R] (hX : ∀ g a b, ρ g⁻¹ (single a 1) b = X g a b) {m : ℕ}
    (x : Fin (m + 1) → π) (hsurj : Function.Surjective (FreeGroup.lift x))
    (r : Fin m → FreeGroup (Fin (m + 1)))
    (hker : (FreeGroup.lift x).ker = Subgroup.normalClosure (Set.range r))
    (B : Matrix n n R) (hB : B.det ≠ 0) {S : Matrix n (Fin (m + 1) × n) R}
    (hS : S * foxColumn (X.comp (FreeGroup.lift x)) = B) {T : Matrix (Fin (m + 1) × n) n R}
    (hT : T * B = foxColumn (X.comp (FreeGroup.lift x))) :
    ∃ Δ : R, Module.IsOrderB R (groupHomology (Rep.of ρ) 1) Δ ∧
      Δ * (X (x (Fin.last m)) - 1).det =
        ((foxJacobian (X.comp (FreeGroup.lift x)) r).submatrix id
          (Prod.map Fin.castSucc id)).det * B.det := by
  classical
  set Xw := X.comp (FreeGroup.lift x)
  set J := foxJacobian Xw r
  set C := foxColumn Xw
  have hrel : ∀ i, Xw (r i) = 1 := fun i => by
    have h : r i ∈ (FreeGroup.lift x).ker := by
      rw [hker]
      exact Subgroup.subset_normalClosure (Set.mem_range_self i)
    rw [MonoidHom.comp_apply, MonoidHom.mem_ker.1 h, map_one]
  have hinjB : ∀ v : n → R, v ᵥ* B = 0 → v = 0 := fun v hv => by
    by_contra hne
    exact hB (Matrix.exists_vecMul_eq_zero_iff.1 ⟨v, hne, hv⟩)
  have hST : S * T = 1 := by
    refine Matrix.ext fun a b => ?_
    have h : ((S * T) a - (1 : Matrix n n R) a) ᵥ* B = 0 := by
      funext c
      have h1 := congrFun₂ (show S * T * B = 1 * B by rw [Matrix.mul_assoc, hT, hS, one_mul]) a c
      rw [sub_vecMul, Pi.sub_apply, Pi.zero_apply, sub_eq_zero]
      exact h1
    exact congrFun (sub_eq_zero.1 (hinjB _ h)) b
  have hJC : J * C = 0 := by
    ext p b
    have h := congrFun₂ (fox_mul_foxColumn Xw (r p.1)) p.2 b
    rw [hrel, sub_self] at h
    simpa [J, C, foxJacobian, Matrix.mul_apply] using h
  -- the projection onto the cycles along the rows of `S`
  let Θ : (Fin (m + 1) →₀ n →₀ R) ≃ₗ[R] (Fin (m + 1) × n → R) := chainEquiv
  let P : (Fin (m + 1) × n → R) →ₗ[R] LinearMap.ker (FoxHomology.d1 (Rep.of ρ) x) :=
    LinearMap.codRestrict _
      (Θ.symm.toLinearMap ∘ₗ (LinearMap.id - S.vecMulLinear ∘ₗ T.vecMulLinear)) fun w => by
        rw [LinearMap.mem_ker]
        refine Finsupp.ext fun b => ?_
        rw [d1_eq_vecMul ρ X x hX]
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.sub_apply,
          LinearMap.id_apply, Matrix.vecMulLinear_apply]
        rw [show chainEquiv (Θ.symm (w - w ᵥ* T ᵥ* S)) = w - w ᵥ* T ᵥ* S from
            Θ.apply_symm_apply _, sub_vecMul, vecMul_vecMul, hS, vecMul_vecMul, hT, sub_self]
        rfl
  let F : (Fin (m + 1) × n → R) →ₗ[R] groupHomology (Rep.of ρ) 1 :=
    FoxHomology.foxToH1 (Rep.of ρ) x ∘ₗ P
  have hP : ∀ v : LinearMap.ker (FoxHomology.d1 (Rep.of ρ) x), P (Θ v.1) = v := fun v => by
    refine Subtype.ext ?_
    have h0 : Θ v.1 ᵥ* C = 0 := funext fun b => by
      rw [← d1_eq_vecMul ρ X x hX, LinearMap.mem_ker.1 v.2]
      rfl
    rw [← hT, ← vecMul_vecMul] at h0
    show Θ.symm (Θ v.1 - Θ v.1 ᵥ* T ᵥ* S) = v.1
    rw [hinjB _ h0, zero_vecMul, sub_zero, Θ.symm_apply_apply]
  have hF : Function.Surjective F := fun z => by
    obtain ⟨v, rfl⟩ := FoxHomology.foxToH1_surjective (Rep.of ρ) x hsurj z
    exact ⟨Θ v.1, congrArg (FoxHomology.foxToH1 (Rep.of ρ) x) (hP v)⟩
  let Jv : Submodule R (Fin (m + 1) × n → R) := LinearMap.range J.vecMulLinear
  have hrels : (FoxHomology.relSubmodule (Rep.of ρ) x (Set.range r)).map Θ.toLinearMap = Jv := by
    refine le_antisymm ?_ ?_
    · rw [FoxHomology.relSubmodule, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, hy, rfl⟩
      obtain ⟨_, ⟨i, rfl⟩, u, rfl⟩ := Set.mem_iUnion₂.1 hy
      refine ⟨fun p => if p.1 = i then u p.2 else 0, ?_⟩
      show _ = chainEquiv _
      rw [map_fox_eq ρ X x hX]
      funext q
      simp [J, Xw, foxJacobian, vecMul, dotProduct, Fintype.sum_prod_type, ite_mul]
    · rintro _ ⟨u, rfl⟩
      refine ⟨∑ i, FoxHomology.fox (Rep.of ρ) x (r i)
        (Finsupp.equivFunOnFinite.symm fun a => u (i, a)), Submodule.sum_mem _ fun i _ =>
          FoxHomology.fox_mem_relSubmodule _ x _ (Set.mem_range_self i) _, ?_⟩
      rw [map_sum]
      funext q
      simp only [Finset.sum_apply]
      show ∑ i, chainEquiv _ q = _
      simp [map_fox_eq ρ X x hX, J, Xw, foxJacobian, vecMul, dotProduct, Fintype.sum_prod_type]
  let M : Matrix ((Fin m × n) ⊕ n) (Fin (m + 1) × n) R := Matrix.fromRows J S
  have hkerF : LinearMap.ker F = LinearMap.range M.vecMulLinear := by
    ext w
    rw [LinearMap.mem_ker, LinearMap.comp_apply, ← LinearMap.mem_ker,
      FoxHomology.ker_foxToH1 (Rep.of ρ) x _ hsurj hker, Submodule.mem_comap]
    have hPw : Θ ((P w).1) = w - w ᵥ* T ᵥ* S := Θ.apply_symm_apply _
    have hiff : (P w).1 ∈ FoxHomology.relSubmodule (Rep.of ρ) x (Set.range r) ↔
        w - w ᵥ* T ᵥ* S ∈ Jv := by
      rw [← hrels, ← hPw]
      exact ⟨fun h => Submodule.mem_map_of_mem h, fun ⟨z, hz, he⟩ => Θ.injective he ▸ hz⟩
    refine hiff.trans ⟨fun ⟨u, hu⟩ => ⟨Sum.elim u (w ᵥ* T), ?_⟩, fun ⟨u, hu⟩ => ?_⟩
    · rw [Matrix.vecMulLinear_apply] at hu ⊢
      simp only [M, Matrix.vecMul_fromRows, Sum.elim_comp_inl, Sum.elim_comp_inr, hu]
      abel
    · rw [Matrix.vecMulLinear_apply, Matrix.vecMul_fromRows] at hu
      refine ⟨u ∘ Sum.inl, ?_⟩
      have h0 : (u ∘ Sum.inl) ᵥ* J ᵥ* T = 0 := hinjB _ (by
        rw [vecMul_vecMul, hT, vecMul_vecMul, hJC, vecMul_zero])
      have h1 : w ᵥ* T = u ∘ Sum.inr := by
        rw [← hu, add_vecMul, h0, zero_add, vecMul_vecMul, hST, vecMul_one]
      rw [Matrix.vecMulLinear_apply, h1, ← hu, add_sub_cancel_right]
  -- the square matrix, with the blocks of the last generator last
  let σ : (Fin m × n) ⊕ n ≃ Fin (m + 1) × n :=
    (Equiv.sumCongr (Equiv.refl _) (Equiv.uniqueProd n (Fin 1)).symm).trans
      ((Equiv.sumProdDistrib _ _ _).symm.trans (Equiv.prodCongr finSumFinEquiv (Equiv.refl _)))
  have hσl : ∀ p, σ (.inl p) = (Fin.castSucc p.1, p.2) := fun p => rfl
  have hσr : ∀ a, σ (.inr a) = (Fin.last m, a) := fun a => Prod.ext (Fin.ext (by simp [σ])) rfl
  let D := M.submatrix id σ
  refine ⟨D.det, ?_, ?_⟩
  · exact isOrderB_det_of_ker_eq_range F hF M hkerF σ
  · set J' := J.submatrix id (Prod.map Fin.castSucc id)
    set j : Matrix (Fin m × n) n R := J.submatrix id (Prod.mk (Fin.last m))
    set S' : Matrix n (Fin m × n) R := S.submatrix id (Prod.map Fin.castSucc id)
    set s : Matrix n n R := S.submatrix id (Prod.mk (Fin.last m))
    set C' : Matrix (Fin m × n) n R := C.submatrix (Prod.map Fin.castSucc id) id
    set c : Matrix n n R := C.submatrix (Prod.mk (Fin.last m)) id
    have hc : c = X (x (Fin.last m)) - 1 := by
      ext a b
      simp [c, C, foxColumn, Xw]
    have hD : D = Matrix.fromBlocks J' j S' s := by
      ext (p | a) (q | b) <;> simp [D, M, hσl, hσr, J', j, S', s, Prod.map]
    have hsplit : ∀ {k : Type} [Fintype k] (A : Matrix k (Fin (m + 1) × n) R),
        A.submatrix id (Prod.map Fin.castSucc id) * C' +
          A.submatrix id (Prod.mk (Fin.last m)) * c = A * C := fun {k} _ A => by
      ext a b
      simp [C', c, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_castSucc]
    have hprod : D * Matrix.fromBlocks 1 C' 0 c = Matrix.fromBlocks J' 0 S' B := by
      rw [hD, Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_one, Matrix.mul_zero, add_zero]
      rw [hsplit J, hsplit S, hJC, hS]
    have h := congrArg Matrix.det hprod
    rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₁₂,
      Matrix.det_one, one_mul, hc] at h
    exact h

end TwistedAlexanderB.Detection
