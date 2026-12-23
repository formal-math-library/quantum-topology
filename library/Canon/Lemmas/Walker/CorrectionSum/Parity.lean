/-
A class mod 2 that vanishes on the curves of all handles but one.
-/
import Canon.Lemmas.Walker.SlopeInduction
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Classes mod 2 of a handlebody

The classes of the standard generators of the boundary surface of a handlebody form two matrices `α`
and `β` for which `α βᵀ` is symmetric and whose columns span.  Let a slope be given on every handle.
This file finds a class in the first cohomology of the handlebody with coefficients in `ℤ/2` that
vanishes on the curves of these slopes on all handles but one, and does not vanish on all curves on
the last handle.

## Main results

* `ComparisonTheorems.Walker.exists_vecMul_ne_zero`: the statement for two matrices over a field.
* `ComparisonTheorems.Walker.exists_odd_slopeMatrix`: the statement for the curves of given slopes.
-/

open Matrix Module

namespace ComparisonTheorems.Walker

/-- Let `C Dᵀ` be symmetric and let no row vector but `0` be orthogonal to all columns of `C` and of
`D`.  Then some row vector is orthogonal to the columns of `C` other than the column `j`, but not to
both columns `j`. -/
theorem exists_vecMul_ne_zero {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    {C D : Matrix ι ι K} (hsymm : C * Dᵀ = D * Cᵀ)
    (hspan : ∀ w, w ᵥ* C = 0 → w ᵥ* D = 0 → w = 0) (j : ι) :
    ∃ w, (∀ i ≠ j, (w ᵥ* C) i = 0) ∧ ((w ᵥ* C) j ≠ 0 ∨ (w ᵥ* D) j ≠ 0) := by
  by_contra! H
  have h0 : ∀ w, w ᵥ* C = 0 → (w ᵥ* D) j = 0 := fun w hw => (H w fun i _ => by simp [hw]).2
  -- the left kernel of `C` is mapped into the right one, onto for reasons of dimension
  have hker : ∀ v, C *ᵥ v = 0 → v j = 0 := by
    let f : LinearMap.ker C.vecMulLinear →ₗ[K] LinearMap.ker C.mulVecLin :=
      (D.vecMulLinear.comp (Submodule.subtype _)).codRestrict _ fun w => by
        have hw : w.1 ᵥ* C = 0 := w.2
        show C *ᵥ (w.1 ᵥ* D) = 0
        rw [← mulVec_transpose, mulVec_mulVec, hsymm, ← mulVec_mulVec, mulVec_transpose, hw,
          mulVec_zero]
    have hf : Function.Injective f := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      exact fun w hw => Subtype.ext (hspan w w.2 (congrArg Subtype.val hw))
    have hdim : finrank K (LinearMap.ker C.vecMulLinear) =
        finrank K (LinearMap.ker C.mulVecLin) := by
      have h1 := LinearMap.finrank_range_add_finrank_ker C.vecMulLinear
      have h2 := LinearMap.finrank_range_add_finrank_ker C.mulVecLin
      have h3 := rank_transpose C
      rw [Matrix.rank, Matrix.rank, mulVecLin_transpose] at h3
      omega
    intro v hv
    obtain ⟨w, hw⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hf ⟨v, hv⟩
    rw [show v = w.1 ᵥ* D from (congrArg Subtype.val hw).symm]
    exact h0 w.1 w.2
  -- so the coordinate `j` factors through `C`
  have hmem : LinearMap.proj j ∈ LinearMap.range C.mulVecLin.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    exact fun v hv => hker v hv
  obtain ⟨g, hg⟩ := hmem
  have hw : ∀ i, ((fun k => g (Pi.single k 1)) ᵥ* C) i = (Pi.single i 1 : ι → K) j := fun i => by
    have h1 : g (C *ᵥ Pi.single i 1) = (Pi.single i 1 : ι → K) j :=
      LinearMap.congr_fun hg (Pi.single i 1)
    rw [← h1, mulVec_single_one, LinearMap.pi_apply_eq_sum_univ g]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_comm]
    exact congrArg (C k i * ·) (congrArg g (funext fun l => by simp [Pi.single_apply, eq_comm]))
  have h1 := (H _ fun i hi => by rw [hw, Pi.single_eq_of_ne hi.symm]).1
  rw [hw, Pi.single_eq_same] at h1
  exact one_ne_zero h1

variable {ι : Type*} [Fintype ι] {α β : Matrix ι ι ℤ} {s t : ι → ℤ × ℤ}

/-- If `α βᵀ` is symmetric, then so is the product for slopes `s` and `t` with `s i` and `t i`
crossing once. -/
theorem slopeMatrix_mul_transpose (hsymm : α * βᵀ = β * αᵀ)
    (hst : ∀ i, (s i).1 * (t i).2 - (s i).2 * (t i).1 = 1) :
    slopeMatrix α β s * (slopeMatrix α β t)ᵀ = slopeMatrix α β t * (slopeMatrix α β s)ᵀ := by
  ext k l
  have h := congrFun (congrFun hsymm k) l
  rw [← sub_eq_zero] at h ⊢
  simp only [Matrix.mul_apply, transpose_apply, slopeMatrix, of_apply, ← Finset.sum_sub_distrib]
    at h ⊢
  rw [← neg_eq_zero, ← h, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  linear_combination (β l i * α k i - β k i * α l i) * hst i

variable [DecidableEq ι]

/-- If the classes of slope `0` and `∞` span, then a linear map that vanishes on the classes of
slopes `s i` and `t i` crossing once is zero. -/
theorem eq_zero_of_slopeMatrix {M : Type*} [AddCommGroup M]
    (hspan : ∀ v : ι → ℤ, ∃ x y, β *ᵥ x + α *ᵥ y = v)
    (hst : ∀ i, (s i).1 * (t i).2 - (s i).2 * (t i).1 = 1) (L : (ι → ℤ) →ₗ[ℤ] M)
    (hs : ∀ i, L ((slopeMatrix α β s).col i) = 0) (ht : ∀ i, L ((slopeMatrix α β t).col i) = 0) :
    L = 0 := by
  have h0 : ∀ γ : Matrix ι ι ℤ, (∀ i, ∃ x y : ℤ,
      γ.col i = x • (slopeMatrix α β s).col i + y • (slopeMatrix α β t).col i) →
      ∀ v, L (γ *ᵥ v) = 0 := fun γ h => LinearMap.congr_fun (f := L ∘ₗ γ.mulVecLin) (g := 0) <|
    LinearMap.pi_ext' fun i => LinearMap.ext_ring <| by
      obtain ⟨x, y, h⟩ := h i
      show L (γ *ᵥ Pi.single i 1) = 0
      rw [mulVec_single_one, h, map_add, map_smul, map_smul, hs, ht, smul_zero, smul_zero, add_zero]
  ext v
  obtain ⟨x, y, h⟩ := hspan (Pi.single v 1)
  show L (Pi.single v 1) = 0
  rw [← h, map_add, h0 β fun i => ⟨(t i).2, -(s i).2, funext fun k => ?_⟩,
    h0 α fun i => ⟨-(t i).1, (s i).1, funext fun k => ?_⟩, add_zero] <;>
    simp only [slopeMatrix, col_apply, of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  · linear_combination -α k i * hst i
  · linear_combination -β k i * hst i

/-- Modulo a prime, given by a map `φ` of the integers onto a field, there is a vector orthogonal to
the classes of slope `s i` on the handles `i ≠ j`, but not to those of slopes `s j` and `t j`. -/
theorem exists_map_slopeMatrix_ne_zero {K : Type*} [Field K] {φ : ℤ →+* K}
    (hφ : Function.Surjective φ) (hsymm : α * βᵀ = β * αᵀ)
    (hspan : ∀ v : ι → ℤ, ∃ x y, β *ᵥ x + α *ᵥ y = v)
    (hst : ∀ i, (s i).1 * (t i).2 - (s i).2 * (t i).1 = 1) (j : ι) :
    ∃ w : ι → ℤ, (∀ i ≠ j, φ ((w ᵥ* slopeMatrix α β s) i) = 0) ∧
      (φ ((w ᵥ* slopeMatrix α β s) j) ≠ 0 ∨ φ ((w ᵥ* slopeMatrix α β t) j) ≠ 0) := by
  have hsymm' : (slopeMatrix α β s).map φ * ((slopeMatrix α β t).map φ)ᵀ =
      (slopeMatrix α β t).map φ * ((slopeMatrix α β s).map φ)ᵀ := by
    have h := congrArg (Matrix.map · φ) (slopeMatrix_mul_transpose hsymm hst)
    simpa only [Matrix.map_mul, transpose_map] using h
  have hspan' : ∀ w, w ᵥ* (slopeMatrix α β s).map φ = 0 → w ᵥ* (slopeMatrix α β t).map φ = 0 →
      w = 0 := fun w hs ht => by
    choose v hv using fun k => hφ (w k)
    obtain rfl : φ ∘ v = w := funext hv
    let L : (ι → ℤ) →ₗ[ℤ] K :=
      (φ.toAddMonoidHom.comp (dotProductBilin ℤ ℤ v).toAddMonoidHom).toIntLinearMap
    have hL := eq_zero_of_slopeMatrix hspan hst L
      (fun i => (RingHom.map_vecMul φ _ v i).trans (congrFun hs i))
      fun i => (RingHom.map_vecMul φ _ v i).trans (congrFun ht i)
    ext k
    simpa [L] using LinearMap.congr_fun hL (Pi.single k 1)
  obtain ⟨w, hw, hwj⟩ := exists_vecMul_ne_zero hsymm' hspan' j
  choose v hv using fun k => hφ (w k)
  obtain rfl : φ ∘ v = w := funext hv
  exact ⟨v, fun i hi => by rw [RingHom.map_vecMul, hw i hi], by
    rwa [RingHom.map_vecMul, RingHom.map_vecMul]⟩

/-- There is a vector of integers that has even products with the classes of slope `s i` on the
handles `i ≠ j`, and an odd product with that of slope `s j` or with that of slope `t j`. -/
theorem exists_odd_slopeMatrix (hsymm : α * βᵀ = β * αᵀ)
    (hspan : ∀ v : ι → ℤ, ∃ x y, β *ᵥ x + α *ᵥ y = v)
    (hst : ∀ i, (s i).1 * (t i).2 - (s i).2 * (t i).1 = 1) (j : ι) :
    ∃ w : ι → ℤ, (∀ i ≠ j, Even ((w ᵥ* slopeMatrix α β s) i)) ∧
      (Odd ((w ᵥ* slopeMatrix α β s) j) ∨ Odd ((w ᵥ* slopeMatrix α β t) j)) := by
  obtain ⟨w, hw, hwj⟩ := exists_map_slopeMatrix_ne_zero (K := ZMod 2)
    (φ := Int.castRingHom (ZMod 2)) (fun x => ZMod.intCast_surjective x) hsymm hspan hst j
  simp only [eq_intCast, ne_eq, ZMod.intCast_eq_zero_iff_even, Int.not_even_iff_odd] at hw hwj
  exact ⟨w, hw, hwj⟩

end ComparisonTheorems.Walker
