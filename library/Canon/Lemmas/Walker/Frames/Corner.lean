/-
Determinants of the unitary matrices at the corners of the square in Walker's correction term.
-/
import Canon.Lemmas.Walker.Frames.Form
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Topology.Homotopy.Lifting

/-!
# The corners of the square

Over the square of characters that defines Walker's correction term the Lagrangian subspaces of the
moved handlebody are graphs of unitary matrices, which are involutions at the corners.  The
determinant of such an involution depends on the two Lagrangian subspaces alone, not on the frame:
it is the parity of the codimension of their intersection.  So the number of turns of the
determinants along the boundary is an integer.

## Main statements

* `ComparisonTheorems.Walker.det_eq_det_of_isGraph`: the determinant at a corner does not depend on the
  frame.
* `ComparisonTheorems.Walker.exists_turns`: the number of turns exists and is an integer.
-/

open Matrix unitInterval
open scoped ComplexConjugate Real

namespace ComparisonTheorems.Walker

/-- The determinant of a unitary involution `U` is the parity of the rank of `1 - U`. -/
theorem det_eq_neg_one_pow_rank {n : Type*} [Fintype n] [DecidableEq n] {U : unitaryGroup n ℂ}
    (hU : U ^ 2 = 1) : U.1.det = (-1) ^ (1 - U.1).rank := by
  have h1 : U.1 * U.1 = 1 := by
    rw [← sq]
    exact congrArg Subtype.val hU
  have h2 : U.1ᴴ = U.1 := by
    have h3 : U⁻¹ = U := inv_eq_of_mul_eq_one_left (by rw [← sq, hU])
    exact congrArg Subtype.val h3
  have hA : (1 - U.1).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_sub, conjTranspose_one, h2]
  have hμ : ∀ i, hA.eigenvalues i ≠ 0 → hA.eigenvalues i = 2 := fun i hi => by
    have h3 := hA.mulVec_eigenvectorBasis i
    have h4 : (1 - U.1) * (1 - U.1) = (2 : ℝ) • (1 - U.1) := by
      rw [mul_sub, mul_one, sub_mul, one_mul, h1, two_smul]
      abel
    have h5 : hA.eigenvalues i • hA.eigenvalues i • (hA.eigenvectorBasis i).ofLp =
        (2 : ℝ) • hA.eigenvalues i • (hA.eigenvectorBasis i).ofLp := by
      conv_lhs => rw [← h3, ← mulVec_smul, ← h3, mulVec_mulVec, h4, smul_mulVec, h3]
    have h6 : (hA.eigenvectorBasis i).ofLp ≠ 0 := fun h0 =>
      hA.eigenvectorBasis.orthonormal.ne_zero i ((WithLp.ofLp_eq_zero 2).1 h0)
    rw [smul_smul, smul_smul] at h5
    exact mul_right_cancel₀ hi (smul_left_injective ℝ h6 h5)
  have h5 := (1 - U.1).eval_charpoly 1
  rw [hA.charpoly_eq, Polynomial.eval_prod] at h5
  simp only [map_one, sub_sub_cancel, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C] at h5
  have h6 : ∀ i, (1 : ℂ) - (hA.eigenvalues i : ℂ) = if hA.eigenvalues i ≠ 0 then -1 else 1 :=
    fun i => by
      split_ifs with hi
      · rw [hμ i hi]; norm_num
      · rw [not_not.1 hi]; simp
  rw [← h5, hA.rank_eq_card_non_zero_eigs]
  refine (Finset.prod_congr rfl fun i _ => h6 i).trans ?_
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, Fintype.card_subtype]

variable {g : ℕ} {F : Type*}

/-- The common vectors of the graphs of `U` and of `1` are the fixed vectors of `U`. -/
theorem map_ker_eq_inter {e : Fin g ⊕ Fin g → F → ℂ} (he : LinearIndependent ℂ e)
    {U : unitaryGroup (Fin g) ℂ} {L₁ L₂ : Set (F → ℂ)} (h₁ : IsGraph e U L₁) (h₂ : IsGraph e 1 L₂) :
    ((LinearMap.ker (1 - U.1).mulVecLin).map (Fintype.linearCombination ℂ
      fun k => e (Sum.inl k) + e (Sum.inr k)) : Set (F → ℂ)) = L₁ ∩ L₂ := by
  have hi : ∀ x y x' y' : Fin g → ℂ, ∑ k, (x k • e (Sum.inl k) + y k • e (Sum.inr k)) =
      ∑ k, (x' k • e (Sum.inl k) + y' k • e (Sum.inr k)) → x = x' ∧ y = y' := fun x y x' y' h => by
    have h1 := Fintype.linearIndependent_iff.1 he (Sum.elim (x - x') (y - y')) (by
      rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
      simp only [Sum.elim_inl, Sum.elim_inr, Pi.sub_apply, sub_smul]
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at h
      rw [← h]
      exact Finset.sum_congr rfl fun k _ => by abel)
    exact ⟨funext fun k => sub_eq_zero.1 (h1 (Sum.inl k)),
      funext fun k => sub_eq_zero.1 (h1 (Sum.inr k))⟩
  rw [IsGraph] at h₁ h₂
  rw [h₁, h₂]
  ext z
  simp only [Submodule.map_coe, Set.mem_image, SetLike.mem_coe, LinearMap.mem_ker,
    Matrix.mulVecLin_apply, sub_mulVec, one_mulVec, sub_eq_zero, Fintype.linearCombination_apply,
    Set.mem_inter_iff, Set.mem_range, smul_add, OneMemClass.coe_one]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨⟨y, by rw [← hy]⟩, ⟨y, rfl⟩⟩
  · rintro ⟨⟨y, rfl⟩, ⟨y', hy'⟩⟩
    obtain ⟨h1, h2⟩ := hi _ _ _ _ hy'
    refine ⟨y, ?_, ?_⟩
    · exact h1.symm.trans h2
    · rw [← hy', h1]

/-- The determinant of an involution is independent of the frame. -/
theorem det_eq_det_of_isGraph {e e' : Fin g ⊕ Fin g → F → ℂ} (he : LinearIndependent ℂ e)
    (he' : LinearIndependent ℂ e') {U U' : unitaryGroup (Fin g) ℂ} {L₁ L₂ : Set (F → ℂ)}
    (h₁ : IsGraph e U L₁) (h₂ : IsGraph e 1 L₂) (h₁' : IsGraph e' U' L₁) (h₂' : IsGraph e' 1 L₂)
    (hU : U ^ 2 = 1) (hU' : U' ^ 2 = 1) : U.1.det = U'.1.det := by
  have hi : ∀ {e : Fin g ⊕ Fin g → F → ℂ}, LinearIndependent ℂ e → Function.Injective
      (Fintype.linearCombination ℂ fun k => e (Sum.inl k) + e (Sum.inr k)) := fun {e} he => by
    rw [injective_iff_map_eq_zero]
    intro y hy
    have h1 := Fintype.linearIndependent_iff.1 he (Sum.elim y y) (by
      rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
      simpa [Fintype.linearCombination_apply] using hy)
    exact funext fun k => h1 (Sum.inl k)
  have hk : (LinearMap.ker (1 - U.1).mulVecLin).map (Fintype.linearCombination ℂ
      fun k => e (Sum.inl k) + e (Sum.inr k)) = (LinearMap.ker (1 - U'.1).mulVecLin).map
        (Fintype.linearCombination ℂ fun k => e' (Sum.inl k) + e' (Sum.inr k)) :=
    SetLike.coe_injective ((map_ker_eq_inter he h₁ h₂).trans (map_ker_eq_inter he' h₁' h₂').symm)
  have h1 : Module.finrank ℂ (LinearMap.ker (1 - U.1).mulVecLin) =
      Module.finrank ℂ (LinearMap.ker (1 - U'.1).mulVecLin) := by
    rw [(Submodule.equivMapOfInjective _ (hi he) _).finrank_eq, hk,
      (Submodule.equivMapOfInjective _ (hi he') _).finrank_eq]
  have h2 := LinearMap.finrank_range_add_finrank_ker (1 - U.1).mulVecLin
  have h3 := LinearMap.finrank_range_add_finrank_ker (1 - U'.1).mulVecLin
  rw [det_eq_neg_one_pow_rank hU, det_eq_neg_one_pow_rank hU', Matrix.rank, Matrix.rank]
  congr 1
  omega

/-- A unitary frame is linearly independent. -/
theorem IsUnitaryFrame.linearIndependent [Group F] {a b : Fin g → F} {χ : F →* Circle}
    {e : Fin g ⊕ Fin g → F → ℂ} (he : IsUnitaryFrame a b χ e) : LinearIndependent ℂ e := by
  rw [Fintype.linearIndependent_iff]
  intro c hc l
  have h1 : ∀ k, hermitianMap a b χ (e l) (e k) = fromBlocks 1 0 0 (-1) k l := fun k =>
    congrFun (congrFun he.2 k) l
  have h2 : hermitianMap a b χ (e l) (∑ k, c k • e k) = 0 := by rw [hc, map_zero]
  simp only [map_sum, map_smul, h1, smul_eq_mul] at h2
  rcases l with l | l <;> simpa [Matrix.one_apply] using h2

/-- The determinants of two paths of unitary matrices differ by a continuous number of turns, an
integer for the whole path if they agree at its ends up to exchange and a sign. -/
theorem exists_turns {n : Type*} [Fintype n] [DecidableEq n] (U₀ U₁ : C(I, unitaryGroup n ℂ))
    (h₀ : U₀ 0 ^ 2 = 1) (h₁ : U₀ 1 ^ 2 = 1) (h : (U₁ 1).1.det = (U₀ 0).1.det)
    (h' : (U₁ 0).1.det = (U₀ 1).1.det) :
    ∃ (θ : C(I, ℝ)) (N : ℤ), (∀ s, (U₀ s).1.det = Circle.exp (2 * π * θ s) * (U₁ s).1.det) ∧
      N = θ 1 - θ 0 := by
  have hn : ∀ U : unitaryGroup n ℂ, ‖U.1.det‖ = 1 := fun U =>
    CStarRing.norm_of_mem_unitary (det_of_mem_unitary U.2)
  let d : unitaryGroup n ℂ → Circle := fun U => ⟨U.1.det, mem_sphere_zero_iff_norm.2 (hn U)⟩
  have hd : Continuous d := Continuous.subtype_mk continuous_subtype_val.matrix_det _
  let f : C(I, Circle) := ⟨fun s => d (U₀ s) * (d (U₁ s))⁻¹, by fun_prop⟩
  obtain ⟨e, he⟩ := Circle.exp_surjective (f 0)
  obtain ⟨Γ, hΓ, -⟩ := Circle.isCoveringMap_exp.exists_path_lifts f e he.symm
  have hsq : ∀ U : unitaryGroup n ℂ, U ^ 2 = 1 → d U * d U = 1 := fun U hU => by
    refine Subtype.ext ?_
    have h1 := congrArg (fun V : unitaryGroup n ℂ => V.1.det) hU
    simpa [sq] using h1
  have hf : f 1 = f 0 := by
    have h1 : d (U₁ 1) = d (U₀ 0) := Subtype.ext h
    have h2 : d (U₁ 0) = d (U₀ 1) := Subtype.ext h'
    change d (U₀ 1) * (d (U₁ 1))⁻¹ = d (U₀ 0) * (d (U₁ 0))⁻¹
    rw [h1, h2, ← eq_inv_of_mul_eq_one_left (hsq _ h₀), ← eq_inv_of_mul_eq_one_left (hsq _ h₁),
      mul_comm]
  have hΓ' : ∀ s, Circle.exp (Γ s) = f s := congrFun hΓ
  obtain ⟨N, hN⟩ := Circle.exp_eq_exp.1 ((hΓ' 1).trans (hf.trans (hΓ' 0).symm))
  refine ⟨⟨fun s => Γ s / (2 * π), by fun_prop⟩, N, fun s => ?_, ?_⟩
  · have h1 : 2 * π * (Γ s / (2 * π)) = Γ s := by field_simp
    have h2 : d (U₀ s) = Circle.exp (2 * π * (Γ s / (2 * π))) * d (U₁ s) := by
      rw [h1, hΓ']
      simp [f]
    exact congrArg Subtype.val h2
  · change (N : ℝ) = Γ 1 / (2 * π) - Γ 0 / (2 * π)
    rw [hN]
    field_simp
    ring


end ComparisonTheorems.Walker
