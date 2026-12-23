/-
Invariant subspaces and centralisers of families of special unitary matrices.
-/
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Invariant subspaces and centralisers in `SU(n)`

The matrices of `SU(n)` that map a subspace onto itself form a subgroup.  If every matrix of a
family preserves a subspace `W`, then so do their inverses, so the reflection in `W`, scaled to
determinant one, commutes with the family; it is central only if `W` is `⊥` or `⊤`.  So a family
whose centraliser is the centre has no invariant subspaces other than these two.
-/

noncomputable section

namespace QuantumRep.SUn

open Matrix

variable {n : ℕ}

/-- The matrices of `SU(n)` that map the subspace `W` of `ℂⁿ` onto itself. -/
def invariantSubgroup (W : Submodule ℂ (Fin n → ℂ)) :
    Subgroup (specialUnitaryGroup (Fin n) ℂ) where
  carrier := {a | W.map (toLin' (a : Matrix (Fin n) (Fin n) ℂ)) = W}
  one_mem' := by simp
  mul_mem' := fun {a b} (ha : W.map (toLin' (a : Matrix (Fin n) (Fin n) ℂ)) = W)
      (hb : W.map (toLin' (b : Matrix (Fin n) (Fin n) ℂ)) = W) => by
    show W.map (toLin' ((a * b : specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)) = W
    rw [Submonoid.coe_mul, toLin'_mul, Submodule.map_comp, hb, ha]
  inv_mem' := fun {a} (ha : W.map (toLin' (a : Matrix (Fin n) (Fin n) ℂ)) = W) => by
    show W.map (toLin' ((a⁻¹ : specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)) = W
    conv_lhs => rw [← ha]
    rw [← Submodule.map_comp, ← toLin'_mul, ← Submonoid.coe_mul, inv_mul_cancel,
      Submonoid.coe_one, toLin'_one, Submodule.map_id]

/-- A matrix of `SU(n)` that maps `W` into itself maps it onto itself. -/
theorem mem_invariantSubgroup {W : Submodule ℂ (Fin n → ℂ)}
    {a : specialUnitaryGroup (Fin n) ℂ}
    (h : ∀ v ∈ W, (a : Matrix (Fin n) (Fin n) ℂ) *ᵥ v ∈ W) : a ∈ invariantSubgroup W := by
  have hinj : Function.Injective (toLin' (a : Matrix (Fin n) (Fin n) ℂ)) := fun u w huw => by
    have := congrArg (toLin' ((a⁻¹ : specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)) huw
    simpa [mulVec_mulVec, ← Submonoid.coe_mul] using this
  refine Submodule.eq_of_le_of_finrank_eq ?_
    (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj W).symm)
  rintro _ ⟨w, hw, rfl⟩
  simpa using h w hw

/-- A matrix in the invariant subgroup of `W` maps `W` into itself. -/
theorem mulVec_mem_of_mem_invariantSubgroup {W : Submodule ℂ (Fin n → ℂ)}
    {a : specialUnitaryGroup (Fin n) ℂ} (ha : a ∈ invariantSubgroup W) {v : Fin n → ℂ}
    (hv : v ∈ W) : (a : Matrix (Fin n) (Fin n) ℂ) *ᵥ v ∈ W :=
  (le_of_eq (show W.map _ = W from ha)) ⟨v, hv, toLin'_apply _ v⟩

/-- Every unitary matrix has a scalar multiple in `SU(n)`. -/
theorem exists_smul_mem_specialUnitaryGroup (hn : 0 < n) {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ unitaryGroup (Fin n) ℂ) :
    ∃ c : ℂ, c ≠ 0 ∧ c • U ∈ specialUnitaryGroup (Fin n) ℂ := by
  have hdet : U.det * star U.det = 1 := by
    rw [← Matrix.det_conjTranspose, ← Matrix.det_mul, ← star_eq_conjTranspose,
      mem_unitaryGroup_iff.1 hU, det_one]
  have hne : U.det ≠ 0 := left_ne_zero_of_mul_eq_one hdet
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq U.det⁻¹ hn
  have hnorm : ‖U.det‖ = 1 := by
    have h := congrArg (‖·‖) hdet
    simp only [norm_mul, norm_star, norm_one] at h
    nlinarith [norm_nonneg U.det]
  have hc1 : ‖c‖ = 1 := by
    have h := congrArg (‖·‖) hc
    rw [norm_pow, norm_inv, hnorm, inv_one] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg c) hn.ne').1 h
  have hcc : c * star c = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc1]
    norm_num
  refine ⟨c, left_ne_zero_of_mul_eq_one hcc, mem_specialUnitaryGroup_iff.2 ⟨?_, ?_⟩⟩
  · rw [mem_unitaryGroup_iff, star_smul, smul_mul_smul_comm, mem_unitaryGroup_iff.1 hU, hcc,
      one_smul]
  · rw [det_smul, Fintype.card_fin, hc, inv_mul_cancel₀ hne]

/-- A matrix that commutes with all unitary matrices is scalar. -/
theorem eq_smul_one_of_commute_unitary (hn : 0 < n) {P : Matrix (Fin n) (Fin n) ℂ}
    (h : ∀ U ∈ unitaryGroup (Fin n) ℂ, U * P = P * U) : P = P ⟨0, hn⟩ ⟨0, hn⟩ • 1 := by
  have hoff : ∀ i j, i ≠ j → P i j = 0 := by
    intro i j hij
    let f : Fin n → ℂ := fun a => if a = i then -1 else 1
    have hU : Matrix.diagonal f ∈ unitaryGroup (Fin n) ℂ := by
      rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal,
        ← diagonal_one]
      congr 1
      funext a
      simp only [f, Pi.star_apply]
      split_ifs <;> simp
    have h1 := congrFun (congrFun (h _ hU) i) j
    rw [diagonal_mul, mul_diagonal] at h1
    simp only [f, if_pos rfl, if_neg (Ne.symm hij), neg_mul, one_mul, mul_one] at h1
    exact CharZero.neg_eq_self_iff.1 h1
  have hdiag : ∀ i j, P i i = P j j := by
    intro i j
    let σ := Equiv.swap i j
    have hU : σ.permMatrix ℂ ∈ unitaryGroup (Fin n) ℂ := by
      rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_permMatrix, ← permMatrix_mul]
      simp
    have h1 := congrFun (congrFun (h _ hU) i) j
    rw [Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv] at h1
    simp [σ] at h1
    exact h1.symm
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · simp [hdiag i ⟨0, hn⟩]
  · simp [hoff i j hij, one_apply_ne hij]

/-- A family in `SU(n)` whose centraliser is the centre has no invariant subspaces other than
`⊥` and `⊤`. -/
theorem eq_bot_or_eq_top_of_centraliser {X : Type*} (hn : 0 < n)
    (ρ : X → specialUnitaryGroup (Fin n) ℂ)
    (h : ∀ k, (∀ x, k * ρ x = ρ x * k) → k ∈ Subgroup.center (specialUnitaryGroup (Fin n) ℂ))
    (W : Submodule ℂ (Fin n → ℂ))
    (hW : ∀ x, ∀ v ∈ W, (ρ x : Matrix (Fin n) (Fin n) ℂ) *ᵥ v ∈ W) : W = ⊥ ∨ W = ⊤ := by
  let e : EuclideanSpace ℂ (Fin n) ≃ₗ[ℂ] (Fin n → ℂ) := WithLp.linearEquiv 2 ℂ (Fin n → ℂ)
  let K : Submodule ℂ (EuclideanSpace ℂ (Fin n)) := W.comap e.toLinearMap
  let Φ := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)
  let P : Matrix (Fin n) (Fin n) ℂ := Φ.symm K.starProjection
  have hP : Φ P = K.starProjection := Φ.apply_symm_apply _
  have hsq : P * P = P := EquivLike.injective Φ <| by
    rw [map_mul, hP]; exact K.isIdempotentElem_starProjection
  have hst : star P = P := EquivLike.injective Φ <| by
    rw [map_star, hP]; exact (isSelfAdjoint_starProjection K).star_eq
  have hfix : ∀ a : specialUnitaryGroup (Fin n) ℂ, a ∈ invariantSubgroup W →
      P * a * P = a * P := by
    intro a ha
    refine EquivLike.injective Φ (ContinuousLinearMap.ext fun v => ?_)
    simp only [map_mul, hP]
    refine Submodule.starProjection_eq_self_iff.2 ?_
    have h1 : e (K.starProjection v) ∈ W := K.starProjection_apply_mem v
    show e (Φ (a : Matrix (Fin n) (Fin n) ℂ) (K.starProjection v)) ∈ W
    simpa [Φ, e] using mulVec_mem_of_mem_invariantSubgroup ha h1
  have hcomm : ∀ x, P * (ρ x : Matrix (Fin n) (Fin n) ℂ) = ρ x * P := fun x => by
    have h1 := hfix _ (mem_invariantSubgroup (hW x))
    have h2 := congrArg star (hfix _ (inv_mem (mem_invariantSubgroup (hW x))))
    have h3 : star ((ρ x)⁻¹ : specialUnitaryGroup (Fin n) ℂ).1 =
        (ρ x : Matrix (Fin n) (Fin n) ℂ) := star_star _
    rw [StarMul.star_mul, StarMul.star_mul, StarMul.star_mul, hst, h3, ← mul_assoc, h1] at h2
    exact h2.symm
  let U : Matrix (Fin n) (Fin n) ℂ := P + P - 1
  have hU : U ∈ unitaryGroup (Fin n) ℂ := by
    rw [mem_unitaryGroup_iff]
    simp only [U, star_sub, star_add, hst, star_one, sub_mul, mul_sub, add_mul, mul_add, hsq,
      one_mul, mul_one]
    abel
  obtain ⟨c, hc0, hc⟩ := exists_smul_mem_specialUnitaryGroup hn hU
  have hk := h ⟨c • U, hc⟩ fun x => Subtype.ext (by
    simp only [Submonoid.coe_mul, Matrix.smul_mul, Matrix.mul_smul, U, sub_mul, mul_sub, add_mul,
      mul_add, hcomm x, one_mul, mul_one])
  have hall : ∀ V ∈ unitaryGroup (Fin n) ℂ, V * P = P * V := by
    intro V hV
    obtain ⟨b, hb0, hb⟩ := exists_smul_mem_specialUnitaryGroup hn hV
    have h1 : (b • V) * (c • U) = (c • U) * (b • V) :=
      congrArg Subtype.val (Subgroup.mem_center_iff.1 hk ⟨b • V, hb⟩)
    rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm c b] at h1
    have h2 := smul_right_injective _ (mul_ne_zero hb0 hc0) h1
    simp only [U, mul_sub, sub_mul, mul_add, add_mul, mul_one, one_mul, sub_left_inj] at h2
    exact smul_right_injective (Matrix (Fin n) (Fin n) ℂ) (two_ne_zero : (2 : ℂ) ≠ 0)
      (by simpa [two_smul] using h2)
  obtain ⟨s, hs⟩ : ∃ s : ℂ, P = s • 1 := ⟨_, eq_smul_one_of_commute_unitary hn hall⟩
  have hs2 : s * s = s := by
    have h1 := congrFun (congrFun hsq ⟨0, hn⟩) ⟨0, hn⟩
    simpa [hs] using h1
  rcases mul_right_eq_self₀.1 hs2 with h1 | h0
  · refine Or.inr (eq_top_iff.2 fun w _ => ?_)
    have h2 : K.starProjection (e.symm w) = e.symm w := by simp [← hP, hs, h1]
    simpa [K] using Submodule.starProjection_eq_self_iff.1 h2
  · refine Or.inl (eq_bot_iff.2 fun w hw => ?_)
    have h2 : K.starProjection (e.symm w) = e.symm w :=
      Submodule.starProjection_eq_self_iff.2 (show e (e.symm w) ∈ W by simpa using hw)
    have h3 : e.symm w = 0 := by simpa [← hP, hs, h0] using h2.symm
    simpa using congrArg e h3

end QuantumRep.SUn

end
