/-
Values of the quasi-R-matrix on tensor products in `O_int`.
-/
import Canon.Lemmas.QuantumGroup.KMatrix.SourceForm
import Canon.Lemmas.QuantumGroup.KMatrix.DoubletRMatrix

/-!
# The quasi-R-matrix on tensor products

The sum `∑ Θ_ν` of the components of the quasi-R-matrix `Θ`, in `U⁻ ⊗ U⁺`, fixes `v ⊗ w` when `w`
is killed by all `E_i` or `v` by all `F_i`; on doublets of quantum `sl₂` it adds to `v ⊗ w` a
multiple of `F v ⊗ E w`.

## Main results

* `QuantumGroup.OIntRep.exists_eq_quasiR_kappaInv`: `q ^ (-(x, y)) ∑ Θ_ν` is an element of `𝒰⁽²⁾`.
* `QuantumGroup.OIntRep.finsum_tensorAct_highest`, `QuantumGroup.OIntRep.finsum_tensorAct_lowest`,
  `QuantumGroup.OIntRep.finsum_tensorAct_doublets`: the values.
-/

universe u

open scoped TensorProduct

namespace QuantumGroup.OIntRep

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type u} [Field k]
  [CharZero k] {s : kˣ} [Fact C.IsFiniteType] [Fact (∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)]
  {Θ : (I →₀ ℤ) → Uq k (s ^ C.index) (RootDatum.rootLattice C) ⊗[k]
    Uq k (s ^ C.index) (RootDatum.rootLattice C)}

/-- The R-matrix in `U⁺ ⊗ U⁻`, with its legs exchanged, is the sum of any quasi-R-matrix after
`q ^ (-(x, y))`. -/
theorem exists_isKasselRMatrix_eq_sum (hΘ : Uq.IsQuasiRMatrix k (s ^ C.index) C Θ) :
    ∃ X : completionTwo C (s ^ C.index), IsKasselRMatrix X ∧
      ∀ (M N : OIntRep C (s ^ C.index)) (x y : I → ℤ), ∀ v ∈ M.weightPiece x,
        ∀ w ∈ N.weightPiece y,
        {ν | tensorAct M N (Θ ν) (v ⊗ₜ[k] w) ≠ 0}.Finite ∧
          TensorProduct.comm k N.V M.V (X.1 N M (w ⊗ₜ[k] v)) =
            ((s ^ (-C.scaledWeightForm x y) : kˣ) : k) •
              ∑ᶠ ν, tensorAct M N (Θ ν) (v ⊗ₜ[k] w) := by
  rw [Uq.IsQuasiRMatrix.eq Fact.out Fact.out hΘ (Uq.isQuasiRMatrix_quasiFamily Fact.out Fact.out)]
  exact exists_isKasselRMatrix_comm_conj_apply

/-- `q ^ (-(x, y)) ∑ Θ_ν` is an element of `𝒰⁽²⁾`. -/
theorem exists_eq_quasiR_kappaInv (hΘ : Uq.IsQuasiRMatrix k (s ^ C.index) C Θ) :
    ∃ Y : completionTwo C (s ^ C.index), ∀ (M N : OIntRep C (s ^ C.index)) (x y : I → ℤ),
      ∀ v ∈ M.weightPiece x, ∀ w ∈ N.weightPiece y,
        {ν | tensorAct M N (Θ ν) (v ⊗ₜ[k] w) ≠ 0}.Finite ∧
          Y.1 M N (v ⊗ₜ[k] w) = ((s ^ (-C.scaledWeightForm x y) : kˣ) : k) •
            ∑ᶠ ν, tensorAct M N (Θ ν) (v ⊗ₜ[k] w) := by
  obtain ⟨X, -, hval⟩ := exists_isKasselRMatrix_eq_sum hΘ
  obtain ⟨Y, hY⟩ := exists_comm_conj X
  refine ⟨Y, fun M N x y v hv w hw => ⟨(hval M N x y v hv w hw).1, ?_⟩⟩
  rw [hY]
  exact (hval M N x y v hv w hw).2

/-- The sum fixes `v ⊗ w` when every `E_i` kills `w`. -/
theorem finsum_tensorAct_highest (hΘ : Uq.IsQuasiRMatrix k (s ^ C.index) C Θ)
    {M N : OIntRep C (s ^ C.index)} {x y : I → ℤ} {v : M.V} {w : N.V}
    (hv : v ∈ M.weightPiece x) (hw : w ∈ N.weightPiece y)
    (hE : ∀ i, N.ρ (Uq.E k _ (RootDatum.rootLattice C) i) w = 0) :
    ∑ᶠ ν, tensorAct M N (Θ ν) (v ⊗ₜ[k] w) = v ⊗ₜ[k] w := by
  obtain ⟨X, hX, hval⟩ := exists_isKasselRMatrix_eq_sum hΘ
  have h := (hval M N x y v hv w hw).2
  rw [hX.isBasicRMatrix.apply_tmul_of_highest hw hE hv, map_smul, TensorProduct.comm_tmul,
    CartanDatum.scaledWeightForm_comm] at h
  exact (smul_right_injective _ (Units.ne_zero _) h).symm

/-- The sum fixes `v ⊗ w` when every `F_i` kills `v`. -/
theorem finsum_tensorAct_lowest (hΘ : Uq.IsQuasiRMatrix k (s ^ C.index) C Θ)
    {M N : OIntRep C (s ^ C.index)} {x y : I → ℤ} {v : M.V} {w : N.V}
    (hv : v ∈ M.weightPiece x) (hw : w ∈ N.weightPiece y)
    (hF : ∀ i, M.ρ (Uq.F k _ (RootDatum.rootLattice C) i) v = 0) :
    ∑ᶠ ν, tensorAct M N (Θ ν) (v ⊗ₜ[k] w) = v ⊗ₜ[k] w := by
  obtain ⟨X, hX, hval⟩ := exists_isKasselRMatrix_eq_sum hΘ
  have h := (hval M N x y v hv w hw).2
  rw [hX.isBasicRMatrix.apply_tmul_of_lowest hw hv hF, map_smul, TensorProduct.comm_tmul,
    CartanDatum.scaledWeightForm_comm] at h
  exact (smul_right_injective _ (Units.ne_zero _) h).symm

section SlTwo

variable {s : kˣ} [Fact (CartanDatum.rankOne 1 Nat.one_pos).IsFiniteType]
  [Fact (∀ n : ℕ, n ≠ 0 → (s ^ (CartanDatum.rankOne 1 Nat.one_pos).index) ^ n ≠ 1)]

/-- On doublets `v, w = F v` and `v', w' = F v'` of quantum `sl₂`, `q = s ^ 2`, the sum sends
`v ⊗ w'` to `v ⊗ w' - (q - q⁻¹) w ⊗ v'`. -/
theorem finsum_tensorAct_doublets
    {Θ : (Unit →₀ ℤ) → Uq k (s ^ (CartanDatum.rankOne 1 Nat.one_pos).index)
        (RootDatum.rootLattice (CartanDatum.rankOne 1 Nat.one_pos)) ⊗[k]
      Uq k (s ^ (CartanDatum.rankOne 1 Nat.one_pos).index)
        (RootDatum.rootLattice (CartanDatum.rankOne 1 Nat.one_pos))}
    (hΘ : Uq.IsQuasiRMatrix k (s ^ (CartanDatum.rankOne 1 Nat.one_pos).index)
      (CartanDatum.rankOne 1 Nat.one_pos) Θ)
    {M N : OIntRep (CartanDatum.rankOne 1 Nat.one_pos)
      (s ^ (CartanDatum.rankOne 1 Nat.one_pos).index)}
    {v w : M.V} {v' w' : N.V}
    (hv : v ∈ M.weightPiece fun _ => 1) (hw : w ∈ M.weightPiece fun _ => -1)
    (hv' : v' ∈ N.weightPiece fun _ => 1) (hw' : w' ∈ N.weightPiece fun _ => -1)
    (hEv' : N.ρ (Uq.E k _ (RootDatum.rootLattice (CartanDatum.rankOne 1 Nat.one_pos)) ()) v' = 0)
    (hFv : M.ρ (Uq.F k _ (RootDatum.rootLattice (CartanDatum.rankOne 1 Nat.one_pos)) ()) v = w)
    (hFv' : N.ρ (Uq.F k _ (RootDatum.rootLattice (CartanDatum.rankOne 1 Nat.one_pos)) ()) v' =
      w') :
    ∑ᶠ ν, tensorAct M N (Θ ν) (v ⊗ₜ[k] w') =
      v ⊗ₜ[k] w' + (((s ^ (-2 : ℤ) : kˣ) : k) - ((s ^ (2 : ℤ) : kˣ) : k)) • (w ⊗ₜ[k] v') := by
  obtain ⟨X, hX, hval⟩ := exists_isKasselRMatrix_eq_sum hΘ
  have h := (hval M N _ _ v hv w' hw').2
  have h3 := (hX.isBasicRMatrix.apply_doublets (a := (1 : k)) (b := (1 : k)) hv' hEv' hv hw
    (hFv'.trans (one_smul k w').symm) (hFv.trans (one_smul k w).symm)).2.2
  rw [one_smul, one_mul, one_mul] at h3
  rw [h3, Sl2Braiding.scaledWeightForm_datum, map_add, map_smul, map_smul,
    TensorProduct.comm_tmul, TensorProduct.comm_tmul] at h
  simp only [one_mul, neg_neg, zpow_one] at h
  refine smul_right_injective _ s.ne_zero (h.symm.trans ?_)
  simp only [smul_add, smul_smul, mul_sub, ← Units.val_mul, ← zpow_one_add]
  norm_num

end SlTwo

end QuantumGroup.OIntRep
