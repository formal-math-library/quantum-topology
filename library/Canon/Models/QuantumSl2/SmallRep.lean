import Canon.Models.QuantumSl2.SmallHopf

noncomputable section

open TensorProduct

namespace UqSl2

universe u

variable {k : Type u} [Field k] {q : kˣ} {ℓ : ℕ}

/-- If `q` has odd order `ℓ`, then `q²` is a primitive `ℓ`-th root of unity. -/
theorem IsSmallRoot.of_orderOf (h : orderOf q = ℓ) (hodd : Odd ℓ) : IsSmallRoot q ℓ where
  pos := hodd.pos
  isPrimitiveRoot := by
    have h1 : IsPrimitiveRoot (q : k) ℓ := by
      rw [← h, ← orderOf_units]; exact IsPrimitiveRoot.orderOf _
    exact h1.pow_of_coprime 2 (Nat.coprime_two_left.mpr hodd)

namespace Small

/-- The natural representation of `U q` kills the relations of `u_q(sl₂)` when `q^ℓ = 1`. -/
theorem natRep_rel (hq : (q : k) ^ ℓ = 1) (hℓ : 2 ≤ ℓ) ⦃x y : U q⦄ (h : SmallRel q ℓ x y) :
    natRep q x = natRep q y := by
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 2 := ⟨ℓ - 2, by omega⟩
  have h0 : (q : k) ≠ 0 := q.ne_zero
  cases h
  · have hE : natGen q .E ^ 2 = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [natGen, sq, Matrix.mul_apply]
    rw [map_pow, natRep_gen, map_zero, pow_add, hE, mul_zero]
  · have hF : natGen q .F ^ 2 = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [natGen, sq, Matrix.mul_apply]
    rw [map_pow, natRep_gen, map_zero, pow_add, hF, mul_zero]
  · rw [map_pow, natRep_gen, map_one]
    have hd : natGen q .K = Matrix.diagonal ![(q : k), ((q⁻¹ : kˣ) : k)] := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [hd, Matrix.diagonal_pow, ← Matrix.diagonal_one]
    congr 1
    ext i; fin_cases i
    · simpa using hq
    · simp [inv_pow, hq]

end Small

variable (q ℓ) in
/-- The natural two-dimensional representation of `u_q(sl₂)`, for `q^ℓ = 1` and `ℓ ≥ 2`. -/
def smallNatRep (hq : (q : k) ^ ℓ = 1) (hℓ : 2 ≤ ℓ) :
    SmallU q ℓ →ₐ[k] Matrix (Fin 2) (Fin 2) k :=
  RingQuot.liftAlgHom k ⟨natRep q, Small.natRep_rel hq hℓ⟩

/-- `smallNatRep` on the class of `x` is the natural representation of `x`. -/
theorem smallNatRep_toSmall (hq : (q : k) ^ ℓ = 1) (hℓ : 2 ≤ ℓ) (x : U q) :
    smallNatRep q ℓ hq hℓ (toSmall q ℓ x) = natRep q x :=
  RingQuot.liftAlgHom_mkAlgHom_apply k _ _ x

/-- `u_q(sl₂)` is not commutative when `q^ℓ = 1` and `ℓ ≥ 2`. -/
theorem small_not_commutative (hq : (q : k) ^ ℓ = 1) (hℓ : 2 ≤ ℓ) :
    ¬ ∀ x y : SmallU q ℓ, x * y = y * x := fun h => by
  have := congrArg (fun x => smallNatRep q ℓ hq hℓ x 0 0)
    (h (toSmall q ℓ (gen .E)) (toSmall q ℓ (gen .F)))
  simp [smallNatRep_toSmall, natRep_gen, natGen, Matrix.mul_apply, Fin.sum_univ_two] at this

/-- `u_q(sl₂)` is not cocommutative when `q^ℓ = 1` and `ℓ ≥ 2`. -/
theorem small_not_cocommutative [IsSmallRoot q ℓ]
    (hq : (q : k) ^ ℓ = 1) (hℓ : 2 ≤ ℓ) :
    ¬ ∀ x : SmallU q ℓ,
      TensorProduct.comm k _ _ (Coalgebra.comul (R := k) x) = Coalgebra.comul (R := k) x := by
  intro h
  have hq2 : (q : k) ^ 2 ≠ 1 := by
    have hp : IsPrimitiveRoot ((q : k) ^ 2) ℓ := IsSmallRoot.isPrimitiveRoot
    simpa using hp.pow_ne_one_of_pos_of_lt one_ne_zero (by omega : 1 < ℓ)
  let ρ := smallNatRep q ℓ hq hℓ
  let m : SmallU q ℓ ⊗[k] SmallU q ℓ →ₗ[k] Matrix (Fin 2) (Fin 2) k :=
    LinearMap.mul' k _ ∘ₗ TensorProduct.map ρ.toLinearMap ρ.toLinearMap
  have := congrArg (fun x => m x 0 1) (h (toSmall q ℓ (gen .E)))
  have hq0 : (q : k) ≠ 0 := q.ne_zero
  simp [m, ρ, Small.comul_toSmall, comul_gen, comulGen, smallNatRep_toSmall, natRep_gen,
    natGen] at this
  apply hq2
  field_simp at this
  exact this

end UqSl2
