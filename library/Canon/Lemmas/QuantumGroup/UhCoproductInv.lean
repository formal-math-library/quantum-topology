/-
Algebra maps from the h-adic quantum group to its completed tensor square with the values
`E_i ⊗̂ 1 + K_i⁻¹ ⊗̂ E_i`, `F_i ⊗̂ K_i + 1 ⊗̂ F_i`, `H_i ⊗̂ 1 + 1 ⊗̂ H_i` on the generators.
-/
import Canon.Lemmas.Hadic.Antipode
import Canon.Lemmas.QuantumGroup.RMatrix.OppositeForm

/-!
# The coproduct of `U_h(𝔤)` with `K_i⁻¹` in the coproduct of `E_i`

Let `φ` be an algebra map from `QuantumGroup.UhB k C t` to its completed tensor square with

`φ(E_i) = E_i ⊗̂ 1 + K_i⁻¹ ⊗̂ E_i`, `φ(F_i) = F_i ⊗̂ K_i + 1 ⊗̂ F_i`, `φ(H_i) = H_i ⊗̂ 1 + 1 ⊗̂ H_i`.

The homomorphism `negHom` to the algebra at the parameter `-t` fixes the generators and
exchanges `K_i` and `K_i⁻¹`, so it carries `φ` to the coproduct `UhB.comul k C (-t)`.  This file
proves

* `UhB.eq_transportComul_negEquiv`, `UhB.completedTensorMap_negHom_apply`: `φ` is the coproduct
  of the algebra at `-t`, transported;
* `UhB.map_cartanEval_exp_of_H`, `UhB.map_K_of_H`, `UhB.map_K_inv_of_H`: the exponentials of the
  `H_i`, among them `K_i` and `K_i⁻¹`, are group-like for every algebra map with the values
  `H_i ⊗̂ 1 + 1 ⊗̂ H_i`;
* `UhB.isAntipode_antipodeNeg`: with the counit of `U_h(𝔤)`, the map `φ` makes `U_h(𝔤)` a
  topological Hopf algebra, whose antipode `UhB.antipodeNeg` reverses products and has
  `S(E_i) = -K_i E_i`, `S(F_i) = -F_i K_i⁻¹`, `S(H_i) = -H_i`;
* for `U_h(𝔰𝔩₂)` over `ℚ` at `q = e^h`, the matrix coefficient between `v₀ ⊗ v₁` and `v₀ ⊗ v₀`
  of four elements of the completed tensor square in the tensor square of the vector
  representation: it tells the four conventions for the coproduct of `E` apart.
-/

open scoped TensorProduct

open PowerSeries

namespace QuantumGroup

namespace UhB

variable (k : Type*) [CommRing k] [Algebra ℚ k] {I : Type*} (C : CartanDatum I) (t : k⟦X⟧)

section Neg

/-- The counit of the algebra at `t`, after the homomorphism from the algebra at `-t` that
fixes the generators, is the counit of the algebra at `-t`. -/
theorem counit_negHomSymm (x : UhB k C (-t)) :
    counit k C t (negHomSymm k C t x) = counit k C (-t) x :=
  AlgHom.congr_fun (eq_counit k C (-t) ((counit k C t).comp (negHomSymm k C t))) x

/-- The antipode of the algebra at the parameter `-t`, read in the algebra at `t` through the
isomorphism that fixes the generators `E_i`, `F_i`, `H_i`.  It reverses products and sends
`E_i`, `F_i`, `H_i` to `-K_i E_i`, `-F_i K_i⁻¹`, `-H_i`. -/
noncomputable def antipodeNeg : UhB k C t →ₗ[k⟦X⟧] UhB k C t :=
  (negHomSymm k C t).toLinearMap ∘ₗ antipode k C (-t) ∘ₗ (negHom k C t).toLinearMap

theorem antipodeNeg_apply (x : UhB k C t) :
    antipodeNeg k C t x = negHomSymm k C t (antipode k C (-t) (negHom k C t x)) :=
  rfl

theorem antipodeNeg_mul (x y : UhB k C t) :
    antipodeNeg k C t (x * y) = antipodeNeg k C t y * antipodeNeg k C t x := by
  rw [antipodeNeg_apply, map_mul, antipode_mul, map_mul]
  rfl

theorem antipodeNeg_E (i : I) :
    antipodeNeg k C t (E k C t i) = -((K k C t i : UhB k C t) * E k C t i) := by
  rw [antipodeNeg_apply, negHom_E, antipode_E, map_neg, map_mul, negHomSymm_K_inv, negHomSymm_E]

theorem antipodeNeg_F (i : I) :
    antipodeNeg k C t (F k C t i) =
      -(F k C t i * (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t)) := by
  rw [antipodeNeg_apply, negHom_F, antipode_F, map_neg, map_mul, negHomSymm_K, negHomSymm_F]

theorem antipodeNeg_H (i : I) : antipodeNeg k C t (H k C t i) = -H k C t i := by
  rw [antipodeNeg_apply, negHom_H, antipode_H, map_neg, negHomSymm_H]

end Neg

section Values

variable {k C t}
variable (φ : UhB k C t →ₐ[k⟦X⟧] Hadic.completedTensor k (UhB k C t) (UhB k C t))

/-- An algebra map with the values `E_i ⊗̂ 1 + K_i⁻¹ ⊗̂ E_i`, `F_i ⊗̂ K_i + 1 ⊗̂ F_i`,
`H_i ⊗̂ 1 + 1 ⊗̂ H_i` on the generators is the coproduct of the algebra at `-t`, transported by
the isomorphism that fixes the generators. -/
theorem eq_transportComul_negEquiv
    (hE : ∀ i, φ (E k C t i) = Hadic.tmul k (E k C t i) 1 +
      Hadic.tmul k (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) (E k C t i))
    (hF : ∀ i, φ (F k C t i) = Hadic.tmul k (F k C t i) (K k C t i : UhB k C t) +
      Hadic.tmul k 1 (F k C t i))
    (hH : ∀ i, φ (H k C t i) = Hadic.tmul k (H k C t i) 1 + Hadic.tmul k 1 (H k C t i)) :
    φ = Hadic.transportComul k (negEquiv k C t) (comul k C (-t)) :=
  hom_ext (fun i => by rw [hE, transportComul_negEquiv_E])
    (fun i => by rw [hF, transportComul_negEquiv_F]) fun i => by rw [hH, transportComul_negEquiv_H]

/-- An algebra map `φ` with the values `E_i ⊗̂ 1 + K_i⁻¹ ⊗̂ E_i`, `F_i ⊗̂ K_i + 1 ⊗̂ F_i`,
`H_i ⊗̂ 1 + 1 ⊗̂ H_i` on the generators is carried to the coproduct of the algebra at `-t` by the
homomorphism that fixes the generators: `(ν ⊗̂ ν) ∘ φ = Δ ∘ ν`. -/
theorem completedTensorMap_negHom_apply
    (hE : ∀ i, φ (E k C t i) = Hadic.tmul k (E k C t i) 1 +
      Hadic.tmul k (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) (E k C t i))
    (hF : ∀ i, φ (F k C t i) = Hadic.tmul k (F k C t i) (K k C t i : UhB k C t) +
      Hadic.tmul k 1 (F k C t i))
    (hH : ∀ i, φ (H k C t i) = Hadic.tmul k (H k C t i) 1 + Hadic.tmul k 1 (H k C t i))
    (x : UhB k C t) :
    Hadic.completedTensorMap k (negHom k C t) (negHom k C t) (φ x) =
      comul k C (-t) (negHom k C t x) := by
  have key : (Hadic.completedTensorMap k (negHom k C t) (negHom k C t)).comp φ =
      (comul k C (-t)).comp (negHom k C t) := by
    refine hom_ext (fun i => ?_) (fun i => ?_) (fun i => ?_)
    · simp only [AlgHom.comp_apply, hE, negHom_E, comul_E, map_add,
        Hadic.completedTensorMap_tmul, negHom_K_inv, map_one]
    · simp only [AlgHom.comp_apply, hF, negHom_F, comul_F, map_add,
        Hadic.completedTensorMap_tmul, negHom_K, map_one]
    · simp only [AlgHom.comp_apply, hH, negHom_H, comul_H, map_add,
        Hadic.completedTensorMap_tmul, map_one]
  have h := AlgHom.congr_fun key x
  rwa [AlgHom.comp_apply, AlgHom.comp_apply] at h

/-- An algebra map with the values `H_i ⊗̂ 1 + 1 ⊗̂ H_i` sends the exponential `e^{X s H_i}` to
`e^{X s H_i} ⊗̂ e^{X s H_i}`. -/
theorem map_cartanEval_exp_of_H
    (hH : ∀ i, φ (H k C t i) = Hadic.tmul k (H k C t i) 1 + Hadic.tmul k 1 (H k C t i)) (i : I)
    (s : k⟦X⟧) :
    φ (cartanEval k (H k C t i) ((exp (Polynomial k)).subst (cartanArg k s))) =
      Hadic.tmul k (cartanEval k (H k C t i) ((exp (Polynomial k)).subst (cartanArg k s)))
        (cartanEval k (H k C t i) ((exp (Polynomial k)).subst (cartanArg k s))) := by
  have hc : Commute (Hadic.inl k (UhB k C t) (UhB k C t) (H k C t i))
      (Hadic.inr k (UhB k C t) (UhB k C t) (H k C t i)) := by
    rw [commute_iff_eq, Hadic.inl_mul_inr, Hadic.inr_mul_inl]
  rw [map_cartanEval, hH, ← Hadic.inl_apply, ← Hadic.inr_apply, cartanEval_add_exp s hc,
    ← map_cartanEval, ← map_cartanEval, Hadic.inl_mul_inr]

/-- An algebra map with the values `H_i ⊗̂ 1 + 1 ⊗̂ H_i` sends `K_i` to `K_i ⊗̂ K_i`. -/
theorem map_K_of_H
    (hH : ∀ i, φ (H k C t i) = Hadic.tmul k (H k C t i) 1 + Hadic.tmul k 1 (H k C t i)) (i : I) :
    φ (K k C t i : UhB k C t) = Hadic.tmul k (K k C t i : UhB k C t) (K k C t i : UhB k C t) := by
  rw [K_eq_cartanEval, map_cartanEval_exp_of_H φ hH]

/-- An algebra map with the values `H_i ⊗̂ 1 + 1 ⊗̂ H_i` sends `K_i⁻¹` to `K_i⁻¹ ⊗̂ K_i⁻¹`. -/
theorem map_K_inv_of_H
    (hH : ∀ i, φ (H k C t i) = Hadic.tmul k (H k C t i) 1 + Hadic.tmul k 1 (H k C t i)) (i : I) :
    φ (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) =
      Hadic.tmul k (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t)
        (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) := by
  have h := map_cartanEval_exp_of_H φ hH i (-(C.d i • t))
  have e : cartanArg k (-(C.d i • t)) = -cartanArg k (C.d i • t) := by
    simp [cartanArg]
  rw [e] at h
  rw [K_inv_eq_cartanEval, h]

/-- **The Hopf algebra structure.**  An algebra map `φ` with the values
`E_i ⊗̂ 1 + K_i⁻¹ ⊗̂ E_i`, `F_i ⊗̂ K_i + 1 ⊗̂ F_i`, `H_i ⊗̂ 1 + 1 ⊗̂ H_i` on the generators, the
counit of `U_h(𝔤)` and the map `antipodeNeg` satisfy the axioms of a topological Hopf algebra:
the bialgebra axioms, the antipode axiom, and the antipode is bijective. -/
theorem isAntipode_antipodeNeg
    (hE : ∀ i, φ (E k C t i) = Hadic.tmul k (E k C t i) 1 +
      Hadic.tmul k (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) (E k C t i))
    (hF : ∀ i, φ (F k C t i) = Hadic.tmul k (F k C t i) (K k C t i : UhB k C t) +
      Hadic.tmul k 1 (F k C t i))
    (hH : ∀ i, φ (H k C t i) = Hadic.tmul k (H k C t i) 1 + Hadic.tmul k 1 (H k C t i)) :
    Hadic.IsAntipode k φ (counit k C t) (antipodeNeg k C t) := by
  have hφ := eq_transportComul_negEquiv φ hE hF hH
  refine Hadic.IsAntipode.of_algEquiv (negEquiv k C t) (fun x => ?_)
    (fun x => counit_negHomSymm k C t x) (fun x => ?_) (isAntipode_antipode k C (-t))
  · rw [hφ]
    exact (Hadic.transportComul_apply k (negEquiv k C t) (comul k C (-t)) x).symm
  · change negHomSymm k C t (antipode k C (-t) x) =
      negHomSymm k C t (antipode k C (-t) (negHom k C t (negHomSymm k C t x)))
    rw [negHom_negHomSymm]

end Values

section RankOne

open Kronecker

/-- The coefficient of `h` in `q = e^h` is `1`, and in its inverse `-1`. -/
theorem coeff_one_q_one :
    coeff 1 ((q ℚ 1 : (ℚ⟦X⟧)ˣ) : ℚ⟦X⟧) = 1 ∧ coeff 1 (((q ℚ 1)⁻¹ : (ℚ⟦X⟧)ˣ) : ℚ⟦X⟧) = -1 := by
  have h1 := coeff_one_q_zpow (k := ℚ) 1 1
  have h2 := coeff_one_q_zpow (k := ℚ) 1 (-1)
  rw [zpow_one] at h1
  rw [zpow_neg, zpow_one] at h2
  simp only [Int.cast_one, Int.cast_neg, map_one, mul_one] at h1 h2
  exact ⟨h1, h2⟩

/-- In the tensor square of the vector representation of `U_h(𝔰𝔩₂)`, the matrix coefficient of
`a ⊗̂ b` between basis vectors is the product of the coefficients of `a` and of `b`. -/
theorem tensorRep_rankOneRep_tmul_apply (a b : UhB ℚ (CartanDatum.typeA 1) 1)
    (i j i' j' : Fin 2) :
    Hadic.tensorRep ℚ (rankOneRep ℚ (CartanDatum.typeA 1) 1)
        (rankOneRep ℚ (CartanDatum.typeA 1) 1) (Hadic.tmul ℚ a b) (i, j) (i', j') =
      rankOneRep ℚ (CartanDatum.typeA 1) 1 a i i' * rankOneRep ℚ (CartanDatum.typeA 1) 1 b j j' := by
  rw [Hadic.tensorRep_tmul]
  rfl

end RankOne

end UhB

end QuantumGroup
