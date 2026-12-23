/-
The Cartan involution, the anti-automorphism, the bar involution and the mirror homomorphism of
the h-adic quantum group.
-/
import Canon.Lemmas.QuantumGroup.HadicPBW.BaseChange
import Canon.Lemmas.QuantumGroup.UhHopf
import Canon.Lemmas.Hadic.Semilinear
import Canon.Lemmas.QuantumGroup.SerreTwisted

/-!
# Symmetries of `U_h(𝔤)`

This file constructs the symmetries of the algebra `QuantumGroup.UhB k C t` that are not
homomorphisms of Hopf algebras over `k⟦X⟧`.

* The Cartan involution `ω` (`QuantumGroup.UhB.omegaHom`) and the anti-automorphism `τ`
  (`QuantumGroup.UhB.tauHom`), which are `k⟦X⟧`-linear.
* The bar involution `ι` (`QuantumGroup.UhB.exists_barHom`): a ring homomorphism that is
  semilinear over the substitution `h ↦ -h` of `k⟦X⟧` and fixes the generators.  It exists when
  the parameter `t` is even in `h`, for example constant: the semilinear homomorphism to the
  algebra at the parameter `-t` is followed by `QuantumGroup.UhB.negHomSymm`.
* The mirror homomorphism `φ` (`QuantumGroup.UhB.exists_mirrorHom`): the semilinear ring
  homomorphism with `φ(E_i) = -F_i K_i`, `φ(F_i) = -K_i⁻¹ E_i`, `φ(H_i) = -H_i`, which is
  `S ∘ τ ∘ ω ∘ ι`.  It fixes the `K_i` (`QuantumGroup.UhB.mirror_K`), commutes with the antipode
  (`QuantumGroup.UhB.mirror_antipode`) and with the coproduct (`QuantumGroup.UhB.mirror_comul`),
  and its square is the square of the antipode (`QuantumGroup.UhB.mirror_mirror`).
-/

open scoped TensorProduct

open PowerSeries

namespace QuantumGroup

namespace UhB

variable (k : Type*) [CommRing k] [Algebra ℚ k] {I : Type*} (C : CartanDatum I) (t : k⟦X⟧)

section Linear

/-- The elements `F_i`, `E_i`, `-H_i` satisfy the defining relations of `U_h(𝔤)`. -/
theorem omega_relations : ∀ r ∈ relators k t C,
    preEval k (F k C t) (E k C t) (fun i => -H k C t i) r = 0 := by
  refine preEval_eq_zero_of_relations _ _ _ (fun i j => ?_) (fun i j => ?_) (fun i j => ?_)
    (fun i => ?_) (fun i j hij => ?_) (fun i j hij => qSerre_F k C t hij)
    (fun i j hij => qSerre_E k C t hij)
  · rw [neg_mul_neg, neg_mul_neg, H_mul_H]
  · rw [neg_mul, mul_neg, ← neg_sub, neg_sub_neg, H_mul_F_sub, neg_neg]
  · rw [neg_mul, mul_neg, ← neg_sub, neg_sub_neg, H_mul_E_sub]
  · rw [cartanEval_neg_cartanSeries, ← cartan_eq_cartanEval, ← E_mul_F_sub, neg_sub]
  · exact (E_mul_F_of_ne k C t (Ne.symm hij)).symm

/-- The Cartan involution `ω` of `U_h(𝔤)`: the homomorphism of `k⟦X⟧`-algebras with
`ω(E_i) = F_i`, `ω(F_i) = E_i` and `ω(H_i) = -H_i`. -/
noncomputable def omegaHom : UhB k C t →ₐ[k⟦X⟧] UhB k C t :=
  lift k C t _ _ _ (omega_relations k C t)

@[simp]
theorem omegaHom_E (i : I) : omegaHom k C t (E k C t i) = F k C t i :=
  lift_E _ _ _ _ i

@[simp]
theorem omegaHom_F (i : I) : omegaHom k C t (F k C t i) = E k C t i :=
  lift_F _ _ _ _ i

@[simp]
theorem omegaHom_H (i : I) : omegaHom k C t (H k C t i) = -H k C t i :=
  lift_H _ _ _ _ i

theorem omegaHom_comp_omegaHom :
    (omegaHom k C t).comp (omegaHom k C t) = AlgHom.id k⟦X⟧ (UhB k C t) :=
  hom_ext (fun i => by simp) (fun i => by simp) (fun i => by simp)

theorem omegaHom_K (i : I) : omegaHom k C t (K k C t i : UhB k C t) =
    (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) := by
  rw [K_eq_cartanEval, map_cartanEval, omegaHom_H, cartanEval_neg_exp, K_inv_eq_cartanEval]

/-- The classes of `E_i`, `F_i`, `-H_i` in the opposite algebra satisfy the defining relations
of `U_h(𝔤)`. -/
theorem tau_relations : ∀ r ∈ relators k t C,
    preEval k (fun i => MulOpposite.op (E k C t i)) (fun i => MulOpposite.op (F k C t i))
      (fun i => MulOpposite.op (-H k C t i)) r = 0 := by
  refine preEval_eq_zero_of_relations _ _ _ (fun i j => ?_) (fun i j => ?_) (fun i j => ?_)
    (fun i => ?_) (fun i j hij => ?_) (fun i j hij => qSerre_op_eq_zero _ _ (qSerre_E k C t hij))
    (fun i j hij => qSerre_op_eq_zero _ _ (qSerre_F k C t hij))
  · rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, neg_mul_neg, neg_mul_neg, H_mul_H]
  · rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_sub, ← MulOpposite.op_smul,
      mul_neg, neg_mul, neg_sub_neg, H_mul_E_sub]
  · rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_sub, ← MulOpposite.op_smul,
      ← MulOpposite.op_neg, mul_neg, neg_mul, neg_sub_neg, H_mul_F_sub]
  · rw [cartanEval_op, cartanEval_neg_cartanSeries, ← cartan_eq_cartanEval, ← E_mul_F_sub,
      ← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_sub, neg_sub]
  · rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, E_mul_F_of_ne k C t hij]

/-- The anti-automorphism `τ` of `U_h(𝔤)`, as a homomorphism of `k⟦X⟧`-algebras to the opposite
algebra: it fixes the `E_i` and the `F_i` and sends `H_i` to `-H_i`. -/
noncomputable def tauHom : UhB k C t →ₐ[k⟦X⟧] (UhB k C t)ᵐᵒᵖ :=
  lift k C t _ _ _ (tau_relations k C t)

@[simp]
theorem tauHom_E (i : I) : tauHom k C t (E k C t i) = MulOpposite.op (E k C t i) :=
  lift_E _ _ _ _ i

@[simp]
theorem tauHom_F (i : I) : tauHom k C t (F k C t i) = MulOpposite.op (F k C t i) :=
  lift_F _ _ _ _ i

@[simp]
theorem tauHom_H (i : I) : tauHom k C t (H k C t i) = MulOpposite.op (-H k C t i) :=
  lift_H _ _ _ _ i

theorem tauHom_K (i : I) : tauHom k C t (K k C t i : UhB k C t) =
    MulOpposite.op (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) := by
  rw [K_eq_cartanEval, map_cartanEval, tauHom_H, cartanEval_op, cartanEval_neg_exp,
    K_inv_eq_cartanEval]

/-- The homomorphism of `k⟦X⟧`-algebras `S ∘ τ ∘ ω` of `U_h(𝔤)`; it sends `E_i`, `F_i`, `H_i` to
`-F_i K_i`, `-K_i⁻¹ E_i`, `-H_i`. -/
noncomputable def mirrorLin : UhB k C t →ₐ[k⟦X⟧] UhB k C t :=
  AlgHom.ofLinearMap
    (antipode k C t ∘ₗ (MulOpposite.opLinearEquiv k⟦X⟧).symm.toLinearMap ∘ₗ
      ((tauHom k C t).comp (omegaHom k C t)).toLinearMap)
    (by simp [antipode_one])
    (fun x y => by simp [antipode_mul])

theorem mirrorLin_apply (x : UhB k C t) :
    mirrorLin k C t x = antipode k C t (MulOpposite.unop (tauHom k C t (omegaHom k C t x))) :=
  rfl

theorem mirrorLin_E (i : I) :
    mirrorLin k C t (E k C t i) = -(F k C t i * (K k C t i : UhB k C t)) := by
  rw [mirrorLin_apply, omegaHom_E, tauHom_F, MulOpposite.unop_op, antipode_F]

theorem mirrorLin_F (i : I) :
    mirrorLin k C t (F k C t i) =
      -((((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) * E k C t i) := by
  rw [mirrorLin_apply, omegaHom_F, tauHom_E, MulOpposite.unop_op, antipode_E]

theorem mirrorLin_H (i : I) : mirrorLin k C t (H k C t i) = -H k C t i := by
  rw [mirrorLin_apply, omegaHom_H, map_neg, tauHom_H, MulOpposite.unop_neg, MulOpposite.unop_op,
    neg_neg, antipode_H]

end Linear

section Semilinear

variable {k}

omit [Algebra ℚ k] in
/-- The substitution `h ↦ -h` of `k⟦X⟧` is the homomorphism of scalars that rescales `X` by
`-1`. -/
theorem scalarHom_id_neg_one (r : k⟦X⟧) : scalarHom (RingHom.id k) (-1) r = evalNegHom r :=
  rfl

omit [Algebra ℚ k] in
/-- The substitution `h ↦ -h` of `k⟦X⟧` fixes the constants. -/
theorem evalNegHom_C (c : k) : evalNegHom (PowerSeries.C c) = PowerSeries.C c :=
  scalarHom_C (RingHom.id k) (-1) c

omit [Algebra ℚ k] in
/-- The substitution `h ↦ -h` of `k⟦X⟧` is an involution. -/
theorem evalNegHom_evalNegHom (r : k⟦X⟧) : evalNegHom (evalNegHom r) = r := by
  ext n
  rw [← scalarHom_id_neg_one, ← scalarHom_id_neg_one, coeff_scalarHom, coeff_scalarHom,
    RingHom.id_apply, RingHom.id_apply, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow,
    one_mul]

omit [Algebra ℚ k] in
/-- For a parameter `t` that is even in `h`, the substitution `h ↦ -h` carries the parameter
`t` to the parameter `-t`. -/
theorem C_neg_one_mul_scalarHom {t : k⟦X⟧} (ht : evalNegHom t = t) :
    PowerSeries.C (-1 : k) * scalarHom (RingHom.id k) (-1) t = -t := by
  rw [scalarHom_id_neg_one, ht, map_neg, map_one, neg_one_mul]

/-- For a parameter `t` that is even in `h`, the substitution `h ↦ -h` inverts `q = e^{t h}`. -/
theorem evalNegHom_q {t : k⟦X⟧} (ht : evalNegHom t = t) :
    evalNegHom (q k t : k⟦X⟧) = (((q k t)⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧) := by
  have h := congrArg Units.val (units_map_scalarHom_q (RingHom.id k) (-1 : k) t)
  rw [C_neg_one_mul_scalarHom ht, q_neg_eq] at h
  exact h

variable (k)

variable {t}

/-- Two ring homomorphisms from `U_h(𝔤)` to itself that are semilinear over `h ↦ -h` and agree
on the generators are equal. -/
theorem ringHom_ext_of_evalNegHom {ψ₁ ψ₂ : UhB k C t →+* UhB k C t}
    (h₁ : ∀ (r : k⟦X⟧) (u : UhB k C t), ψ₁ (r • u) = evalNegHom r • ψ₁ u)
    (h₂ : ∀ (r : k⟦X⟧) (u : UhB k C t), ψ₂ (r • u) = evalNegHom r • ψ₂ u)
    (hE : ∀ i, ψ₁ (E k C t i) = ψ₂ (E k C t i)) (hF : ∀ i, ψ₁ (F k C t i) = ψ₂ (F k C t i))
    (hH : ∀ i, ψ₁ (H k C t i) = ψ₂ (H k C t i)) : ψ₁ = ψ₂ :=
  ringHom_ext_of_semilinear (RingHom.id k) (isUnit_one.neg : IsUnit (-1 : k)) C t h₁ h₂ hE hF hH

/-- **The bar involution.**  For a parameter `t` that is even in `h` there is a ring
homomorphism `ι` of `U_h(𝔤)` that is semilinear over `h ↦ -h` and fixes the generators `E_i`,
`F_i`, `H_i`; it inverts the `K_i` and is an involution. -/
theorem exists_barHom (ht : evalNegHom t = t) :
    ∃ ι : UhB k C t →+* UhB k C t,
      (∀ (r : k⟦X⟧) (u : UhB k C t), ι (r • u) = evalNegHom r • ι u) ∧
      (∀ i, ι (E k C t i) = E k C t i) ∧ (∀ i, ι (F k C t i) = F k C t i) ∧
      (∀ i, ι (H k C t i) = H k C t i) ∧
      (∀ i, ι (K k C t i : UhB k C t) = (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t)) ∧
      ∀ u, ι (ι u) = u := by
  have ha : IsUnit (-1 : k) := isUnit_one.neg
  obtain ⟨Θ, hΘ, hE, hF, hH⟩ := exists_ringHom_semilinear_of_eq (RingHom.id k) ha C t
    (C_neg_one_mul_scalarHom ht)
  have hK := map_K_of_semilinear (RingHom.id k) ha C t (C_neg_one_mul_scalarHom ht) Θ hΘ hH
  let ι : UhB k C t →+* UhB k C t := (negHomSymm k C t : UhB k C (-t) →+* UhB k C t).comp Θ
  have hι : ∀ (r : k⟦X⟧) (u : UhB k C t), ι (r • u) = evalNegHom r • ι u := fun r u => by
    change negHomSymm k C t (Θ (r • u)) = _ • negHomSymm k C t (Θ u)
    rw [hΘ, map_smul, scalarHom_id_neg_one]
  have hιE : ∀ i, ι (E k C t i) = E k C t i := fun i => by
    change negHomSymm k C t (Θ (E k C t i)) = _
    rw [hE, negHomSymm_E]
  have hιF : ∀ i, ι (F k C t i) = F k C t i := fun i => by
    change negHomSymm k C t (Θ (F k C t i)) = _
    rw [hF, negHomSymm_F]
  have hιH : ∀ i, ι (H k C t i) = H k C t i := fun i => by
    change negHomSymm k C t (Θ (H k C t i)) = _
    rw [hH, negHomSymm_H]
  refine ⟨ι, hι, hιE, hιF, hιH, fun i => ?_, fun u => ?_⟩
  · change negHomSymm k C t (Θ (K k C t i : UhB k C t)) = _
    rw [hK, negHomSymm_K]
  · let ψ : UhB k C t →ₐ[k⟦X⟧] UhB k C t :=
      { ι.comp ι with
        commutes' := fun r => by
          change ι (ι (algebraMap k⟦X⟧ (UhB k C t) r)) = algebraMap k⟦X⟧ (UhB k C t) r
          rw [Algebra.algebraMap_eq_smul_one, hι, map_one, hι, map_one,
            evalNegHom_evalNegHom] }
    have hψ : ψ = AlgHom.id k⟦X⟧ (UhB k C t) :=
      hom_ext (fun i => by change ι (ι (E k C t i)) = E k C t i; rw [hιE, hιE])
        (fun i => by change ι (ι (F k C t i)) = F k C t i; rw [hιF, hιF])
        (fun i => by change ι (ι (H k C t i)) = H k C t i; rw [hιH, hιH])
    exact AlgHom.congr_fun hψ u

end Semilinear

section Mirror

variable {k C t}

omit [Algebra ℚ k] in
/-- `(-a) ⊗̂ b = -(a ⊗̂ b)`. -/
theorem _root_.Hadic.neg_tmul {A B : Type*} [Ring A] [Algebra k⟦X⟧ A] [Ring B] [Algebra k⟦X⟧ B]
    (a : A) (b : B) : Hadic.tmul k (-a) b = -Hadic.tmul k a b := by
  rw [eq_neg_iff_add_eq_zero, ← Hadic.add_tmul, neg_add_cancel, Hadic.zero_tmul]

omit [Algebra ℚ k] in
/-- `a ⊗̂ (-b) = -(a ⊗̂ b)`. -/
theorem _root_.Hadic.tmul_neg {A B : Type*} [Ring A] [Algebra k⟦X⟧ A] [Ring B] [Algebra k⟦X⟧ B]
    (a : A) (b : B) : Hadic.tmul k a (-b) = -Hadic.tmul k a b := by
  rw [eq_neg_iff_add_eq_zero, ← Hadic.tmul_add, neg_add_cancel, Hadic.tmul_zero]

variable (φ : UhB k C t →+* UhB k C t)
  (hφ : ∀ (r : k⟦X⟧) (u : UhB k C t), φ (r • u) = evalNegHom r • φ u)
  (hE : ∀ i, φ (E k C t i) = -(F k C t i * (K k C t i : UhB k C t)))
  (hF : ∀ i, φ (F k C t i) = -((((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) * E k C t i))
  (hH : ∀ i, φ (H k C t i) = -H k C t i)
  (ht : evalNegHom t = t)

include hφ hH ht in
/-- A ring homomorphism of `U_h(𝔤)` that is semilinear over `h ↦ -h` and sends `H_i` to `-H_i`
fixes the elements `K_i`, for a parameter `t` that is even in `h`. -/
theorem mirror_K (i : I) : φ (K k C t i : UhB k C t) = (K k C t i : UhB k C t) := by
  have ha : IsUnit (-1 : k) := isUnit_one.neg
  rw [K_eq_cartanEval, map_cartanEval_of_semilinear (RingHom.id k) ha φ hφ, hH,
    scalarHom_exp_subst_cartanArg, C_mul_scalarHom_nsmul, C_neg_one_mul_scalarHom ht,
    cartanEval_neg_exp, smul_neg, cartanArg, map_neg, mul_neg, neg_neg, cartanArg]

include hφ hH ht in
/-- A ring homomorphism of `U_h(𝔤)` that is semilinear over `h ↦ -h` and sends `H_i` to `-H_i`
fixes the elements `K_i⁻¹`. -/
theorem mirror_K_inv (i : I) :
    φ (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) = (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) := by
  have h1 : φ (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) * φ (K k C t i : UhB k C t) = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  rw [mirror_K φ hφ hH ht] at h1
  rw [← mul_one (φ _), ← Units.mul_inv (K k C t i), ← mul_assoc, h1, one_mul]

include hφ hE hF hH ht in
/-- The mirror homomorphism commutes with the antipode. -/
theorem mirror_antipode (x : UhB k C t) : φ (antipode k C t x) = antipode k C t (φ x) := by
  have ha : IsUnit (-1 : k) := isUnit_one.neg
  let Ψ₁ : UhB k C t →+* (UhB k C t)ᵐᵒᵖ :=
    (RingHom.op φ).comp (antipodeHom k C t : UhB k C t →+* (UhB k C t)ᵐᵒᵖ)
  let Ψ₂ : UhB k C t →+* (UhB k C t)ᵐᵒᵖ :=
    (antipodeHom k C t : UhB k C t →+* (UhB k C t)ᵐᵒᵖ).comp φ
  have e₁ : ∀ u, Ψ₁ u = MulOpposite.op (φ (antipode k C t u)) := fun u => rfl
  have e₂ : ∀ u, Ψ₂ u = MulOpposite.op (antipode k C t (φ u)) := fun u => rfl
  have h₁ : ∀ (r : k⟦X⟧) (u : UhB k C t),
      Ψ₁ (r • u) = scalarHom (RingHom.id k) (-1) r • Ψ₁ u := fun r u => by
    rw [e₁, e₁, map_smul, hφ, MulOpposite.op_smul, scalarHom_id_neg_one]
  have h₂ : ∀ (r : k⟦X⟧) (u : UhB k C t),
      Ψ₂ (r • u) = scalarHom (RingHom.id k) (-1) r • Ψ₂ u := fun r u => by
    rw [e₂, e₂, hφ, map_smul, MulOpposite.op_smul, scalarHom_id_neg_one]
  have key : Ψ₁ = Ψ₂ := by
    refine ringHom_ext_of_semilinear (RingHom.id k) ha C t h₁ h₂ (fun i => ?_) (fun i => ?_)
      fun i => ?_
    · rw [e₁, e₂, antipode_E, map_neg, map_mul, mirror_K_inv φ hφ hH ht, hE, map_neg,
        antipode_mul, antipode_K, antipode_F]
    · rw [e₁, e₂, antipode_F, map_neg, map_mul, mirror_K φ hφ hH ht, hF, map_neg,
        antipode_mul, antipode_K_inv, antipode_E]
    · rw [e₁, e₂, antipode_H, map_neg, hH, map_neg, antipode_H]
  have := DFunLike.congr_fun key x
  rw [e₁, e₂] at this
  exact MulOpposite.op_injective this

include hφ hE hF hH ht in
/-- The mirror homomorphism commutes with the coproduct: `(φ ⊗̂ φ) ∘ Δ = Δ ∘ φ`. -/
theorem mirror_comul
    (φ₂ : Hadic.completedTensor k (UhB k C t) (UhB k C t) →+*
      Hadic.completedTensor k (UhB k C t) (UhB k C t))
    (h₂ : ∀ (r : k⟦X⟧) (z : Hadic.completedTensor k (UhB k C t) (UhB k C t)),
      φ₂ (r • z) = evalNegHom r • φ₂ z)
    (hT : ∀ a b : UhB k C t, φ₂ (Hadic.tmul k a b) = Hadic.tmul k (φ a) (φ b)) (x : UhB k C t) :
    φ₂ (comul k C t x) = comul k C t (φ x) := by
  have ha : IsUnit (-1 : k) := isUnit_one.neg
  let Ψ₁ : UhB k C t →+* Hadic.completedTensor k (UhB k C t) (UhB k C t) :=
    φ₂.comp (comul k C t : UhB k C t →+* Hadic.completedTensor k (UhB k C t) (UhB k C t))
  let Ψ₂ : UhB k C t →+* Hadic.completedTensor k (UhB k C t) (UhB k C t) :=
    (comul k C t : UhB k C t →+* Hadic.completedTensor k (UhB k C t) (UhB k C t)).comp φ
  have e₁ : ∀ u, Ψ₁ u = φ₂ (comul k C t u) := fun u => rfl
  have e₂ : ∀ u, Ψ₂ u = comul k C t (φ u) := fun u => rfl
  have h₁' : ∀ (r : k⟦X⟧) (u : UhB k C t),
      Ψ₁ (r • u) = scalarHom (RingHom.id k) (-1) r • Ψ₁ u := fun r u => by
    rw [e₁, e₁, map_smul, h₂, scalarHom_id_neg_one]
  have h₂' : ∀ (r : k⟦X⟧) (u : UhB k C t),
      Ψ₂ (r • u) = scalarHom (RingHom.id k) (-1) r • Ψ₂ u := fun r u => by
    rw [e₂, e₂, hφ, map_smul, scalarHom_id_neg_one]
  have key : Ψ₁ = Ψ₂ := by
    refine ringHom_ext_of_semilinear (RingHom.id k) ha C t h₁' h₂' (fun i => ?_) (fun i => ?_)
      fun i => ?_
    · rw [e₁, e₂, comul_E, map_add, hT, hT, map_one, mirror_K φ hφ hH ht, hE, map_neg, map_mul,
        comul_F, comul_K, add_mul, Hadic.tmul_mul_tmul, Hadic.tmul_mul_tmul, Units.inv_mul,
        one_mul, Hadic.neg_tmul, Hadic.tmul_neg, neg_add]
    · rw [e₁, e₂, comul_F, map_add, hT, hT, map_one, mirror_K_inv φ hφ hH ht, hF, map_neg,
        map_mul, comul_E, comul_K_inv, mul_add, Hadic.tmul_mul_tmul, Hadic.tmul_mul_tmul,
        Units.inv_mul, mul_one, Hadic.neg_tmul, Hadic.tmul_neg, neg_add]
    · rw [e₁, e₂, comul_H, map_add, hT, hT, map_one, hH, map_neg, comul_H, Hadic.neg_tmul,
        Hadic.tmul_neg, neg_add]
  exact DFunLike.congr_fun key x

include hφ hE hF hH ht in
/-- The square of the mirror homomorphism is the square of the antipode. -/
theorem mirror_mirror (x : UhB k C t) : φ (φ x) = antipode k C t (antipode k C t x) := by
  let ψ₁ : UhB k C t →ₐ[k⟦X⟧] UhB k C t :=
    { φ.comp φ with
      commutes' := fun r => by
        change φ (φ (algebraMap k⟦X⟧ (UhB k C t) r)) = algebraMap k⟦X⟧ (UhB k C t) r
        rw [Algebra.algebraMap_eq_smul_one, hφ, map_one, hφ, map_one, evalNegHom_evalNegHom] }
  let ψ₂ : UhB k C t →ₐ[k⟦X⟧] UhB k C t :=
    AlgHom.ofLinearMap (antipode k C t ∘ₗ antipode k C t) (by simp [antipode_one])
      (fun x y => by simp [antipode_mul])
  have key : ψ₁ = ψ₂ := by
    refine hom_ext (fun i => ?_) (fun i => ?_) fun i => ?_
    · change φ (φ (E k C t i)) = antipode k C t (antipode k C t (E k C t i))
      rw [hE, map_neg, map_mul, hF, mirror_K φ hφ hH ht, antipode_antipode_E, neg_mul, neg_neg]
    · change φ (φ (F k C t i)) = antipode k C t (antipode k C t (F k C t i))
      rw [hF, map_neg, map_mul, hE, mirror_K_inv φ hφ hH ht, antipode_antipode_F, mul_neg,
        neg_neg, mul_assoc]
    · change φ (φ (H k C t i)) = antipode k C t (antipode k C t (H k C t i))
      rw [hH, map_neg, hH, neg_neg, antipode_antipode_H]
  exact AlgHom.congr_fun key x

variable (k C)

/-- **The mirror homomorphism.**  For a parameter `t` that is even in `h` there are a ring
homomorphism `φ` of `U_h(𝔤)` that is semilinear over `h ↦ -h` and sends `E_i`, `F_i`, `H_i` to
`-F_i K_i`, `-K_i⁻¹ E_i`, `-H_i`, and its completed tensor square `φ ⊗̂ φ`. -/
theorem exists_mirrorHom (ht : evalNegHom t = t) :
    ∃ (φ : UhB k C t →+* UhB k C t)
      (φ₂ : Hadic.completedTensor k (UhB k C t) (UhB k C t) →+*
        Hadic.completedTensor k (UhB k C t) (UhB k C t)),
      (∀ (r : k⟦X⟧) (u : UhB k C t), φ (r • u) = evalNegHom r • φ u) ∧
      (∀ i, φ (E k C t i) = -(F k C t i * (K k C t i : UhB k C t))) ∧
      (∀ i, φ (F k C t i) = -((((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) * E k C t i)) ∧
      (∀ i, φ (H k C t i) = -H k C t i) ∧
      (∀ (r : k⟦X⟧) (z : Hadic.completedTensor k (UhB k C t) (UhB k C t)),
        φ₂ (r • z) = evalNegHom r • φ₂ z) ∧
      ∀ a b : UhB k C t, φ₂ (Hadic.tmul k a b) = Hadic.tmul k (φ a) (φ b) := by
  have ha : IsUnit (-1 : k) := isUnit_one.neg
  obtain ⟨ι, hι, hιE, hιF, hιH, -, -⟩ := exists_barHom k C ht
  let φ : UhB k C t →+* UhB k C t := (mirrorLin k C t : UhB k C t →+* UhB k C t).comp ι
  have hφ : ∀ (r : k⟦X⟧) (u : UhB k C t), φ (r • u) = evalNegHom r • φ u := fun r u => by
    change mirrorLin k C t (ι (r • u)) = _ • mirrorLin k C t (ι u)
    rw [hι, map_smul]
  obtain ⟨φ₂, h₂, hT⟩ := Hadic.exists_ringHom_completedTensor_of_semilinear
    (scalarHom (RingHom.id k) (-1)) (ha.map PowerSeries.C).unit (scalarHom_X (RingHom.id k) (-1))
    φ hφ φ hφ
  refine ⟨φ, φ₂, hφ, fun i => ?_, fun i => ?_, fun i => ?_, h₂, hT⟩
  · change mirrorLin k C t (ι (E k C t i)) = _
    rw [hιE, mirrorLin_E]
  · change mirrorLin k C t (ι (F k C t i)) = _
    rw [hιF, mirrorLin_F]
  · change mirrorLin k C t (ι (H k C t i)) = _
    rw [hιH, mirrorLin_H]

end Mirror

end UhB

end QuantumGroup
