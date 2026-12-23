/-
The algebra `U_h(𝔤)` of Drinfeld and Jimbo is the `h`-adic quantum group of a Cartan datum.
-/
import Canon.Lemmas.QuantumGroup.QuantizedEnvelopingUhB

/-!
# `U_h(𝔤)` of Drinfeld and Jimbo is isomorphic to the `h`-adic quantum group

For a Cartan datum `D`, `QuantumGroup.quantizedEnveloping.toUh` compares the algebra of Drinfeld
and Jimbo on the span of the simple coroots (`QuantumGroup.quantizedEnveloping`) with the
`h`-adic quantum group `QuantumGroup.UhB` at `q = e^{-h / 2}`.  This file constructs its inverse:
the elements

* `h_i`, `X_i⁺ e^{-h H_i / 4}` and `c_i⁻¹ X_i⁻ e^{h H_i / 4}`

of the algebra of Drinfeld and Jimbo satisfy the defining relations of the `h`-adic quantum
group, with the invertible scalar `c_i` of `QuantumGroup.quantizedEnveloping.uhScalar`.

## Main statements

* `uhB_relations`, `fromUh`: the relations and the homomorphism from the `h`-adic quantum group.
* `toUh_comp_fromUh`, `fromUh_comp_toUh`: the two homomorphisms are inverse to each other.
* `uhEquiv`: the isomorphism of `ℂ⟦X⟧`-algebras, and `comul_uhEquiv`: it carries the
  comultiplication of Drinfeld and Jimbo to the coproduct of the `h`-adic quantum group.
-/

open PowerSeries

namespace QuantumGroup

namespace quantizedEnveloping

section Skew

variable {k : Type*} [CommRing k] {R : Type*} [Ring R] [Algebra k R]

/-- If `g y = u y g`, `g' x = u x g'` and `g`, `g'` are inverse to each other, then the
commutator of `x g` and `c y g'` is `c u [x, y]`. -/
theorem mul_smul_mul_sub {x y g g' : R} {u : k} (c : k) (hgy : g * y = u • (y * g))
    (hgx : g' * x = u • (x * g')) (h₁ : g * g' = 1) (h₂ : g' * g = 1) :
    x * g * (c • (y * g')) - c • (y * g') * (x * g) = (c * u) • (x * y - y * x) := by
  have e₁ : x * g * (c • (y * g')) = (c * u) • (x * y) := by
    rw [mul_smul_comm, mul_assoc, ← mul_assoc g, hgy, smul_mul_assoc, mul_smul_comm, mul_assoc y,
      h₁, mul_one, smul_smul]
  have e₂ : c • (y * g') * (x * g) = (c * u) • (y * x) := by
    rw [smul_mul_assoc, mul_assoc, ← mul_assoc g', hgx, smul_mul_assoc, mul_smul_comm,
      mul_assoc x, h₂, mul_one, smul_smul]
  rw [e₁, e₂, smul_sub]

/-- If `g y = w y g`, `h x = w x h`, and `g`, `h` commute, as do `x`, `y`, then `x g` and
`c y h` commute. -/
theorem mul_smul_mul_comm {x y g h : R} {w : k} (c : k) (hgy : g * y = w • (y * g))
    (hhx : h * x = w • (x * h)) (hgh : g * h = h * g) (hxy : x * y = y * x) :
    x * g * (c • (y * h)) = c • (y * h) * (x * g) := by
  rw [mul_smul_comm, smul_mul_assoc, mul_assoc, ← mul_assoc g, hgy, smul_mul_assoc,
    mul_smul_comm, mul_assoc y, hgh, mul_assoc y, ← mul_assoc h, hhx, smul_mul_assoc,
    mul_smul_comm, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, hxy]

end Skew

section Inverse

variable {I : Type*} [Fintype I] [DecidableEq I] (D : CartanDatum I)

/-- The image of the coroot generator `H i` of the `h`-adic quantum group in the algebra of
Drinfeld and Jimbo: the element `h_i` of the span of the simple coroots. -/
noncomputable def djH (i : I) : Carrier (corootForm D) (rootVector D) D.cartan :=
  cartan (corootForm D) (rootVector D) D.cartan (Pi.single i 1)

/-- The image `X_i⁺ e^{-h H_i / 4}` of the generator `E_i` of the `h`-adic quantum group in the
algebra of Drinfeld and Jimbo. -/
noncomputable def djE (i : I) : Carrier (corootForm D) (rootVector D) D.cartan :=
  pos (corootForm D) (rootVector D) D.cartan i *
    expCartan (corootForm D) (rootVector D) D.cartan (-(1 / 4)) (rootVector D i)

/-- The image `c_i⁻¹ X_i⁻ e^{h H_i / 4}` of the generator `F_i` of the `h`-adic quantum group in
the algebra of Drinfeld and Jimbo. -/
noncomputable def djF (i : I) : Carrier (corootForm D) (rootVector D) D.cartan :=
  (uhScalar D i)⁻¹ • (neg (corootForm D) (rootVector D) D.cartan i *
    expCartan (corootForm D) (rootVector D) D.cartan (1 / 4) (rootVector D i))

omit [Fintype I] [DecidableEq I] in
/-- The scalar `c_i` has the constant coefficient `d_i`. -/
theorem constantCoeff_uhScalar (i : I) : constantCoeff (uhScalar D i) = (D.d i : ℂ) := by
  have hc : constantCoeff ((X : ℂ⟦X⟧) * C ((D.d i : ℂ) / 2)) = 0 := by simp
  rw [uhScalar, map_mul, map_mul, UhB.constantCoeff_sinhc_subst hc, constantCoeff_C,
    ← coeff_zero_eq_constantCoeff_apply, coeff_expUnit]
  simp

omit [Fintype I] [DecidableEq I] in
/-- The scalar `c_i` is invertible. -/
theorem uhScalar_mul_inv (i : I) : uhScalar D i * (uhScalar D i)⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by rw [constantCoeff_uhScalar]; exact d_ne_zero D i)

omit [Fintype I] [DecidableEq I] in
/-- The inverse of the scalar `c_i` is a left inverse as well. -/
theorem uhScalar_inv_mul (i : I) : (uhScalar D i)⁻¹ * uhScalar D i = 1 := by
  rw [mul_comm, uhScalar_mul_inv]

omit [Fintype I] in
/-- `H_i = d_i h_i` in the span of the simple coroots. -/
theorem rootVector_eq_smul (i : I) : rootVector D i = (D.d i : ℂ) • Pi.single i (1 : ℂ) := by
  rw [rootVector, ← Pi.single_smul, smul_eq_mul, mul_one]

/-- The generator of `H_i` in the algebra of Drinfeld and Jimbo is `d_i` times that of `h_i`. -/
theorem cartan_rootVector (i : I) :
    cartan (corootForm D) (rootVector D) D.cartan (rootVector D i) =
      (C (D.d i : ℂ) : ℂ⟦X⟧) • djH D i := by
  rw [rootVector_eq_smul, cartan_smul, djH]

/-- The form pairs `H_j` with `h_i` to the entry `a_ij` of the Cartan matrix. -/
theorem corootForm_rootVector_single (i j : I) :
    corootForm D (rootVector D j) (Pi.single i 1) = (D.cartan i j : ℂ) := by
  rw [corootForm_rootVector, Finset.sum_eq_single i]
  · rw [Pi.single_eq_same, one_mul]
  · intro l _ hl
    rw [Pi.single_eq_of_ne hl, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- `[h_i, h_j] = 0` for the images. -/
theorem djH_mul_djH (i j : I) : djH D i * djH D j = djH D j * djH D i :=
  cartan_mul_cartan _ _ _ _ _

/-- `[h_i, E_j] = a_ij E_j` for the images. -/
theorem djH_mul_djE_sub (i j : I) :
    djH D i * djE D j - djE D j * djH D i = D.cartan i j • djE D j := by
  have hc := cartan_mul_expCartan (B := corootForm D) (H := rootVector D) (A := D.cartan)
    (Pi.single i 1) (-(1 / 4)) (rootVector D j)
  rw [djH, djE, ← mul_assoc, mul_assoc (pos (corootForm D) (rootVector D) D.cartan j), ← hc,
    ← mul_assoc, ← sub_mul, cartan_mul_pos_sub, corootForm_rootVector_single, smul_mul_assoc,
    ← Int.cast_smul_eq_zsmul ℂ⟦X⟧, map_intCast]

/-- `[h_i, F_j] = -a_ij F_j` for the images. -/
theorem djH_mul_djF_sub (i j : I) :
    djH D i * djF D j - djF D j * djH D i = -(D.cartan i j • djF D j) := by
  have hc := cartan_mul_expCartan (B := corootForm D) (H := rootVector D) (A := D.cartan)
    (Pi.single i 1) (1 / 4) (rootVector D j)
  rw [djH, djF, mul_smul_comm, smul_mul_assoc, ← smul_sub, ← mul_assoc,
    mul_assoc (neg (corootForm D) (rootVector D) D.cartan j), ← hc, ← mul_assoc, ← sub_mul,
    cartan_mul_neg_sub, corootForm_rootVector_single, neg_mul, smul_mul_assoc, smul_neg,
    smul_comm, ← Int.cast_smul_eq_zsmul ℂ⟦X⟧, map_intCast]

/-- `[E_i, F_i] = (K_i - K_i⁻¹) / (q_i - q_i⁻¹)` for the images, as the value at `h_i` of the
quotient series of the `h`-adic quantum group. -/
theorem djE_mul_djF_sub (i : I) :
    djE D i * djF D i - djF D i * djE D i =
      UhB.cartanEval ℂ (djH D i) (UhB.cartanSeries ℂ (D.d i • uhT)) := by
  have hs : (uhScalar D i)⁻¹ * ((expUnit ((D.d i : ℂ) / 2) : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧) *
      (C (D.d i : ℂ) * (UhB.sinhc ℂ).subst (X * C ((D.d i : ℂ) / 2))) = 1 := by
    rw [mul_assoc, ← uhScalar, uhScalar_inv_mul]
  rw [djE, djF, mul_smul_mul_sub (u := ((expUnit ((D.d i : ℂ) / 2) : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧))
      ((uhScalar D i)⁻¹)
      (expCartan_mul_neg _ _ _ (by rw [corootForm_rootVector_self]; ring))
      (expCartan_mul_pos _ _ _ (by rw [corootForm_rootVector_self]; ring))
      (by rw [expCartan_mul_expCartan, neg_add_cancel, expCartan_zero])
      (by rw [expCartan_mul_expCartan, add_neg_cancel, expCartan_zero]),
    pos_mul_neg_sub, cartan_rootVector, sinhEval_smul, smul_smul, hs, one_smul, d_nsmul,
    UhB.cartanSeries_neg]

/-- `E_i` and `F_j` commute for `i ≠ j`, for the images. -/
theorem djE_mul_djF_of_ne {i j : I} (hij : i ≠ j) : djE D i * djF D j = djF D j * djE D i := by
  rw [djE, djF]
  exact mul_smul_mul_comm
    (w := ((expUnit (corootForm D (rootVector D j) (rootVector D i) / 4) : (ℂ⟦X⟧)ˣ) : ℂ⟦X⟧)) _
    (expCartan_mul_neg _ _ _ (by ring))
    (expCartan_mul_pos _ _ _ (by rw [(corootForm_isSymm D).eq]; ring))
    (expCartan_mul_expCartan_comm _ _ _ _) (pos_mul_neg_of_ne _ _ _ hij)

/-- The quantum Serre relations of the `h`-adic quantum group for the images of the `E_i`. -/
theorem qSerre_djE {i j : I} (hij : i ≠ j) :
    qSerre ℂ⟦X⟧ (UhB.q ℂ uhT ^ D.d i) (D.serreExp i j) (djE D i) (djE D j) = 0 := by
  have h0 : qSerre ℂ⟦X⟧ (expUnit ((D.d i : ℂ) / 2)) (D.serreExp i j)
      (pos (corootForm D) (rootVector D) D.cartan i)
      (pos (corootForm D) (rootVector D) D.cartan j) = 0 := by
    have h := qSerre_pos (corootForm D) (rootVector D) D.cartan hij
    rw [corootForm_rootVector_self] at h
    rw [show (D.d i : ℂ) / 2 = 2 * (D.d i : ℂ) / 4 by ring]
    exact h
  rw [q_pow_d, UhB.qSerre_inv, djE, djE]
  exact qSerre_mul_right_eq_zero _ _ (expCartan_mul_pos _ _ _ rfl) (expCartan_mul_pos _ _ _ rfl)
    (expCartan_mul_pos _ _ _ (by rw [(corootForm_isSymm D).eq]))
    (expCartan_mul_expCartan_comm _ _ _ _) h0

/-- The quantum Serre relations of the `h`-adic quantum group for the images of the `F_i`. -/
theorem qSerre_djF {i j : I} (hij : i ≠ j) :
    qSerre ℂ⟦X⟧ (UhB.q ℂ uhT ^ D.d i) (D.serreExp i j) (djF D i) (djF D j) = 0 := by
  have h0 : qSerre ℂ⟦X⟧ (expUnit ((D.d i : ℂ) / 2)) (D.serreExp i j)
      (neg (corootForm D) (rootVector D) D.cartan i)
      (neg (corootForm D) (rootVector D) D.cartan j) = 0 := by
    have h := qSerre_neg (corootForm D) (rootVector D) D.cartan hij
    rw [corootForm_rootVector_self] at h
    rw [show (D.d i : ℂ) / 2 = 2 * (D.d i : ℂ) / 4 by ring]
    exact h
  rw [q_pow_d, UhB.qSerre_inv, djF, djF, qSerre_smul_smul,
    qSerre_mul_right_eq_zero _ _ (expCartan_mul_neg _ _ _ rfl) (expCartan_mul_neg _ _ _ rfl)
      (expCartan_mul_neg _ _ _ (by rw [(corootForm_isSymm D).eq]))
      (expCartan_mul_expCartan_comm _ _ _ _) h0, smul_zero]

/-- The elements `X_i⁺ e^{-h H_i / 4}`, `c_i⁻¹ X_i⁻ e^{h H_i / 4}` and `h_i` of the algebra of
Drinfeld and Jimbo satisfy the defining relations of the `h`-adic quantum group at
`q = e^{-h / 2}`. -/
theorem uhB_relations :
    ∀ r ∈ UhB.relators ℂ uhT D, UhB.preEval ℂ (djE D) (djF D) (djH D) r = 0 :=
  UhB.preEval_eq_zero_of_relations _ _ _ (djH_mul_djH D) (djH_mul_djE_sub D)
    (djH_mul_djF_sub D) (djE_mul_djF_sub D) (fun _ _ hij => djE_mul_djF_of_ne D hij)
    (fun _ _ hij => qSerre_djE D hij) (fun _ _ hij => qSerre_djF D hij)

/-- The homomorphism from the `h`-adic quantum group at `q = e^{-h / 2}` to the algebra
`U_h(𝔤)` of Drinfeld and Jimbo for the span of the simple coroots: it sends `E_i` to
`X_i⁺ e^{-h H_i / 4}`, `F_i` to `c_i⁻¹ X_i⁻ e^{h H_i / 4}` and `H i` to `h_i`. -/
noncomputable def fromUh :
    UhB ℂ D uhT →ₐ[ℂ⟦X⟧] Carrier (corootForm D) (rootVector D) D.cartan :=
  UhB.lift ℂ D uhT (djE D) (djF D) (djH D) (uhB_relations D)

/-- The homomorphism `fromUh` sends the generator `UhB.E i` to `djE D i`. -/
@[simp]
theorem fromUh_E (i : I) : fromUh D (UhB.E ℂ D uhT i) = djE D i :=
  UhB.lift_E _ _ _ _ i

/-- The homomorphism `fromUh` sends the generator `UhB.F i` to `djF D i`. -/
@[simp]
theorem fromUh_F (i : I) : fromUh D (UhB.F ℂ D uhT i) = djF D i :=
  UhB.lift_F _ _ _ _ i

/-- The homomorphism `fromUh` sends the generator `UhB.H i` to `djH D i`. -/
@[simp]
theorem fromUh_H (i : I) : fromUh D (UhB.H ℂ D uhT i) = djH D i :=
  UhB.lift_H _ _ _ _ i

/-- The generator of `0` in the algebra of Drinfeld and Jimbo is `0`. -/
theorem cartan_zero : cartan (corootForm D) (rootVector D) D.cartan 0 = 0 := by
  have h := cartan_smul (corootForm D) (rootVector D) D.cartan 0 0
  rwa [zero_smul, map_zero, zero_smul] at h

/-- The generators of the algebra of Drinfeld and Jimbo are additive over finite sums. -/
theorem cartan_sum {ι : Type*} (s : Finset ι) (a : ι → I → ℂ) :
    cartan (corootForm D) (rootVector D) D.cartan (∑ l ∈ s, a l) =
      ∑ l ∈ s, cartan (corootForm D) (rootVector D) D.cartan (a l) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, cartan_zero]
  | insert l s hl ih => rw [Finset.sum_insert hl, Finset.sum_insert hl, cartan_add, ih]

/-- The homomorphism from the `h`-adic quantum group sends `∑ a_i H i` to the generator of
`a = ∑ a_i h_i`. -/
theorem fromUh_uhCartan (a : I → ℂ) :
    fromUh D (uhCartan D a) = cartan (corootForm D) (rootVector D) D.cartan a := by
  have ha : a = ∑ i, a i • Pi.single i (1 : ℂ) := by
    conv_lhs => rw [← Finset.univ_sum_single a]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  conv_rhs => rw [ha]
  rw [cartan_sum, uhCartan, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, fromUh_H, cartan_smul, djH]

/-- The composite of the two comparison homomorphisms is the identity of the `h`-adic quantum
group. -/
theorem toUh_comp_fromUh : (toUh D).comp (fromUh D) = AlgHom.id ℂ⟦X⟧ (UhB ℂ D uhT) := by
  refine UhB.hom_ext (fun i => ?_) (fun i => ?_) fun i => ?_
  · rw [AlgHom.comp_apply, fromUh_E, djE, map_mul, toUh_pos, toUh_expCartan, uhPos, mul_assoc,
      expEval_mul_neg, mul_one, AlgHom.id_apply]
  · rw [AlgHom.comp_apply, fromUh_F, djF, map_smul, map_mul, toUh_neg, toUh_expCartan, uhNeg,
      smul_mul_assoc, smul_smul, uhScalar_inv_mul, one_smul, mul_assoc, expEval_neg_mul, mul_one,
      AlgHom.id_apply]
  · rw [AlgHom.comp_apply, fromUh_H, djH, toUh_cartan, uhCartan, Finset.sum_eq_single i,
      Pi.single_eq_same, map_one, one_smul, AlgHom.id_apply]
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj, map_zero, zero_smul]
    · intro h
      exact absurd (Finset.mem_univ i) h

/-- The composite of the two comparison homomorphisms is the identity of the algebra of
Drinfeld and Jimbo. -/
theorem fromUh_comp_toUh : (fromUh D).comp (toUh D) =
    AlgHom.id ℂ⟦X⟧ (Carrier (corootForm D) (rootVector D) D.cartan) := by
  refine hom_ext (fun a => ?_) (fun i => ?_) fun i => ?_
  · rw [AlgHom.comp_apply, toUh_cartan, fromUh_uhCartan, AlgHom.id_apply]
  · rw [AlgHom.comp_apply, toUh_pos, uhPos, map_mul, fromUh_E, map_expEval, fromUh_uhCartan,
      ← expCartan_eq_expEval, djE, mul_assoc, expCartan_mul_expCartan, neg_add_cancel,
      expCartan_zero, mul_one, AlgHom.id_apply]
  · rw [AlgHom.comp_apply, toUh_neg, uhNeg, map_smul, map_mul, fromUh_F, map_expEval,
      fromUh_uhCartan, ← expCartan_eq_expEval, djF, smul_mul_assoc, smul_smul, uhScalar_mul_inv,
      one_smul, mul_assoc, expCartan_mul_expCartan, add_neg_cancel, expCartan_zero, mul_one,
      AlgHom.id_apply]

/-- The algebra `U_h(𝔤)` of Drinfeld and Jimbo for the span of the simple coroots of a Cartan
datum is isomorphic to the `h`-adic quantum group of the datum at `q = e^{-h / 2}`. -/
noncomputable def uhEquiv :
    Carrier (corootForm D) (rootVector D) D.cartan ≃ₐ[ℂ⟦X⟧] UhB ℂ D uhT :=
  AlgEquiv.ofAlgHom (toUh D) (fromUh D) (toUh_comp_fromUh D) (fromUh_comp_toUh D)

/-- As a map, the isomorphism `uhEquiv` is `toUh`. -/
@[simp]
theorem uhEquiv_apply (x : Carrier (corootForm D) (rootVector D) D.cartan) :
    uhEquiv D x = toUh D x :=
  rfl

/-- As a map, the inverse of the isomorphism `uhEquiv` is `fromUh`. -/
@[simp]
theorem uhEquiv_symm_apply (y : UhB ℂ D uhT) : (uhEquiv D).symm y = fromUh D y :=
  rfl

/-- The comparison homomorphism is bijective. -/
theorem toUh_bijective : Function.Bijective (toUh D) :=
  (uhEquiv D).bijective

/-- The isomorphism carries the comultiplication of Drinfeld and Jimbo to the coproduct of the
`h`-adic quantum group. -/
theorem comul_uhEquiv (x : Carrier (corootForm D) (rootVector D) D.cartan) :
    UhB.comul ℂ D uhT (uhEquiv D x) =
      Hadic.completedTensorMap ℂ (uhEquiv D : _ →ₐ[ℂ⟦X⟧] UhB ℂ D uhT) (uhEquiv D : _ →ₐ[ℂ⟦X⟧] _)
        (comul (corootForm D) (rootVector D) D.cartan (corootForm_isSymm D)
          (cartan_mul_corootForm D) x) :=
  comul_toUh D x

end Inverse

end quantizedEnveloping

end QuantumGroup
