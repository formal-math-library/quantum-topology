import Canon.Lemmas.Soergel.Monoidal
import Canon.Lemmas.Soergel.Trace

/-!
# The two Koszul sign conventions for the tensor product of complexes

The differential of the tensor product of two complexes of graded bimodules puts the Koszul sign
on the second summand, `d (m ⊗ m') = d m ⊗ m' + (-1)^b m ⊗ d m'` for `m` of homological degree
`b`. This file constructs the automorphism `m ⊗ m' ↦ (-1)^(b b') m ⊗ m'` of the tensor product
over the polynomial ring (`Soergel.BimoduleComplex.tensorKoszulTwist`, from the projections onto
the parts of even and of odd homological degree) and shows that it carries the differential of
the other convention, `m ⊗ m' ↦ (-1)^b' d m ⊗ m' + m ⊗ d m'`, to this one.
-/

noncomputable section

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

theorem evenPart_of_even (M : BimoduleComplex k n) {a b : ℤ} {m : M.carrier}
    (hm : m ∈ M.piece a b) (hb : Even b) : M.evenPart m = m := by
  rw [M.evenPart_of_mem hm, if_pos hb, one_smul]

theorem evenPart_of_odd (M : BimoduleComplex k n) {a b : ℤ} {m : M.carrier}
    (hm : m ∈ M.piece a b) (hb : ¬ Even b) : M.evenPart m = 0 := by
  rw [M.evenPart_of_mem hm, if_neg hb, zero_smul]

theorem oddPart_of_even (M : BimoduleComplex k n) {a b : ℤ} {m : M.carrier}
    (hm : m ∈ M.piece a b) (hb : Even b) : M.oddPart m = 0 := by
  rw [M.oddPart_of_mem hm, if_pos hb, zero_smul]

theorem oddPart_of_odd (M : BimoduleComplex k n) {a b : ℤ} {m : M.carrier}
    (hm : m ∈ M.piece a b) (hb : ¬ Even b) : M.oddPart m = m := by
  rw [M.oddPart_of_mem hm, if_neg hb, one_smul]

/-- The projection onto the part of even homological degree is a bimodule map of bidegree
`(0, 0)`. -/
theorem isBimodHom_evenPart (M : BimoduleComplex k n) : IsBimodHom M M 0 0 M.evenPart where
  xl i m := by
    have key : M.evenPart ∘ₗ M.xl i = M.xl i ∘ₗ M.evenPart := by
      refine Internal.ext_of_isInternal (fun p : ℤ × ℤ => M.piece p.1 p.2) M.isInternal ?_
      rintro ⟨a, b⟩ v hv
      simp only [LinearMap.coe_comp, Function.comp_apply]
      by_cases hb : Even b
      · rw [M.evenPart_of_even (M.xl_mem i a b v hv) hb, M.evenPart_of_even hv hb]
      · rw [M.evenPart_of_odd (M.xl_mem i a b v hv) hb, M.evenPart_of_odd hv hb, map_zero]
    exact LinearMap.congr_fun key m
  xr i m := by
    have key : M.evenPart ∘ₗ M.xr i = M.xr i ∘ₗ M.evenPart := by
      refine Internal.ext_of_isInternal (fun p : ℤ × ℤ => M.piece p.1 p.2) M.isInternal ?_
      rintro ⟨a, b⟩ v hv
      simp only [LinearMap.coe_comp, Function.comp_apply]
      by_cases hb : Even b
      · rw [M.evenPart_of_even (M.xr_mem i a b v hv) hb, M.evenPart_of_even hv hb]
      · rw [M.evenPart_of_odd (M.xr_mem i a b v hv) hb, M.evenPart_of_odd hv hb, map_zero]
    exact LinearMap.congr_fun key m
  mem p q m hm := by
    rw [add_zero, add_zero]
    by_cases hq : Even q
    · rwa [M.evenPart_of_even hm hq]
    · rw [M.evenPart_of_odd hm hq]
      exact zero_mem _

/-- The projection onto the part of odd homological degree is a bimodule map of bidegree
`(0, 0)`. -/
theorem isBimodHom_oddPart (M : BimoduleComplex k n) : IsBimodHom M M 0 0 M.oddPart where
  xl i m := by
    have key : M.oddPart ∘ₗ M.xl i = M.xl i ∘ₗ M.oddPart := by
      refine Internal.ext_of_isInternal (fun p : ℤ × ℤ => M.piece p.1 p.2) M.isInternal ?_
      rintro ⟨a, b⟩ v hv
      simp only [LinearMap.coe_comp, Function.comp_apply]
      by_cases hb : Even b
      · rw [M.oddPart_of_even (M.xl_mem i a b v hv) hb, M.oddPart_of_even hv hb, map_zero]
      · rw [M.oddPart_of_odd (M.xl_mem i a b v hv) hb, M.oddPart_of_odd hv hb]
    exact LinearMap.congr_fun key m
  xr i m := by
    have key : M.oddPart ∘ₗ M.xr i = M.xr i ∘ₗ M.oddPart := by
      refine Internal.ext_of_isInternal (fun p : ℤ × ℤ => M.piece p.1 p.2) M.isInternal ?_
      rintro ⟨a, b⟩ v hv
      simp only [LinearMap.coe_comp, Function.comp_apply]
      by_cases hb : Even b
      · rw [M.oddPart_of_even (M.xr_mem i a b v hv) hb, M.oddPart_of_even hv hb, map_zero]
      · rw [M.oddPart_of_odd (M.xr_mem i a b v hv) hb, M.oddPart_of_odd hv hb]
    exact LinearMap.congr_fun key m
  mem p q m hm := by
    rw [add_zero, add_zero]
    by_cases hq : Even q
    · rw [M.oddPart_of_even hm hq]
      exact zero_mem _
    · rwa [M.oddPart_of_odd hm hq]

theorem sign_of_even (M : BimoduleComplex k n) {a b : ℤ} {m : M.carrier}
    (hm : m ∈ M.piece a b) (hb : Even b) : M.sign m = m := by
  rw [M.sign_of_mem hm, Int.negOnePow_even b hb, Units.val_one, Int.cast_one, one_smul]

theorem sign_of_odd (M : BimoduleComplex k n) {a b : ℤ} {m : M.carrier}
    (hm : m ∈ M.piece a b) (hb : ¬ Even b) : M.sign m = -m := by
  rw [M.sign_of_mem hm, Int.negOnePow_odd b (Int.not_even_iff_odd.mp hb), Units.val_neg,
    Units.val_one, Int.cast_neg, Int.cast_one, neg_one_smul]

/-- The automorphism `m ⊗ m' ↦ (-1)^(b b') m ⊗ m'` of the tensor product of two complexes of
graded bimodules over the polynomial ring, for `m` and `m'` of homological degrees `b` and `b'`:
the identity on `m ⊗ m'` for `m` of even homological degree, and the sign operator on the second
factor for `m` of odd homological degree. -/
def tensorKoszulTwist (M N : BimoduleComplex k n) :
    (M.tensor N).carrier →ₗ[k] (M.tensor N).carrier :=
  tensorMap M.evenPart LinearMap.id (isBimodHom_evenPart M).xr (fun _ _ => rfl) +
    tensorMap M.oddPart N.sign (isBimodHom_oddPart M).xr (IsBimodHom.sign N).xl

theorem tensorKoszulTwist_tmul_of_even (M N : BimoduleComplex k n) {a b : ℤ} {m : M.carrier}
    (hm : m ∈ M.piece a b) (hb : Even b) (m' : N.carrier) :
    tensorKoszulTwist M N (tmul M N m m') = tmul M N m m' := by
  rw [tensorKoszulTwist, LinearMap.add_apply, tensorMap_tmul, tensorMap_tmul,
    M.evenPart_of_even hm hb, M.oddPart_of_even hm hb, LinearMap.id_apply, zero_tmul, add_zero]

theorem tensorKoszulTwist_tmul_of_odd (M N : BimoduleComplex k n) {a b : ℤ} {m : M.carrier}
    (hm : m ∈ M.piece a b) (hb : ¬ Even b) (m' : N.carrier) :
    tensorKoszulTwist M N (tmul M N m m') = tmul M N m (N.sign m') := by
  rw [tensorKoszulTwist, LinearMap.add_apply, tensorMap_tmul, tensorMap_tmul,
    M.evenPart_of_odd hm hb, M.oddPart_of_odd hm hb, zero_tmul, zero_add]

/-- On the pure tensor of elements of homological degrees `b` and `b'` the Koszul twist is the
sign `(-1)^(b b')`. -/
theorem tensorKoszulTwist_tmul_of_mem (M N : BimoduleComplex k n) {a b a' b' : ℤ}
    {m : M.carrier} {m' : N.carrier} (hm : m ∈ M.piece a b) (hm' : m' ∈ N.piece a' b') :
    tensorKoszulTwist M N (tmul M N m m') =
      (((b * b').negOnePow : ℤ) : k) • tmul M N m m' := by
  by_cases hb : Even b
  · rw [tensorKoszulTwist_tmul_of_even M N hm hb, Int.negOnePow_even _ (hb.mul_right b'),
      Units.val_one, Int.cast_one, one_smul]
  · rw [tensorKoszulTwist_tmul_of_odd M N hm hb, N.sign_of_mem hm', tmul_smul]
    congr 3
    obtain ⟨c, rfl⟩ := Int.not_even_iff_odd.mp hb
    rw [show (2 * c + 1) * b' = 2 * (c * b') + b' by ring, Int.negOnePow_add,
      Int.negOnePow_even _ (even_two_mul _), one_mul]

/-- Two linear maps out of a tensor product that agree on the pure tensors whose first factor is
homogeneous are equal. -/
theorem tensor_ext_of_mem (M N : BimoduleComplex k n) {V : Type*} [AddCommGroup V] [Module k V]
    {f g : (M.tensor N).carrier →ₗ[k] V}
    (h : ∀ (a b : ℤ) (m : M.carrier) (m' : N.carrier), m ∈ M.piece a b →
      f (tmul M N m m') = g (tmul M N m m')) : f = g := by
  refine tensor_ext M N fun m m' => ?_
  have key : f ∘ₗ (tmulₗ M N).flip m' = g ∘ₗ (tmulₗ M N).flip m' := by
    refine Internal.ext_of_isInternal (fun p : ℤ × ℤ => M.piece p.1 p.2) M.isInternal ?_
    rintro ⟨a, b⟩ v hv
    exact h a b v m' hv
  exact LinearMap.congr_fun key m

/-- The Koszul twist is an involution. -/
theorem tensorKoszulTwist_tensorKoszulTwist (M N : BimoduleComplex k n)
    (t : (M.tensor N).carrier) : tensorKoszulTwist M N (tensorKoszulTwist M N t) = t := by
  have key : tensorKoszulTwist M N ∘ₗ tensorKoszulTwist M N = LinearMap.id := by
    refine tensor_ext_of_mem M N fun a b m m' hm => ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_apply]
    by_cases hb : Even b
    · rw [tensorKoszulTwist_tmul_of_even M N hm hb, tensorKoszulTwist_tmul_of_even M N hm hb]
    · rw [tensorKoszulTwist_tmul_of_odd M N hm hb, tensorKoszulTwist_tmul_of_odd M N hm hb,
        N.sign_sign_apply]
  exact LinearMap.congr_fun key t

/-- The Koszul twist is a bimodule map of bidegree `(0, 0)`. -/
theorem isBimodHom_tensorKoszulTwist (M N : BimoduleComplex k n) :
    IsBimodHom (M.tensor N) (M.tensor N) 0 0 (tensorKoszulTwist M N) :=
  (((isBimodHom_evenPart M).tensorMap (IsBimodHom.id N)).congr_deg (add_zero 0)
      (add_zero 0)).add
    (((isBimodHom_oddPart M).tensorMap (IsBimodHom.sign N)).congr_deg (add_zero 0) (add_zero 0))

/-- The Koszul twist carries the differential of the other sign convention,
`m ⊗ m' ↦ d m ⊗ σ m' + m ⊗ d m'` with `σ` the sign operator, to the differential of the tensor
product. -/
theorem tensor_d_tensorKoszulTwist_tmul (M N : BimoduleComplex k n) (m : M.carrier)
    (m' : N.carrier) :
    (M.tensor N).d (tensorKoszulTwist M N (tmul M N m m')) =
      tensorKoszulTwist M N (tmul M N (M.d m) (N.sign m') + tmul M N m (N.d m')) := by
  have key : (M.tensor N).d ∘ₗ tensorKoszulTwist M N ∘ₗ (tmulₗ M N).flip m' =
      tensorKoszulTwist M N ∘ₗ
        ((tmulₗ M N).flip (N.sign m') ∘ₗ M.d + (tmulₗ M N).flip (N.d m')) := by
    refine Internal.ext_of_isInternal (fun p : ℤ × ℤ => M.piece p.1 p.2) M.isInternal ?_
    rintro ⟨a, b⟩ v hv
    change (M.tensor N).d (tensorKoszulTwist M N (tmul M N v m')) =
      tensorKoszulTwist M N (tmul M N (M.d v) (N.sign m') + tmul M N v (N.d m'))
    have hd : M.d v ∈ M.piece a (b + 1) := M.d_mem a b v hv
    by_cases hb : Even b
    · have hb1 : ¬ Even (b + 1) := fun h => (Int.even_add_one.mp h) hb
      rw [tensorKoszulTwist_tmul_of_even M N hv hb, tensor_d_tmul, M.sign_of_even hv hb,
        map_add, tensorKoszulTwist_tmul_of_odd M N hd hb1,
        tensorKoszulTwist_tmul_of_even M N hv hb, N.sign_sign_apply]
    · have hb1 : Even (b + 1) := Int.even_add_one.mpr hb
      have hs : N.d (N.sign m') = -N.sign (N.d m') := by
        rw [N.sign_d_apply, neg_neg]
      rw [tensorKoszulTwist_tmul_of_odd M N hv hb, tensor_d_tmul, M.sign_of_odd hv hb, hs,
        neg_tmul, tmul_neg, neg_neg, map_add, tensorKoszulTwist_tmul_of_even M N hd hb1,
        tensorKoszulTwist_tmul_of_odd M N hv hb]
  exact LinearMap.congr_fun key m

/-- The Koszul twist as a linear automorphism of the tensor product. -/
def tensorKoszulTwistEquiv (M N : BimoduleComplex k n) :
    (M.tensor N).carrier ≃ₗ[k] (M.tensor N).carrier :=
  LinearEquiv.ofInvolutive (tensorKoszulTwist M N) (tensorKoszulTwist_tensorKoszulTwist M N)

end BimoduleComplex

end Soergel
