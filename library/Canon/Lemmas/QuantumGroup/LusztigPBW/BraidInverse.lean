/-
Lusztig's substitution `T'_{i,-1}` is the inverse of the braid automorphism `T_i` of a quantum
group of finite type.
-/
import Canon.Lemmas.QuantumGroup.PBW.Braid
import Canon.Lemmas.QuantumGroup.LusztigPBW.BraidSubstInv

/-!
# The inverse of the braid automorphism `T_i`

Let `U` be the quantized enveloping algebra of a Cartan datum of finite type at a unit `q` that
is not a root of unity, `T_i = Uq.braid` Lusztig's braid automorphism `T''_{i,1}` and `σ` the
anti-involution that fixes the `E_j`, `F_j` and inverts the `K_μ`.  The composite `T_i σ T_i σ`
rescales the generators (`Uq.exists_braidHom_sigma_braidE`, `Uq.exists_braidHom_sigma_braidF`);
here the scalars are computed: they are `1`.

* `neg_stringCoeff_succ_eq_qInt`, `prod_neg_stringCoeff_succ`: the scalars of the commutators of
  the string of `E_j` under `E_i` with `F_i` are `-c_(t+1) = [t + 1] [r - t]`, and their product
  along the string is `([r]!)²`.
* `Uq.braidHom_sigma_braidE`, `Uq.braidHom_sigma_braidF`: `T_i σ T_i σ` fixes `E_j` and `F_j`.
* `Uq.braid_symm_apply`: `T_i⁻¹ = σ T_i σ`.
* `Uq.lift_braidSubstInv_eq_braid_symm`: the substitution `braidSubstInv` of Lusztig's operator
  `T'_{i,-1}` on the free algebra is carried by the evaluation map to the inverse of `T_i`.
-/

namespace QuantumGroup

section Scalars

variable {k : Type*} [Field k]

/-- The scalar of the commutator of a string element with the lowering element, as a product of
two quotients: a rational identity in `V`, `X = V ^ (t + 1)` and `Y`. -/
theorem neg_stringCoeff_succ_eq {V X Y : k} (hV : V ≠ 0) (hV2 : V ^ 2 ≠ 1) (hX0 : X ≠ 0)
    (hY0 : Y ≠ 0) (t : ℕ) (hX : X = V ^ (t + 1)) :
    -stringCoeff (X * Y / V)⁻¹ (X * Y / V) (V ^ 2) (V ^ 2)⁻¹ (V - V⁻¹)⁻¹ (t + 1) =
      (X - X⁻¹) / (V - V⁻¹) * ((Y - Y⁻¹) / (V - V⁻¹)) := by
  have h1 : (V ^ 2)⁻¹ ≠ 1 := by simpa using hV2
  have hX2 : (V ^ 2) ^ (t + 1) = X ^ 2 := by rw [hX]; ring
  have hX3 : ((V ^ 2)⁻¹) ^ (t + 1) = (X ^ 2)⁻¹ := by rw [inv_pow, hX2]
  rw [stringCoeff, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    geom_sum_eq hV2 (t + 1), geom_sum_eq h1 (t + 1), hX2, hX3]
  have hV21 : V ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hV2
  have hV12 : 1 - V ^ 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hV2)
  have hVV : V - V⁻¹ ≠ 0 := by
    intro h
    apply hV21
    field_simp at h
    linear_combination h
  field_simp
  ring

/-- The scalars of the commutators of the string of `E_j` under `E_i` with `F_i` are products of
two quantum integers: `-c_(t+1) = [t + 1] [r - t]` for `t < r`. -/
theorem neg_stringCoeff_succ_eq_qInt {v : kˣ} (hv : ∀ n : ℕ, n ≠ 0 → v ^ n ≠ 1) {a : ℤ} {r t : ℕ}
    (ha : a = -(r : ℤ)) (ht : t < r) :
    -stringCoeff ((v ^ a : kˣ) : k) ((v ^ (-a) : kˣ) : k) ((v ^ (2 : ℤ) : kˣ) : k)
        ((v ^ (-2 : ℤ) : kˣ) : k) (((v : k) - ((v⁻¹ : kˣ) : k))⁻¹) (t + 1) =
      qInt v ((t + 1 : ℕ) : ℤ) * qInt v ((r - t : ℕ) : ℤ) := by
  have hV : (v : k) ≠ 0 := v.ne_zero
  have hsub := KBinomial.sub_inv_ne_zero hv
  have hV2 : (v : k) ^ 2 ≠ 1 := by
    intro h
    exact hv 2 (by norm_num) (Units.ext (by rw [Units.val_pow_eq_pow_val, h, Units.val_one]))
  have hr : (v : k) ^ (t + 1) * (v : k) ^ (r - t) / (v : k) = (v : k) ^ r := by
    rw [← pow_add, show t + 1 + (r - t) = r + 1 by omega, pow_succ, mul_div_assoc, div_self hV,
      mul_one]
  have e1 : ((v ^ a : kˣ) : k) = ((v : k) ^ (t + 1) * (v : k) ^ (r - t) / (v : k))⁻¹ := by
    rw [hr, ha, Units.val_zpow_eq_zpow_val, zpow_neg, zpow_natCast]
  have e2 : ((v ^ (-a) : kˣ) : k) = (v : k) ^ (t + 1) * (v : k) ^ (r - t) / (v : k) := by
    rw [hr, ha, neg_neg, Units.val_zpow_eq_zpow_val, zpow_natCast]
  have e3 : ((v ^ (2 : ℤ) : kˣ) : k) = (v : k) ^ 2 := by
    rw [Units.val_zpow_eq_zpow_val, zpow_ofNat]
  have e4 : ((v ^ (-2 : ℤ) : kˣ) : k) = ((v : k) ^ 2)⁻¹ := by
    rw [Units.val_zpow_eq_zpow_val, zpow_neg, zpow_ofNat]
  rw [e1, e2, e3, e4, Units.val_inv_eq_inv_val,
    neg_stringCoeff_succ_eq hV hV2 (pow_ne_zero _ hV) (pow_ne_zero _ hV) t rfl,
    qInt_eq_div v hsub, qInt_eq_div v hsub, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]

/-- The product of the scalars of the commutators along a string of length `r` is the square
of the quantum factorial `[r]!`. -/
theorem prod_neg_stringCoeff_succ {v : kˣ} (hv : ∀ n : ℕ, n ≠ 0 → v ^ n ≠ 1) {a : ℤ} {r : ℕ}
    (ha : a = -(r : ℤ)) :
    ∏ u ∈ Finset.range r, -stringCoeff ((v ^ a : kˣ) : k) ((v ^ (-a) : kˣ) : k)
        ((v ^ (2 : ℤ) : kˣ) : k) ((v ^ (-2 : ℤ) : kˣ) : k) (((v : k) - ((v⁻¹ : kˣ) : k))⁻¹)
        (u + 1) = qFactorial v r * qFactorial v r := by
  have h1 : ∏ u ∈ Finset.range r, qInt v ((u + 1 : ℕ) : ℤ) = qFactorial v r := by
    rw [qFactorial]
    exact Finset.prod_congr rfl fun u _ => by push_cast; rfl
  have h2 : ∏ u ∈ Finset.range r, qInt v ((r - u : ℕ) : ℤ) = qFactorial v r := by
    rw [← h1]
    refine Eq.trans (Finset.prod_congr rfl fun u hu => ?_)
      (Finset.prod_range_reflect (fun u => qInt v ((u + 1 : ℕ) : ℤ)) r)
    have := Finset.mem_range.mp hu
    show qInt v ((r - u : ℕ) : ℤ) = qInt v ((r - 1 - u + 1 : ℕ) : ℤ)
    congr 2
    omega
  rw [Finset.prod_congr rfl fun u hu =>
    neg_stringCoeff_succ_eq_qInt hv ha (Finset.mem_range.mp hu), Finset.prod_mul_distrib, h1, h2]

/-- The twists of the string with weight `v ^ a`, `a = -r`, and of the string with the inverse
twists cancel up to sign. -/
theorem prod_twists_mul_prod_neg_twists {v : kˣ} {a : ℤ} {r : ℕ} (ha : a = -(r : ℤ)) :
    (∏ u ∈ Finset.range r, ((v ^ a : kˣ) : k) * ((v ^ (2 : ℤ) : kˣ) : k) ^ r *
        ((v ^ (-2 : ℤ) : kˣ) : k) ^ u) *
      ∏ u ∈ Finset.range r, -(((v ^ a : kˣ) : k) * ((v ^ (2 : ℤ) : kˣ) : k) ^ u) =
      (-1) ^ r := by
  have hx : ((v ^ a : kˣ) : k) * ((v ^ a : kˣ) : k) * ((v ^ (2 : ℤ) : kˣ) : k) ^ r = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← Units.val_mul, ← zpow_natCast,
      ← zpow_mul, ← zpow_add, ← zpow_add, show a + a + 2 * (r : ℤ) = 0 by omega, zpow_zero,
      Units.val_one]
  have hy : ∀ u : ℕ, ((v ^ (-2 : ℤ) : kˣ) : k) ^ u * ((v ^ (2 : ℤ) : kˣ) : k) ^ u = 1 := by
    intro u
    rw [← mul_pow, ← Units.val_mul, ← zpow_add]
    simp
  have hc : ∀ u ∈ Finset.range r, ((v ^ a : kˣ) : k) * ((v ^ (2 : ℤ) : kˣ) : k) ^ r *
      ((v ^ (-2 : ℤ) : kˣ) : k) ^ u * -(((v ^ a : kˣ) : k) * ((v ^ (2 : ℤ) : kˣ) : k) ^ u) =
      (-1 : k) := fun u _ => by
    linear_combination
      (-(((v ^ (-2 : ℤ) : kˣ) : k) ^ u * ((v ^ (2 : ℤ) : kˣ) : k) ^ u)) * hx - hy u
  rw [← Finset.prod_mul_distrib, Finset.prod_congr rfl hc, Finset.prod_const, Finset.card_range]

end Scalars

namespace Uq

open Finsupp Triangular

universe u v

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {q : kˣ}

/-- `T_i σ T_i σ` fixes `E_j`, `j ≠ i`: the scalar of `Uq.exists_braidHom_sigma_braidE` is
`1`. -/
theorem braidHom_sigma_braidE (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    {i j : I} (hij : i ≠ j) :
    braidHom k q hC hq i (sigma k q _ (braidE k q C i j)) = E k q (RootDatum.rootLattice C) j := by
  have hv := pow_d_ne_one (C := C) hq i
  have har : C.cartan i j = -(((-C.cartan i j).toNat : ℕ) : ℤ) := by
    have := C.cartan_nonpos i j hij
    omega
  have hF := KBinomial.qFactorial_ne_zero hv (-C.cartan i j).toNat
  have hstr : ∃ c : k,
      c * (∏ u ∈ Finset.range (-C.cartan i j).toNat,
        -((((q ^ C.d i) ^ C.cartan i j : kˣ) : k) * (((q ^ C.d i) ^ (2 : ℤ) : kˣ) : k) ^ u)) =
        qFactorial (q ^ C.d i) (-C.cartan i j).toNat ∧
      braidHom k q hC hq i (qString (((q ^ C.d i) ^ (-C.cartan i j) : kˣ) : k)
        (((q ^ C.d i) ^ (-2 : ℤ) : kˣ) : k) (E k q (RootDatum.rootLattice C) i)
        (E k q (RootDatum.rootLattice C) j) (-C.cartan i j).toNat) =
      c • stringE k q C i j ((-C.cartan i j).toNat - (-C.cartan i j).toNat) := by
    refine Exists.intro ?c (And.intro ?hval ?heq)
    case heq =>
      rw [stringE, qString, map_twAd, braidHom_E, braidHom_E, braidE, if_pos rfl, braidE,
        if_neg (Ne.symm hij), ← neg_one_smul k (F k q _ i * K k q _ _), twAd_smul_smul,
        length_serreTwists, stringE,
        (isString_E hij).twAd_mul_qString (zpow_cartan_mul_self hij) (le_refl _), smul_smul]
    case hval =>
      have hP := prod_twists_mul_prod_neg_twists (k := k) (v := q ^ C.d i) har
      have hS : ∏ u ∈ Finset.range (-C.cartan i j).toNat,
          -stringCoeff (((q ^ C.d i) ^ C.cartan i j : kˣ) : k)
            (((q ^ C.d i) ^ (-C.cartan i j) : kˣ) : k) (((q ^ C.d i) ^ (2 : ℤ) : kˣ) : k)
            (((q ^ C.d i) ^ (-2 : ℤ) : kˣ) : k)
            ((((q ^ C.d i : kˣ) : k) - (((q ^ C.d i)⁻¹ : kˣ) : k))⁻¹)
            ((-C.cartan i j).toNat - (-C.cartan i j).toNat + u + 1) =
          qFactorial (q ^ C.d i) (-C.cartan i j).toNat *
            qFactorial (q ^ C.d i) (-C.cartan i j).toNat := by
        simp only [Nat.sub_self, zero_add]
        exact prod_neg_stringCoeff_succ hv har
      have hsign : (-1 : k) ^ (-C.cartan i j).toNat * (-1) ^ (-C.cartan i j).toNat = 1 := by
        rw [← mul_pow]
        norm_num
      have key : ∀ A B S F s : k, A * B = s → S = F * F → s * s = 1 → F ≠ 0 →
          s * F⁻¹ * (A * S) * B = F := by
        intro A B S F s h1 h2 h3 h4
        subst h2
        have e : s * F⁻¹ * (A * (F * F)) * B = s * (A * B) * (F⁻¹ * F) * F := by ring
        rw [e, h1, h3, inv_mul_cancel₀ h4, one_mul, one_mul]
      exact key _ _ _ _ _ hP hS hsign hF
  obtain ⟨c, hc, h⟩ := hstr
  rw [braidE, if_neg (Ne.symm hij), map_smul, sigma_stringE hij, map_smul, map_smul, h,
    Nat.sub_self, stringE, qString_zero, smul_smul, smul_smul, mul_assoc, mul_comm _ c, hc,
    inv_mul_cancel₀ hF, one_smul]

/-- `T_i σ T_i σ` fixes `F_j`, `j ≠ i`: the scalar of `Uq.exists_braidHom_sigma_braidF` is
`1`. -/
theorem braidHom_sigma_braidF (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    {i j : I} (hij : i ≠ j) :
    braidHom k q hC hq i (sigma k q _ (braidF k q C i j)) = F k q (RootDatum.rootLattice C) j := by
  have hv := pow_d_ne_one (C := C) hq i
  have har : C.cartan i j = -(((-C.cartan i j).toNat : ℕ) : ℤ) := by
    have := C.cartan_nonpos i j hij
    omega
  have hF := KBinomial.qFactorial_ne_zero hv (-C.cartan i j).toNat
  have hstr : ∃ c : k,
      c * ((-((q ^ C.d i : kˣ) : k)) ^ (-C.cartan i j).toNat *
        ∏ u ∈ Finset.range (-C.cartan i j).toNat,
          -((((q ^ C.d i) ^ C.cartan i j : kˣ) : k) * (((q ^ C.d i) ^ (2 : ℤ) : kˣ) : k) ^ u)) =
        qFactorial (q ^ C.d i) (-C.cartan i j).toNat ∧
      braidHom k q hC hq i (qString (((q ^ C.d i) ^ (-C.cartan i j) : kˣ) : k)
        (((q ^ C.d i) ^ (-2 : ℤ) : kˣ) : k) (F k q (RootDatum.rootLattice C) i)
        (F k q (RootDatum.rootLattice C) j) (-C.cartan i j).toNat) =
      c • stringF k q C i j ((-C.cartan i j).toNat - (-C.cartan i j).toNat) := by
    refine Exists.intro ?c (And.intro ?hval ?heq)
    case heq =>
      rw [stringF, qString, map_twAd, braidHom_F, braidHom_F, braidF, if_pos rfl, braidF,
        if_neg (Ne.symm hij), (isString_E hij).K'_x, ← neg_smul, twAd_smul_smul,
        length_serreTwists, stringF,
        (isString_F hij).twAd_mul_qString (zpow_cartan_mul_self hij) (le_refl _), smul_smul]
    case hval =>
      have hP := prod_twists_mul_prod_neg_twists (k := k) (v := q ^ C.d i) har
      have hS : ∏ u ∈ Finset.range (-C.cartan i j).toNat,
          -stringCoeff (((q ^ C.d i) ^ C.cartan i j : kˣ) : k)
            (((q ^ C.d i) ^ (-C.cartan i j) : kˣ) : k) (((q ^ C.d i) ^ (2 : ℤ) : kˣ) : k)
            (((q ^ C.d i) ^ (-2 : ℤ) : kˣ) : k)
            ((((q ^ C.d i : kˣ) : k) - (((q ^ C.d i)⁻¹ : kˣ) : k))⁻¹)
            ((-C.cartan i j).toNat - (-C.cartan i j).toNat + u + 1) =
          qFactorial (q ^ C.d i) (-C.cartan i j).toNat *
            qFactorial (q ^ C.d i) (-C.cartan i j).toNat := by
        simp only [Nat.sub_self, zero_add]
        exact prod_neg_stringCoeff_succ hv har
      have hsign : (-(((q ^ C.d i) ^ (-2 : ℤ) : kˣ) : k)) ^ (-C.cartan i j).toNat *
          (-((q ^ C.d i : kˣ) : k)) ^ (-C.cartan i j).toNat *
          (-((q ^ C.d i : kˣ) : k)) ^ (-C.cartan i j).toNat * (-1) ^ (-C.cartan i j).toNat = 1 := by
        have h1 : (((q ^ C.d i) ^ (-2 : ℤ) : kˣ) : k) * ((q ^ C.d i : kˣ) : k) *
            ((q ^ C.d i : kˣ) : k) = 1 := by
          rw [← Units.val_mul, ← Units.val_mul, mul_assoc, ← pow_two, ← zpow_natCast (q ^ C.d i) 2,
            ← zpow_add]
          simp
        rw [← mul_pow, ← mul_pow, ← mul_pow,
          show -(((q ^ C.d i) ^ (-2 : ℤ) : kˣ) : k) * -((q ^ C.d i : kˣ) : k) *
            -((q ^ C.d i : kˣ) : k) * -1 = (((q ^ C.d i) ^ (-2 : ℤ) : kˣ) : k) *
              ((q ^ C.d i : kˣ) : k) * ((q ^ C.d i : kˣ) : k) by ring, h1, one_pow]
      have key : ∀ A B S F s s1 s2 : k, A * B = s → S = F * F → s1 * s2 * s2 * s = 1 → F ≠ 0 →
          s1 * (s2 * F⁻¹) * (A * S) * (s2 * B) = F := by
        intro A B S F s s1 s2 h1 h2 h3 h4
        subst h2
        have e : s1 * (s2 * F⁻¹) * (A * (F * F)) * (s2 * B) =
            s1 * s2 * s2 * (A * B) * (F⁻¹ * F) * F := by ring
        rw [e, h1, h3, inv_mul_cancel₀ h4, one_mul, one_mul]
      exact key _ _ _ _ _ _ _ hP hS hsign hF
  obtain ⟨c, hc, h⟩ := hstr
  have key2 : ∀ s F P c : k, c * (s * P) = F → F ≠ 0 → s * F⁻¹ * P * c = 1 := by
    intro s F P c h1 h2
    rw [show s * F⁻¹ * P * c = F⁻¹ * (c * (s * P)) by ring, h1, inv_mul_cancel₀ h2]
  rw [braidF, if_neg (Ne.symm hij), map_smul, sigma_stringF hij, map_smul, map_smul, h,
    Nat.sub_self, stringF, qString_zero, smul_smul, smul_smul, key2 _ _ _ _ hc hF, one_smul]

/-- **`T_i ∘ σ T_i σ` is the identity**, for a datum of finite type and `q` not a root of
unity. -/
theorem braidHom_comp_braidHomConj (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (i : I) :
    (braidHom k q hC hq i).comp (braidHomConj k q hC hq i) =
      AlgHom.id k (Uq k q (RootDatum.rootLattice C)) := by
  refine hom_ext (fun j => ?_) (fun j => ?_) (fun μ => ?_)
  · rw [AlgHom.comp_apply, braidHomConj_apply, sigma_E, braidHom_E, AlgHom.id_apply]
    by_cases hj : j = i
    · subst hj
      exact braidHom_sigma_braidE_self hC hq j
    · exact braidHom_sigma_braidE hC hq (Ne.symm hj)
  · rw [AlgHom.comp_apply, braidHomConj_apply, sigma_F, braidHom_F, AlgHom.id_apply]
    by_cases hj : j = i
    · subst hj
      exact braidHom_sigma_braidF_self hC hq j
    · exact braidHom_sigma_braidF hC hq (Ne.symm hj)
  · rw [AlgHom.comp_apply, braidHomConj_apply, sigma_K, braidHom_K, sigma_K, braidHom_K,
      map_neg, C.rootLatticeReflection_rootLatticeReflection, neg_neg, AlgHom.id_apply]

/-- **The inverse of the braid automorphism**: `T_i⁻¹ = σ T_i σ`, for a datum of finite type and
`q` not a root of unity, where `σ` is the anti-involution that fixes the `E_j`, `F_j` and
inverts the `K_μ`. -/
theorem braid_symm_apply (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : I)
    (x : Uq k q (RootDatum.rootLattice C)) :
    (braid k q hC hq i).symm x = sigma k q _ (braid k q hC hq i (sigma k q _ x)) := by
  rw [AlgEquiv.symm_apply_eq, braid_apply, braid_apply]
  exact (DFunLike.congr_fun (braidHom_comp_braidHomConj hC hq i) x).symm

/-- **The substitution `T'_{i,-1}` is the inverse of the braid automorphism.**  In finite type
and for `q` not a root of unity, the substitution `braidSubstInv` on the free algebra is carried,
by the evaluation map that sends the four families of symbols to `E_j`, `F_j`, `K_j`, `K_j⁻¹`,
to the inverse of Lusztig's braid automorphism `T_i = T''_{i,1}`. -/
theorem lift_braidSubstInv_eq_braid_symm (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : I) (x : FreeAlgebra k (I ⊕ I ⊕ I ⊕ I)) :
    FreeAlgebra.lift k (Sum.elim (E k q (RootDatum.rootLattice C))
        (Sum.elim (F k q (RootDatum.rootLattice C))
          (Sum.elim (fun j => K k q (RootDatum.rootLattice C) (single j 1))
            (fun j => K k q (RootDatum.rootLattice C) (single j (-1))))))
        (braidSubstInv k q hq C i x) =
      (braid k q hC hq i).symm
        (FreeAlgebra.lift k (Sum.elim (E k q (RootDatum.rootLattice C))
          (Sum.elim (F k q (RootDatum.rootLattice C))
            (Sum.elim (fun j => K k q (RootDatum.rootLattice C) (single j 1))
              (fun j => K k q (RootDatum.rootLattice C) (single j (-1)))))) x) := by
  rw [lift_braidSubstInv hC hq i x, braid_symm_apply]

end Uq

end QuantumGroup
