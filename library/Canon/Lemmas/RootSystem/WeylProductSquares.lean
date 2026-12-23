/-
The sum of the squares of Weyl's product over the weights of the alcove.
-/
import Canon.Lemmas.RootSystem.SinWeylProduct
import Canon.Lemmas.RootSystem.AlcoveFree
import Canon.Lemmas.RootSystem.CartanDet
import Canon.Lemmas.RootSystem.Walls.LinkedAlcove
import Canon.Lemmas.Tilting.Linkage.Separation
import Mathlib.Algebra.Group.AddChar
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The sum of the squares of Weyl's product over the alcove

Let `C` be the Cartan datum of a simple Lie algebra, `ℓ` a number divisible by the symmetrizers
with `0` in the Weyl alcove at `ℓ`, and `ζ = exp(πi/ℓ)`.  Weyl's product at `ζ` is a function on
the finite group `G` of the weights modulo the translations `T` of the linkage relation at `ℓ`.
By the denominator identity it is the alternating sum of the characters of `G` of the images of
`2ρ`, and these characters are different, as the Weyl group acts freely on the class of `ρ`.  So
the sum of its squares over `G` is `|W| |G|`.  The classes where it does not vanish are those of
the `w (x + ρ)` with `x` in the alcove, each once, and `|G| = det(a) ∏ i, (ℓ / d i)`.  This is
the unitarity of the first row of the S-matrix of Kac and Peterson.

## Main definitions

* `QuantumGroup.CartanDatum.linkageShiftMap`: the map `u ↦ ∑ i, u i * (ℓ / d i) • α_i`.
* `QuantumGroup.CartanDatum.linkageShifts`: its range, the translations of the linkage
  relation at `ℓ`.

## Main results

* `QuantumGroup.CartanDatum.IsFiniteType.natCard_quotient_linkageShifts`: the number of classes.
* `QuantumGroup.CartanDatum.IsSimple.sum_sq_sinWeylProduct`: the sum over the alcove of the
  squares of `2 ^ N` times the products of sines is `det(a) ∏ i, (ℓ / d i)`.
-/

open scoped BigOperators

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} [Fintype I] (C : CartanDatum I)

/-- The map `u ↦ ∑ i, u i * (ℓ / d i) • α_i` from `I → ℤ` to the weight lattice. -/
noncomputable def linkageShiftMap (ℓ : ℕ) : (I → ℤ) →ₗ[ℤ] (I → ℤ) where
  toFun u := C.toWeight fun i => u i * ((ℓ / C.d i : ℕ) : ℤ)
  map_add' u v := by
    rw [← toWeight_add]
    congr 1
    funext i
    simp [add_mul]
  map_smul' n u := by
    rw [RingHom.id_apply, ← toWeight_smul]
    congr 1
    funext i
    simp [mul_assoc]

/-- The translations of the linkage relation at `ℓ`, for `ℓ` divisible by the symmetrizers. -/
noncomputable def linkageShifts (ℓ : ℕ) : Submodule ℤ (I → ℤ) :=
  LinearMap.range (C.linkageShiftMap ℓ)

variable {C}

/-- The translations are the weights of the `c` with `ℓ ∣ c i * d i` for all `i`. -/
theorem mem_linkageShifts_iff {ℓ : ℕ} (hℓ : ∀ i, C.d i ∣ ℓ) {t : I → ℤ} :
    t ∈ C.linkageShifts ℓ ↔
      ∃ c : I → ℤ, (∀ i, (ℓ : ℤ) ∣ c i * (C.d i : ℤ)) ∧ t = C.toWeight c := by
  have hdiv : ∀ i, ((ℓ / C.d i : ℕ) : ℤ) * (C.d i : ℤ) = ℓ := fun i => by
    exact_mod_cast Nat.div_mul_cancel (hℓ i)
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨_, fun i => ⟨u i, ?_⟩, rfl⟩
    rw [mul_assoc, hdiv, mul_comm]
  · rintro ⟨c, hc, rfl⟩
    choose u hu using hc
    refine ⟨u, ?_⟩
    show C.toWeight (fun i => u i * ((ℓ / C.d i : ℕ) : ℤ)) = C.toWeight c
    congr 1
    funext i
    have hd : (C.d i : ℤ) ≠ 0 := by exact_mod_cast (C.d_pos i).ne'
    refine mul_right_cancel₀ hd ?_
    rw [mul_assoc, hdiv, hu, mul_comm]

/-- The determinant of `linkageShiftMap` is `det(a) ∏ i, (ℓ / d i)`. -/
theorem det_linkageShiftMap [DecidableEq I] (ℓ : ℕ) :
    LinearMap.det (C.linkageShiftMap ℓ) = C.cartan.det * ∏ i, ((ℓ / C.d i : ℕ) : ℤ) := by
  rw [← LinearMap.det_toMatrix', ← Matrix.det_diagonal, ← Matrix.det_mul]
  congr 1
  ext i j
  rw [LinearMap.toMatrix'_apply, Matrix.mul_diagonal]
  show C.toWeight _ i = _
  rw [toWeight_eq_mulVec, Matrix.mulVec, dotProduct,
    Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun b _ hb => by
      simp [Pi.single_eq_of_ne hb]]
  simp

/-- **The number of classes of weights.**  The quotient of the weight lattice by the
translations at `ℓ` has `det(a) ∏ i, (ℓ / d i)` elements. -/
theorem IsFiniteType.natCard_quotient_linkageShifts [DecidableEq I] (hC : C.IsFiniteType)
    {ℓ : ℕ} (hℓ : ∀ i, C.d i ∣ ℓ) (h0 : 0 < ℓ) :
    (Nat.card ((I → ℤ) ⧸ C.linkageShifts ℓ) : ℤ) =
      C.cartan.det * ∏ i, ((ℓ / C.d i : ℕ) : ℤ) := by
  have hinj : Function.Injective (C.linkageShiftMap ℓ) := by
    intro u v h
    have h' := congrFun (hC.toWeight_injective h)
    funext i
    refine mul_right_cancel₀ ?_ (h' i)
    exact_mod_cast (Nat.div_pos (Nat.le_of_dvd h0 (hℓ i)) (C.d_pos i)).ne'
  have h := Submodule.natAbs_det_equiv (C.linkageShifts ℓ)
    (LinearEquiv.ofInjective (C.linkageShiftMap ℓ) hinj)
  replace h : (LinearMap.det (C.linkageShiftMap ℓ)).natAbs =
      Nat.card ((I → ℤ) ⧸ C.linkageShifts ℓ) := by
    refine Eq.trans (congrArg (fun f : (I → ℤ) →ₗ[ℤ] (I → ℤ) => Int.natAbs (LinearMap.det f)) ?_) h
    exact LinearMap.ext fun u => rfl
  rw [← h, det_linkageShiftMap, Int.natAbs_of_nonneg]
  exact mul_nonneg hC.det_cartan_pos.le (Finset.prod_nonneg fun i _ => Int.natCast_nonneg _)

variable {ζ : ℂˣ} {ℓ : ℕ}

omit [Fintype I] in
/-- The powers of `exp(πi/ℓ)` repeat with period `2ℓ`. -/
theorem zpow_eq_one_iff_dvd (hζ : (ζ : ℂ) = Complex.exp (Real.pi * Complex.I / ℓ)) (h0 : 0 < ℓ)
    (n : ℤ) : ζ ^ n = 1 ↔ (2 * (ℓ : ℤ)) ∣ n := by
  have h : IsPrimitiveRoot (ζ : ℂ) (2 * ℓ) := by
    rw [hζ]
    convert Complex.isPrimitiveRoot_exp (2 * ℓ) (by omega) using 2
    push_cast
    field_simp
  have h' : IsPrimitiveRoot ζ (2 * ℓ) := IsPrimitiveRoot.coe_units_iff.1 h
  rw [h'.zpow_eq_one_iff_dvd]
  push_cast
  exact Iff.rfl

omit [Fintype I] in
/-- The square of `exp(πi/ℓ)` has order `ℓ`. -/
theorem orderOf_sq_eq (hζ : (ζ : ℂ) = Complex.exp (Real.pi * Complex.I / ℓ)) (h0 : 0 < ℓ) :
    orderOf (ζ ^ 2) = ℓ := by
  refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one ?_) ?_
  · rw [← pow_mul, ← zpow_natCast, zpow_eq_one_iff_dvd hζ h0]
    exact ⟨1, by push_cast; ring⟩
  · have h := pow_orderOf_eq_one (ζ ^ 2)
    rw [← pow_mul, ← zpow_natCast, zpow_eq_one_iff_dvd hζ h0] at h
    push_cast at h
    exact_mod_cast (mul_dvd_mul_iff_left (two_ne_zero' ℤ)).1 h

/-- A weight is regular at `ℓ` when Weyl's product at `x + ρ` does not vanish. -/
theorem IsFiniteType.isRegularAt_of_qWeylProduct_ne_zero (hC : C.IsFiniteType)
    (hζ : (ζ : ℂ) = Complex.exp (Real.pi * Complex.I / ℓ)) (h0 : 0 < ℓ) {x : I → ℤ}
    (hx : C.qWeylProduct ζ (x + C.rho) ≠ 0) : C.IsRegularAt ℓ x := by
  intro β n hwall hn
  rw [qWeylProduct_ne_zero_iff C ζ hC, orderOf_sq_eq hζ h0] at hx
  refine hx β hwall.1 ((mul_dvd_mul_iff_left (two_ne_zero' ℤ)).1 ?_)
  rw [← corootPairing_mul_rootNorm (C := C) hwall.1.1, hn]
  exact hwall.2

/-- If `w ρ` is congruent to `w' ρ` modulo the translations at `ℓ`, then `w = w'`, and likewise
for any weight `x + ρ` of the alcove, whose class no other weight of the alcove meets. -/
theorem IsSimple.eq_of_apply_sub_apply_mem_linkageShifts (hC : C.IsSimple) (hℓ : ∀ i, C.d i ∣ ℓ)
    {x y : I → ℤ} (hx : x ∈ C.alcove ℓ) (hy : y ∈ C.alcove ℓ)
    {w w' : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)} (hw : w ∈ C.weylGroup) (hw' : w' ∈ C.weylGroup)
    (h : w' (y + C.rho) - w (x + C.rho) ∈ C.linkageShifts ℓ) : w = w' ∧ x = y := by
  obtain ⟨c, hc, he⟩ := (mem_linkageShifts_iff hℓ).1 h
  obtain ⟨c', hc', he'⟩ := C.exists_apply_toWeight_eq_of_dvd (inv_mem hw') hc
  have hcancel : ∀ z, w'⁻¹ (w' z) = z := fun z => w'.symm_apply_apply z
  have hy' : y + C.rho = (w'⁻¹ * w) (x + C.rho) + C.toWeight c' := by
    have h1 := congrArg (⇑w'⁻¹) he
    rw [map_sub, hcancel, he'] at h1
    rw [LinearEquiv.mul_apply, ← h1]
    abel
  obtain ⟨h1, h2⟩ := hC.eq_one_and_toWeight_eq_zero_of_mem_alcove
    (mul_mem (inv_mem hw') hw) hc' hy' hx hy
  refine ⟨(inv_mul_eq_one.1 h1).symm, ?_⟩
  rw [h1, h2, add_zero, LinearEquiv.coe_one, id_eq] at hy'
  exact (add_right_cancel hy').symm

open Classical in
/-- The sum over the classes of the values `ζ ^ (2 (δ, y))` is the number of the classes if the
weight of `δ` is a translation at `ℓ`, and `0` otherwise. -/
theorem IsFiniteType.sum_zpow_form_eq_ite [DecidableEq I] (hC : C.IsFiniteType)
    [Fintype ((I → ℤ) ⧸ C.linkageShifts ℓ)]
    (hζ : (ζ : ℂ) = Complex.exp (Real.pi * Complex.I / ℓ)) (h0 : 0 < ℓ) (hℓ : ∀ i, C.d i ∣ ℓ)
    (δ : I → ℤ) :
    ∑ g : (I → ℤ) ⧸ C.linkageShifts ℓ, ((ζ ^ (2 * C.form δ g.out) : ℂˣ) : ℂ) =
      if C.toWeight δ ∈ C.linkageShifts ℓ then
        (Nat.card ((I → ℤ) ⧸ C.linkageShifts ℓ) : ℂ) else 0 := by
  -- the character
  let e : (I → ℤ) →+ ℤ := AddMonoidHom.mk' (fun y => 2 * C.form δ y) fun y z => by
    rw [form_add_right, mul_add]
  have hT : ∀ t ∈ C.linkageShifts ℓ, ∀ y, ζ ^ (2 * C.form δ (y + t)) = ζ ^ (2 * C.form δ y) := by
    intro t ht y
    obtain ⟨c, hc, rfl⟩ := (mem_linkageShifts_iff hℓ).1 ht
    rw [form_add_right, mul_add, zpow_add,
      (zpow_eq_one_iff_dvd hζ h0 _).2 (mul_dvd_mul_left 2 (C.dvd_form_toWeight hc δ)), mul_one]
  have hout : ∀ y : I → ℤ, ζ ^ (2 * C.form δ (Submodule.Quotient.mk
      (p := C.linkageShifts ℓ) y).out) = ζ ^ (2 * C.form δ y) := by
    intro y
    have h : (Submodule.Quotient.mk (p := C.linkageShifts ℓ) y).out - y ∈ C.linkageShifts ℓ :=
      (Submodule.Quotient.eq _).1 (Quotient.out_eq _)
    rw [← hT _ h y, add_sub_cancel]
  let χ : AddChar ((I → ℤ) ⧸ C.linkageShifts ℓ) ℂ :=
    { toFun := fun g => ((ζ ^ (2 * C.form δ g.out) : ℂˣ) : ℂ)
      map_zero_eq_one' := by
        have h := hout 0
        rw [form_zero_right, mul_zero, zpow_zero] at h
        rw [← Submodule.Quotient.mk_zero, h, Units.val_one]
      map_add_eq_mul' := by
        intro g g'
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ g
        obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ g'
        rw [← Submodule.Quotient.mk_add, hout, hout, hout, ← Units.val_mul, ← zpow_add,
          ← mul_add, ← form_add_right] }
  by_cases hδ : C.toWeight δ ∈ C.linkageShifts ℓ
  · rw [if_pos hδ]
    have h1 : ∀ g : (I → ℤ) ⧸ C.linkageShifts ℓ,
        ((ζ ^ (2 * C.form δ g.out) : ℂˣ) : ℂ) = 1 := by
      intro g
      rw [(zpow_eq_one_iff_dvd hζ h0 _).2, Units.val_one]
      refine mul_dvd_mul_left 2 (Finset.dvd_sum fun i _ => ?_)
      obtain ⟨c, hc, he⟩ := (mem_linkageShifts_iff hℓ).1 hδ
      rw [hC.toWeight_injective he, ← mul_assoc]
      exact (hc i).mul_right _
    rw [Finset.sum_congr rfl fun g _ => h1 g, Finset.sum_const, Finset.card_univ, nsmul_one,
      Nat.card_eq_fintype_card]
  · rw [if_neg hδ]
    refine AddChar.sum_eq_zero_iff_ne_zero.2 (fun hχ : χ = 0 => hδ ?_)
    refine (mem_linkageShifts_iff hℓ).2 ⟨δ, fun i => ?_, rfl⟩
    have h1 : ((ζ ^ (2 * C.form δ (Pi.single i 1)) : ℂˣ) : ℂ) = 1 := by
      rw [← hout]
      exact DFunLike.congr_fun hχ (Submodule.Quotient.mk (p := C.linkageShifts ℓ) (Pi.single i 1))
    rw [Units.val_eq_one, zpow_eq_one_iff_dvd hζ h0, mul_dvd_mul_iff_left (two_ne_zero' ℤ)] at h1
    rwa [form, Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun b _ hb => by
      simp [Pi.single_eq_of_ne hb], Pi.single_eq_same, mul_one] at h1

/-- **The sum of the squares of Weyl's product over all classes** is the order of the Weyl
group times the number of classes. -/
theorem IsSimple.sum_qWeylProduct_mul_conj [DecidableEq I] (hC : C.IsSimple)
    [Fintype ((I → ℤ) ⧸ C.linkageShifts ℓ)]
    (hζ : (ζ : ℂ) = Complex.exp (Real.pi * Complex.I / ℓ)) (h0 : 0 < ℓ) (hℓ : ∀ i, C.d i ∣ ℓ)
    (halc : (0 : I → ℤ) ∈ C.alcove ℓ) :
    ∑ g : (I → ℤ) ⧸ C.linkageShifts ℓ,
        C.qWeylProduct ζ g.out * (starRingEnd ℂ) (C.qWeylProduct ζ g.out) =
      (Nat.card C.weylGroup : ℂ) * Nat.card ((I → ℤ) ⧸ C.linkageShifts ℓ) := by
  classical
  have hfin := hC.1
  have := hfin.finite_weylGroup
  let _ : Fintype C.weylGroup := Fintype.ofFinite _
  -- the images of `2ρ` are `2ρ - 2 ν`
  have hν : ∀ w : C.weylGroup, ∃ ν : I → ℤ,
      ((w⁻¹ : C.weylGroup) : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) C.rho = C.rho - C.toWeight ν := fun w => by
    obtain ⟨μ, -, hμ⟩ := hfin.weylLowers C.rho (fun i => zero_le_one) _ (w⁻¹).2
    exact ⟨μ, hμ⟩
  choose ν hν using hν
  have hpair : ∀ (w : C.weylGroup) (y : I → ℤ),
      C.weight ((w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) y) C.twoRho =
        C.form C.twoRho y - 2 * C.form (ν w) y := by
    intro w y
    have h1 : C.weight ((w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) y) C.twoRho =
        C.form C.twoRho ((w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) y) := by
      rw [CartanDatum.weight_apply, Finsupp.sum_fintype _ _ (fun i => by rw [zero_mul])]
      rfl
    have h2 : C.toWeight (⇑C.twoRho - (2 : ℤ) • ν w) =
        ((w⁻¹ : C.weylGroup) : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) (C.toWeight C.twoRho) := by
      rw [toWeight_sub, toWeight_smul, hfin.toWeight_twoRho, ← ofNat_zsmul, map_smul, hν,
        smul_sub]
    have h3 := hfin.form_apply_of_toWeight_eq (w⁻¹).2 h2 ((w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) y)
    have h4 : ((w⁻¹ : C.weylGroup) : (I → ℤ) ≃ₗ[ℤ] (I → ℤ))
        ((w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) y) = y :=
      (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)).symm_apply_apply y
    rw [h4] at h3
    rw [h1, ← h3, form_sub_left, form_smul_left]
  have hconj : ∀ n : ℤ, (starRingEnd ℂ) ((ζ ^ n : ℂˣ) : ℂ) = ((ζ ^ (-n) : ℂˣ) : ℂ) := by
    intro n
    rw [Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, map_zpow₀, zpow_neg, ← inv_zpow,
      hζ, ← Complex.exp_conj, ← Complex.exp_neg]
    congr 2
    simp [neg_div]
  let ε : C.weylGroup → ℂ := fun w =>
    (((LinearEquiv.det (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) : ℤˣ) : ℤ) : ℂ)
  have hexp : ∀ y : I → ℤ, C.qWeylProduct ζ y * (starRingEnd ℂ) (C.qWeylProduct ζ y) =
      ∑ w : C.weylGroup, ∑ w' : C.weylGroup,
        ε w * ε w' * ((ζ ^ (2 * C.form (ν w' - ν w) y) : ℂˣ) : ℂ) := by
    intro y
    rw [← C.finsum_weylGroup_zpow_weight_twoRho ζ hfin y, finsum_eq_sum_of_fintype, map_sum,
      Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun w' _ => ?_
    rw [map_mul, map_intCast, hconj, hpair, hpair, mul_mul_mul_comm, ← Units.val_mul, ← zpow_add]
    congr 3
    rw [form_sub_left]
    ring
  -- the character of two elements is trivial only if they are equal
  have hkey : ∀ w w' : C.weylGroup,
      C.toWeight (ν w' - ν w) ∈ C.linkageShifts ℓ ↔ w = w' := by
    intro w w'
    refine ⟨fun h => ?_, fun h => by rw [h, sub_self, toWeight_zero]; exact zero_mem _⟩
    have h1 : ((w'⁻¹ : C.weylGroup) : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) (0 + C.rho) -
        ((w⁻¹ : C.weylGroup) : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) (0 + C.rho) ∈ C.linkageShifts ℓ := by
      rw [zero_add, hν, hν]
      have h2 : C.rho - C.toWeight (ν w') - (C.rho - C.toWeight (ν w)) =
          -C.toWeight (ν w' - ν w) := by
        rw [toWeight_sub]
        abel
      rw [h2]
      exact neg_mem h
    exact inv_injective (Subtype.ext (hC.eq_of_apply_sub_apply_mem_linkageShifts hℓ halc halc
      (w⁻¹).2 (w'⁻¹).2 h1).1)
  rw [Finset.sum_congr rfl fun g _ => hexp g.out, Finset.sum_comm]
  have hsq : ∀ w, ε w * ε w = 1 := fun w => by
    rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]
  calc ∑ w : C.weylGroup, ∑ g : (I → ℤ) ⧸ C.linkageShifts ℓ, ∑ w' : C.weylGroup,
        ε w * ε w' * ((ζ ^ (2 * C.form (ν w' - ν w) g.out) : ℂˣ) : ℂ)
      = ∑ _w : C.weylGroup, (Nat.card ((I → ℤ) ⧸ C.linkageShifts ℓ) : ℂ) := by
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum, hfin.sum_zpow_form_eq_ite hζ h0 hℓ, hkey]
        simp [hsq]
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          Nat.card_eq_fintype_card (α := C.weylGroup)]

/-- **The sum of the squares over the alcove.**  For the Cartan datum of a simple Lie algebra, a
number `ℓ` divisible by the symmetrizers with `0` in the alcove at `ℓ`, and `N` the number of
positive roots, the sum over the alcove of the `(2 ^ N ∏ β > 0, sin (π (β, x + ρ) / ℓ)) ^ 2` is
`det(a) ∏ i, (ℓ / d i)`. -/
theorem IsSimple.sum_sq_sinWeylProduct [DecidableEq I] (hC : C.IsSimple)
    (hℓ : ∀ i, C.d i ∣ ℓ) (halc : (0 : I → ℤ) ∈ C.alcove ℓ) {A : Finset (I → ℤ)}
    (hA : ∀ x, x ∈ A ↔ x ∈ C.alcove ℓ) :
    ∑ x ∈ A, (2 ^ hC.1.finite_positiveRoots.toFinset.card *
        C.sinWeylProduct ℓ (x + C.rho)) ^ 2 =
      (C.cartan.det : ℝ) * ∏ i, ((ℓ / C.d i : ℕ) : ℝ) := by
  classical
  have hfin := hC.1
  have h0 : 0 < ℓ := by
    have : Nonempty I := hC.2.1.1
    obtain ⟨i⟩ := this
    obtain ⟨h1, h2⟩ := hC.form_add_rho_mem_Ioo hℓ halc
      (show Pi.single i 1 ∈ C.positiveRoots from ⟨C.single_mem_roots i, fun j => by
        by_cases hj : j = i
        · subst hj
          simp
        · simp [Pi.single_eq_of_ne hj]⟩)
    exact_mod_cast h1.trans h2
  have hne : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h0.ne'
  let ζ : ℂˣ := Units.mk0 (Complex.exp (Real.pi * Complex.I / ℓ)) (Complex.exp_ne_zero _)
  have hζ : (ζ : ℂ) = Complex.exp (Real.pi * Complex.I / ℓ) := rfl
  have := hfin.finite_weylGroup
  let _ : Fintype C.weylGroup := Fintype.ofFinite _
  have hcard := hfin.natCard_quotient_linkageShifts hℓ h0
  have : Finite ((I → ℤ) ⧸ C.linkageShifts ℓ) := by
    refine Nat.finite_of_card_ne_zero fun h => ?_
    rw [h, Nat.cast_zero] at hcard
    refine (mul_pos hfin.det_cartan_pos (Finset.prod_pos fun i _ => ?_)).ne hcard
    exact_mod_cast Nat.div_pos (Nat.le_of_dvd h0 (hℓ i)) (C.d_pos i)
  let _ : Fintype ((I → ℤ) ⧸ C.linkageShifts ℓ) := Fintype.ofFinite _
  let F : (I → ℤ) → ℂ := fun y => C.qWeylProduct ζ y * (starRingEnd ℂ) (C.qWeylProduct ζ y)
  have hshift : ∀ (y : I → ℤ), ∀ t ∈ C.linkageShifts ℓ, F (y + t) = F y := by
    intro y t ht
    obtain ⟨c, hc, rfl⟩ := (mem_linkageShifts_iff hℓ).1 ht
    show C.qWeylProduct ζ _ * _ = _
    rw [C.qWeylProduct_add_toWeight ζ hfin (by rwa [orderOf_sq_eq hζ h0]) y]
  have hout : ∀ y : I → ℤ, F (Submodule.Quotient.mk (p := C.linkageShifts ℓ) y).out = F y := by
    intro y
    have h : (Submodule.Quotient.mk (p := C.linkageShifts ℓ) y).out - y ∈ C.linkageShifts ℓ :=
      (Submodule.Quotient.eq _).1 (Quotient.out_eq _)
    rw [← hshift y _ h, add_sub_cancel]
  have hweyl : ∀ (w : C.weylGroup) (y : I → ℤ),
      F ((w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) y) = F y := by
    intro w y
    show C.qWeylProduct ζ _ * _ = _
    rw [C.qWeylProduct_apply ζ hfin w.2, map_mul, map_intCast, mul_mul_mul_comm, ← Int.cast_mul,
      Int.units_coe_mul_self, Int.cast_one, one_mul]
  have hsin : ∀ x, F (x + C.rho) = (((2 ^ hfin.finite_positiveRoots.toFinset.card *
      C.sinWeylProduct ℓ (x + C.rho)) ^ 2 : ℝ) : ℂ) := by
    intro x
    show C.qWeylProduct ζ _ * _ = _
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, C.qWeylProduct_eq_sinWeylProduct hfin hζ]
    congr 1
    simp [mul_pow, sq_abs]
  -- the classes where Weyl's product does not vanish
  have hclasses : ∑ p ∈ (Finset.univ : Finset C.weylGroup) ×ˢ A, F (p.2 + C.rho) =
      ∑ g : (I → ℤ) ⧸ C.linkageShifts ℓ, F g.out := by
    refine Finset.sum_bij_ne_zero (fun p _ _ => Submodule.Quotient.mk
      (p := C.linkageShifts ℓ) ((p.1 : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) (p.2 + C.rho)))
      (fun _ _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro p hp _ q hq _ h
      rw [Submodule.Quotient.eq] at h
      obtain ⟨h1, h2⟩ := hC.eq_of_apply_sub_apply_mem_linkageShifts hℓ
        ((hA _).1 (Finset.mem_product.1 hq).2) ((hA _).1 (Finset.mem_product.1 hp).2)
        q.1.2 p.1.2 h
      exact Prod.ext (Subtype.ext h1).symm h2.symm
    · intro g _ hg
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ g
      rw [hout] at hg
      have hreg : C.IsRegularAt ℓ (y - C.rho) :=
        hfin.isRegularAt_of_qWeylProduct_ne_zero hζ h0 (by
          rw [sub_add_cancel]
          exact left_ne_zero_of_mul hg)
      obtain ⟨z, hz, w, hw, c, hc, hwc⟩ := IsSimple.exists_mem_alcove_isLinkedAt C hC halc hreg
      rw [sub_add_cancel] at hwc
      obtain ⟨c', hc', hcc'⟩ := C.exists_apply_toWeight_eq_of_dvd (inv_mem hw) hc
      have hmem : C.toWeight c' ∈ C.linkageShifts ℓ := (mem_linkageShifts_iff hℓ).2 ⟨c', hc', rfl⟩
      have he : w⁻¹ (z + C.rho) = y + C.toWeight c' := by
        rw [hwc, map_add, hcc']
        congr 1
        exact w.symm_apply_apply y
      refine ⟨(⟨w⁻¹, inv_mem hw⟩, z), Finset.mem_product.2 ⟨Finset.mem_univ _, (hA z).2 hz⟩,
        ?_, ?_⟩
      · rw [← hweyl ⟨w⁻¹, inv_mem hw⟩]
        show F (w⁻¹ (z + C.rho)) ≠ 0
        rwa [he, hshift _ _ hmem]
      · rw [Submodule.Quotient.eq]
        show w⁻¹ (z + C.rho) - y ∈ C.linkageShifts ℓ
        rw [he, add_sub_cancel_left]
        exact hmem
    · intro p _ _
      rw [hout, hweyl]
  have hW : (Nat.card C.weylGroup : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  rw [hC.sum_qWeylProduct_mul_conj hζ h0 hℓ halc, Finset.sum_product] at hclasses
  simp only at hclasses
  rw [Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
    Finset.sum_congr rfl fun x _ => hsin x, ← Complex.ofReal_sum] at hclasses
  have h := mul_left_cancel₀ hW hclasses
  have hcast : (Nat.card ((I → ℤ) ⧸ C.linkageShifts ℓ) : ℂ) =
      (((C.cartan.det : ℝ) * ∏ i, ((ℓ / C.d i : ℕ) : ℝ) : ℝ) : ℂ) := by
    rw [← Int.cast_natCast (R := ℂ), hcard, Complex.ofReal_mul, Complex.ofReal_intCast,
      Complex.ofReal_prod, Int.cast_mul, Int.cast_prod]
    simp only [Int.cast_natCast, Complex.ofReal_natCast]
  rw [hcast] at h
  exact_mod_cast h

end CartanDatum

end QuantumGroup
