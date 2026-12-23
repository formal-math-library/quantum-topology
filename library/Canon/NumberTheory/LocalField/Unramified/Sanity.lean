import Canon.NumberTheory.LocalField.Unramified
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.FieldTheory.Finite.GaloisField

open ValuativeRel WithZero
open scoped NNReal

noncomputable section

namespace IsNonarchimedeanLocalField

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- Every nonzero `a ∈ K` is uniquely `u π^m` with `u ∈ 𝒪_K^×` and `m ∈ ℤ`, for a uniformiser `π`.
Catalogue: nt-def-uniformizer-2. -/
theorem exists_unique_unit_mul_zpow {π : 𝒪[K]} (hπ : Irreducible π) {a : K} (ha : a ≠ 0) :
    ∃! p : 𝒪[K]ˣ × ℤ, a = ((p.1 : 𝒪[K]) : K) * (π : K) ^ p.2 := by
  have hπ0 : (π : K) ≠ 0 := by exact_mod_cast hπ.ne_zero
  have key : ∀ b : K, b ≠ 0 → b ∈ 𝒪[K] →
      ∃ (u : 𝒪[K]ˣ) (n : ℕ), b = ((u : 𝒪[K]) : K) * (π : K) ^ n := by
    intro b hb hbO
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
      (x := (⟨b, hbO⟩ : 𝒪[K])) (fun h => hb (congrArg Subtype.val h)) hπ
    exact ⟨u, n, by simpa using congrArg Subtype.val hu⟩
  have uniq : ∀ (u u' : 𝒪[K]ˣ) (m m' : ℤ),
      ((u : 𝒪[K]) : K) * (π : K) ^ m = ((u' : 𝒪[K]) : K) * (π : K) ^ m' → u = u' ∧ m = m' := by
    intro u u' m m' h
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (a := m + (m.natAbs + m'.natAbs : ℕ)) (by omega)
    obtain ⟨k', hk'⟩ := Int.eq_ofNat_of_zero_le (a := m' + (m.natAbs + m'.natAbs : ℕ)) (by omega)
    have h2 : (((u : 𝒪[K]) * π ^ k : 𝒪[K]) : K) = (((u' : 𝒪[K]) * π ^ k' : 𝒪[K]) : K) := by
      push_cast
      rw [← zpow_natCast, ← zpow_natCast, ← hk, ← hk', zpow_add₀ hπ0, zpow_add₀ hπ0,
        ← mul_assoc, ← mul_assoc, h]
    have h3 := Subtype.coe_injective h2
    obtain rfl := IsDiscreteValuationRing.unit_mul_pow_congr_pow hπ hπ u u' k k' h3
    exact ⟨IsDiscreteValuationRing.unit_mul_pow_congr_unit hπ u u' k k h3, by omega⟩
  have hex : ∃ p : 𝒪[K]ˣ × ℤ, a = ((p.1 : 𝒪[K]) : K) * (π : K) ^ p.2 := by
    rcases (valuation K).valuationSubring.mem_or_inv_mem a with h | h
    · obtain ⟨u, n, hu⟩ := key a ha ((Valuation.mem_valuationSubring_iff _ _).1 h)
      exact ⟨(u, n), by simpa using hu⟩
    · obtain ⟨u, n, hu⟩ := key a⁻¹ (inv_ne_zero ha) ((Valuation.mem_valuationSubring_iff _ _).1 h)
      refine ⟨(u⁻¹, -(n : ℤ)), ?_⟩
      have hinv : (((u⁻¹ : 𝒪[K]ˣ) : 𝒪[K]) : K) = (((u : 𝒪[K]ˣ) : 𝒪[K]) : K)⁻¹ :=
        map_units_inv (𝒪[K].subtype) u
      simp only [hinv, zpow_neg, zpow_natCast, ← mul_inv, ← hu, inv_inv]
  obtain ⟨⟨u, m⟩, hum⟩ := hex
  refine ⟨(u, m), hum, ?_⟩
  rintro ⟨u', m'⟩ h'
  obtain ⟨h1, h2⟩ := uniq u' u m' m (h'.symm.trans hum)
  simp [h1, h2]

/-- A uniformiser has normalised absolute value `|π| = q⁻¹`, `q` the size of the residue field.
Catalogue: nt-def-normalized-absolute-value-2. -/
theorem normalizedAbsValue_of_irreducible {π : 𝒪[K]} (hπ : Irreducible π) :
    normalizedAbsValue K π = (Nat.card 𝓀[K] : ℝ≥0)⁻¹ := by
  have hq : (1 : ℝ≥0) < Nat.card 𝓀[K] := by exact_mod_cast Finite.one_lt_card
  set e := valueGroupWithZeroIsoInt K
  have hπ0 : (π : K) ≠ 0 := by exact_mod_cast hπ.ne_zero
  have hmax : ∀ x : K, valuation K x < 1 → valuation K x ≤ valuation K π := by
    intro x hx
    have hxO : x ∈ 𝒪[K] := hx.le
    have hxm : (⟨x, hxO⟩ : 𝒪[K]) ∈ 𝓂[K] := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      exact hx.ne ((Valuation.integer.integers (valuation K)).one_of_isUnit hu)
    rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer π).1 hπ,
      Ideal.mem_span_singleton'] at hxm
    obtain ⟨y, hy⟩ := hxm
    have hx' : x = (y : K) * π := by simpa using (congrArg Subtype.val hy).symm
    rw [hx', map_mul]
    exact mul_le_of_le_one_left' y.2
  have hπ1 : valuation K π < 1 := lt_of_le_of_ne π.2 fun h => hπ.not_isUnit
    ((Valuation.integer.integers (valuation K)).isUnit_of_one (isUnit_iff_ne_zero.2 hπ0) h)
  have he : e (valuation K π) = exp (-1 : ℤ) := by
    have hne : e (valuation K π) ≠ 0 := by simpa using hπ0
    have hlt : e (valuation K π) < 1 := by rw [← map_one e, map_lt_map_iff]; exact hπ1
    apply le_antisymm
    · rw [← exp_log hne] at hlt ⊢
      rw [← exp_zero, exp_lt_exp] at hlt
      rw [exp_le_exp]
      omega
    · obtain ⟨x, hx⟩ := valuation_surjective (e.symm (exp (-1 : ℤ)))
      have hx1 : valuation K x < 1 := by
        rw [hx, ← map_one e.symm, map_lt_map_iff, ← exp_zero, exp_lt_exp]; omega
      have := hmax x hx1
      rw [← map_le_map_iff e, hx, OrderMonoidIso.apply_symm_apply] at this
      exact this
  change WithZeroMulInt.toNNReal (ne_zero_of_lt hq) (e (valuation K π)) = _
  rw [he, WithZeroMulInt.toNNReal_neg_apply _ exp_ne_zero]
  change (Nat.card 𝓀[K] : ℝ≥0) ^ (-1 : ℤ) = _
  exact zpow_neg_one _

/-- `|a| ≤ 1` exactly on the ring of integers `𝒪_K`.
Catalogue: nt-def-normalized-absolute-value-2. -/
theorem normalizedAbsValue_le_one_iff (a : K) : normalizedAbsValue K a ≤ 1 ↔ a ∈ 𝒪[K] := by
  have hq : (1 : ℝ≥0) < Nat.card 𝓀[K] := by exact_mod_cast Finite.one_lt_card
  rw [Valuation.mem_integer_iff]
  change WithZeroMulInt.toNNReal (ne_zero_of_lt hq) (valueGroupWithZeroIsoInt K (valuation K a))
    ≤ 1 ↔ _
  rw [WithZeroMulInt.toNNReal_le_one_iff hq, ← map_one (valueGroupWithZeroIsoInt K),
    map_le_map_iff]

/-- For the trivial extension `K/K` the identity is a Frobenius (`α^q ≡ α` on `𝒪_K`).
Catalogue: nt-def-frobenius-element-2. -/
theorem isFrobenius_one : IsFrobenius (1 : K ≃ₐ[K] K) := by
  intro Q hQ x
  have hU : Q.under 𝒪[K] = 𝓂[K] := IsLocalRing.eq_maximalIdeal inferInstance
  obtain ⟨y, hy⟩ : ∃ y : 𝒪[K], algebraMap 𝒪[K] (integralClosure 𝒪[K] K) y = x :=
    ⟨⟨x, (Valuation.integer.integers (valuation K)).mem_of_integral x.2⟩, Subtype.ext rfl⟩
  have hφ : (((1 : K ≃ₐ[K] K) : K →ₐ[K] K).restrictScalars 𝒪[K]).mapIntegralClosure x = x :=
    Subtype.ext rfl
  rw [hφ, hU, ← hy, ← map_pow, ← map_sub]
  refine Ideal.mem_comap.1 (?_ : _ ∈ Q.under 𝒪[K])
  have : Fintype 𝓀[K] := Fintype.ofFinite _
  have hc : Nat.card (𝒪[K] ⧸ 𝓂[K]) = Fintype.card 𝓀[K] := Nat.card_eq_fintype_card (α := 𝓀[K])
  rw [hU, ← IsLocalRing.residue_eq_zero_iff, map_sub, map_pow, hc, FiniteField.pow_card, sub_self]

/-- A Frobenius `σ` raises every root of unity `ζ` of order prime to `p` to the power `q`.
Catalogue: nt-def-frobenius-element-2. -/
theorem IsFrobenius.apply_of_pow_eq_one {L : Type*} [Field L] [Algebra K L] {σ : L ≃ₐ[K] L}
    (hσ : IsFrobenius σ) {ζ : L} {m : ℕ} (hζ : ζ ^ m = 1) (hm : IsUnit (m : 𝒪[K])) :
    σ ζ = ζ ^ Nat.card 𝓀[K] := by
  obtain ⟨Q, hQ⟩ := Ideal.exists_maximal (integralClosure 𝒪[K] L)
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h => by simp [h] at hm
  have hζi : IsIntegral 𝒪[K] ζ := IsIntegral.of_pow hm0 (hζ ▸ isIntegral_one)
  let ζ' : integralClosure 𝒪[K] L := ⟨ζ, hζi⟩
  have hζ' : ζ' ^ m = 1 := Subtype.ext (by simpa using hζ)
  have hk : (m : integralClosure 𝒪[K] L) ∉ Q := by
    intro h
    have hu : IsUnit (m : integralClosure 𝒪[K] L) := by
      simpa using hm.map (algebraMap 𝒪[K] (integralClosure 𝒪[K] L))
    exact hQ.ne_top (Ideal.eq_top_of_isUnit_mem Q h hu)
  have hU : Q.under 𝒪[K] = 𝓂[K] := IsLocalRing.eq_maximalIdeal inferInstance
  have H := (hσ Q hQ).apply_of_pow_eq_one hζ' hk
  rw [hU] at H
  exact congrArg Subtype.val H

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- When a Frobenius for `L/K` exists, `Frob_{L/K}` is one.
Catalogue: nt-def-frobenius-element-2. -/
theorem isFrobenius_frobenius {L : Type*} [Field L] [Algebra K L]
    (h : ∃ σ : L ≃ₐ[K] L, IsFrobenius σ) : IsFrobenius (frobenius K L) := by
  rw [frobenius, dif_pos h]
  exact h.choose_spec

/-- For the trivial extension, `Frob_{K/K}` is a Frobenius (existence holds unconditionally).
Catalogue: nt-def-frobenius-element-2. -/
theorem isFrobenius_frobenius_self : IsFrobenius (frobenius K K) :=
  isFrobenius_frobenius ⟨1, isFrobenius_one⟩

/-- `Frob_K` acts on a root of unity `ζ ∈ K^un` with `ζ^m = 1`, where `m` is a unit in `𝒪_K`
(i.e. prime to the residue characteristic `p`), as `ζ ↦ ζ^q`. The existence of a Frobenius of
`K^un/K` is taken as a hypothesis.
Catalogue: nt-def-frobenius-element-3. -/
theorem frobeniusMaxUnramified_apply_of_pow_eq_one (Ks : Type*) [Field Ks] [Algebra K Ks]
    [IsSepClosure K Ks]
    (h : ∃ σ : IntermediateField.maxUnramified 𝒪[K] K Ks ≃ₐ[K]
      IntermediateField.maxUnramified 𝒪[K] K Ks, IsFrobenius σ)
    {ζ : IntermediateField.maxUnramified 𝒪[K] K Ks} {m : ℕ} (hζ : ζ ^ m = 1)
    (hm : IsUnit (m : 𝒪[K])) :
    frobeniusMaxUnramified K Ks ζ = ζ ^ Nat.card 𝓀[K] :=
  (isFrobenius_frobenius h).apply_of_pow_eq_one hζ hm

/-- Frobenius elements are compatible with restriction: if `σ ∈ Gal(M/K)` is a Frobenius and
`τ ∈ Gal(L/K)` agrees with `σ` on `L ⊆ M`, then `τ` is a Frobenius (through a maximal ideal of
`𝒪_M` over each maximal ideal of `𝒪_L`, by going up). Auxiliary for
`isFrobenius_frobeniusMaxUnramified_restrictNormal`.
Catalogue: nt-def-frobenius-element-3. -/
private theorem isFrobenius_of_algebraMap_apply {L M : Type*} [Field L] [Field M] [Algebra K L]
    [Algebra K M] [Algebra L M] [IsScalarTower K L M] {σ : M ≃ₐ[K] M} (hσ : IsFrobenius σ)
    (τ : L ≃ₐ[K] L) (hτ : ∀ x, algebraMap L M (τ x) = σ (algebraMap L M x)) : IsFrobenius τ := by
  intro Q hQ x
  let ι := ((IsScalarTower.toAlgHom K L M).restrictScalars 𝒪[K]).mapIntegralClosure
  have hι : Function.Injective ι := fun a b hab =>
    Subtype.ext ((algebraMap L M).injective (congrArg Subtype.val hab))
  have hcomm : ∀ y, ι (((τ : L →ₐ[K] L).restrictScalars 𝒪[K]).mapIntegralClosure y) =
      ((σ : M →ₐ[K] M).restrictScalars 𝒪[K]).mapIntegralClosure (ι y) := fun y =>
    Subtype.ext (hτ y)
  clear_value ι
  obtain ⟨P, hP, hPQ⟩ : ∃ P : Ideal (integralClosure 𝒪[K] M),
      P.IsMaximal ∧ P.comap ι.toRingHom = Q := by
    let _ : Algebra (integralClosure 𝒪[K] L) (integralClosure 𝒪[K] M) := ι.toRingHom.toAlgebra
    have : Algebra.IsIntegral (integralClosure 𝒪[K] L) (integralClosure 𝒪[K] M) := by
      refine ⟨fun y => ?_⟩
      have hy : (algebraMap 𝒪[K] _).IsIntegralElem y :=
        Algebra.IsIntegral.isIntegral (R := 𝒪[K]) y
      rw [← ι.comp_algebraMap] at hy
      exact RingHom.IsIntegralElem.of_comp hy
    exact Ideal.exists_ideal_over_maximal_of_isIntegral Q fun z hz => by
      have hz' : ι z = ι 0 := (map_zero ι).symm ▸ RingHom.mem_ker.1 hz
      rw [hι hz']
      exact Q.zero_mem
  have hUQ : Q.under 𝒪[K] = 𝓂[K] := IsLocalRing.eq_maximalIdeal inferInstance
  have hUP : P.under 𝒪[K] = 𝓂[K] := IsLocalRing.eq_maximalIdeal inferInstance
  have hn : Nat.card (𝒪[K] ⧸ Q.under 𝒪[K]) = Nat.card (𝒪[K] ⧸ P.under 𝒪[K]) := by
    rw [hUQ, hUP]
  rw [hn, ← hPQ]
  change ι _ ∈ P
  rw [map_sub, map_pow, hcomm]
  exact hσ P hP (ι x)

/-- `Frob_K` restricts to a Frobenius of `L/K` on every subextension `K ⊆ L ⊆ K^un` normal over
`K` (when a Frobenius of `K^un/K` exists, a catalogued result): `Frob_K|_L = Frob_{L/K}`.
Catalogue: nt-def-frobenius-element-3. -/
theorem isFrobenius_frobeniusMaxUnramified_restrictNormal (Ks : Type*) [Field Ks] [Algebra K Ks]
    [IsSepClosure K Ks]
    (h : ∃ σ : IntermediateField.maxUnramified 𝒪[K] K Ks ≃ₐ[K]
      IntermediateField.maxUnramified 𝒪[K] K Ks, IsFrobenius σ)
    (L : IntermediateField K (IntermediateField.maxUnramified 𝒪[K] K Ks)) [Normal K L] :
    IsFrobenius ((frobeniusMaxUnramified K Ks).restrictNormal L) :=
  isFrobenius_of_algebraMap_apply (isFrobenius_frobenius h) _
    (AlgEquiv.restrictNormal_commutes _ L)

end IsNonarchimedeanLocalField

namespace UnramifiedSanity

open ValuativeRel

/-- A ring embedded in a finite field has every nonzero element a unit. -/
theorem isUnit_of_injective {S F : Type*} [CommRing S] [Field F] [Fintype F] (f : S →+* F)
    (hf : Function.Injective f) {z : S} (hz : z ≠ 0) : IsUnit z := by
  refine IsUnit.of_pow_eq_one (n := Fintype.card F - 1) (hf ?_) ?_
  · rw [map_pow, map_one, FiniteField.pow_card_sub_one_eq_one _ ((map_ne_zero_iff f hf).2 hz)]
  · have := Fintype.one_lt_card (α := F)
    omega

/-- A proper ideal of a ring embedded in a finite field is zero. -/
theorem eq_zero_of_mem {S F : Type*} [CommRing S] [Field F] [Fintype F] (f : S →+* F)
    (hf : Function.Injective f) {I : Ideal S} (hI : I ≠ ⊤) {z : S} (hz : z ∈ I) : z = 0 := by
  by_contra h
  exact hI (Ideal.eq_top_of_isUnit_mem I hz (isUnit_of_injective f hf h))

/-- Every element of a finite field is integral over any ring. -/
theorem isIntegral_of_finite {R L : Type*} [CommRing R] [Field L] [Finite L] [Algebra R L]
    (x : L) : IsIntegral R x := by
  have : Module.Finite ℤ L := Module.Finite.of_finite
  exact ((Algebra.IsIntegral.of_finite ℤ L).isIntegral x).tower_top

/-- A finite field with more than two elements has an element with `x² ≠ x`. -/
theorem exists_sq_ne_self {F : Type*} [Field F] [Fintype F] (h : 2 < Fintype.card F) :
    ∃ x : F, x ^ 2 ≠ x := by
  classical
  by_contra! H
  have hsub : (Finset.univ : Finset F) ⊆ {0, 1} := fun x _ => by
    rcases (IsIdempotentElem.iff_eq_zero_or_one (p := x)).1 (by
      rw [IsIdempotentElem, ← sq]; exact H x) with h | h <;> simp [h]
  have := (Finset.card_le_card hsub).trans Finset.card_le_two
  rw [Finset.card_univ] at this
  omega

/-- For any valuative relation on `𝔽₂`, a proper quotient of `𝒪` has two elements. -/
theorem natCard_quotient_zmod_two [ValuativeRel (ZMod 2)] {I : Ideal 𝒪[ZMod 2]} (hI : I ≠ ⊤) :
    Nat.card (𝒪[ZMod 2] ⧸ I) = 2 := by
  have := Ideal.Quotient.nontrivial_iff.2 hI
  have : Finite (𝒪[ZMod 2] ⧸ I) := Finite.of_surjective _ Ideal.Quotient.mk_surjective
  have h1 := Finite.one_lt_card (α := 𝒪[ZMod 2] ⧸ I)
  have h2 := Nat.card_le_card_of_surjective _ (Ideal.Quotient.mk_surjective (I := I))
  have h3 := Nat.card_le_card_of_injective _ (Subtype.val_injective (p := (· ∈ 𝒪[ZMod 2])))
  rw [Nat.card_zmod] at h3
  omega

/-- For any valuative relation on `𝔽₄` (necessarily trivial), a proper quotient of `𝒪` has four
elements. -/
theorem natCard_quotient_galoisField_two_two [ValuativeRel (GaloisField 2 2)]
    {I : Ideal 𝒪[GaloisField 2 2]} (hI : I ≠ ⊤) : Nat.card (𝒪[GaloisField 2 2] ⧸ I) = 4 := by
  have : Fintype (GaloisField 2 2) := Fintype.ofFinite _
  have hc : Fintype.card (GaloisField 2 2) = 4 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by norm_num)]; norm_num
  have hO : ∀ x : GaloisField 2 2, x ∈ 𝒪[GaloisField 2 2] := by
    intro x
    rcases (valuation (GaloisField 2 2)).valuationSubring.mem_or_inv_mem x with h | h
    · exact (Valuation.mem_integer_iff _ _).2 ((Valuation.mem_valuationSubring_iff _ _).1 h)
    · have hx : x = x⁻¹ ^ 2 := by
        by_cases hx0 : x = 0
        · simp [hx0]
        · have h3 := FiniteField.pow_card_sub_one_eq_one x hx0
          rw [hc] at h3
          field_simp
          linear_combination h3
      rw [hx]
      exact pow_mem ((Valuation.mem_integer_iff _ _).2
        ((Valuation.mem_valuationSubring_iff _ _).1 h)) 2
  have hinj : Function.Injective (Ideal.Quotient.mk I) := fun a b hab =>
    sub_eq_zero.1 (eq_zero_of_mem (𝒪[GaloisField 2 2]).subtype Subtype.val_injective hI
      (Ideal.Quotient.eq.1 hab))
  rw [← Nat.card_eq_of_bijective _ ⟨hinj, Ideal.Quotient.mk_surjective⟩,
    Nat.card_eq_of_bijective _ ⟨Subtype.val_injective, fun x => ⟨⟨x, hO x⟩, rfl⟩⟩,
    GaloisField.card 2 2 (by norm_num)]
  norm_num

end UnramifiedSanity

namespace IsNonarchimedeanLocalField

open ValuativeRel

/-- Over `𝔽₂` (with any valuation) the identity of `𝔽₄` is not a Frobenius: `q = 2` and `x ↦ x²`
moves `𝔽₄ ∖ 𝔽₂`. Would fail if the Frobenius condition dropped the `q`-th power.
Catalogue: nt-def-frobenius-element-2. -/
theorem not_isFrobenius_one_galoisField_two_two [ValuativeRel (ZMod 2)] :
    ¬ IsFrobenius (1 : GaloisField 2 2 ≃ₐ[ZMod 2] GaloisField 2 2) := by
  intro h
  have : Fintype (GaloisField 2 2) := Fintype.ofFinite _
  obtain ⟨Q, hQ⟩ := Ideal.exists_maximal (integralClosure 𝒪[ZMod 2] (GaloisField 2 2))
  obtain ⟨x, hx⟩ := UnramifiedSanity.exists_sq_ne_self (F := GaloisField 2 2) (by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by norm_num)]; norm_num)
  have hm := h Q hQ ⟨x, UnramifiedSanity.isIntegral_of_finite x⟩
  rw [UnramifiedSanity.natCard_quotient_zmod_two (Ideal.comap_ne_top _ hQ.ne_top)] at hm
  have := UnramifiedSanity.eq_zero_of_mem
    (integralClosure 𝒪[ZMod 2] (GaloisField 2 2)).val.toRingHom Subtype.val_injective hQ.ne_top hm
  exact hx (sub_eq_zero.1 (congrArg Subtype.val this)).symm

/-- Over `𝔽₄` (with any valuation, necessarily trivial) the identity is a Frobenius, `q = 4`:
`x⁴ = x` on `𝔽₄`. Would fail if the Frobenius used the residue characteristic `p = 2`.
Catalogue: nt-def-frobenius-element-2. -/
theorem isFrobenius_one_galoisField_two_two [ValuativeRel (GaloisField 2 2)] :
    IsFrobenius (1 : GaloisField 2 2 ≃ₐ[GaloisField 2 2] GaloisField 2 2) := by
  intro Q hQ x
  have : Fintype (GaloisField 2 2) := Fintype.ofFinite _
  rw [UnramifiedSanity.natCard_quotient_galoisField_two_two (Ideal.comap_ne_top _ hQ.ne_top)]
  convert Q.zero_mem
  rw [sub_eq_zero]
  apply Subtype.ext
  change x.1 = x.1 ^ 4
  have h4 : Fintype.card (GaloisField 2 2) = 4 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by norm_num)]; norm_num
  rw [← h4, FiniteField.pow_card]

/-- `Frob_{𝔽₈/𝔽₂}` (with any valuation on `𝔽₂`) is `x ↦ x²`. Would fail for the geometric
Frobenius `x ↦ x⁴` (the inverse) and for the fallback `1`.
Catalogue: nt-def-frobenius-element-2. -/
theorem frobenius_galoisField_two_three_apply [ValuativeRel (ZMod 2)] (x : GaloisField 2 3) :
    IsNonarchimedeanLocalField.frobenius (ZMod 2) (GaloisField 2 3) x = x ^ 2 := by
  have : Fintype (GaloisField 2 3) := Fintype.ofFinite _
  have hsq : ∀ σ : GaloisField 2 3 ≃ₐ[ZMod 2] GaloisField 2 3, IsFrobenius σ →
      ∀ y, σ y = y ^ 2 := by
    intro σ hσ y
    obtain ⟨Q, hQ⟩ := Ideal.exists_maximal (integralClosure 𝒪[ZMod 2] (GaloisField 2 3))
    have hm := hσ Q hQ ⟨y, UnramifiedSanity.isIntegral_of_finite y⟩
    rw [UnramifiedSanity.natCard_quotient_zmod_two (Ideal.comap_ne_top _ hQ.ne_top)] at hm
    have := UnramifiedSanity.eq_zero_of_mem
      (integralClosure 𝒪[ZMod 2] (GaloisField 2 3)).val.toRingHom Subtype.val_injective
      hQ.ne_top hm
    exact sub_eq_zero.1 (congrArg Subtype.val this)
  refine hsq _ (isFrobenius_frobenius ⟨FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) _,
    fun Q hQ y => ?_⟩) x
  rw [UnramifiedSanity.natCard_quotient_zmod_two (Ideal.comap_ne_top _ hQ.ne_top)]
  convert Q.zero_mem
  rw [sub_eq_zero]
  apply Subtype.ext
  change FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) (GaloisField 2 3) y.1 = y.1 ^ 2
  rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic, ZMod.card]

/-- `Frob_{𝔽₂}` on `𝔽₂^un ⊆ 𝔽̄₂` (with any valuation on `𝔽₂`) is a Frobenius: the squaring map is
one, so the chosen element is a Frobenius. Would fail for the geometric Frobenius.
Catalogue: nt-def-frobenius-element-3. -/
theorem isFrobenius_frobeniusMaxUnramified_zmod_two [ValuativeRel (ZMod 2)] :
    IsFrobenius (frobeniusMaxUnramified (ZMod 2) (AlgebraicClosure (ZMod 2))) := by
  refine isFrobenius_frobenius ⟨FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) _,
    fun Q hQ y => ?_⟩
  rw [UnramifiedSanity.natCard_quotient_zmod_two (Ideal.comap_ne_top _ hQ.ne_top)]
  convert Q.zero_mem
  rw [sub_eq_zero]
  apply Subtype.ext
  change FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) _ y.1 = y.1 ^ 2
  rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic, ZMod.card]

/-- `|a| = q^n` whenever the valuation of `a` reads `exp n` in `ℤᵐ⁰` (so `ord_K(a) = -n`), on every
local field `K : Type`. Would fail for the base `p = char k` in place of `q = |k|` on a field with
`q ≠ p` (such as `ℚ₂(ζ₃)`, `q = 4`), and for the exponent `-n` (the wrong sign of `ord_K`).
Catalogue: nt-def-normalized-absolute-value-2. -/
theorem normalizedAbsValue_of_valuation_eq_exp {K : Type} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (a : K) (n : ℤ)
    (h : valueGroupWithZeroIsoInt K (valuation K a) = WithZero.exp n) :
    normalizedAbsValue K a = (Nat.card 𝓀[K] : ℝ≥0) ^ n := by
  have hq : (1 : ℝ≥0) < Nat.card 𝓀[K] := by exact_mod_cast Finite.one_lt_card
  change WithZeroMulInt.toNNReal (ne_zero_of_lt hq) (valueGroupWithZeroIsoInt K (valuation K a))
    = _
  rw [h, WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
  rfl

end IsNonarchimedeanLocalField
