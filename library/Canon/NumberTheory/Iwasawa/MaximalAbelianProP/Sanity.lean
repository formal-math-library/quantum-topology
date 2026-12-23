import Canon.NumberTheory.Iwasawa.MaximalAbelianProP
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.GroupTheory.PGroup
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

open NumberField

namespace IntermediateField

variable (p : ℕ) [hp : Fact p.Prime] {Ω : Type*} [Field Ω] [CharZero Ω]

/-- `ℚ(ζ)` for a primitive `p^n`-th root of unity `ζ` is unramified outside `p`: every number
field inside it has `e = 1` at every prime above every `ℓ ≠ p`. -/
theorem isUnramifiedOutside_adjoin_primitiveRoot {n : ℕ} {ζ : Ω}
    (hζ : IsPrimitiveRoot ζ (p ^ n)) : IsUnramifiedOutside p (adjoin ℚ {ζ}) := by
  intro F hFE hF ℓ hℓ hℓp P hP hPℓ
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have : IsCyclotomicExtension {p ^ n} ℚ (adjoin ℚ {ζ}) := by
    change IsCyclotomicExtension {p ^ n} ℚ (adjoin ℚ {ζ}).toSubalgebra
    rw [adjoin_simple_toSubalgebra_of_isAlgebraic
      ((hζ.isIntegral (NeZero.pos _)).tower_top (A := ℚ)).isAlgebraic]
    exact hζ.adjoin_isCyclotomicExtension ℚ
  have : NumberField (adjoin ℚ {ζ}) := IsCyclotomicExtension.numberField {p ^ n} ℚ _
  have : NumberField F := @NumberField.mk F _ inferInstance hF
  have := Fact.mk hℓ
  let : Algebra F (adjoin ℚ {ζ}) := (inclusion hFE).toRingHom.toAlgebra
  have : FaithfulSMul (𝓞 F) (𝓞 (adjoin ℚ {ζ})) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr
      (RingOfIntegers.algebraMap.injective F (adjoin ℚ {ζ}))
  obtain ⟨⟨Q, hQ, hQP⟩⟩ := P.nonempty_primesOver (S := 𝓞 (adjoin ℚ {ζ}))
  have : Q.LiesOver (Ideal.span {(ℓ : ℤ)}) := Ideal.LiesOver.trans Q P _
  have hnd : ¬ ℓ ∣ p ^ n := fun h =>
    hℓp ((Nat.prime_dvd_prime_iff_eq hℓ hp.out).mp (hℓ.dvd_of_dvd_pow h))
  have h1 := IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd ℓ (adjoin ℚ {ζ}) Q hnd
  have h2 := Ideal.ramificationIdx_tower (R := ℤ) P Q
  rw [h1] at h2
  exact (mul_eq_one.mp h2.symm).1

omit hp in
/-- For an odd prime `ℓ ≠ p` and a primitive `ℓ`-th root of unity `ζ`, the field `ℚ(ζ)` is NOT
unramified outside `p`: `ℓ` ramifies in it with index `ℓ - 1 ≥ 2`. -/
theorem not_isUnramifiedOutside_adjoin_primitiveRoot {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓp : ℓ ≠ p)
    (hℓ2 : ℓ ≠ 2) {ζ : Ω} (hζ : IsPrimitiveRoot ζ ℓ) :
    ¬ IsUnramifiedOutside p (adjoin ℚ {ζ}) := by
  intro h
  have := Fact.mk hℓ
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have : IsCyclotomicExtension {ℓ} ℚ (adjoin ℚ {ζ}) := by
    change IsCyclotomicExtension {ℓ} ℚ (adjoin ℚ {ζ}).toSubalgebra
    rw [adjoin_simple_toSubalgebra_of_isAlgebraic
      ((hζ.isIntegral (NeZero.pos _)).tower_top (A := ℚ)).isAlgebraic]
    exact hζ.adjoin_isCyclotomicExtension ℚ
  have : NumberField (adjoin ℚ {ζ}) := IsCyclotomicExtension.numberField {ℓ} ℚ _
  have : (Ideal.span {(ℓ : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast hℓ.ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp hℓ)
  obtain ⟨⟨Q, hQ, hQℓ⟩⟩ := (Ideal.span {(ℓ : ℤ)}).nonempty_primesOver (S := 𝓞 (adjoin ℚ {ζ}))
  have h1 := h (adjoin ℚ {ζ}) le_rfl inferInstance ℓ hℓ hℓp Q hQ hQℓ
  rw [IsCyclotomicExtension.Rat.ramificationIdx_eq_of_prime ℓ (adjoin ℚ {ζ}) Q] at h1
  have := hℓ.two_le
  omega

variable (Ω) [IsAlgClosed Ω]

omit hp in
/-- Reuse: `ℚ_∞ = adjoinPPowRootsOfUnity p Ω` is the `p`-power cyclotomic extension
`pPowCyclotomic p ℚ Ω` of `Canon.NumberTheory.PAdicHodge.Sen.CyclotomicTower`, and not its first
layer `pPowCyclotomicLayer p ℚ Ω 1 = ℚ(μ_p)`. -/
theorem adjoinPPowRootsOfUnity_eq_pPowCyclotomic :
    adjoinPPowRootsOfUnity p Ω = pPowCyclotomic p ℚ Ω :=
  rfl

omit hp in
/-- Every primitive `p^n`-th root of unity of `Ω` lies in `ℚ_∞ = ℚ(μ_{p^∞})`, at every level
`n`, not only `n = 1`. -/
theorem primitiveRoot_mem_adjoinPPowRootsOfUnity {n : ℕ} {ζ : Ω}
    (hζ : IsPrimitiveRoot ζ (p ^ n)) : ζ ∈ adjoinPPowRootsOfUnity p Ω :=
  subset_adjoin ℚ _ ⟨n, hζ.pow_eq_one⟩

/-- `ℚ_∞ = ℚ(μ_{p^∞})` is unramified outside `p`: every number field inside it lies in some
`ℚ(ζ_{p^N})`. -/
theorem isUnramifiedOutside_adjoinPPowRootsOfUnity :
    IsUnramifiedOutside p (adjoinPPowRootsOfUnity p Ω) := by
  intro F hFK hF ℓ hℓ hℓp P hP hPℓ
  let _ : Algebra ℚ F := F.algebra'
  have _ : FiniteDimensional ℚ F := by exact hF
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ F
  have hFα : F ≤ adjoin ℚ {(α : Ω)} := by
    intro x hx
    have h1 : (⟨x, hx⟩ : F) ∈ adjoin ℚ {α} := hα ▸ mem_top
    have h2 : x ∈ (adjoin ℚ {α}).map F.val := (mem_map _).mpr ⟨⟨x, hx⟩, h1, rfl⟩
    rwa [adjoin_map, Set.image_singleton] at h2
  obtain ⟨T, hTS, hαT⟩ := exists_finset_of_mem_adjoin (hFK α.2)
  have hT : ∀ t : T, ∃ m : ℕ, (t : Ω) ^ p ^ m = 1 := fun t => hTS t.2
  choose m hm using hT
  set N := Finset.univ.sup m
  have : NeZero ((p ^ N : ℕ) : Ω) := ⟨Nat.cast_ne_zero.mpr (pow_ne_zero _ hp.out.ne_zero)⟩
  have : NeZero (p ^ N) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω (p ^ N)
  have hTζ : adjoin ℚ (T : Set Ω) ≤ adjoin ℚ {ζ} := by
    refine adjoin_le_iff.mpr fun t ht => ?_
    have hle : m ⟨t, ht⟩ ≤ N := Finset.le_sup (f := m) (Finset.mem_univ _)
    obtain ⟨c, hc⟩ := pow_dvd_pow p hle
    have ht1 : t ^ p ^ N = 1 := by rw [hc, pow_mul, hm ⟨t, ht⟩, one_pow]
    obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one ht1
    exact hi ▸ pow_mem (mem_adjoin_simple_self ℚ ζ) i
  exact isUnramifiedOutside_adjoin_primitiveRoot p hζ F
    (hFα.trans ((adjoin_simple_le_iff.mpr hαT).trans hTζ)) hF ℓ hℓ hℓp P hP hPℓ

/-- The trivial extension `ℚ_∞/ℚ_∞` (degree `p^0`) is a finite layer of `M_∞`. This uses that
`ℚ_∞` itself is unramified outside `p`. -/
theorem isAbelianPUnramifiedOutside_bot :
    IsAbelianPUnramifiedOutside p Ω ⊥ := by
  refine ⟨inferInstance, inferInstance,
    ⟨0, by simp only [IntermediateField.finrank_bot, pow_zero]⟩, ?_⟩
  have : (⊥ : IntermediateField (adjoinPPowRootsOfUnity p Ω) Ω).restrictScalars ℚ =
      adjoinPPowRootsOfUnity p Ω := by
    ext x
    simp only [mem_restrictScalars, mem_bot, Set.mem_range, algebraMap_apply, Subtype.exists,
      exists_prop, exists_eq_right]
  rw [this]
  exact isUnramifiedOutside_adjoinPPowRootsOfUnity p Ω

omit hp in
/-- Every finite abelian `p`-power extension of `ℚ_∞` unramified outside `p` lies in `M_∞`. -/
theorem le_maximalAbelianProPExtension
    {L : IntermediateField (adjoinPPowRootsOfUnity p Ω) Ω}
    (hL : IsAbelianPUnramifiedOutside p Ω L) : L ≤ maximalAbelianProPExtension p Ω :=
  le_iSup₂ (f := fun L (_ : IsAbelianPUnramifiedOutside p Ω L) => L) L hL

/-- Local shorthand for `ℚ_∞`. -/
local notation "𝕂" => adjoinPPowRootsOfUnity p Ω
/-- Local shorthand for `M_∞`. -/
local notation "𝕄" => maximalAbelianProPExtension p Ω

omit hp in
/-- Non-instance: for an odd prime `ℓ ≠ p`, an extension `L` of `ℚ_∞` containing a primitive
`ℓ`-th root of unity `ζ` is NOT a finite layer of `M_∞`, since `ℓ` ramifies in `ℚ(ζ) ⊆ L`. At
`p = 2`, `ℓ = 3` this is the unramified conjunct at work: `ℚ_∞(ζ_3)/ℚ_∞` is abelian of degree
`2`. -/
theorem not_isAbelianPUnramifiedOutside_of_primitiveRoot_mem {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hℓp : ℓ ≠ p) (hℓ2 : ℓ ≠ 2) {ζ : Ω} (hζ : IsPrimitiveRoot ζ ℓ) {L : IntermediateField 𝕂 Ω}
    (hL : ζ ∈ L) : ¬ IsAbelianPUnramifiedOutside p Ω L := by
  intro h
  have hζL : adjoin ℚ {ζ} ≤ L.restrictScalars ℚ :=
    adjoin_simple_le_iff.mpr ((mem_restrictScalars ℚ).mpr hL)
  exact not_isUnramifiedOutside_adjoin_primitiveRoot p hℓ hℓp hℓ2 hζ
    fun F hF => h.2.2.2 F (hF.trans hζL)

omit hp in
/-- The Galois group `Gal(L/ℚ_∞)` of a finite layer `L` of `M_∞` is a `p`-group: it has order
`[L : ℚ_∞] = p ^ k`. -/
theorem isPGroup_of_isAbelianPUnramifiedOutside {L : IntermediateField 𝕂 Ω}
    (hL : IsAbelianPUnramifiedOutside p Ω L) : IsPGroup p (L ≃ₐ[𝕂] L) := by
  obtain ⟨hfin, hab, ⟨k, hk⟩, -⟩ := hL
  exact IsPGroup.of_card ((IsGalois.card_aut_eq_finrank 𝕂 L).trans hk)

omit hp in
open scoped IsMulCommutative in
/-- `X_∞ = Gal(M_∞/ℚ_∞)` is commutative: `M_∞` is an abelian extension of `ℚ_∞`. -/
theorem maximalAbelianProPExtension_mul_comm (σ τ : 𝕄 ≃ₐ[𝕂] 𝕄) : σ * τ = τ * σ := by
  obtain ⟨g, hgdef⟩ : ∃ g, g = (τ * σ)⁻¹ * (σ * τ) := ⟨_, rfl⟩
  have hfix : 𝕄 ≤ lift (fixedField (Subgroup.zpowers g)) := by
    refine iSup₂_le fun L hL x hx => ?_
    have hLM : L ≤ 𝕄 := le_maximalAbelianProPExtension p Ω hL
    refine (mem_lift (⟨x, hLM hx⟩ : 𝕄)).mpr ?_
    rw [mem_fixedField_iff, Subgroup.forall_mem_zpowers]
    intro k
    have hg : g ∈ MulAction.stabilizer (𝕄 ≃ₐ[𝕂] 𝕄) (⟨x, hLM hx⟩ : 𝕄) := by
      rw [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def]
      have : IsAbelianGalois 𝕂 L := hL.2.1
      have : IsAbelianGalois 𝕂 (restrict hLM) :=
        IsAbelianGalois.of_algHom (restrictAlgEquiv hLM).symm.toAlgHom
      have hx' : (⟨x, hLM hx⟩ : 𝕄) ∈ restrict hLM := (mem_restrict hLM _).mpr hx
      have key : ∀ ρ : 𝕄 ≃ₐ[𝕂] 𝕄, ρ ⟨x, hLM hx⟩ =
          (AlgEquiv.restrictNormalHom (restrict hLM) ρ ⟨_, hx'⟩ : 𝕄) := fun ρ =>
        (AlgEquiv.restrictNormalHom_apply (restrict hLM) ρ ⟨_, hx'⟩).symm
      have hcomm : (σ * τ) ⟨x, hLM hx⟩ = (τ * σ) ⟨x, hLM hx⟩ := by
        rw [key (σ * τ), key (τ * σ), map_mul, map_mul,
          mul_comm (AlgEquiv.restrictNormalHom (restrict hLM) σ)]
      rw [hgdef, AlgEquiv.mul_apply, hcomm]
      exact AlgEquiv.symm_apply_apply (τ * σ) _
    exact (MulAction.stabilizer _ _).zpow_mem hg k
  have hg1 : g = 1 := by
    ext y
    have hy := (mem_lift y).mp (hfix y.2)
    rw [mem_fixedField_iff] at hy
    simpa only [AlgEquiv.one_apply, SetLike.coe_eq_coe] using hy g (Subgroup.mem_zpowers g)
  have : σ * τ = τ * σ * g := hgdef ▸ (mul_inv_cancel_left (τ * σ) (σ * τ)).symm
  rw [this, hg1, mul_one]

omit hp in
/-- `M_∞/ℚ_∞` is Galois: it is the compositum of the finite layers, each Galois over `ℚ_∞`, so it
is normal, and it is separable because `ℚ_∞` has characteristic zero. -/
theorem isGalois_maximalAbelianProPExtension : IsGalois 𝕂 𝕄 := by
  have h : 𝕄 = ⨆ L : {L : IntermediateField 𝕂 Ω // IsAbelianPUnramifiedOutside p Ω L}, L.1 := by
    rw [maximalAbelianProPExtension, iSup_subtype']
  have hn : ∀ L : {L : IntermediateField 𝕂 Ω // IsAbelianPUnramifiedOutside p Ω L},
      Normal 𝕂 L.1 := fun L => haveI := L.2.2.1; inferInstance
  rw [h]
  have hN := normal_iSup _ _ fun L : {L : IntermediateField 𝕂 Ω //
    IsAbelianPUnramifiedOutside p Ω L} => L.1
  have hC : CharZero 𝕂 := RingHom.charZero (algebraMap 𝕂 Ω)
  have hS := @Algebra.IsAlgebraic.isSeparable_of_perfectField _ _ _ _ _ hN.toIsAlgebraic
    (@PerfectField.ofCharZero _ _ hC)
  exact { to_isSeparable := hS, to_normal := hN }

/-- Degenerate value: at the junk input `p = 1` every finite layer has degree `1 ^ k = 1` over
`ℚ_∞`, so `M_∞ = ℚ_∞` (the value the module's Decisions predict). -/
theorem maximalAbelianProPExtension_one : maximalAbelianProPExtension 1 Ω = ⊥ := by
  refine le_bot_iff.mp (iSup₂_le fun L hL => ?_)
  obtain ⟨-, -, ⟨k, hk⟩, -⟩ := hL
  rw [one_pow] at hk
  exact (finrank_eq_one_iff.mp hk).le

end IntermediateField

