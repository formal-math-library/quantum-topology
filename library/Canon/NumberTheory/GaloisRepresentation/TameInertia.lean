import Canon.NumberTheory.GaloisRepresentation.SemistableLAdic

noncomputable section

namespace ValuationSubring

variable (K : Type*) {Ks : Type*} [Field K] [Field Ks] [Algebra K Ks] (A : ValuationSubring Ks)

/-- The wild inertia subgroup `P_K ⊂ I_K`: the `σ ∈ I_K` with `σ(x)/x ≡ 1 mod 𝔪_A` for every
`x ∈ K^s ∖ 0`, i.e. `v(σx - x) > v(x)`. For `K = ℚ_p`, `K^s = ℚ̄_p` this is
`PadicAlgCl.wildInertia p`. Such `σ` already lie in `I_K`, so the condition alone defines `P_K`.
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, p. 111, unnumbered (cited
from [43, 1.3]).
Catalogue: nt-con-tame-character-grothendieck-s-canonical-isomorphism-on-tame. -/
def wildInertiaSubgroup : Subgroup (A.inertiaSubgroup K) :=
  Subgroup.comap ((A.decompositionSubgroup K).subtype.comp (A.inertiaSubgroup K).subtype)
  { carrier := {σ | ∀ x : Ks, x ≠ 0 → σ x / x - 1 ∈ A.nonunits}
    one_mem' := fun x hx => by
      rw [AlgEquiv.one_apply, div_self hx, sub_self]; exact ZeroMemClass.zero_mem _
    mul_mem' := fun {σ τ} hσ hτ x hx => by
      have hτx : τ x ≠ 0 := (map_ne_zero τ).2 hx
      have e : (σ * τ) x / x - 1 =
          (σ (τ x) / τ x - 1) * (τ x / x - 1) + (σ (τ x) / τ x - 1) + (τ x / x - 1) := by
        rw [AlgEquiv.mul_apply]; field_simp; ring
      rw [e]
      exact AddMemClass.add_mem (AddMemClass.add_mem
        (MulMemClass.mul_mem (hσ _ hτx) (hτ x hx)) (hσ _ hτx)) (hτ x hx)
    inv_mem' := fun {σ} hσ x hx => by
      have hy : σ⁻¹ x ≠ 0 := (map_ne_zero _).2 hx
      have h := hσ _ hy
      rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply] at h
      have hα := (A.mem_nonunits_iff).1 h
      have h1 : x / σ⁻¹ x ≠ 0 := div_ne_zero hx hy
      have e : σ⁻¹ x / x - 1 = -(x / σ⁻¹ x - 1) / (1 + (x / σ⁻¹ x - 1)) := by
        rw [add_sub_cancel]; field_simp; ring
      rw [A.mem_nonunits_iff, e, map_div₀, Valuation.map_neg,
        Valuation.map_one_add_of_lt _ hα, div_one]
      exact hα }

/-- `P_K` is normal in `I_K`: for `τ ∈ I_K ⊂ D_A`, `τστ⁻¹(x)/x - 1 = τ(σ(y)/y - 1)` with
`y = τ⁻¹x`, and `τ` preserves `A`, hence `𝔪_A`. This makes `I_K^t = I_K / P_K` a group.
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, p. 111, unnumbered (cited
from [43, 1.3]).
Catalogue: nt-con-tame-character-grothendieck-s-canonical-isomorphism-on-tame. -/
instance wildInertiaSubgroup_normal : (A.wildInertiaSubgroup K).Normal where
  conj_mem σ hσ τ x hx := by
    let t : Ks ≃ₐ[K] Ks := ((τ : A.decompositionSubgroup K) : Ks ≃ₐ[K] Ks)
    let s : Ks ≃ₐ[K] Ks := ((σ : A.decompositionSubgroup K) : Ks ≃ₐ[K] Ks)
    have hy : t⁻¹ x ≠ 0 := (map_ne_zero _).2 hx
    have hσ' : s (t⁻¹ x) / t⁻¹ x - 1 ∈ A.nonunits := hσ _ hy
    have htx : t (t⁻¹ x) = x := by rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
    change t (s (t⁻¹ x)) / x - 1 ∈ A.nonunits
    rw [show t (s (t⁻¹ x)) / x - 1 = t (s (t⁻¹ x) / t⁻¹ x - 1) by
      rw [map_sub, map_div₀, map_one, htx]]
    obtain h | h := (A.mem_nonunits_iff_or).1 hσ'
    · rw [h, map_zero]; exact ZeroMemClass.zero_mem _
    · refine (A.mem_nonunits_iff_or).2 (Or.inr fun h' => h ?_)
      have h'' := (A.subMulAction K).smul_mem ((τ : A.decompositionSubgroup K)⁻¹) h'
      rw [← map_inv₀] at h''
      rw [← inv_smul_smul (τ : A.decompositionSubgroup K) (s (t⁻¹ x) / t⁻¹ x - 1)⁻¹]
      exact h''

variable {K A}

/-- The tame character `t_K : I_K^t = I_K / P_K → ∏_{ℓ ≠ p} ℤ_ℓ(1)`,
`σ ↦ (σ(ϖ^{1/ℓⁿ}) / ϖ^{1/ℓⁿ})_{ℓ, n}`. Here `ϖ` is a uniformiser of `K` (an irreducible element
of `A ∩ K`), `c ℓ = (ϖ^{1/ℓⁿ})ₙ` is a compatible system of its `ℓ`-power roots in `K^s`, and `ℓ`
runs over the primes invertible in `A`. Its `ℓ`-component on `I_K` is the `ℓ`-adic tame
character `ValuationSubring.tameCharacter`. It is a homomorphism because `I_K` fixes the
prime-to-`p` roots of unity. It kills `P_K` because a prime-to-`p` root of unity `≡ 1 mod 𝔪_A`
is `1`.
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, p. 111, unnumbered (cited
from [43, 1.3]).
Catalogue: nt-con-tame-character-grothendieck-s-canonical-isomorphism-on-tame. -/
def tameInertiaCharacter {ϖ : A.comap (algebraMap K Ks)} (hϖ : Irreducible ϖ)
    (c : ∀ ℓ : {ℓ : ℕ // ℓ.Prime ∧ IsUnit (ℓ : A)},
      PerfectoidTilt.CompatibleRoots Ks ℓ (algebraMap K Ks ϖ)) :
    A.inertiaSubgroup K ⧸ A.wildInertiaSubgroup K →*
      ∀ ℓ : {ℓ : ℕ // ℓ.Prime ∧ IsUnit (ℓ : A)},
        MonoidHom.mker (PerfectoidTilt.sharp (R := Ks) (p := (ℓ : ℕ))) := by
  have hϖ0 : algebraMap K Ks ϖ ≠ 0 := (map_ne_zero _).2 fun h => hϖ.ne_zero (Subtype.ext h)
  have hN0 (ℓ : {ℓ : ℕ // ℓ.Prime ∧ IsUnit (ℓ : A)}) (n : ℕ) : (ℓ : ℕ) ^ n ≠ 0 :=
    pow_ne_zero n ℓ.2.1.ne_zero
  have hr (ℓ : {ℓ : ℕ // ℓ.Prime ∧ IsUnit (ℓ : A)}) (n : ℕ) : (c ℓ).root n ≠ 0 := fun h =>
    hϖ0 (by rw [← (c ℓ).root_pow_pow n, h, zero_pow (hN0 ℓ n)])
  have key (ℓ : {ℓ : ℕ // ℓ.Prime ∧ IsUnit (ℓ : A)}) (n : ℕ) (ξ : Ks) (hξN : ξ ^ (ℓ : ℕ) ^ n = 1)
      (hξ : ξ - 1 ∈ A.nonunits) : ξ = 1 := by
    have hA : ξ ∈ A := by
      have := AddMemClass.add_mem (A.nonunits_subset hξ : ξ - 1 ∈ A) A.one_mem
      rwa [sub_add_cancel] at this
    let η : A := ⟨ξ, hA⟩
    have hη : η - 1 ∈ IsLocalRing.maximalIdeal A := (A.coe_mem_nonunits_iff (a := η - 1)).1 hξ
    by_contra hne
    have hsum : ∑ i ∈ Finset.range ((ℓ : ℕ) ^ n), η ^ i = 0 := by
      have h := geom_sum_mul η ((ℓ : ℕ) ^ n)
      rw [show η ^ (ℓ : ℕ) ^ n = 1 from Subtype.ext (by push_cast; exact hξN), sub_self] at h
      exact (mul_eq_zero.1 h).resolve_right
        (sub_ne_zero.2 fun h => hne (congrArg Subtype.val h))
    have hu : IsUnit (((ℓ : ℕ) ^ n : ℕ) : A) := by rw [Nat.cast_pow]; exact ℓ.2.2.pow n
    refine (IsLocalRing.mem_maximalIdeal _).1 ?_ hu
    have e : (((ℓ : ℕ) ^ n : ℕ) : A) = ∑ i ∈ Finset.range ((ℓ : ℕ) ^ n),
        -((∑ j ∈ Finset.range i, η ^ j) * (η - 1)) := by
      simp only [geom_sum_mul, neg_sub, Finset.sum_sub_distrib, hsum, Finset.sum_const,
        Finset.card_range, nsmul_one, sub_zero]
    rw [e]
    exact Ideal.sum_mem _ fun i _ => (Ideal.neg_mem_iff _).2 (Ideal.mul_mem_left _ _ hη)
  have hfix (σ : A.inertiaSubgroup K) (ℓ : {ℓ : ℕ // ℓ.Prime ∧ IsUnit (ℓ : A)}) (n : ℕ) (ζ : Ks)
      (hζ : ζ ^ (ℓ : ℕ) ^ n = 1) : ((σ : A.decompositionSubgroup K) : Ks ≃ₐ[K] Ks) ζ = ζ := by
    have hζ0 : ζ ≠ 0 := by
      rintro rfl; rw [zero_pow (hN0 ℓ n)] at hζ; exact zero_ne_one hζ
    have hinv : ζ⁻¹ = ζ ^ ((ℓ : ℕ) ^ n - 1) :=
      (eq_inv_of_mul_eq_one_left (by rw [pow_sub_one_mul (hN0 ℓ n), hζ])).symm
    have hmem : ζ ∈ A ∧ ζ⁻¹ ∈ A := by
      rcases A.mem_or_inv_mem ζ with h | h
      · exact ⟨h, hinv ▸ _root_.pow_mem h _⟩
      · refine ⟨?_, h⟩
        have := _root_.pow_mem h ((ℓ : ℕ) ^ n - 1); rwa [inv_pow, ← hinv, inv_inv] at this
    let η : A := ⟨ζ, hmem.1⟩
    have hres : IsLocalRing.residue A ((σ : A.decompositionSubgroup K) • η) =
        IsLocalRing.residue A η :=
      DFunLike.congr_fun (MonoidHom.mem_ker.1 σ.2) (IsLocalRing.residue A η)
    have hm : ((σ : A.decompositionSubgroup K) • η - η) * ⟨ζ⁻¹, hmem.2⟩ ∈
        IsLocalRing.maximalIdeal A := Ideal.mul_mem_right _ _
      ((IsLocalRing.residue_eq_zero_iff _).1 (by rw [map_sub, hres, sub_self]))
    refine (div_eq_one_iff_eq hζ0).1 (key ℓ n _ ?_ ?_)
    · rw [div_pow, ← map_pow, hζ, map_one, div_one]
    · rw [div_sub_one hζ0, div_eq_mul_inv]; exact A.coe_mem_nonunits_iff.2 hm
  let f : A.inertiaSubgroup K → ∀ ℓ : {ℓ : ℕ // ℓ.Prime ∧ IsUnit (ℓ : A)},
      MonoidHom.mker (PerfectoidTilt.sharp (R := Ks) (p := (ℓ : ℕ))) := fun σ ℓ =>
    ⟨(A.tameCharacter hϖ (c ℓ) σ).1, (A.tameCharacter hϖ (c ℓ) σ).2⟩
  have ext (a b : ∀ ℓ : {ℓ : ℕ // ℓ.Prime ∧ IsUnit (ℓ : A)},
      MonoidHom.mker (PerfectoidTilt.sharp (R := Ks) (p := (ℓ : ℕ))))
      (h : ∀ ℓ n, (a ℓ : PerfectoidTilt Ks ℓ).1 n = (b ℓ : PerfectoidTilt Ks ℓ).1 n) : a = b :=
    funext fun ℓ => Subtype.ext (Subtype.ext (funext (h ℓ)))
  refine QuotientGroup.lift _ { toFun := f, map_one' := ?_, map_mul' := ?_ } ?_
  · refine ext _ _ fun ℓ n => ?_
    change (c ℓ).root n * ((c ℓ).root n)⁻¹ = 1
    exact mul_inv_cancel₀ (hr ℓ n)
  · intro σ τ
    refine ext _ _ fun ℓ n => ?_
    let s : Ks ≃ₐ[K] Ks := ((σ : A.decompositionSubgroup K) : Ks ≃ₐ[K] Ks)
    let t : Ks ≃ₐ[K] Ks := ((τ : A.decompositionSubgroup K) : Ks ≃ₐ[K] Ks)
    change s (t ((c ℓ).root n)) * ((c ℓ).root n)⁻¹ =
      s ((c ℓ).root n) * ((c ℓ).root n)⁻¹ * (t ((c ℓ).root n) * ((c ℓ).root n)⁻¹)
    have hz := hfix σ ℓ n (t ((c ℓ).root n) * ((c ℓ).root n)⁻¹) (by
      rw [mul_pow, inv_pow, ← map_pow, (c ℓ).root_pow_pow, AlgEquiv.commutes,
        mul_inv_cancel₀ hϖ0])
    rw [map_mul, map_inv₀] at hz
    have hs : s (t ((c ℓ).root n)) = t ((c ℓ).root n) * ((c ℓ).root n)⁻¹ * s ((c ℓ).root n) := by
      rw [← hz, inv_mul_cancel_right₀ ((map_ne_zero s).2 (hr ℓ n))]
    rw [hs]; ring
  · intro σ hσ
    refine ext _ _ fun ℓ n => ?_
    change ((σ : A.decompositionSubgroup K) : Ks ≃ₐ[K] Ks) ((c ℓ).root n) *
      ((c ℓ).root n)⁻¹ = 1
    rw [← div_eq_mul_inv]
    refine key ℓ n _ ?_ (hσ _ (hr ℓ n))
    rw [div_pow, ← map_pow, (c ℓ).root_pow_pow, AlgEquiv.commutes, div_self hϖ0]

end ValuationSubring
