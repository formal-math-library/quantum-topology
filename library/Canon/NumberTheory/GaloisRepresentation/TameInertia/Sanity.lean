import Canon.NumberTheory.GaloisRepresentation.TameInertia
import Canon.NumberTheory.LocalField.Inertia
import Canon.NumberTheory.LocalField.HenselianTrait.Sanity
import Canon.NumberTheory.LocalField.TameInertia.Sanity

open PerfectoidTilt

namespace TameInertiaSanity

/-- The valuation ring `{x | ‖x‖ ≤ 1}` of `ℚ̄_p`, that of the spectral norm. -/
noncomputable abbrev padicIntegers (p : ℕ) [Fact p.Prime] : ValuationSubring (PadicAlgCl p) :=
  (Valued.v : Valuation (PadicAlgCl p) NNReal).valuationSubring

/-- Non-instance: when `2` is a unit of `A`, an inertia element with `σ(x) = -x` for some
`x ≠ 0` is not wild (`σ(x)/x - 1 = -2` is a unit of `A`, not in `𝔪_A`). Fails for a `P_K`
taken to be all of `I_K`, or whose condition is read modulo `A` instead of `𝔪_A`.
Catalogue: nt-con-tame-character-grothendieck-s-canonical-isomorphism-on-tame. -/
theorem not_mem_wildInertiaSubgroup_of_apply_eq_neg {K Ks : Type*} [Field K] [Field Ks]
    [Algebra K Ks] (A : ValuationSubring Ks) (h2 : IsUnit (2 : A)) (σ : A.inertiaSubgroup K)
    {x : Ks} (hx : x ≠ 0) (hσx : ((σ : A.decompositionSubgroup K) : Ks ≃ₐ[K] Ks) x = -x) :
    σ ∉ A.wildInertiaSubgroup K := by
  intro hσ
  have h : ((σ : A.decompositionSubgroup K) : Ks ≃ₐ[K] Ks) x / x - 1 ∈ A.nonunits := hσ x hx
  rw [hσx, neg_div, div_self hx, show (-1 - 1 : Ks) = ((-2 : A) : Ks) by
      rw [show ((-2 : A) : Ks) = -2 from (map_neg A.subtype 2).trans
        (congrArg _ (map_ofNat A.subtype 2))]; ring,
    A.coe_mem_nonunits_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at h
  exact h h2.neg

/-- The non-units of `padicIntegers p` are the open unit ball. -/
theorem mem_nonunits_padicIntegers_iff (p : ℕ) [Fact p.Prime] (z : PadicAlgCl p) :
    z ∈ (padicIntegers p).nonunits ↔ ‖z‖ < 1 := by
  rw [ValuationSubring.mem_nonunits_iff, ← map_one (padicIntegers p).valuation,
    ← (Valuation.isEquiv_valuation_valuationSubring _).lt_iff_lt, map_one,
    PadicAlgCl.valuation_def, ← NNReal.coe_lt_coe, coe_nnnorm, NNReal.coe_one]

/-- Degenerate (boundary of the index set of `t_K`): over `ℚ̄_p` with the valuation ring of its
spectral norm, a prime `ℓ` is invertible in `A` iff `ℓ ≠ p`, so the module's requirement that `ℓ`
be a unit in `A` amounts to the source's condition `ℓ ≠ p`. Fails for an index set that keeps
`p`, or drops every prime.
Catalogue: nt-con-tame-character-grothendieck-s-canonical-isomorphism-on-tame. -/
theorem isUnit_natCast_padicIntegers_iff (p : ℕ) [Fact p.Prime] {ℓ : ℕ} (hℓ : ℓ.Prime) :
    IsUnit (ℓ : padicIntegers p) ↔ ℓ ≠ p := by
  rw [← not_iff_not, not_not, ← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal,
    ← ValuationSubring.coe_mem_nonunits_iff, mem_nonunits_padicIntegers_iff]
  push_cast
  rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), PadicAlgCl.norm_extends,
    Padic.norm_natCast_lt_one_iff, Nat.prime_dvd_prime_iff_eq (Fact.out) hℓ, eq_comm]

/-- Over `ℚ_p`, with `ℚ̄_p` and the valuation ring of its spectral norm, an inertia element is
wild (`σ(x)/x ≡ 1 mod 𝔪`) iff it lies in the library's `P_p = PadicAlgCl.wildInertia p`, i.e.
`‖σx - x‖ < ‖x‖` for every `x ≠ 0`.
Catalogue: nt-con-tame-character-grothendieck-s-canonical-isomorphism-on-tame. -/
theorem mem_wildInertiaSubgroup_padicAlgCl_iff (p : ℕ) [Fact p.Prime]
    (σ : (padicIntegers p).inertiaSubgroup ℚ_[p]) :
    σ ∈ (padicIntegers p).wildInertiaSubgroup ℚ_[p] ↔
      ((σ : (padicIntegers p).decompositionSubgroup ℚ_[p]) : Gal(PadicAlgCl p/ℚ_[p])) ∈
        PadicAlgCl.wildInertia p := by
  have hv : ∀ z : PadicAlgCl p, z ∈ (padicIntegers p).nonunits ↔ ‖z‖ < 1 := fun z => by
    rw [ValuationSubring.mem_nonunits_iff, ← map_one (padicIntegers p).valuation,
      ← (Valuation.isEquiv_valuation_valuationSubring _).lt_iff_lt, map_one,
      PadicAlgCl.valuation_def, ← NNReal.coe_lt_coe, coe_nnnorm, NNReal.coe_one]
  show (∀ x : PadicAlgCl p, x ≠ 0 → _) ↔ ∀ x : PadicAlgCl p, x ≠ 0 → _
  refine forall_congr' fun x => imp_congr_right fun hx => ?_
  rw [hv, div_sub_one hx, norm_div, div_lt_one (norm_pos_iff.2 hx)]
  rfl

/-- For `τ ∈ G_{ℚ_p}`, the norm form of wildness (`‖τx - x‖ < ‖x‖` for `x ≠ 0`) is the
form `τ(x) = x(1 + m)`, `m ∈ 𝔪ₛ`, on the nonzero `x` of `𝒪ₛ = integralClosure ℤ_p ℚ̄_p`. -/
theorem norm_wild_iff_integralClosure (p : ℕ) [Fact p.Prime] (τ : Gal(PadicAlgCl p/ℚ_[p])) :
    (∀ x : PadicAlgCl p, x ≠ 0 → ‖τ x - x‖ < ‖x‖) ↔
      ∀ x : integralClosure ℤ_[p] (PadicAlgCl p), x ≠ 0 →
        ∃ m ∈ IsLocalRing.integralClosureMaximalIdeal ℤ_[p] (PadicAlgCl p),
          τ • x = x * (1 + m) := by
  have hint (y : PadicAlgCl p) (hy : ‖y‖ ≤ 1) : IsIntegral ℤ_[p] y :=
    (PadicAlgCl.isIntegral_padicInt_iff p y).2 hy
  constructor
  · intro h x hx
    have hx0 : (x : PadicAlgCl p) ≠ 0 := fun h0 => hx (Subtype.ext h0)
    have hm : ‖τ x / x - 1‖ < 1 := by
      rw [div_sub_one hx0, norm_div, div_lt_one (norm_pos_iff.2 hx0)]; exact h x hx0
    refine ⟨⟨_, hint _ hm.le⟩, (PadicAlgCl.mem_integralClosureMaximalIdeal_iff p _).2 hm,
      Subtype.ext ?_⟩
    change τ (x : PadicAlgCl p) = x * (1 + (τ x / x - 1))
    field_simp; ring
  · intro h
    have hle (y : PadicAlgCl p) (hy0 : y ≠ 0) (hy : ‖y‖ ≤ 1) : ‖τ y - y‖ < ‖y‖ := by
      obtain ⟨m, hm, e⟩ := h ⟨y, hint y hy⟩ fun h0 => hy0 (congrArg Subtype.val h0)
      have e' : τ y - y = y * m := by
        have := congrArg Subtype.val e
        change τ y = y * (1 + (m : PadicAlgCl p)) at this
        rw [this]; ring
      rw [e', norm_mul]
      exact mul_lt_of_lt_one_right (norm_pos_iff.2 hy0)
        ((PadicAlgCl.mem_integralClosureMaximalIdeal_iff p _).1 hm)
    intro x hx
    rcases le_or_gt ‖x‖ 1 with hx1 | hx1
    · exact hle x hx hx1
    · have hxi : ‖x⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hx1.le
      have h' := hle x⁻¹ (inv_ne_zero hx) hxi
      have hτ : ‖τ x‖ = ‖x‖ := (spectralNorm_eq_of_equiv τ x).symm
      have hτx : τ x ≠ 0 := (map_ne_zero τ).2 hx
      have e : τ x - x = τ x * x * -(τ x⁻¹ - x⁻¹) := by
        rw [map_inv₀]; field_simp; ring
      rw [e, norm_mul, norm_mul, norm_neg, hτ]
      have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
      calc ‖x‖ * ‖x‖ * ‖τ x⁻¹ - x⁻¹‖ < ‖x‖ * ‖x‖ * ‖x⁻¹‖ :=
            mul_lt_mul_of_pos_left h' (mul_pos hx0 hx0)
        _ = ‖x‖ := by rw [norm_inv]; field_simp

/-- Over the henselian trait `ℤ_p`, the library's `HenselianLocalRing.wildInertiaGroup`
(rt-def-wild-inertia-subgroup) is `PadicAlgCl.wildInertia p` (nt-def-wild-inertia-group). -/
theorem wildInertiaGroup_padicInt_eq_wildInertia (p : ℕ) [Fact p.Prime] :
    HenselianLocalRing.wildInertiaGroup ℤ_[p] ℚ_[p] (PadicAlgCl p) = PadicAlgCl.wildInertia p := by
  ext τ
  rw [HenselianLocalRing.mem_wildInertiaGroup_iff]
  constructor
  · rintro ⟨h, -⟩
    exact (norm_wild_iff_integralClosure p τ).2 h
  · intro h
    exact ⟨(norm_wild_iff_integralClosure p τ).1 h,
      (norm_wild_iff_integralClosure p τ⁻¹).1 (inv_mem h)⟩

/-- Agreement with the library's wild inertia of a henselian trait
(`Canon.NumberTheory.LocalField.TameInertia`, rt-def-wild-inertia-subgroup): for `R = ℤ_p`,
`K = ℚ_p`, `K^s = ℚ̄_p` and `A` the valuation ring of the spectral norm (which is
`integralClosure ℤ_p ℚ̄_p`, with `𝔪_A` the radical of `p·𝒪ₛ`), `P_K` is the pull-back to
`I_K ⊂ D_A ⊂ G_{ℚ_p}` of `HenselianLocalRing.wildInertiaGroup ℤ_p ℚ_p ℚ̄_p`.
Catalogue: nt-con-tame-character-grothendieck-s-canonical-isomorphism-on-tame. -/
theorem wildInertiaSubgroup_padicAlgCl_eq_comap_wildInertiaGroup (p : ℕ) [Fact p.Prime] :
    (padicIntegers p).wildInertiaSubgroup ℚ_[p] =
      (HenselianLocalRing.wildInertiaGroup ℤ_[p] ℚ_[p] (PadicAlgCl p)).comap
        (((padicIntegers p).decompositionSubgroup ℚ_[p]).subtype.comp
          ((padicIntegers p).inertiaSubgroup ℚ_[p]).subtype) := by
  ext σ
  rw [Subgroup.mem_comap, wildInertiaGroup_padicInt_eq_wildInertia]
  exact mem_wildInertiaSubgroup_padicAlgCl_iff p σ

/-- The roots `ϖ^{1/ℓⁿ}` of a nonzero `ϖ` are nonzero. -/
private theorem root_ne_zero {Ks : Type*} [Field Ks] {K : Type*} [Field K] [Algebra K Ks]
    {ℓ : ℕ} (hℓ : ℓ ≠ 0) {a : K} (ha : a ≠ 0) (x : CompatibleRoots Ks ℓ (algebraMap K Ks a))
    (n : ℕ) : x.root n ≠ 0 := fun h =>
  ha ((map_eq_zero _).1 (by rw [← x.root_pow_pow n, h, zero_pow (pow_ne_zero n hℓ)]))

section Character

variable {K Ks : Type*} [Field K] [Field Ks] [Algebra K Ks] (A : ValuationSubring Ks)
  {ϖ : A.comap (algebraMap K Ks)} (hϖ : Irreducible ϖ)
  (c : ∀ ℓ : {ℓ : ℕ // ℓ.Prime ∧ IsUnit (ℓ : A)}, CompatibleRoots Ks ℓ (algebraMap K Ks ϖ))

/-- The source's defining equation of `t_K`: for `σ ∈ I_K`,
`σ(ϖ^{1/ℓⁿ}) = t_K(σ)_{ℓ,n} · ϖ^{1/ℓⁿ}`, with `t_K(σ)` on the left of the root (not its
inverse, not the trivial character).
Catalogue: nt-con-tame-character-grothendieck-s-canonical-isomorphism-on-tame. -/
theorem apply_root_eq_tameInertiaCharacter_mul (σ : A.inertiaSubgroup K)
    (ℓ : {ℓ : ℕ // ℓ.Prime ∧ IsUnit (ℓ : A)}) (n : ℕ) :
    ((σ : A.decompositionSubgroup K) : Ks ≃ₐ[K] Ks) ((c ℓ).root n) =
      (A.tameInertiaCharacter hϖ c (QuotientGroup.mk σ) ℓ : PerfectoidTilt Ks ℓ).1 n *
        (c ℓ).root n := by
  have hr := root_ne_zero ℓ.2.1.ne_zero (fun h => hϖ.ne_zero (Subtype.ext h)) (c ℓ) n
  change _ = ((σ : A.decompositionSubgroup K) : Ks ≃ₐ[K] Ks) ((c ℓ).root n) *
    ((c ℓ).root n)⁻¹ * (c ℓ).root n
  rw [inv_mul_cancel_right₀ hr]

/-- The kernel of `t_K` on `I_K`: `t_K(σ) = 1` iff `σ` fixes every chosen root `ϖ^{1/ℓⁿ}`.
Catalogue: nt-con-tame-character-grothendieck-s-canonical-isomorphism-on-tame. -/
theorem tameInertiaCharacter_eq_one_iff (σ : A.inertiaSubgroup K) :
    A.tameInertiaCharacter hϖ c (QuotientGroup.mk σ) = 1 ↔
      ∀ ℓ n, ((σ : A.decompositionSubgroup K) : Ks ≃ₐ[K] Ks) ((c ℓ).root n) = (c ℓ).root n := by
  have hr (ℓ : {ℓ : ℕ // ℓ.Prime ∧ IsUnit (ℓ : A)}) (n : ℕ) :=
    root_ne_zero ℓ.2.1.ne_zero (fun h => hϖ.ne_zero (Subtype.ext h)) (c ℓ) n
  constructor
  · intro h ℓ n
    have h1 := congrArg (fun a => (a ℓ : PerfectoidTilt Ks ℓ).1 n) h
    change ((σ : A.decompositionSubgroup K) : Ks ≃ₐ[K] Ks) ((c ℓ).root n) *
      ((c ℓ).root n)⁻¹ = 1 at h1
    exact (mul_inv_eq_one₀ (hr ℓ n)).1 h1
  · intro h
    funext ℓ
    apply Subtype.ext
    apply Subtype.ext
    funext n
    change ((σ : A.decompositionSubgroup K) : Ks ≃ₐ[K] Ks) ((c ℓ).root n) *
      ((c ℓ).root n)⁻¹ = 1
    rw [h ℓ n, mul_inv_cancel₀ (hr ℓ n)]

end Character

end TameInertiaSanity
