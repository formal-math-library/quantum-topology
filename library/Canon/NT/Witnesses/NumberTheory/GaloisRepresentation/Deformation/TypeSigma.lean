import Canon.NumberTheory.GaloisRepresentation.Deformation.TypeSigma
import Canon.NumberTheory.GaloisRepresentation.Deformation.TypeSigma.Sanity
import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.Topology.LocallyConstant.Basic

noncomputable section

open Matrix Matrix.GeneralLinearGroup IsLocalRing
open scoped Valued

namespace NT.Witnesses.NumberTheory.GaloisRepresentation.Deformation.TypeSigma

/-- The fixed places `ι p : ℚ̄ → ℚ̄_p`: a `ℚ`-embedding into the algebraically closed `ℚ̄_p`. -/
def places (p : ℕ) [Fact p.Prime] : AlgebraicClosure ℚ →ₐ[ℚ] PadicAlgCl p :=
  IsAlgClosed.lift

/-- `u ↦ diag(1, u)`, `Rˣ → GL_2(R)`. -/
def diagOneHom (R : Type) [CommRing R] : Rˣ →* GL (Fin 2) R where
  toFun u := ⟨diagonal ![1, (u : R)], diagonal ![1, ((u⁻¹ : Rˣ) : R)],
    by rw [diagonal_mul_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> simp,
    by rw [diagonal_mul_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> simp⟩
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' u v := by
    ext i j; fin_cases i <;> fin_cases j <;> simp

theorem diagOneHom_val {R : Type} [CommRing R] (u : Rˣ) :
    (diagOneHom R u : Matrix (Fin 2) (Fin 2) R) = diagonal ![1, (u : R)] := rfl

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- The `ℓ`-adic cyclotomic character `ε : G_ℚ → ℤ_ℓ^×`. -/
abbrev cyc : Gal(AlgebraicClosure ℚ/ℚ) →* ℤ_[ℓ]ˣ :=
  (cyclotomicCharacter (AlgebraicClosure ℚ) ℓ).comp (MulSemiringAction.toRingAut _ _)

/-- `ρ_R = 1 ⊕ ε_R : G_ℚ → GL_2(R)`, `σ ↦ diag(1, ε(σ))` with `ε` pushed to `R`. -/
def rep (R : Type) [CommRing R] [Algebra ℤ_[ℓ] R] : Gal(AlgebraicClosure ℚ/ℚ) →* GL (Fin 2) R :=
  (diagOneHom R).comp ((Units.map (algebraMap ℤ_[ℓ] R).toMonoidHom).comp (cyc ℓ))

theorem rep_val (R : Type) [CommRing R] [Algebra ℤ_[ℓ] R] (σ : Gal(AlgebraicClosure ℚ/ℚ)) :
    (rep ℓ R σ : Matrix (Fin 2) (Fin 2) R) =
      diagonal ![1, algebraMap ℤ_[ℓ] R (cyc ℓ σ : ℤ_[ℓ])] := rfl

theorem toRingAut_eq {K L : Type} [Field K] [Field L] [Algebra K L] (σ : Gal(L/K)) :
    MulSemiringAction.toRingAut Gal(L/K) L σ = σ.toRingEquiv := rfl

/-- `ε(r(σ)) = ε_{ℚ_ℓ}(σ)` for `σ ∈ G_{ℚ_ℓ}`. -/
theorem cyc_localRestriction (σ : Gal(PadicAlgCl ℓ/ℚ_[ℓ])) :
    cyc ℓ (Rat.localRestriction ℓ (places ℓ) σ) =
      cyclotomicCharacter (PadicAlgCl ℓ) ℓ (MulSemiringAction.toRingAut _ _ σ) := by
  ext1
  refine PadicInt.ext_of_toZModPow.mp fun n ↦ ?_
  rw [MonoidHom.comp_apply, cyclotomicCharacter.toZModPow, cyclotomicCharacter.toZModPow]
  refine (modularCyclotomicCharacter.unique (hc := fun t ht ↦ ?_) ..).symm
  apply (places ℓ).toRingHom.injective
  have ht' : Units.map (places ℓ).toRingHom.toMonoidHom t ∈ rootsOfUnity (ℓ ^ n) _ := by
    rw [mem_rootsOfUnity] at ht ⊢
    rw [← map_pow, ht, map_one]
  have h := modularCyclotomicCharacter.spec (PadicAlgCl ℓ)
    (HasEnoughRootsOfUnity.natCard_rootsOfUnity (PadicAlgCl ℓ) (ℓ ^ n))
    (MulSemiringAction.toRingAut _ _ σ) ht'
  change places ℓ (Rat.localRestriction ℓ (places ℓ) σ t) = places ℓ (t ^ _)
  rw [Rat.localRestriction_commutes, map_pow]
  exact h

section Unramified

variable {p : ℕ} [Fact p.Prime]

theorem norm_eq_one_of_pow_eq_one {ω : PadicAlgCl p} {N : ℕ} (hN : N ≠ 0) (h : ω ^ N = 1) :
    ‖ω‖ = 1 := by
  have := congrArg norm h
  rw [norm_pow, norm_one] at this
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hN).mp this

theorem norm_pow_sub_one_le {ω : PadicAlgCl p} (hω : ‖ω‖ ≤ 1) (i : ℕ) :
    ‖ω ^ i - 1‖ ≤ ‖ω - 1‖ := by
  rw [← mul_geom_sum, norm_mul]
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ ↦ ?_
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) hω

/-- An `ℓ`-th root of unity congruent to `1` modulo `𝔪_{ℚ̄_p}`, `p ≠ ℓ`, is `1`. -/
theorem eq_one_of_pow_prime {ω : PadicAlgCl p} (hpℓ : p ≠ ℓ) (hω : ω ^ ℓ = 1)
    (h : ‖ω - 1‖ < 1) : ω = 1 := by
  by_contra hne
  have hℓ0 : ℓ ≠ 0 := (Fact.out : ℓ.Prime).ne_zero
  have hn1 : ‖ω‖ ≤ 1 := (norm_eq_one_of_pow_eq_one hℓ0 hω).le
  have hsum : ∑ i ∈ Finset.range ℓ, ω ^ i = 0 := by
    have := geom_sum_mul ω ℓ
    rw [hω, sub_self] at this
    exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hne)
  have hle : ‖∑ i ∈ Finset.range ℓ, (ω ^ i - 1)‖ ≤ ‖ω - 1‖ :=
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _)
      fun i _ ↦ norm_pow_sub_one_le hn1 i
  rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    zero_sub, norm_neg] at hle
  have h1 : ‖(ℓ : PadicAlgCl p)‖ = 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), PadicAlgCl.norm_extends,
      Padic.norm_natCast_eq_one_iff]
    exact (Nat.coprime_primes (Fact.out) (Fact.out)).mpr hpℓ
  linarith

/-- An `ℓ^n`-th root of unity congruent to `1` modulo `𝔪_{ℚ̄_p}`, `p ≠ ℓ`, is `1`. -/
theorem eq_one_of_pow_prime_pow {ω : PadicAlgCl p} (hpℓ : p ≠ ℓ) (n : ℕ) (hω : ω ^ ℓ ^ n = 1)
    (h : ‖ω - 1‖ < 1) : ω = 1 := by
  induction n generalizing ω with
  | zero => simpa using hω
  | succ n ih =>
    have hℓ0 : ℓ ^ (n + 1) ≠ 0 := pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero
    have hn1 : ‖ω‖ ≤ 1 := (norm_eq_one_of_pow_eq_one hℓ0 hω).le
    refine eq_one_of_pow_prime ℓ hpℓ (ih ?_ ((norm_pow_sub_one_le hn1 ℓ).trans_lt h)) h
    rw [← pow_mul, ← pow_succ']
    exact hω

theorem norm_lt_one_of_mem_maximalIdeal {x : 𝒪[PadicAlgCl p]} (hx : x ∈ maximalIdeal _) :
    ‖(x : PadicAlgCl p)‖ < 1 := by
  have hx1 : ‖(x : PadicAlgCl p)‖ ≤ 1 := by
    have h : ‖(x : PadicAlgCl p)‖₊ ≤ 1 := x.2
    exact_mod_cast h
  refine lt_of_le_of_ne hx1 fun heq ↦ ?_
  have hx0 : (x : PadicAlgCl p) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at heq; exact zero_ne_one heq
  have hy : ‖(x : PadicAlgCl p)⁻¹‖₊ ≤ 1 := by
    rw [nnnorm_inv, ← NNReal.coe_le_coe, NNReal.coe_inv, coe_nnnorm, heq, inv_one,
      NNReal.coe_one]
  let y : 𝒪[PadicAlgCl p] := ⟨(x : PadicAlgCl p)⁻¹, hy⟩
  have hxy : x * y = 1 := Subtype.ext (mul_inv_cancel₀ hx0)
  exact (mem_maximalIdeal _).mp hx ⟨⟨x, y, hxy, by rw [mul_comm]; exact hxy⟩, rfl⟩

/-- Two `ℓ^n`-th roots of unity of `ℚ̄_p`, `p ≠ ℓ`, congruent modulo `𝔪_{ℚ̄_p}`, are equal. -/
theorem eq_of_norm_sub_lt (hpℓ : p ≠ ℓ) (n : ℕ) {u w : PadicAlgCl p} (hu : u ^ ℓ ^ n = 1)
    (hw : w ^ ℓ ^ n = 1) (h : ‖w - u‖ < 1) : w = u := by
  have hℓn : ℓ ^ n ≠ 0 := pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero
  have hu1 : ‖u‖ = 1 := norm_eq_one_of_pow_eq_one hℓn hu
  have hu0 : u ≠ 0 := by intro h0; rw [h0, norm_zero] at hu1; exact zero_ne_one hu1
  have hω : (w * u⁻¹) ^ ℓ ^ n = 1 := by rw [mul_pow, hw, inv_pow, hu, inv_one, mul_one]
  have hωn : ‖w * u⁻¹ - 1‖ < 1 := by
    rwa [show w * u⁻¹ - 1 = (w - u) * u⁻¹ by field_simp, norm_mul, norm_inv, hu1,
      inv_one, mul_one]
  have := eq_one_of_pow_prime_pow ℓ hpℓ n hω hωn
  rwa [mul_inv_eq_one₀ hu0] at this

/-- `ε` is unramified at `p ≠ ℓ`: trivial on `I_p`. -/
theorem cyc_eq_one_of_mem_inertiaGroup (hpℓ : p ≠ ℓ) {σ : Gal(AlgebraicClosure ℚ/ℚ)}
    (hσ : σ ∈ Rat.inertiaGroup p (places p)) : cyc ℓ σ = 1 := by
  obtain ⟨τ, hτ, e⟩ := hσ
  have hfix : ∀ n, ∀ t : AlgebraicClosure ℚ, t ^ ℓ ^ n = 1 → σ t = t := by
    intro n t ht
    apply (places p).toRingHom.injective
    change places p (σ t) = places p t
    rw [e]
    set u := places p t
    have hu : u ^ ℓ ^ n = 1 := by rw [← map_pow, ht, map_one]
    have hℓn : ℓ ^ n ≠ 0 := pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero
    have hu1 : ‖u‖ = 1 := norm_eq_one_of_pow_eq_one hℓn hu
    let x : 𝒪[PadicAlgCl p] := ⟨u, show ‖u‖₊ ≤ 1 by
      rw [← NNReal.coe_le_coe, coe_nnnorm, hu1, NNReal.coe_one]⟩
    have hτ' : τ ∈ (maximalIdeal 𝒪[PadicAlgCl p]).inertia Gal(PadicAlgCl p/ℚ_[p]) := hτ
    have hm : τ • x - x ∈ maximalIdeal 𝒪[PadicAlgCl p] := AddSubgroup.mem_inertia.mp hτ' x
    have hlt := norm_lt_one_of_mem_maximalIdeal hm
    rw [AddSubgroupClass.coe_sub] at hlt
    have h3 : ((τ • x : 𝒪[PadicAlgCl p]) : PadicAlgCl p) = τ u := rfl
    rw [h3] at hlt
    exact eq_of_norm_sub_lt ℓ hpℓ n hu (by rw [← map_pow, hu, map_one]) hlt
  ext1
  refine PadicInt.ext_of_toZModPow.mp fun n ↦ ?_
  rw [MonoidHom.comp_apply, cyclotomicCharacter.toZModPow, Units.val_one, map_one]
  refine (modularCyclotomicCharacter.unique (hc := fun t ht ↦ ?_) ..).symm
  rw [mem_rootsOfUnity] at ht
  have ht' : (t : AlgebraicClosure ℚ) ^ ℓ ^ n = 1 := by rw [← Units.val_pow_eq_pow_val, ht]; rfl
  change σ t = _
  rw [hfix n _ ht']
  rcases n with _ | n
  · rw [pow_zero, pow_one] at ht'
    rw [ht', one_pow]
  · rw [ZMod.val_one'' (Nat.one_lt_pow (Nat.succ_ne_zero n) (Fact.out : ℓ.Prime).one_lt).ne',
      pow_one]

/-- For `q ≡ 1 mod ℓ`, `q ≠ ℓ`, and `σ ∈ Frob_q ⊂ G_{ℚ_q}`: `ε(r(σ)) ≡ 1 mod ℓ`. -/
theorem residue_cyc_frob {q : ℕ} [Fact q.Prime] (hqℓ : q ≠ ℓ) (hq : q % ℓ = 1)
    {σ : Gal(PadicAlgCl q/ℚ_[q])} (hσ : σ ∈ PadicAlgCl.frobeniusSet q) :
    residue ℤ_[ℓ] (cyc ℓ (Rat.localRestriction q (places q) σ) : ℤ_[ℓ]) = 1 := by
  have hfix : ∀ t : AlgebraicClosure ℚ, t ^ ℓ ^ 1 = 1 →
      Rat.localRestriction q (places q) σ t = t := by
    intro t ht
    apply (places q).toRingHom.injective
    change places q (Rat.localRestriction q (places q) σ t) = places q t
    rw [Rat.localRestriction_commutes]
    set u := places q t
    have hu : u ^ ℓ ^ 1 = 1 := by rw [← map_pow, ht, map_one]
    have hu1 : ‖u‖ = 1 := norm_eq_one_of_pow_eq_one (pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero) hu
    let x : 𝒪[PadicAlgCl q] := ⟨u, show ‖u‖₊ ≤ 1 by
      rw [← NNReal.coe_le_coe, coe_nnnorm, hu1, NNReal.coe_one]⟩
    have hxq : x ^ q = x := by
      apply Subtype.ext
      change u ^ q = u
      rw [pow_one] at hu
      have e : q = ℓ * (q / ℓ) + 1 := by have := Nat.div_add_mod q ℓ; omega
      rw [show u ^ q = u ^ (ℓ * (q / ℓ) + 1) from congrArg (u ^ ·) e, pow_add, pow_mul, hu,
        one_pow, one_mul, pow_one]
    have hres : residue _ (σ • x) = residue _ x := by
      rw [IsLocalRing.ResidueField.residue_smul]
      have := hσ (residue _ x)
      rw [← map_pow, hxq] at this
      exact this
    have hm : σ • x - x ∈ maximalIdeal 𝒪[PadicAlgCl q] := Ideal.Quotient.eq.mp hres
    have hlt := norm_lt_one_of_mem_maximalIdeal hm
    rw [AddSubgroupClass.coe_sub] at hlt
    have h3 : ((σ • x : 𝒪[PadicAlgCl q]) : PadicAlgCl q) = σ u := rfl
    rw [h3] at hlt
    exact eq_of_norm_sub_lt ℓ hqℓ 1 hu (by rw [← map_pow, hu, map_one]) hlt
  have h1 : PadicInt.toZModPow 1 (cyc ℓ (Rat.localRestriction q (places q) σ) : ℤ_[ℓ]) = 1 := by
    rw [MonoidHom.comp_apply, cyclotomicCharacter.toZModPow]
    refine (modularCyclotomicCharacter.unique (hc := fun t ht ↦ ?_) ..).symm
    rw [mem_rootsOfUnity] at ht
    have ht' : (t : AlgebraicClosure ℚ) ^ ℓ ^ 1 = 1 := by
      rw [← Units.val_pow_eq_pow_val, ht]; rfl
    change Rat.localRestriction q (places q) σ t = _
    rw [hfix _ ht', ZMod.val_one'' (by rw [pow_one]; exact (Fact.out : ℓ.Prime).ne_one), pow_one]
  have hker : maximalIdeal ℤ_[ℓ] = RingHom.ker (PadicInt.toZModPow (p := ℓ) 1) := by
    rw [PadicInt.ker_toZModPow, pow_one, PadicInt.maximalIdeal_eq_span_p]
  rw [← map_one (residue ℤ_[ℓ])]
  refine Ideal.Quotient.eq.mpr ?_
  rw [hker, RingHom.mem_ker, map_sub, h1, map_one, sub_self]

end Unramified

/-- On `ℤ_ℓ` the `𝔪`-adic topology is the `ℓ`-adic (metric) topology. -/
theorem isAdic_maximalIdeal : IsAdic (maximalIdeal ℤ_[ℓ]) := by
  have key : ∀ n : ℕ, ((maximalIdeal ℤ_[ℓ] ^ n : Ideal ℤ_[ℓ]) : Set ℤ_[ℓ]) =
      Metric.closedBall 0 ((ℓ : ℝ) ^ (-(n : ℤ))) := by
    intro n; ext x
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow, SetLike.mem_coe,
      ← PadicInt.norm_le_pow_iff_mem_span_pow, Metric.mem_closedBall, dist_zero_right]
  rw [isAdic_iff]
  refine ⟨fun n ↦ ?_, fun s hs ↦ ?_⟩
  · rw [key]
    exact IsUltrametricDist.isOpen_closedBall _
      (zpow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero))
  · obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs
    obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt ℓ hε
    exact ⟨n, (key n).symm ▸ (Metric.closedBall_subset_ball hn).trans hball⟩

theorem adicTopology_padicInt :
    (maximalIdeal ℤ_[ℓ]).adicTopology = (inferInstance : TopologicalSpace ℤ_[ℓ]) :=
  (isAdic_maximalIdeal ℓ).symm

theorem adicTopology_residueField :
    (maximalIdeal (ResidueField ℤ_[ℓ])).adicTopology = ⊥ := by
  let _ : TopologicalSpace (ResidueField ℤ_[ℓ]) := ⊥
  have : DiscreteTopology (ResidueField ℤ_[ℓ]) := ⟨rfl⟩
  rw [maximalIdeal_eq_bot]
  exact (is_bot_adic_iff.mpr this).symm

theorem isClosed_padicInt : letI : TopologicalSpace ℤ_[ℓ] := (maximalIdeal ℤ_[ℓ]).adicTopology
    IsClosed {x : Fin 2 → ℤ_[ℓ] | x 0 = 0} := by
  rw [adicTopology_padicInt]
  exact isClosed_eq (continuous_apply 0) continuous_const

theorem isClosed_residueField :
    letI : TopologicalSpace (ResidueField ℤ_[ℓ]) := (maximalIdeal _).adicTopology
    IsClosed {x : Fin 2 → ResidueField ℤ_[ℓ] | x 0 = 0} := by
  rw [adicTopology_residueField]
  let _ : TopologicalSpace (ResidueField ℤ_[ℓ]) := ⊥
  have : DiscreteTopology (ResidueField ℤ_[ℓ]) := ⟨rfl⟩
  exact isClosed_discrete _

theorem rep_eq_one_of_mem_inertiaGroup (R : Type) [CommRing R] [Algebra ℤ_[ℓ] R] {p : ℕ}
    [Fact p.Prime] (hpℓ : p ≠ ℓ) {σ : Gal(AlgebraicClosure ℚ/ℚ)}
    (hσ : σ ∈ Rat.inertiaGroup p (places p)) : rep ℓ R σ = 1 := by
  rw [rep, MonoidHom.comp_apply, MonoidHom.comp_apply, cyc_eq_one_of_mem_inertiaGroup ℓ hpℓ hσ,
    map_one, map_one]

/-- `ρ_R|_{G_ℓ}` is semi-stable (ordinary: `N = R e₂`, `I_ℓ` acting by `ε` on `N`, trivially on
`R² / N`) with `det = ε` on `I_ℓ`. -/
theorem isSemistableRep_rep (R : Type) [CommRing R] [IsLocalRing R] [Algebra ℤ_[ℓ] R]
    (hN : letI : TopologicalSpace R := (maximalIdeal R).adicTopology
      IsClosed {x : Fin 2 → R | x 0 = 0}) :
    PadicAlgCl.IsSemistableRep ((Units.map (algebraMap ℤ_[ℓ] ℤ_[ℓ]).toMonoidHom).comp
      ((cyclotomicCharacter (PadicAlgCl ℓ) ℓ).comp
        (MulSemiringAction.toRingAut Gal(PadicAlgCl ℓ/ℚ_[ℓ]) (PadicAlgCl ℓ))))
      ((rep ℓ R).comp (Rat.localRestriction ℓ (places ℓ))) := by
  have hdiag : ∀ σ (x : Fin 2 → R), toRepresentation ℤ_[ℓ]
      ((rep ℓ R).comp (Rat.localRestriction ℓ (places ℓ))) σ x =
      ![x 0, algebraMap ℤ_[ℓ] R (cyclotomicCharacter (PadicAlgCl ℓ) ℓ
        (MulSemiringAction.toRingAut _ _ σ) : ℤ_[ℓ]) * x 1] := by
    intro σ x
    ext i
    fin_cases i <;>
      simp [toRepresentation, rep_val, mulVec_diagonal, cyc_localRestriction]
  refine ⟨fun σ _ ↦ ?_, Or.inr ⟨LinearMap.ker (LinearMap.proj 0), hN, ?_, ?_, ?_⟩⟩
  · ext1
    simp [val_det_apply, rep_val, det_diagonal, Fin.prod_univ_two, cyc_localRestriction]
  · intro σ x hx
    rw [LinearMap.mem_ker, LinearMap.proj_apply] at hx ⊢
    rw [hdiag]
    simpa using hx
  · intro σ _ x hx
    rw [LinearMap.mem_ker, LinearMap.proj_apply] at hx
    rw [hdiag]
    ext i
    fin_cases i
    · simp [hx]
    · simp [Algebra.smul_def]
  · intro σ _ x
    rw [LinearMap.mem_ker, LinearMap.proj_apply, Pi.sub_apply, hdiag]
    simp

/-- `ρ̄ = 1 ⊕ ε̄` is semi-stable (general odd or even `ℓ`). -/
theorem isSemistableResidual_rep :
    Rat.IsSemistableResidual ℓ places (rep ℓ (ResidueField ℤ_[ℓ])) where
  semistable := isSemistableRep_rep ℓ _ (isClosed_residueField ℓ)
  card_inertia_dvd p _ hp := by
    rw [(Subgroup.map_eq_bot_iff _).mpr fun σ hσ ↦
      rep_eq_one_of_mem_inertiaGroup ℓ _ hp hσ, Subgroup.card_bot]
    exact one_dvd _

/-- `ℤ_ℓ` is an object of `C_{ℤ_ℓ}`. -/
theorem isCompleteLocalNoetherian_padicInt : Algebra.IsCompleteLocalNoetherian ℤ_[ℓ] ℤ_[ℓ] where
  isLocalRing := inferInstance
  isNoetherianRing := inferInstance
  isAdicComplete := inferInstance
  surjective_residue y := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨a, rfl⟩

/-- `ρ = 1 ⊕ ε : G_ℚ → GL_2(ℤ_ℓ)` is a lifting of `ρ̄ = 1 ⊕ ε̄` of type `{ℓ}`. -/
theorem isLiftingOfTypeSigma_rep :
    Rat.IsLiftingOfTypeSigma ℓ places (rep ℓ (ResidueField ℤ_[ℓ])) {ℓ} (rep ℓ ℤ_[ℓ]) where
  isCompleteLocalNoetherian := isCompleteLocalNoetherian_padicInt ℓ
  continuous := by
    rw [adicTopology_padicInt]
    have hc := cyclotomicCharacter.continuous ℓ ℚ (AlgebraicClosure ℚ)
    refine Continuous.matrix_diagonal (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact continuous_const
    · exact Units.continuous_val.comp hc
  reduction g i j a ha := by
    have h : (rep ℓ (ResidueField ℤ_[ℓ]) g).val i j = residue ℤ_[ℓ] ((rep ℓ ℤ_[ℓ] g).val i j) := by
      fin_cases i <;> fin_cases j <;> simp [rep_val]
    rw [h] at ha
    exact Ideal.Quotient.eq.mp ha.symm
  det_eq g := by
    ext1
    simp [val_det_apply, rep_val, det_diagonal, Fin.prod_univ_two]
  semistable := isSemistableRep_rep ℓ _ (isClosed_padicInt ℓ)
  good h := absurd (Finset.mem_singleton_self ℓ) h
  unramified p _ _ hp _ σ hσ := rep_eq_one_of_mem_inertiaGroup ℓ _ hp hσ
  unipotent p _ _ hp := ⟨1, fun σ hσ ↦ by simp [rep_eq_one_of_mem_inertiaGroup ℓ _ hp hσ]⟩

/-- Example of `Rat.IsSemistableResidual`: `ρ̄ = 1 ⊕ ε̄ : G_ℚ → GL_2(𝔽_3)`
(`k = ResidueField ℤ_3`), the reduction of `ℤ_3 ⊕ ℤ_3(1)`: ordinary at `3`, unramified at every
`p ≠ 3`, nontrivial (`rep_residueField_three_ne_one`). -/
theorem isSemistableResidual_three :
    Rat.IsSemistableResidual 3 places (rep 3 (ResidueField ℤ_[3])) :=
  isSemistableResidual_rep 3

/-- Example of `Rat.IsLiftingOfTypeSigma`: `ρ = 1 ⊕ ε : G_ℚ → GL_2(ℤ_3)`, the `3`-adic Tate
module of `μ_{3^∞} × ℚ_3/ℤ_3`, a lifting of `ρ̄ = 1 ⊕ ε̄` of type `Σ = {3}` (`R = O = ℤ_3`). -/
theorem isLiftingOfTypeSigma_three :
    Rat.IsLiftingOfTypeSigma 3 places (rep 3 (ResidueField ℤ_[3])) {3} (rep 3 ℤ_[3]) :=
  isLiftingOfTypeSigma_rep 3

/-- The permutation matrix `(0, 1; 1, 0) ∈ GL_2(R)`. -/
def swapGL (R : Type) [CommRing R] : GL (Fin 2) R :=
  ⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by simp [one_fin_two], by simp [one_fin_two]⟩

open IntermediateField in
/-- The elements of `Gal(L/F)` fixing every `n`-th root of unity contain an open subgroup
(the fixer of `F(ζ_n)`). -/
theorem exists_isOpen_fix_pow_eq_one (F L : Type) [Field F] [Field L] [Algebra F L] (n : ℕ)
    [NeZero n] [HasEnoughRootsOfUnity L n] :
    ∃ H : Subgroup Gal(L/F), IsOpen (H : Set Gal(L/F)) ∧
      ∀ σ ∈ H, ∀ t : L, t ^ n = 1 → σ t = t := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot L n
  have : FiniteDimensional F F⟮ζ⟯ :=
    adjoin.finiteDimensional ((hζ.isIntegral (Nat.pos_of_neZero n)).tower_top)
  refine ⟨F⟮ζ⟯.fixingSubgroup, F⟮ζ⟯.fixingSubgroup_isOpen, fun σ hσ t ht ↦ ?_⟩
  obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one ht
  exact hσ ⟨ζ ^ i, pow_mem (mem_adjoin_simple_self F ζ) _⟩

open scoped Pointwise in
/-- A function on a topological group invariant under right translation by an open subgroup is
continuous (it is locally constant). -/
theorem continuous_of_mul_right_eq {G X : Type} [Group G] [TopologicalSpace G]
    [ContinuousMul G] [TopologicalSpace X] (f : G → X) (H : Subgroup G)
    (hH : IsOpen (H : Set G)) (hf : ∀ g, ∀ h ∈ H, f (g * h) = f g) : Continuous f := by
  refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_exists_open f).2 fun g ↦
    ⟨g • (H : Set G), hH.leftCoset g, ⟨1, H.one_mem, mul_one g⟩, ?_⟩)
  rintro _ ⟨h, hh, rfl⟩
  exact hf g h hh

/-- `7` is prime (instance for `ℤ/7`). -/
instance fact_prime_seven : Fact (Nat.Prime 7) := ⟨by norm_num⟩

/-- `1 < 9` (instance: `ℤ/9` is nontrivial). -/
instance fact_one_lt_nine : Fact (1 < 9) := ⟨by norm_num⟩

/-- `ℤ/9` is a local ring (an Artinian object of `C_{ℤ_3}`). -/
instance isLocalRing_zmod_nine : IsLocalRing (ZMod 9) :=
  IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a ↦ by
    have h : ∀ a : ZMod 9, (∃ b, a * b = 1) ∨ ∃ b, (1 - a) * b = 1 := by decide
    rcases h a with ⟨b, hb⟩ | ⟨b, hb⟩
    · exact Or.inl (IsUnit.of_mul_eq_one _ hb)
    · exact Or.inr (IsUnit.of_mul_eq_one _ hb)

/-- The values of the cubic character `(ℤ/7)^× → μ_3(ℤ/9) = {1, 4, 7}`, `3 ↦ 4`. -/
def cubeTable (x : ZMod 7) : ZMod 9 :=
  if x = 1 ∨ x = 6 then 1 else if x = 3 ∨ x = 4 then 4 else if x = 0 then 0 else 7

theorem cubeTable_mul_inv (u : (ZMod 7)ˣ) : cubeTable u * cubeTable ↑u⁻¹ = 1 := by
  have h : ∀ x y : ZMod 7, x * y = 1 → cubeTable x * cubeTable y = 1 := by decide
  exact h _ _ u.mul_inv

theorem cubeTable_mul (u v : (ZMod 7)ˣ) :
    cubeTable (↑u * ↑v) = cubeTable u * cubeTable v := by
  have h : ∀ x y : ZMod 7, x ≠ 0 → y ≠ 0 → cubeTable (x * y) = cubeTable x * cubeTable y := by
    decide
  exact h _ _ u.ne_zero v.ne_zero

/-- The cubic character `(ℤ/7)^× → (ℤ/9)^×`, `3 ↦ 4` (`4` has order `3` in `(ℤ/9)^×`). -/
def cubeChar : (ZMod 7)ˣ →* (ZMod 9)ˣ where
  toFun u := ⟨cubeTable u, cubeTable ↑u⁻¹, cubeTable_mul_inv u,
    by rw [mul_comm]; exact cubeTable_mul_inv u⟩
  map_one' := Units.ext (by decide)
  map_mul' u v := Units.ext (by simp only [Units.val_mul]; exact cubeTable_mul u v)

theorem cubeChar_pow_three (u : (ZMod 7)ˣ) : cubeChar u ^ 3 = 1 := by
  have h : ∀ x : ZMod 7, x ≠ 0 → cubeTable x ^ 3 = 1 := by decide
  exact Units.ext (by rw [Units.val_pow_eq_pow_val]; exact h _ u.ne_zero)

/-- `ψ : Δ_7 → (ℤ/9)^×` for `ℓ = 3`, induced by `cubeChar` (which kills `((ℤ/7)^×)^{3^6}`). -/
def cubeCharΔ : Rat.taylorWilesGroup 3 7 →* (ZMod 9)ˣ :=
  QuotientGroup.lift _ cubeChar (by
    rintro _ ⟨y, rfl⟩
    rw [MonoidHom.mem_ker, powMonoidHom_apply, map_pow,
      show 3 ^ (7 - 1) = 3 * 243 by norm_num, pow_mul, cubeChar_pow_three, one_pow])

/-- `ξ_Q = ψ ∘ χ_7 : G_ℚ → Δ_7 → (ℤ/9)^×`, factoring through the Taylor–Wiles character `χ_Q`. -/
def xiQ : Gal(AlgebraicClosure ℚ/ℚ) →* (ZMod 9)ˣ :=
  cubeCharΔ.comp (Rat.taylorWilesCharacter 3 7)

/-- `ρ = 1 ⊕ ξ_Q : G_ℚ → GL_2(ℤ/9)`. -/
def twRep : Gal(AlgebraicClosure ℚ/ℚ) →* GL (Fin 2) (ZMod 9) :=
  (diagOneHom (ZMod 9)).comp xiQ

theorem twRep_val (σ : Gal(AlgebraicClosure ℚ/ℚ)) :
    (twRep σ : Matrix (Fin 2) (Fin 2) (ZMod 9)) = diagonal ![1, (xiQ σ : ZMod 9)] := rfl

theorem xiQ_eq_one_of_fix {σ : Gal(AlgebraicClosure ℚ/ℚ)}
    (h : ∀ t : AlgebraicClosure ℚ, t ^ 7 = 1 → σ t = t) : xiQ σ = 1 := by
  rw [xiQ, MonoidHom.comp_apply, Rat.taylorWilesCharacter_eq_one 7 σ h, map_one]

/-- Every value of `ξ_Q` is `≡ 1 mod 3`: `ξ̄_Q = 1`. -/
theorem residue_xiQ (σ : Gal(AlgebraicClosure ℚ/ℚ)) :
    residue (ZMod 9) (xiQ σ : ZMod 9) = 1 := by
  obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (Rat.taylorWilesCharacter 3 7 σ)
  have hx : (xiQ σ : ZMod 9) = cubeTable a := by
    rw [xiQ, MonoidHom.comp_apply, ← ha, cubeCharΔ, QuotientGroup.lift_mk]
    rfl
  have h : ∀ x : ZMod 7, x ≠ 0 → (cubeTable x - 1) ^ 2 = 0 := by decide
  rw [hx, ← map_one (residue (ZMod 9))]
  refine Ideal.Quotient.eq.mpr ((mem_maximalIdeal _).mpr fun hu ↦ ?_)
  have h0 := (hu.pow 2)
  rw [h _ a.ne_zero, isUnit_zero_iff] at h0
  exact absurd h0 (by decide)

/-- A `σ ∈ I_p`, `p ≠ ℓ`, fixes every `ℓ^n`-th root of unity. -/
theorem fix_of_mem_inertiaGroup {p : ℕ} [Fact p.Prime] (hpℓ : p ≠ ℓ)
    {σ : Gal(AlgebraicClosure ℚ/ℚ)} (hσ : σ ∈ Rat.inertiaGroup p (places p)) (n : ℕ)
    (t : AlgebraicClosure ℚ) (ht : t ^ ℓ ^ n = 1) : σ t = t := by
  obtain ⟨τ, hτ, e⟩ := hσ
  apply (places p).toRingHom.injective
  change places p (σ t) = places p t
  rw [e]
  set u := places p t
  have hu : u ^ ℓ ^ n = 1 := by rw [← map_pow, ht, map_one]
  have hℓn : ℓ ^ n ≠ 0 := pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero
  have hu1 : ‖u‖ = 1 := norm_eq_one_of_pow_eq_one hℓn hu
  let x : 𝒪[PadicAlgCl p] := ⟨u, show ‖u‖₊ ≤ 1 by
    rw [← NNReal.coe_le_coe, coe_nnnorm, hu1, NNReal.coe_one]⟩
  have hτ' : τ ∈ (maximalIdeal 𝒪[PadicAlgCl p]).inertia Gal(PadicAlgCl p/ℚ_[p]) := hτ
  have hm : τ • x - x ∈ maximalIdeal 𝒪[PadicAlgCl p] := AddSubgroup.mem_inertia.mp hτ' x
  have hlt := norm_lt_one_of_mem_maximalIdeal hm
  rw [AddSubgroupClass.coe_sub] at hlt
  have h3 : ((τ • x : 𝒪[PadicAlgCl p]) : PadicAlgCl p) = τ u := rfl
  rw [h3] at hlt
  exact eq_of_norm_sub_lt ℓ hpℓ n hu (by rw [← map_pow, hu, map_one]) hlt

/-- `ξ_Q` is unramified at every `p ≠ 7`. -/
theorem xiQ_eq_one_of_mem_inertiaGroup {p : ℕ} [Fact p.Prime] (hp : p ≠ 7)
    {σ : Gal(AlgebraicClosure ℚ/ℚ)} (hσ : σ ∈ Rat.inertiaGroup p (places p)) : xiQ σ = 1 := by
  exact xiQ_eq_one_of_fix fun t ht ↦
    fix_of_mem_inertiaGroup 7 hp hσ 1 t (by rw [pow_one]; exact ht)

/-- For `u ∈ (ℤ/n)^×` some `σ ∈ G_ℚ` acts on `μ_n` by `t ↦ t^u` (the lift to `ℚ̄` of
`ζ_n ↦ ζ_n^u ∈ Gal(ℚ(ζ_n)/ℚ)`, `Φ_n` being irreducible over `ℚ`). -/
theorem exists_gal_pow (n : ℕ) [NeZero n] (u : (ZMod n)ˣ) :
    ∃ σ : Gal(AlgebraicClosure ℚ/ℚ), ∀ t : AlgebraicClosure ℚ, t ^ n = 1 →
      σ t = t ^ (u : ZMod n).val := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure ℚ) n
  obtain ⟨K, hK⟩ : ∃ K : IntermediateField ℚ (AlgebraicClosure ℚ),
      IsCyclotomicExtension {n} ℚ K := ⟨_, hζ.intermediateField_adjoin_isCyclotomicExtension ℚ⟩
  have : Normal ℚ (AlgebraicClosure ℚ) := IsAlgClosure.normal ℚ _
  have hirr := Polynomial.cyclotomic.irreducible_rat (Nat.pos_of_neZero n)
  set τ : Gal(K/ℚ) := (IsCyclotomicExtension.autEquivPow K hirr).symm u
  have hμ := IsCyclotomicExtension.zeta_spec n ℚ K
  have hτ : τ (IsCyclotomicExtension.zeta n ℚ K) =
      IsCyclotomicExtension.zeta n ℚ K ^ (u : ZMod n).val := by
    rw [← hμ.autToPow_spec ℚ τ]
    have h := (IsCyclotomicExtension.autEquivPow K hirr).apply_symm_apply u
    rw [IsCyclotomicExtension.autEquivPow_apply] at h
    have h' : hμ.autToPow ℚ τ = u := h
    rw [h']
  have hm := hμ.map_of_injective (algebraMap K (AlgebraicClosure ℚ)).injective
  refine ⟨τ.liftNormal (AlgebraicClosure ℚ), fun t ht ↦ ?_⟩
  obtain ⟨i, -, rfl⟩ := hm.eq_pow_of_pow_eq_one ht
  rw [map_pow, AlgEquiv.liftNormal_commutes, hτ, map_pow, ← pow_mul, ← pow_mul, mul_comm]

/-- The residual model is not trivial: `ρ̄ = 1 ⊕ ε̄ ≠ 1` over `𝔽_3` (`ε̄(σ) = -1` for `σ` acting
on `μ_3` by `t ↦ t^{-1}`). -/
theorem rep_residueField_three_ne_one : rep 3 (ResidueField ℤ_[3]) ≠ 1 := by
  obtain ⟨σ, hσ⟩ := exists_gal_pow (3 ^ 1) (-1)
  have hc : ((-1 : (ZMod (3 ^ 1))ˣ) : ZMod (3 ^ 1)) = modularCyclotomicCharacter
      (AlgebraicClosure ℚ) (HasEnoughRootsOfUnity.natCard_rootsOfUnity _ (3 ^ 1))
      (MulSemiringAction.toRingAut Gal(AlgebraicClosure ℚ/ℚ) _ σ) := by
    refine modularCyclotomicCharacter.unique (hc := fun t ht ↦ ?_) ..
    have ht' : (t : AlgebraicClosure ℚ) ^ 3 ^ 1 = 1 := by
      rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity _ _).1 ht, Units.val_one]
    exact hσ _ ht'
  have h1 : PadicInt.toZModPow 1 (cyc 3 σ : ℤ_[3]) = ((-1 : (ZMod (3 ^ 1))ˣ) : ZMod (3 ^ 1)) := by
    rw [MonoidHom.comp_apply, cyclotomicCharacter.toZModPow]
    exact hc.symm
  intro h
  have h11 := congrArg (fun f ↦ (f σ : Matrix (Fin 2) (Fin 2) (ResidueField ℤ_[3])) 1 1) h
  simp only [rep_val, MonoidHom.one_apply, Units.val_one] at h11
  have h11' : residue ℤ_[3] (cyc 3 σ : ℤ_[3]) = residue ℤ_[3] 1 := by
    simpa using h11
  have hker : maximalIdeal ℤ_[3] = RingHom.ker (PadicInt.toZModPow (p := 3) 1) := by
    rw [PadicInt.ker_toZModPow, pow_one, PadicInt.maximalIdeal_eq_span_p]
  have hm := Ideal.Quotient.eq.mp h11'
  rw [hker, RingHom.mem_ker, map_sub, h1, map_one] at hm
  exact absurd hm (by decide)

/-- `ξ_Q` is nontrivial: for `σ` acting on `μ_7` by `t ↦ t^3`, `ξ_Q(σ) = ψ(3) = 4 ≠ 1`. -/
theorem xiQ_ne_one : xiQ ≠ 1 := by
  set u : (ZMod 7)ˣ := ZMod.unitOfCoprime 3 (by norm_num)
  obtain ⟨σ, hσ⟩ := exists_gal_pow 7 u
  have hc : (u : ZMod 7) = modularCyclotomicCharacter (AlgebraicClosure ℚ)
      (HasEnoughRootsOfUnity.natCard_rootsOfUnity _ 7)
      (MulSemiringAction.toRingAut Gal(AlgebraicClosure ℚ/ℚ) _ σ) := by
    refine modularCyclotomicCharacter.unique (hc := fun t ht ↦ ?_) ..
    have ht' : (t : AlgebraicClosure ℚ) ^ 7 = 1 := by
      rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity _ _).1 ht, Units.val_one]
    exact hσ _ ht'
  have hx : (xiQ σ : ZMod 9) = 4 := by
    have hu := Units.ext hc
    simp only [xiQ, Rat.taylorWilesCharacter, MonoidHom.comp_apply, QuotientGroup.mk'_apply]
    rw [← hu, cubeCharΔ, QuotientGroup.lift_mk]
    rfl
  intro h
  rw [h, MonoidHom.one_apply, Units.val_one] at hx
  exact absurd hx (by decide)

/-- Example of `Rat.TaylorWilesDeformationCharacter`: `ℓ = 3`, `Q = {7}` (`7 ≡ 1 mod 3`),
`R = ℤ/9`, `ρ = 1 ⊕ ξ_Q` with `ξ_Q = ψ ∘ χ_7 : G_ℚ → Δ_7 ≅ ℤ/3 → μ_3(ℤ/9)` (the cubic
character of conductor `7`), `ξ_{7,Q} = ξ_Q|_{G_7}` (`ρ|_{G_7} ∼ diag(ξ_{7,Q}, 1)`) and
`α_7 = 1`; `ξ_Q` factors through `χ_Q`, is unramified outside `7`, continuous, and
nontrivial (`xiQ_ne_one`). -/
def taylorWilesDeformationCharacter_seven :
    Rat.TaylorWilesDeformationCharacter places ({7} : Finset ℕ) twRep fun _ ↦ 1 where
  localChar q _ _ := xiQ.comp (Rat.localRestriction q (places q))
  toMonoidHom := xiQ
  isDiagonal q _ _ := ⟨swapGL (ZMod 9), fun _ ↦ 1, fun σ ↦ by
    rw [Units.val_mul, Units.val_mul, twRep_val, diagonal_vec2, diagonal_vec2]
    simp [swapGL]⟩
  residue_frob q _ _ σ _ := residue_xiQ _
  unramified p _ hp σ hσ := xiQ_eq_one_of_mem_inertiaGroup (by simpa using hp) hσ
  eq_on_inertia _ _ _ _ _ := rfl
  continuous_localChar q _ _ := by
    let _ : TopologicalSpace (ZMod 9) := (maximalIdeal (ZMod 9)).adicTopology
    show Continuous _
    obtain ⟨H, hH, hfix⟩ := exists_isOpen_fix_pow_eq_one ℚ_[q] (PadicAlgCl q) 7
    refine continuous_of_mul_right_eq _ H hH fun g h hh ↦ ?_
    have h1 : xiQ (Rat.localRestriction q (places q) h) = 1 := xiQ_eq_one_of_fix fun t ht ↦ by
      apply (places q).toRingHom.injective
      change places q (Rat.localRestriction q (places q) h t) = places q t
      rw [Rat.localRestriction_commutes]
      exact hfix h hh _ (by rw [← map_pow, ht, map_one])
    simp only [MonoidHom.comp_apply, map_mul, h1, mul_one]
  continuous_toMonoidHom := by
    let _ : TopologicalSpace (ZMod 9) := (maximalIdeal (ZMod 9)).adicTopology
    show Continuous _
    obtain ⟨H, hH, hfix⟩ := exists_isOpen_fix_pow_eq_one ℚ (AlgebraicClosure ℚ) 7
    refine continuous_of_mul_right_eq _ H hH fun g h hh ↦ ?_
    simp only [map_mul, xiQ_eq_one_of_fix (hfix h hh), mul_one]

end NT.Witnesses.NumberTheory.GaloisRepresentation.Deformation.TypeSigma
