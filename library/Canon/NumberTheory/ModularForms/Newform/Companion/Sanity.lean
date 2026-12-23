import Canon.NumberTheory.ModularForms.Newform.Companion

open scoped MatrixGroups
open CongruenceSubgroup NumberField UpperHalfPlane

noncomputable section

namespace TaylorWiles

variable {ℓ N : ℕ} {good : Prop} [Decidable good] {S : Finset ℕ}
variable {k : Type*} [Field k] [TopologicalSpace k] {ρ : GaloisRepresentation k 2}
variable {K : Type*} [Field K] [Algebra k K] {O : Subring ℂ} {red : O →+* K}

/-- `N_Σ ∣ N_Σ'` for `Σ ⊆ Σ'` (the exponent `δ` and the product over `Σ − {ℓ}` grow). -/
theorem level_dvd_level_of_subset {S' : Finset ℕ} (hS : S ⊆ S') :
    level ℓ N good S ∣ level ℓ N good S' := by
  unfold level
  refine mul_dvd_mul (mul_dvd_mul (pow_dvd_pow ℓ ?_) dvd_rfl)
    (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset_erase ℓ hS))
  split_ifs with h1 h2 h2 <;> first | omega | exact absurd ⟨h2.1, fun hl ↦ h2.2 (hS hl)⟩ h1

/-- `N_Σ ⊆ N_Σ'` for `Σ ⊆ Σ'`: catches the trace condition imposed at `p ∣ N_Σ ℓ` instead of
`p ∤ N_Σ ℓ`, and `N_Σ ∣ N_f` in place of `N_f ∣ N_Σ`.
Catalogue: nt-con-the-companion-eigenform-g-attached-to-a-newform-f-with-f-ove. -/
theorem IsResidualNewform.mono {S' : Finset ℕ} {M : ℕ} [NeZero M] {f : CuspForm (Gamma0 M) 2}
    (hS : S ⊆ S') (hf : IsResidualNewform ℓ N good S ρ O red f) :
    IsResidualNewform ℓ N good S' ρ O red f := by
  obtain ⟨hM, hnew, htr⟩ := hf
  have hd := level_dvd_level_of_subset (ℓ := ℓ) (N := N) (good := good) hS
  exact ⟨hM.trans hd, hnew, fun p hp hpd ↦ htr p hp fun h ↦ hpd (h.trans (mul_dvd_mul_right hd ℓ))⟩

/-- `0 ∉ N_Σ`: catches a definition that drops the newform (normalisation `a₁ = 1`) clause.
Catalogue: nt-con-the-companion-eigenform-g-attached-to-a-newform-f-with-f-ove. -/
theorem not_isResidualNewform_zero {M : ℕ} [NeZero M] :
    ¬ IsResidualNewform ℓ N good S ρ O red (0 : CuspForm (Gamma0 M) 2) := by
  rintro ⟨-, ⟨-, -, h1⟩, -⟩
  simp only [FunLike.coe_zero, qExpansion_zero, map_zero, zero_ne_one] at h1

/-- Catalogue: nt-con-the-companion-eigenform-g-attached-to-a-newform-f-with-f-ove. -/
theorem not_isCompanionEigenform_zero [NeZero (level ℓ N good S)] {M : ℕ} [NeZero M]
    (f : CuspForm (Gamma0 M) 2) :
    ¬ IsCompanionEigenform ℓ N good S ρ O red f (0 : CuspForm (Gamma0 (level ℓ N good S)) 2) := by
  rintro ⟨-, -, h1, -⟩
  simp only [FunLike.coe_zero, qExpansion_zero, map_zero, zero_ne_one] at h1

/-- Catalogue: nt-con-the-companion-eigenform-g-attached-to-a-newform-f-with-f-ove. -/
theorem IsCompanionEigenform.coeff_eq_of_level_eq [NeZero (level ℓ N good S)] {M : ℕ} [NeZero M]
    {f : CuspForm (Gamma0 M) 2} {g : CuspForm (Gamma0 (level ℓ N good S)) 2}
    (hM : M = level ℓ N good S) (hg : IsCompanionEigenform ℓ N good S ρ O red f g) (p : ℕ)
    (hp : p.Prime) : (qExpansion 1 g).coeff p = (qExpansion 1 f).coeff p :=
  hg.2.2.2.1 p hp (by
    rw [hM, Nat.div_self (Nat.pos_of_ne_zero (NeZero.ne _))]
    exact hp.not_dvd_one)

/-- Catches the unit condition dropped (either root allowed).
Catalogue: nt-con-the-companion-eigenform-g-attached-to-a-newform-f-with-f-ove. -/
theorem IsCompanionEigenform.coeff_eq [CharP K ℓ] [NeZero (level ℓ N good S)] {M : ℕ} [NeZero M]
    {f : CuspForm (Gamma0 M) 2} {g g' : CuspForm (Gamma0 (level ℓ N good S)) 2}
    (hg : IsCompanionEigenform ℓ N good S ρ O red f g)
    (hg' : IsCompanionEigenform ℓ N good S ρ O red f g') (p : ℕ) (hp : p.Prime) :
    (qExpansion 1 g).coeff p = (qExpansion 1 g').coeff p := by
  obtain ⟨-, -, -, h1, h2, h3⟩ := hg
  obtain ⟨-, -, -, h1', h2', h3'⟩ := hg'
  by_cases hd : p ∣ level ℓ N good S / M
  · by_cases hpl : p = ℓ
    · subst hpl
      obtain ⟨q, x, hx, hx0⟩ := h3 hd
      obtain ⟨q', x', hx', hx0'⟩ := h3' hd
      by_contra hne
      have hsum : (qExpansion 1 g).coeff p + (qExpansion 1 g').coeff p =
          (qExpansion 1 f).coeff p := by
        have : ((qExpansion 1 g).coeff p - (qExpansion 1 g').coeff p) *
            ((qExpansion 1 g).coeff p + (qExpansion 1 g').coeff p - (qExpansion 1 f).coeff p) =
              0 := by
          linear_combination q - q'
        rcases mul_eq_zero.1 this with h | h
        · exact absurd (sub_eq_zero.1 h) hne
        · linear_combination h
      have hprod : x * x' = (p : O) := Subtype.ext (by
        push_cast
        rw [hx, hx']
        linear_combination (qExpansion 1 g).coeff p * hsum - q)
      have := congrArg red hprod
      rw [map_mul, map_natCast, CharP.cast_eq_zero] at this
      exact mul_ne_zero hx0 hx0' this
    · rw [h2 p hp hpl hd, h2' p hp hpl hd]
  · rw [h1 p hp hd, h1' p hp hd]

/-- `a_ℓ(g)·(a_ℓ(f) − a_ℓ(g)) = ℓ` when `ℓ ∣ N_Σ/N_f`: the two roots of `X² − a_ℓ(f)X + ℓ`
multiply to `ℓ`. Catches the sign of the constant term (`X² − a_ℓ(f)X − ℓ`).
Catalogue: nt-con-the-companion-eigenform-g-attached-to-a-newform-f-with-f-ove. -/
theorem IsCompanionEigenform.coeff_mul [NeZero (level ℓ N good S)] {M : ℕ} [NeZero M]
    {f : CuspForm (Gamma0 M) 2} {g : CuspForm (Gamma0 (level ℓ N good S)) 2}
    (hg : IsCompanionEigenform ℓ N good S ρ O red f g) (hd : ℓ ∣ level ℓ N good S / M) :
    (qExpansion 1 g).coeff ℓ * ((qExpansion 1 f).coeff ℓ - (qExpansion 1 g).coeff ℓ) = ℓ := by
  linear_combination -(hg.2.2.2.2.2 hd).1

variable {α : ℕ → k} {M : ℕ} [NeZero M] {f : CuspForm (Gamma0 M) 2}

/-- Catalogue: nt-con-the-trivial-character-companion-eigenform-g-and-its-reductio. -/
theorem not_isTwistedCompanion_zero [NeZero (Nat.lcm (level ℓ N good ∅) (auxModulus ℓ S))] :
    ¬ IsTwistedCompanion ℓ N good S ρ O red α f
      (0 : CuspForm (Gamma0 (Nat.lcm (level ℓ N good ∅) (auxModulus ℓ S))) 2) := by
  rintro ⟨-, -, h1, -⟩
  simp only [FunLike.coe_zero, qExpansion_zero, map_zero, zero_ne_one] at h1

/-- Catalogue: nt-con-the-trivial-character-companion-eigenform-g-and-its-reductio. -/
theorem IsTwistedCompanion.coeff_eq_of_empty
    [NeZero (Nat.lcm (level ℓ N good ∅) (auxModulus ℓ ∅))]
    {g : CuspForm (Gamma0 (Nat.lcm (level ℓ N good ∅) (auxModulus ℓ ∅))) 2}
    (hg : IsTwistedCompanion ℓ N good ∅ ρ O red α f g) (p : ℕ) (hp : p.Prime) :
    (qExpansion 1 g).coeff p = (qExpansion 1 f).coeff p :=
  hg.2.2.2.1 p hp (by simp)

/-- `a_q(g)·(a_q(f) − a_q(g)) = q` for `q ∈ Q`: `a_q(g)` is a root of `X² − a_q(f)X + q`.
Catches the sign of the constant term.
Catalogue: nt-con-the-trivial-character-companion-eigenform-g-and-its-reductio. -/
theorem IsTwistedCompanion.coeff_mul [NeZero (Nat.lcm (level ℓ N good ∅) (auxModulus ℓ S))]
    {g : CuspForm (Gamma0 (Nat.lcm (level ℓ N good ∅) (auxModulus ℓ S))) 2}
    (hg : IsTwistedCompanion ℓ N good S ρ O red α f g) {q : ℕ} (hq : q ∈ auxPrimes ℓ S) :
    (qExpansion 1 g).coeff q * ((qExpansion 1 f).coeff q - (qExpansion 1 g).coeff q) = q := by
  linear_combination -(hg.2.2.2.2.1 q hq).1

/-- On a series with coefficients in `O`, the reduction is `PowerSeries.map red`: catches an index
shift or a dropped constant term.
Catalogue: nt-con-the-trivial-character-companion-eigenform-g-and-its-reductio. -/
theorem qExpansionReduction_map (G : PowerSeries O)
    (h : ∀ n, (PowerSeries.map O.subtype G).coeff n ∈ O) :
    qExpansionReduction O red (PowerSeries.map O.subtype G) h = PowerSeries.map red G := by
  rw [qExpansionReduction]
  congr 1
  ext n
  simp only [PowerSeries.coeff_toSubring, PowerSeries.coeff_map, Subring.subtype_apply]

/-- Catalogue: nt-con-the-trivial-character-companion-eigenform-g-and-its-reductio. -/
theorem IsTwistedCompanion.reduction_coeff_aux
    [NeZero (Nat.lcm (level ℓ N good ∅) (auxModulus ℓ S))]
    {g : CuspForm (Gamma0 (Nat.lcm (level ℓ N good ∅) (auxModulus ℓ S))) 2}
    (hg : IsTwistedCompanion ℓ N good S ρ O red α f g)
    (hint : ∀ n, (qExpansion 1 g).coeff n ∈ O) {q : ℕ} (hq : q ∈ auxPrimes ℓ S) :
    (qExpansionReduction O red (qExpansion 1 g) hint).coeff q = algebraMap k K (α q) := by
  obtain ⟨x, hx, hxα⟩ := (hg.2.2.2.2.1 q hq).2
  rw [qExpansionReduction, PowerSeries.coeff_map,
    show ((qExpansion 1 g).toSubring O hint).coeff q = x from
      Subtype.ext ((PowerSeries.coeff_toSubring _ _ _).trans hx.symm), hxα]

/-- Catalogue: nt-con-the-trivial-character-companion-eigenform-g-and-its-reductio. -/
theorem IsTwistedCompanion.reduction_coeff_one
    [NeZero (Nat.lcm (level ℓ N good ∅) (auxModulus ℓ S))]
    {g : CuspForm (Gamma0 (Nat.lcm (level ℓ N good ∅) (auxModulus ℓ S))) 2}
    (hg : IsTwistedCompanion ℓ N good S ρ O red α f g)
    (hint : ∀ n, (qExpansion 1 g).coeff n ∈ O) :
    (qExpansionReduction O red (qExpansion 1 g) hint).coeff 1 = 1 := by
  rw [qExpansionReduction, PowerSeries.coeff_map,
    show ((qExpansion 1 g).toSubring O hint).coeff 1 = 1 from
      Subtype.ext ((PowerSeries.coeff_toSubring _ _ _).trans hg.2.2.1), map_one]

/-- `0 ∉ N'`: catches a definition without the newform clause.
Catalogue: nt-con-the-set-of-newforms-n-with-prescribed-reduction-at-q. -/
theorem zero_not_mem_prescribedNewforms :
    (⟨1, 0⟩ : (Ng : ℕ+) × ModularForm (Gamma1 Ng) 2) ∉ prescribedNewforms ℓ N good S ρ O red α := by
  rintro ⟨-, ⟨-, -, h1⟩, -⟩
  change (PowerSeries.coeff 1) (qExpansion 1 0) = 1 at h1
  simp only [qExpansion_zero, map_zero, zero_ne_one] at h1

/-- `N'` grows with `Σ`: catches the trace condition at `p ∣ N_Σ ℓ` and `N_Σ ∣ N_g` reversed.
Catalogue: nt-con-the-set-of-newforms-n-with-prescribed-reduction-at-q. -/
theorem prescribedNewforms_mono {S' : Finset ℕ} (hS : S ⊆ S') :
    prescribedNewforms ℓ N good S ρ O red α ⊆ prescribedNewforms ℓ N good S' ρ O red α := by
  have hd := level_dvd_level_of_subset (ℓ := ℓ) (N := N) (good := good) hS
  rintro g ⟨h1, h2, h3, h4⟩
  exact ⟨h1.trans hd, h2, fun p hp hpd ↦ h3 p hp fun h ↦ hpd (h.trans (mul_dvd_mul_right hd ℓ)), h4⟩

/-- For `N_g ∣ N_∅` no prime divides `N_g/N_∅`, so membership does not depend on `α`: catches
`p ∣ N_g/N_∅` read with truncating division (`N_g/N_∅ = 0` for `N_g < N_∅`, divisible by all `p`).
Catalogue: nt-con-the-set-of-newforms-n-with-prescribed-reduction-at-q. -/
theorem mem_prescribedNewforms_iff_of_dvd (hN : level ℓ N good ∅ ≠ 0)
    (g : (Ng : ℕ+) × ModularForm (Gamma1 Ng) 2) (hg : (g.1 : ℕ) ∣ level ℓ N good ∅)
    (α' : ℕ → k) :
    g ∈ prescribedNewforms ℓ N good S ρ O red α ↔ g ∈ prescribedNewforms ℓ N good S ρ O red α' := by
  have key : ∀ p : ℕ, p.Prime → ¬ padicValNat p (level ℓ N good ∅) < padicValNat p g.1 :=
    fun p hp ↦ by
      have := Fact.mk hp
      exact not_lt.2 ((padicValNat_dvd_iff_le hN).1
        (((padicValNat_dvd_iff_le g.1.ne_zero).2 le_rfl).trans hg))
  exact ⟨fun ⟨a, b, c, _⟩ ↦ ⟨a, b, c, fun p hp hlt ↦ absurd hlt (key p hp)⟩,
    fun ⟨a, b, c, _⟩ ↦ ⟨a, b, c, fun p hp hlt ↦ absurd hlt (key p hp)⟩⟩

end TaylorWiles

/-- `ξ⁻² = ψ₀` when `ψ₀` has odd order: catches `ξ = ψ₀^{(o+1)/2}` (the inverse forgotten).
Catalogue: nt-con-the-character-g-and-the-twist-g-g. -/
theorem DirichletCharacter.invSqrt_inv_sq {n : ℕ} (ψ : DirichletCharacter ℂ n)
    (h : _root_.Odd (orderOf ψ.primitiveCharacter)) : ψ.invSqrt⁻¹ ^ 2 = ψ.primitiveCharacter := by
  obtain ⟨m, hm⟩ := h
  have key : (orderOf ψ.primitiveCharacter + 1) / 2 * 2 = orderOf ψ.primitiveCharacter + 1 := by
    omega
  rw [DirichletCharacter.invSqrt, ← inv_pow, inv_inv, ← pow_mul, key, pow_succ,
    pow_orderOf_eq_one, one_mul]

/-- `ξ` has `ℓ`-power order with `ψ₀`: `ψ₀^{ℓ^j} = 1 → ξ^{ℓ^j} = 1`.
Catalogue: nt-con-the-character-g-and-the-twist-g-g. -/
theorem DirichletCharacter.invSqrt_pow_eq_one {n : ℕ} (ψ : DirichletCharacter ℂ n) (ℓ j : ℕ)
    (h : ψ.primitiveCharacter ^ ℓ ^ j = 1) : ψ.invSqrt ^ ℓ ^ j = 1 := by
  rw [DirichletCharacter.invSqrt, ← pow_mul, mul_comm, pow_mul, inv_pow, h, inv_one, one_pow]

/-- Twisting the constant `1` by the trivial character mod `1` gives `1`: catches an index shift
or a wrong `q`-parameter.
Catalogue: nt-con-the-character-g-and-the-twist-g-g. -/
theorem ModularForm.twist_modOne_one :
    ModularForm.twist (1 : DirichletCharacter ℂ 1) (1 : ℍ → ℂ) = 1 := by
  funext τ
  simp only [ModularForm.twist, qExpansion_one]
  rw [tsum_eq_single 0 fun n hn ↦ by
    simp only [PowerSeries.coeff_one, hn, ↓reduceIte, mul_zero, zero_mul]]
  simp only [Nat.cast_zero, MulChar.one_apply (isUnit_of_subsingleton _), PowerSeries.coeff_one,
    ↓reduceIte, mul_one, pow_zero, Pi.one_apply]

/-- Twisting the constant `1` by the trivial character mod `2` gives `0` (`ξ(0) = 0`, extended by
zero): catches a twist that ignores the character.
Catalogue: nt-con-the-character-g-and-the-twist-g-g. -/
theorem ModularForm.twist_modTwo_one :
    ModularForm.twist (1 : DirichletCharacter ℂ 2) (1 : ℍ → ℂ) = 0 := by
  funext τ
  simp only [ModularForm.twist, qExpansion_one, Pi.zero_apply]
  refine (tsum_congr fun n ↦ ?_).trans tsum_zero
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [Nat.cast_zero, MulChar.map_zero, PowerSeries.coeff_one, ↓reduceIte, mul_one,
      pow_zero]
  · simp only [PowerSeries.coeff_one, hn, ↓reduceIte, mul_zero, zero_mul]

/-- `-1 ∈ (ℤ/7)ˣ` has order `2`, prime to `3`. Catches the `ℓ`-primary component in its place.
Catalogue: nt-con-the-subgroup-h-and-the-o-q-algebra-structure-on-t-m. -/
theorem CommGroup.neg_one_mem_primeToComponent_zmod_seven :
    (-1 : (ZMod 7)ˣ) ∈ CommGroup.primeToComponent (ZMod 7)ˣ 3 := by
  show (orderOf (-1 : (ZMod 7)ˣ)).Coprime 3
  rw [orderOf_eq_prime (p := 2) (by rw [neg_one_sq]) (by decide)]
  decide

/-- `3 ∈ (ℤ/7)ˣ` (a generator, order `6`) is not prime to `3`: catches the whole group.
Catalogue: nt-con-the-subgroup-h-and-the-o-q-algebra-structure-on-t-m. -/
theorem CommGroup.not_mem_primeToComponent_zmod_seven (u : (ZMod 7)ˣ) (hu : (u : ZMod 7) = 3) :
    u ∉ CommGroup.primeToComponent (ZMod 7)ˣ 3 := by
  intro h
  change (orderOf u).Coprime 3 at h
  have h6 : u ^ (2 * 3) = 1 :=
    Units.ext (by rw [Units.val_pow_eq_pow_val, hu, Units.val_one]; decide)
  have h2 : u ^ 2 = 1 :=
    orderOf_dvd_iff_pow_eq_one.1 (h.dvd_of_dvd_mul_right (orderOf_dvd_of_pow_eq_one h6))
  have := congrArg Units.val h2
  rw [Units.val_pow_eq_pow_val, hu, Units.val_one] at this
  revert this
  decide

namespace TaylorWiles

variable (ℓ : ℕ) (S : Finset ℕ)

/-- For `ℓ` odd, every `u` with `u² = 1` (e.g. `-1`) lies in `H'`: catches `Δ_q` as the quotient by
the `ℓ`-part (the maximal prime-to-`ℓ` quotient) and `H' = ker((ℤ/M)ˣ → (ℤ/Q)ˣ)`.
Catalogue: nt-con-the-subgroup-h-and-the-o-q-algebra-structure-on-t-m. -/
theorem mem_hPrime_of_sq_eq_one (hℓ : ℓ.Coprime 2) (u : (ZMod (auxModulus ℓ S))ˣ)
    (hu : u ^ 2 = 1) : u ∈ hPrime ℓ S := by
  rw [hPrime, MonoidHom.mem_ker, deltaQMap]
  refine funext fun q ↦ ?_
  rw [MonoidHom.pi_apply, show (1 : deltaQ ℓ S) q = 1 from rfl, MonoidHom.comp_apply,
    QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  have hv {n : ℕ} (hn : n ∣ auxModulus ℓ S) : ZMod.unitsMap hn u ^ 2 = 1 := by
    rw [← map_pow, hu, map_one]
  obtain ⟨m, hm⟩ := hℓ.odd_of_right.pow (n := (q : ℕ) - 1)
  refine ⟨ZMod.unitsMap ((Finset.dvd_prod_of_mem (fun q ↦ q) q.2).trans (dvd_mul_left _ _) :
    (q : ℕ) ∣ auxModulus ℓ S) u, ?_⟩
  rw [powMonoidHom_apply, hm, pow_succ, pow_mul, hv, one_pow, one_mul]

/-- For `q ∈ Q` prime, an element of `H'` whose image in `(ℤ/q)ˣ` has `ℓ`-power order has trivial
image: `Δ_q` keeps all of the `ℓ`-part. Catches a collapsed map to `Δ_Q` and the quotient by the
`ℓ`-part.
Catalogue: nt-con-the-subgroup-h-and-the-o-q-algebra-structure-on-t-m. -/
theorem unitsMap_eq_one_of_mem_hPrime (hℓ : ℓ.Prime) (u : (ZMod (auxModulus ℓ S))ˣ)
    (hu : u ∈ hPrime ℓ S) (q : auxPrimes ℓ S) (hq : (q : ℕ).Prime) (j : ℕ)
    (hj : ZMod.unitsMap ((Finset.dvd_prod_of_mem (fun q ↦ q) q.2).trans (dvd_mul_left _ _) :
      (q : ℕ) ∣ auxModulus ℓ S) u ^ ℓ ^ j = 1) :
    ZMod.unitsMap ((Finset.dvd_prod_of_mem (fun q ↦ q) q.2).trans (dvd_mul_left _ _) :
      (q : ℕ) ∣ auxModulus ℓ S) u = 1 := by
  have : NeZero (q : ℕ) := ⟨hq.ne_zero⟩
  have h := congrFun ((MonoidHom.mem_ker).1 hu) q
  rw [deltaQMap, MonoidHom.pi_apply, show (1 : deltaQ ℓ S) q = 1 from rfl, MonoidHom.comp_apply,
    QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at h
  obtain ⟨w, hw⟩ := h
  rw [powMonoidHom_apply] at hw
  rw [← hw, ← pow_mul, ← pow_add] at hj
  rw [← hw]
  obtain ⟨i, -, hio⟩ := (Nat.dvd_prime_pow hℓ).1 (orderOf_dvd_of_pow_eq_one hj)
  have hcard : orderOf w ∣ (q : ℕ) - 1 := by
    have := orderOf_dvd_card (x := w)
    rwa [ZMod.card_units_eq_totient, Nat.totient_prime hq] at this
  have h1 : ℓ ^ i ≤ (q : ℕ) - 1 :=
    Nat.le_of_dvd (Nat.sub_pos_of_lt hq.one_lt) (hio ▸ hcard)
  have hlt : i < (q : ℕ) - 1 :=
    (Nat.pow_lt_pow_iff_right hℓ.one_lt).1 (h1.trans_lt (Nat.lt_pow_self hℓ.one_lt))
  exact orderOf_dvd_iff_pow_eq_one.1 (hio ▸ pow_dvd_pow ℓ hlt.le)

/-- For `Σ = ∅`, `Q = ∅`, `Δ_Q` is trivial and `H' = (ℤ/Mℤ)ˣ`.
Catalogue: nt-con-the-subgroup-h-and-the-o-q-algebra-structure-on-t-m. -/
theorem hPrime_empty : hPrime ℓ ∅ = ⊤ := by
  refine eq_top_iff.2 fun u _ ↦ ?_
  rw [hPrime, MonoidHom.mem_ker]
  refine funext fun q ↦ absurd q.2 ?_
  simp only [auxPrimes, Finset.filter_empty, Finset.notMem_empty, not_false_eq_true]

variable [NeZero (auxModulus ℓ S)] (hQ : ∀ q ∈ auxPrimes ℓ S, q.Prime) (O T : Type*) [CommRing O]
  [CommRing T] [Algebra O T] (diamond : (ZMod (auxModulus ℓ S))ˣ →* T)
  (h : hPrime ℓ S ≤ diamond.ker)

/-- `O[Δ_Q] → T` sends `[δ_d] ↦ ⟨d⟩`, `δ_d` the image of `d ∈ (ℤ/Mℤ)ˣ`: catches `d ↦ ⟨d⁻¹⟩`.
Catalogue: nt-con-the-subgroup-h-and-the-o-q-algebra-structure-on-t-m. -/
theorem deltaQAlgHom_of (d : (ZMod (auxModulus ℓ S))ˣ) :
    deltaQAlgHom ℓ S hQ O T diamond h (MonoidAlgebra.of O (deltaQ ℓ S) (deltaQMap ℓ S d)) =
      diamond d := by
  dsimp only [deltaQAlgHom]
  generalize_proofs _ _ _ hs
  rw [MonoidAlgebra.lift_of, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  have e : (QuotientGroup.quotientKerEquivOfSurjective _ hs).symm (deltaQMap ℓ S d) =
      (QuotientGroup.mk d : (ZMod (auxModulus ℓ S))ˣ ⧸ (deltaQMap ℓ S).ker) :=
    (MulEquiv.symm_apply_eq _).2 rfl
  exact (congrArg (QuotientGroup.lift _ diamond h) e).trans rfl

/-- `O[Δ_Q] → T` is `O`-linear on basis elements: `c[δ_d] ↦ c⟨d⟩`.
Catalogue: nt-con-the-subgroup-h-and-the-o-q-algebra-structure-on-t-m. -/
theorem deltaQAlgHom_single (d : (ZMod (auxModulus ℓ S))ˣ) (c : O) :
    deltaQAlgHom ℓ S hQ O T diamond h (MonoidAlgebra.single (deltaQMap ℓ S d) c) =
      c • diamond d := by
  dsimp only [deltaQAlgHom]
  generalize_proofs _ _ _ hs
  rw [MonoidAlgebra.lift_single, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  have e : (QuotientGroup.quotientKerEquivOfSurjective _ hs).symm (deltaQMap ℓ S d) =
      (QuotientGroup.mk d : (ZMod (auxModulus ℓ S))ˣ ⧸ (deltaQMap ℓ S).ker) :=
    (MulEquiv.symm_apply_eq _).2 rfl
  exact congrArg (c • ·) ((congrArg (QuotientGroup.lift _ diamond h) e).trans rfl)

end TaylorWiles
