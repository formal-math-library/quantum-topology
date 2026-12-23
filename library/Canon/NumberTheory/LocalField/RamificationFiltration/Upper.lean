import Canon.NumberTheory.LocalField.Inertia
import Canon.NumberTheory.LocalField.RamificationFiltration

open scoped Valued

noncomputable section

namespace Ideal

variable {B : Type*} [CommRing B] (G : Type*) [Group G] [MulSemiringAction G B] (P : Ideal B)

/-- `v` is a jump of the upper-numbering filtration `{G^v}`: `G^v ≠ G^{v+ε}` for every `ε > 0`
(the filtration drops immediately to the right of `v`).
Original citation: Milne, Class Field Theory, Definition 4.5.
See more: Sharifi, Algebraic Number Theory, Definition 11.6.8; Kindler and Rülling, Introductory
course on ℓ-adic sheaves, arXiv:1409.6899, Definition 3.61.
Catalogue: nt-def-jump-ramification-filtration. -/
def IsUpperRamificationJump (v : ℝ) : Prop :=
  ∀ ε > 0, upperRamificationGroup G P v ≠ upperRamificationGroup G P (v + ε)

/-- A finite abelian `p`-group `A = G`, the Galois group of a totally ramified extension
`L/K` (`G = G_0`, acting on `B = 𝒪_L` with `P = 𝔪_L`), is small if its last upper break satisfies
`v_A ≤ p/(p-1) · e_A`, with `e_A = v_K(p)` the absolute ramification index of `O = 𝒪_K` (every `A`
is small when `e_A = ∞`, i.e. `p = 0` in `𝒪_K`).
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition A.81.
Catalogue: nt-def-small-finite-abelian-p-group-ramification-theoretic-sense. -/
def IsSmallRamification (p : ℕ) (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra O B] (A : Type*) [CommGroup A] [Finite A] [MulSemiringAction A B] : Prop :=
  IsPGroup p A ∧ ramificationGroup A P 0 = ⊤ ∧
    ∀ e : ℕ, IsDiscreteValuationRing.absoluteRamificationIdx O = e →
      upperRamificationBreak A P ≤ (p : ℝ) / ((p : ℝ) - 1) * e

end Ideal

namespace ZpExtension

variable {p : ℕ} [Fact p.Prime] {K L : Type*} [NormedField K] [NormedField L] [NormedAlgebra K L]
  (A : Type*) [CommRing A] [IsLocalRing A] [Algebra A K] [Algebra A L] [IsScalarTower A K L]
  (E : ZpExtension p K L)

/-- The jump `y_m` (`m ≥ 0`) of the upper-numbering filtration `{Γ^y}` of `Γ = Gal(K_∞/K) ≅ ℤ_p`
(`A = 𝒪_K`): the largest `y` with `p^m Γ ⊆ Γ^y`, so that `Γ^y = p^m Γ` exactly for
`y ∈ (y_{m-1}, y_m]`; `y_{-1} = -1` is the left end of `[-1, ∞)` and gets no declaration.
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, Example 13.1.5,
unnumbered within.
Catalogue: nt-def-jumps-of-the-ramification-filtration. -/
def ramificationJump (m : ℕ) : ℝ :=
  sSup {y : ℝ | E.galSubgroup m ≤ InfiniteGalois.upperRamificationGroup A K L y}

end ZpExtension

/-- A tower `K = ⋯ ⊆ K_n ⊆ K_{n+1} ⊆ ⋯` of finite Galois extensions of `K` inside `L` (`L = K̄`)
with, from some `n₀` on, `K_n/K_{n₀}` totally ramified (every element of `Gal(K_n/K_{n₀})` acts
trivially on the residue field: `‖σ x - x‖ < 1` for `‖x‖ ≤ 1`) and `Gal(K_n/K_{n₀}) ≅ ℤ/p^{n-n₀}`.
Anything may happen in the layer `K_{n₀}/K`.
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, p. 199, unnumbered.
Catalogue: nt-def-totally-ramified-zp-extension-tower-k-n. -/
structure ZpTower (p : ℕ) [Fact p.Prime] (K L : Type*) [NormedField K] [NormedField L]
    [NormedAlgebra K L] where
  /-- The layers `n ↦ K_n`.
  See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, p. 199, unnumbered.
  Catalogue: nt-def-totally-ramified-zp-extension-tower-k-n. -/
  layer : ℕ → IntermediateField K L
  mono : Monotone layer
  finiteDimensional : ∀ n, FiniteDimensional K (layer n)
  isGalois : ∀ n, IsGalois K (layer n)
  /-- The index `n₀` from which the tower is a totally ramified `ℤ_p`-tower over `K_{n₀}`.
  See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, p. 199, unnumbered.
  Catalogue: nt-def-totally-ramified-zp-extension-tower-k-n. -/
  base : ℕ
  /-- `Gal(K_n/K_{n₀}) ≅ ℤ/p^{n-n₀}` for `n ≥ n₀`.
  See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, p. 199, unnumbered.
  Catalogue: nt-def-totally-ramified-zp-extension-tower-k-n. -/
  galEquiv : ∀ n (h : base ≤ n), Nonempty
    (Gal(IntermediateField.extendScalars (mono h)/layer base) ≃*
      Multiplicative (ZMod (p ^ (n - base))))
  /-- `K_n/K_{n₀}` is totally ramified for `n ≥ n₀`.
  See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, p. 199, unnumbered.
  Catalogue: nt-def-totally-ramified-zp-extension-tower-k-n. -/
  totallyRamified : ∀ n (h : base ≤ n)
    (σ : Gal(IntermediateField.extendScalars (mono h)/layer base))
    (x : IntermediateField.extendScalars (mono h)), ‖(x : L)‖ ≤ 1 → ‖((σ x : _) : L) - x‖ < 1

/-- The union `K_∞ = ⋃ K_n` of a `ℤ_p`-tower; `Γ = Gal(K_∞/K)`.
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, p. 199, unnumbered.
Catalogue: nt-def-totally-ramified-zp-extension-tower-k-n. -/
def ZpTower.union {p : ℕ} [Fact p.Prime] {K L : Type*} [NormedField K] [NormedField L]
    [NormedAlgebra K L] (T : ZpTower p K L) : IntermediateField K L :=
  ⨆ n, T.layer n

namespace PadicAlgCl

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- The uniformiser `ϖ = (-ℓ)^{1/(ℓ²-1)} ∈ ℚ̄_ℓ` (a chosen root of `X^{ℓ²-1} + ℓ`, nonzero),
generating a totally ramified extension of `ℚ_ℓ` of degree `ℓ² - 1`.
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, §2.4, unnumbered, p. 64.
Catalogue: nt-def-fundamental-character-serre. -/
def fundamentalUniformizer : (PadicAlgCl ℓ)ˣ :=
  Units.mk0 (IsAlgClosed.exists_pow_nat_eq (-(ℓ : PadicAlgCl ℓ)) (n := ℓ ^ 2 - 1)
    (Nat.sub_pos_of_lt (Nat.one_lt_pow two_ne_zero (Fact.out : ℓ.Prime).one_lt))).choose (by
      intro h
      have h' := (IsAlgClosed.exists_pow_nat_eq (-(ℓ : PadicAlgCl ℓ)) (n := ℓ ^ 2 - 1)
        (Nat.sub_pos_of_lt (Nat.one_lt_pow two_ne_zero (Fact.out : ℓ.Prime).one_lt))).choose_spec
      rw [h, zero_pow (Nat.sub_pos_of_lt (Nat.one_lt_pow two_ne_zero
        (Fact.out : ℓ.Prime).one_lt)).ne', zero_eq_neg, Nat.cast_eq_zero] at h'
      exact (Fact.out : ℓ.Prime).ne_zero h')

local notation "ϖ" => ((fundamentalUniformizer ℓ : (PadicAlgCl ℓ)ˣ) : PadicAlgCl ℓ)

/-- `σ(ϖ)/ϖ` as a unit of `𝒪_{ℚ̄_ℓ}` (`σ` is an isometry, so `‖σ ϖ / ϖ‖ = 1`), for `σ ∈ G_{ℚ_ℓ}`.
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, §2.4, unnumbered, p. 64.
Catalogue: nt-def-fundamental-character-serre. -/
def fundamentalRatio (σ : Gal(PadicAlgCl ℓ/ℚ_[ℓ])) : (𝒪[PadicAlgCl ℓ])ˣ where
  val := ⟨σ ϖ / ϖ, by
    change ‖σ ϖ / ϖ‖₊ ≤ 1
    rw [← NNReal.coe_le_coe, coe_nnnorm, norm_div, show ‖σ ϖ‖ = ‖ϖ‖ from
      (spectralNorm_eq_of_equiv σ _).symm, div_self (norm_ne_zero_iff.2 (Units.ne_zero _)),
      NNReal.coe_one]⟩
  inv := ⟨ϖ / σ ϖ, by
    change ‖ϖ / σ ϖ‖₊ ≤ 1
    rw [← NNReal.coe_le_coe, coe_nnnorm, norm_div, show ‖σ ϖ‖ = ‖ϖ‖ from
      (spectralNorm_eq_of_equiv σ _).symm, div_self (norm_ne_zero_iff.2 (Units.ne_zero _)),
      NNReal.coe_one]⟩
  val_inv := Subtype.ext (show σ ϖ / ϖ * (ϖ / σ ϖ) = 1 by
    rw [div_mul_div_cancel₀ (Units.ne_zero _), div_self ((map_ne_zero σ).2 (Units.ne_zero _))])
  inv_val := Subtype.ext (show ϖ / σ ϖ * (σ ϖ / ϖ) = 1 by
    rw [div_mul_div_cancel₀ ((map_ne_zero σ).2 (Units.ne_zero _)), div_self (Units.ne_zero _)])

/-- Serre's fundamental character of niveau `2`, `ψ : I_ℓ → 𝔽̄_ℓ^×`, `σ ↦ σ(ϖ)/ϖ mod 𝔪` with
`ϖ^{ℓ²-1} = -ℓ`; a homomorphism on the inertia group `I_ℓ` (which acts trivially mod `𝔪`), with
values in `𝔽_{ℓ²}^×`.
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, §2.4, unnumbered, p. 64.
Catalogue: nt-def-fundamental-character-serre. -/
def fundamentalCharacter : inertia ℓ →* (𝓀[PadicAlgCl ℓ])ˣ where
  toFun σ := Units.map (IsLocalRing.residue 𝒪[PadicAlgCl ℓ]).toMonoidHom (fundamentalRatio ℓ σ)
  map_one' := by
    have h : fundamentalRatio ℓ 1 = 1 := Units.ext (Subtype.ext (show
      (1 : Gal(PadicAlgCl ℓ/ℚ_[ℓ])) ϖ / ϖ = 1 by
        rw [AlgEquiv.one_apply, div_self (Units.ne_zero _)]))
    simp only [OneMemClass.coe_one, h, map_one]
  map_mul' σ τ := by
    ext
    simp only [Subgroup.coe_mul, Units.coe_map, Units.val_mul, RingHom.toMonoidHom_eq_coe,
      MonoidHom.coe_coe]
    have key : ((fundamentalRatio ℓ (σ * τ) : 𝒪[PadicAlgCl ℓ])) =
        (σ : Gal(PadicAlgCl ℓ/ℚ_[ℓ])) • (fundamentalRatio ℓ τ : 𝒪[PadicAlgCl ℓ]) *
          fundamentalRatio ℓ σ := by
      have hσ0 : σ.1 ϖ ≠ 0 := (map_ne_zero _).2 (Units.ne_zero _)
      refine Subtype.ext (show (σ.1 * τ.1) ϖ / ϖ = σ.1 (τ.1 ϖ / ϖ) * (σ.1 ϖ / ϖ) from ?_)
      rw [map_div₀, AlgEquiv.mul_apply, div_mul_div_cancel₀ hσ0]
    have hres : IsLocalRing.residue 𝒪[PadicAlgCl ℓ]
        ((σ : Gal(PadicAlgCl ℓ/ℚ_[ℓ])) • (fundamentalRatio ℓ τ : 𝒪[PadicAlgCl ℓ])) =
        IsLocalRing.residue 𝒪[PadicAlgCl ℓ] (fundamentalRatio ℓ τ) :=
      Ideal.Quotient.eq.2 (σ.2 _)
    rw [key, map_mul, hres, mul_comm]

end PadicAlgCl
