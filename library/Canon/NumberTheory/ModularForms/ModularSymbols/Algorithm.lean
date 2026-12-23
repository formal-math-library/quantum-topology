import Canon.NumberTheory.ModularForms.ModularSymbols.Manin
import Canon.NumberTheory.ModularForms.Newform
import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.NumberTheory.ModularForms.QExpansion

open Matrix CongruenceSubgroup
open scoped MatrixGroups TensorProduct

noncomputable section

namespace SubgroupModularSymbols

/-- The right cosets `Γ h` contained in the double coset `Γ g Γ'` (Mathlib's `doubleCoset`, in
`GL(2, ℚ)`).
See more: Stein, *Modular Forms: A Computational Approach*, Definition 8.27, p. 143.
Catalogue: nt-def-new-and-old-subspaces. -/
def doubleCosets (Γ Γ' : Subgroup SL(2, ℤ)) (g : GL (Fin 2) ℚ) :
    Set (Quotient (QuotientGroup.rightRel (Γ.map (SpecialLinearGroup.mapGL ℚ)))) :=
  Quotient.mk'' '' DoubleCoset.doubleCoset g (Γ.map (SpecialLinearGroup.mapGL ℚ))
    (Γ'.map (SpecialLinearGroup.mapGL ℚ))

open scoped Classical in
/-- The double coset operator `[Γ g Γ'] : M_k(Γ'; ℚ) → M_k(Γ; ℚ)`, `x ↦ ∑ h x` over the right cosets
`Γ h ⊆ Γ g Γ'`; `0` if there are infinitely many (never for congruence subgroups). When
`Γ g Γ' = Γ g` it is `x ↦ g x`.
See more: Stein, *Modular Forms: A Computational Approach*, Definition 8.27, p. 143.
Catalogue: nt-def-new-and-old-subspaces. -/
def doubleCosetMap (k : ℕ) (Γ Γ' : Subgroup SL(2, ℤ)) (g : GL (Fin 2) ℚ) :
    RatCoinvariants k Γ' →ₗ[ℚ] RatCoinvariants k Γ :=
  let G := Γ.map (SpecialLinearGroup.mapGL ℚ)
  let G' := Γ'.map (SpecialLinearGroup.mapGL ℚ)
  let ρ := WeightModularSymbols.ratRep k
  let f : Quotient (QuotientGroup.rightRel G) → (_ →ₗ[ℚ] RatCoinvariants k Γ) :=
    Quotient.lift (fun h => Representation.Coinvariants.mk _ ∘ₗ ρ h) fun a b hab =>
      LinearMap.ext fun x => by
        have e := Representation.Coinvariants.mk_self_apply (ρ.comp G.subtype)
          ⟨b * a⁻¹, QuotientGroup.rightRel_apply.1 hab⟩ (ρ a x)
        change Representation.Coinvariants.mk _ (ρ a x) = Representation.Coinvariants.mk _ (ρ b x)
        rw [← e, show ρ b x = ρ (b * a⁻¹) (ρ a x) by
          rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right]]
        rfl
  let r : G' → Quotient (QuotientGroup.rightRel G) → Quotient (QuotientGroup.rightRel G) :=
    fun γ => Quotient.map' (· * (γ : GL (Fin 2) ℚ)) fun a b hab =>
      (QuotientGroup.rightRel_apply (s := G)).2 (by
        simpa only [_root_.mul_inv_rev, mul_assoc, mul_inv_cancel_left] using
          (QuotientGroup.rightRel_apply (s := G) (x := a) (y := b)).1 hab)
  Representation.Coinvariants.lift _
    (if hS : (doubleCosets Γ Γ' g).Finite then ∑ c ∈ hS.toFinset, f c else 0) fun γ => by
      by_cases hS : (doubleCosets Γ Γ' g).Finite
      · have hr (γ : G') c (hc : c ∈ hS.toFinset) : r γ c ∈ hS.toFinset := by
          obtain ⟨h, hh, rfl⟩ := hS.mem_toFinset.1 hc
          obtain ⟨a, ha, b, hb, rfl⟩ := DoubleCoset.mem_doubleCoset.1 hh
          exact hS.mem_toFinset.2 ⟨_, DoubleCoset.mem_doubleCoset.2
            ⟨a, ha, b * γ, G'.mul_mem hb γ.2, mul_assoc _ _ _⟩, rfl⟩
        rw [dif_pos hS]
        refine LinearMap.ext fun x => ?_
        simp only [LinearMap.comp_apply, LinearMap.sum_apply]
        refine Finset.sum_nbij' (r γ) (r γ⁻¹) (hr γ) (hr γ⁻¹) ?_ ?_ ?_
        all_goals intro c _; obtain ⟨h, rfl⟩ := Quotient.mk''_surjective c
        · change Quotient.mk'' (h * γ * (γ⁻¹ : G')) = Quotient.mk'' h
          rw [Subgroup.coe_inv, mul_inv_cancel_right]
        · change Quotient.mk'' (h * (γ⁻¹ : G') * γ) = Quotient.mk'' h
          rw [Subgroup.coe_inv, inv_mul_cancel_right]
        · change Representation.Coinvariants.mk _ (ρ h (ρ γ x)) =
            Representation.Coinvariants.mk _ (ρ (h * γ) x)
          rw [map_mul, Module.End.mul_apply]
      · rw [dif_neg hS, LinearMap.zero_comp]

/-- The degeneracy map `α_t : M_k(Γ₁(N); ℚ) → M_k(Γ₁(M); ℚ)`, `x ↦ (t 0; 0 1) x` for `M t ∣ N`
(then `Γ₁(M) (t 0; 0 1) Γ₁(N)` is one coset).
See more: Stein, *Modular Forms: A Computational Approach*, Definition 8.27, p. 143.
Catalogue: nt-def-new-and-old-subspaces. -/
def degeneracyAlpha (k : ℕ) (M N t : ℕ+) :
    RatCoinvariants k (Gamma1 N) →ₗ[ℚ] RatCoinvariants k (Gamma1 M) :=
  doubleCosetMap k (Gamma1 M) (Gamma1 N)
    (GeneralLinearGroup.mkOfDetNeZero !![(t : ℚ), 0; 0, 1] (by
      simp only [det_fin_two_of, mul_one, mul_zero, sub_zero, ne_eq, Nat.cast_eq_zero,
        PNat.ne_zero, not_false_eq_true]))

/-- The degeneracy map `β_t : M_k(Γ₁(M); ℚ) → M_k(Γ₁(N); ℚ)`, `x ↦ ∑ T γᵢ x` over the cosets
`Γ₁(N) T γᵢ ⊆ T Γ₁(M)`, `T = (1 0; 0 t)`, for `M t ∣ N`.
See more: Stein, *Modular Forms: A Computational Approach*, Definition 8.27, p. 143.
Catalogue: nt-def-new-and-old-subspaces. -/
def degeneracyBeta (k : ℕ) (M N t : ℕ+) :
    RatCoinvariants k (Gamma1 M) →ₗ[ℚ] RatCoinvariants k (Gamma1 N) :=
  doubleCosetMap k (Gamma1 N) (Gamma1 M)
    (GeneralLinearGroup.mkOfDetNeZero !![1, 0; 0, (t : ℚ)] (by
      simp only [det_fin_two_of, one_mul, mul_zero, sub_zero, ne_eq, Nat.cast_eq_zero,
        PNat.ne_zero, not_false_eq_true]))

/-- The new subspace `M_k(Γ₁(N); ℚ)^new = ⋂ ker α_t`, `M` a proper divisor of `N`, `t ∣ N/M`; at
`N = 1` all of `M_k`. Its `ε`-part (over `ℂ`) is Stein's `M_k(N, ε)^new`; the cuspidal new
subspace is `cuspidalNewSubspace`.
See more: Stein, *Modular Forms: A Computational Approach*, Definition 8.27, p. 143.
Catalogue: nt-def-new-and-old-subspaces. -/
def newSubspace (k : ℕ) (N : ℕ+) : Submodule ℚ (RatCoinvariants k (Gamma1 N)) :=
  ⨅ (M : ℕ+) (t : ℕ+) (_ : (M : ℕ) * t ∣ N) (_ : M ≠ N), LinearMap.ker (degeneracyAlpha k M N t)

/-- The old subspace `M_k(Γ₁(N); ℚ)^old = ∑ im β_t`, `M` a proper divisor of `N`, `t ∣ N/M`; `0` at
`N = 1`. Its `ε`-part (over `ℂ`) is Stein's `M_k(N, ε)^old`.
See more: Stein, *Modular Forms: A Computational Approach*, Definition 8.27, p. 143.
Catalogue: nt-def-new-and-old-subspaces. -/
def oldSubspace (k : ℕ) (N : ℕ+) : Submodule ℚ (RatCoinvariants k (Gamma1 N)) :=
  ⨆ (M : ℕ+) (t : ℕ+) (_ : (M : ℕ) * t ∣ N) (_ : M ≠ N), LinearMap.range (degeneracyBeta k M N t)

/-- The cuspidal new subspace `S_k(Γ₁(N); ℚ)^new`: `newSubspace` meet the `ℚ`-span of the image of
the cuspidal symbols `S_k(Γ₁(N))` in `M_k(Γ₁(N); ℚ)`.
See more: Stein, *Modular Forms: A Computational Approach*, Definition 8.27, p. 143.
Catalogue: nt-def-new-and-old-subspaces. -/
def cuspidalNewSubspace (k : ℕ) (N : ℕ+) : Submodule ℚ (RatCoinvariants k (Gamma1 N)) :=
  newSubspace k N ⊓
    Submodule.span ℚ (toRatCoinvariants k (Gamma1 N) '' (cuspidal k (Gamma1 N) : Set _))

/-- The cuspidal old subspace `S_k(Γ₁(N); ℚ)^old`: `oldSubspace` meet the `ℚ`-span of the image of
the cuspidal symbols `S_k(Γ₁(N))` in `M_k(Γ₁(N); ℚ)`.
See more: Stein, *Modular Forms: A Computational Approach*, Definition 8.27, p. 143.
Catalogue: nt-def-new-and-old-subspaces. -/
def cuspidalOldSubspace (k : ℕ) (N : ℕ+) : Submodule ℚ (RatCoinvariants k (Gamma1 N)) :=
  oldSubspace k N ⊓
    Submodule.span ℚ (toRatCoinvariants k (Gamma1 N) '' (cuspidal k (Gamma1 N) : Set _))

/-- The Atkin–Lehner operator on `M_k(Γ₁(N); ℂ)`,
`W_N(P {α, β}) = N^{(2-k)/2} w_N(P) {w_N α, w_N β}`, `w_N = (0 -1; N 0)`
(`ModularForm.atkinLehnerMatrix`) acting through the adjugate, so `w_N(P) = P(Y, -N X)`.
See more: Stein, *Modular Forms: A Computational Approach*, §10.5, p. 183, unnumbered.
Catalogue: nt-con-atkin-lehner-involution. -/
def atkinLehner (k : ℕ) (N : ℕ+) : Module.End ℂ (ℂ ⊗[ℚ] RatCoinvariants k (Gamma1 N)) :=
  (((N : ℝ) ^ ((2 - k : ℝ) / 2) : ℝ) : ℂ) •
    (doubleCosetMap k (Gamma1 N) (Gamma1 N) (ModularForm.atkinLehnerMatrix N)).baseChange ℂ

/-- An action of `𝕋 = ℤ[T₁, T₂, …]` on `M_k(Γ; ℚ)` by the Hecke operators: `T_n ↦ T_{Γ Δ_n}`, for
`Γ₁(N) ≤ Γ ≤ Γ₀(N)` (that the `T_n` commute, so that such an action exists, is a theorem).
See more: Stein, *Modular Forms: A Computational Approach*, §10.6, p. 186, unnumbered.
Catalogue: nt-def-the-hecke-ideal-i-f-and-the-i-eigenspace-of-the-dual-of-modu. -/
structure HeckeAction (k : ℕ) (Γ : Subgroup SL(2, ℤ)) (N : ℕ) where
  /-- The action `𝕋 → End(M_k(Γ; ℚ))`. -/
  toRingHom : ModularForm.HeckeAlgebra →+* Module.End ℚ (RatCoinvariants k Γ)
  /-- The level: `Γ₁(N) ≤ Γ ≤ Γ₀(N)` (discharged automatically for `Γ = Γ₁(N)`). -/
  level : Gamma1 N ≤ Γ ∧ Γ ≤ Gamma0 N := by
    exact ⟨le_rfl, CongruenceSubgroup.Gamma1_in_Gamma0 _⟩
  /-- `T_n` acts as the Hecke operator of the Hecke pair `(Γ, Γ Δ_n)`. -/
  map_T : ∀ (n : ℕ+) (h : ModularSymbols.IsHeckePair Γ
    {g | ∃ γ ∈ Γ, ∃ δ ∈ gamma1HeckeSetGL N n, g = SpecialLinearGroup.mapGL ℚ γ * δ}),
    toRingHom (ModularForm.HeckeAlgebra.T n) = heckeOperator k Γ _ h

/-- The `I`-eigenspace `M_k(Γ; ℚ)*[I] = {φ : t.φ = 0 for all t ∈ I}` of the dual, with
`(t.φ)(x) = φ(t x)`.
See more: Stein, *Modular Forms: A Computational Approach*, §10.6, p. 186, unnumbered.
Catalogue: nt-def-the-hecke-ideal-i-f-and-the-i-eigenspace-of-the-dual-of-modu. -/
def dualEigenspace {k : ℕ} {Γ : Subgroup SL(2, ℤ)} {N : ℕ} (ρ : HeckeAction k Γ N)
    (I : Ideal ModularForm.HeckeAlgebra) : Submodule ℚ (Module.Dual ℚ (RatCoinvariants k Γ)) :=
  ⨅ t ∈ I, LinearMap.ker (Module.Dual.transpose (R := ℚ) (ρ.toRingHom t))

end SubgroupModularSymbols

namespace ModularForm

/-- The Hecke ideal `I_f = ker(𝕋 → ℤ[a₂, a₃, …] ⊆ ℂ, T_n ↦ a_n(f))` in `𝕋 = ℤ[T₁, T₂, …]`.
See more: Stein, *Modular Forms: A Computational Approach*, §10.6, p. 186, unnumbered.
Catalogue: nt-def-the-hecke-ideal-i-f-and-the-i-eigenspace-of-the-dual-of-modu. -/
def heckeIdeal {N : ℕ+} {k : ℤ} (f : ModularForm (Gamma1 N) k) : Ideal HeckeAlgebra :=
  RingHom.ker (MvPolynomial.eval₂Hom (Int.castRingHom ℂ) fun n : ℕ+ =>
    (UpperHalfPlane.qExpansion 1 f).coeff n)

end ModularForm

namespace ModularSymbols

/-- Merel's algorithm, step (4): `ψ ↦ ∑_{n=1}^m ψ(T_n x) qⁿ` (`V* → K[q]`); on a basis `ψᵢ` of `V*`
for `V = S_k(N, ε)⁺ ⊗ ℚ(ε)` and a generator `x` of `V` over `𝕋` it is a basis of `S_k(N, ε)` mod
`q^{m+1}`.
See more: Stein, *Modular Forms: A Computational Approach*, Algorithm 9.12, p. 165.
Catalogue: nt-con-merel-s-algorithm-for-a-basis-of-cusp-forms. -/
def merelQExpansion {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (T : ℕ → Module.End K V) (x : V) (m : ℕ) : Module.Dual K V →ₗ[K] Polynomial K :=
  ∑ n ∈ Finset.Icc 1 m, Polynomial.monomial n ∘ₗ Module.Dual.eval K V (T n x)

/-- The isomorphism `e : W ≅ 𝕋 / Ann(w₀)` of a `𝕋`-module generated by `w₀` (for `W` simple: any
`w₀ ≠ 0`; the field `L`), inverse to `t ↦ t w₀`.
See more: Stein, *Modular Forms: A Computational Approach*, Algorithm 9.14, p. 166.
Catalogue: nt-con-algorithm-for-a-system-of-hecke-eigenvalues-via-modular-symb. -/
def eigenvalueEquiv {𝕋 W : Type*} [CommRing 𝕋] [AddCommGroup W] [Module 𝕋 W] (w₀ : W)
    (hw : Function.Surjective (LinearMap.toSpanSingleton 𝕋 W w₀)) :
    W ≃ₗ[𝕋] 𝕋 ⧸ LinearMap.ker (LinearMap.toSpanSingleton 𝕋 W w₀) :=
  ((LinearMap.toSpanSingleton 𝕋 W w₀).quotKerEquivOfSurjective hw).symm

/-- The system of eigenvalues `t ↦ e(ψ(t))`, `ψ(t) = t w₀`: `a_n = e(ψ(T_n))`.
See more: Stein, *Modular Forms: A Computational Approach*, Algorithm 9.14, p. 166.
Catalogue: nt-con-algorithm-for-a-system-of-hecke-eigenvalues-via-modular-symb. -/
def heckeEigenvalue {𝕋 W : Type*} [CommRing 𝕋] [AddCommGroup W] [Module 𝕋 W] (w₀ : W)
    (hw : Function.Surjective (LinearMap.toSpanSingleton 𝕋 W w₀)) :
    𝕋 →ₗ[𝕋] 𝕋 ⧸ LinearMap.ker (LinearMap.toSpanSingleton 𝕋 W w₀) :=
  (eigenvalueEquiv w₀ hw).toLinearMap ∘ₗ LinearMap.toSpanSingleton 𝕋 W w₀

end ModularSymbols

namespace PeriodPair

/-- `c₄(Λ) = 12 g₂(Λ)` for the lattice `Λ = ℤ ω₁ + ℤ ω₂`.
See more: Stein, *Modular Forms: A Computational Approach*, Algorithm 10.12, p. 187.
Catalogue: nt-con-algorithm-to-compute-all-elliptic-curves-of-a-given-conducto. -/
def c₄ (L : PeriodPair) : ℂ := 12 * L.g₂

/-- `c₆(Λ) = 216 g₃(Λ)` for the lattice `Λ = ℤ ω₁ + ℤ ω₂`.
See more: Stein, *Modular Forms: A Computational Approach*, Algorithm 10.12, p. 187.
Catalogue: nt-con-algorithm-to-compute-all-elliptic-curves-of-a-given-conducto. -/
def c₆ (L : PeriodPair) : ℂ := 216 * L.g₃

/-- Step (4)(d): the curve `E_Λ : y² = x³ - (c₄/48) x - c₆/864` of a period lattice `Λ`.
See more: Stein, *Modular Forms: A Computational Approach*, Algorithm 10.12, p. 187.
Catalogue: nt-con-algorithm-to-compute-all-elliptic-curves-of-a-given-conducto. -/
def toWeierstrassCurve (L : PeriodPair) : WeierstrassCurve ℂ :=
  { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -L.c₄ / 48, a₆ := -L.c₆ / 864 }

end PeriodPair
