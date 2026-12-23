import Canon.NumberTheory.GaloisRepresentation.Monodromy
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Topology.Algebra.InfiniteSum.Basic

open Polynomial PerfectoidTilt
open scoped Pointwise

namespace MonodromySanity

/-- The compatible system `(e^{πi/2ⁿ})ₙ` of square roots of `-1 ∈ ℝ` in `ℂ`. -/
noncomputable def sqrtNegOneSystem : CompatibleRoots ℂ 2 (algebraMap ℝ ℂ (-1)) :=
  ⟨(⟨fun n => Complex.exp (Real.pi * Complex.I / 2 ^ n), fun n => by
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      rw [pow_succ]
      field_simp⟩ : Perfection ℂ 2), by
    change Complex.exp (Real.pi * Complex.I / 2 ^ 0) = algebraMap ℝ ℂ (-1)
    simp [Complex.exp_pi_mul_I]⟩

/-- Complex conjugation sends `e^{πi/4}` to `e^{-πi/4}`, so its Kummer cocycle on the square roots
of `-1` has second coordinate `e^{-πi/4} / e^{πi/4} = -i` (not `i`: the cocycle is `σ(x)/x`, not
`x/σ(x)`).
Catalogue: nt-def-the-maximal-pro-quotient-of-inertia-and-its-character-t. -/
theorem kummerCocycle_conj_root_two :
    (sqrtNegOneSystem.kummerCocycle (by norm_num) Complex.conjAe).root 2 = -Complex.I := by
  change Complex.conjAe (Complex.exp (Real.pi * Complex.I / 2 ^ 2)) *
      (Complex.exp (Real.pi * Complex.I / 2 ^ 2))⁻¹ = -Complex.I
  rw [Complex.conjAe_coe, ← Complex.exp_conj, ← Complex.exp_neg, ← Complex.exp_add]
  have h : (starRingEnd ℂ) (Real.pi * Complex.I / 2 ^ 2) + -(Real.pi * Complex.I / 2 ^ 2) =
      -(Real.pi / 2 * Complex.I) := by
    simp only [map_div₀, map_mul, map_pow, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    ring
  rw [h, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]

/-- The Kummer map is a crossed homomorphism: `κ(στ) = σ(κ(τ)) · κ(σ)` in each coordinate.
Catalogue: nt-def-the-maximal-pro-quotient-of-inertia-and-its-character-t. -/
theorem kummerCocycle_mul {k Ks : Type*} [Field k] [Field Ks] [Algebra k Ks] {ℓ : ℕ} {ϖ : k}
    (hϖ : ϖ ≠ 0) (c : CompatibleRoots Ks ℓ (algebraMap k Ks ϖ)) (σ τ : Ks ≃ₐ[k] Ks) (n : ℕ) :
    (c.kummerCocycle hϖ (σ * τ)).root n =
      σ ((c.kummerCocycle hϖ τ).root n) * (c.kummerCocycle hϖ σ).root n := by
  change (σ * τ) (c.root n) * (c.root n)⁻¹ =
    σ (τ (c.root n) * (c.root n)⁻¹) * (σ (c.root n) * (c.root n)⁻¹)
  rw [AlgEquiv.mul_apply, map_mul, map_inv₀]
  rcases eq_or_ne (c.root n) 0 with h | h
  · simp [h]
  · rw [mul_assoc (σ (τ (c.root n))), inv_mul_cancel_left₀ ((_root_.map_ne_zero σ).2 h)]

/-- The source's defining equation `σ(ϖ^{1/ℓⁿ}) = t_{ℓ,n}(σ) · ϖ^{1/ℓⁿ}` for `σ ∈ I_k`.
Catalogue: nt-def-the-maximal-pro-quotient-of-inertia-and-its-character-t. -/
theorem tameCharacter_root_mul {k Ks : Type*} [Field k] [Field Ks] [Algebra k Ks]
    (A : ValuationSubring Ks) {ℓ : ℕ} {ϖ : A.comap (algebraMap k Ks)} (hϖ : Irreducible ϖ)
    (c : CompatibleRoots Ks ℓ (algebraMap k Ks ϖ)) (σ : A.inertiaSubgroup k) (n : ℕ) :
    (A.tameCharacter hϖ c σ).root n * c.root n =
      ((σ : A.decompositionSubgroup k) : Ks ≃ₐ[k] Ks) (c.root n) := by
  change ((σ : A.decompositionSubgroup k) : Ks ≃ₐ[k] Ks) (c.root n) * (c.root n)⁻¹ * c.root n = _
  rcases eq_or_ne (c.root n) 0 with h | h
  · simp [h]
  · exact inv_mul_cancel_right₀ h _

/-- For `ℓ ≠ 0` the roots of a nonzero element are nonzero. -/
theorem root_ne_zero {K : Type*} [Field K] {ℓ : ℕ} {a : K} (hℓ : ℓ ≠ 0) (ha : a ≠ 0)
    (c : CompatibleRoots K ℓ a) (n : ℕ) : c.root n ≠ 0 := by
  induction n with
  | zero => rw [show c.root 0 = a from c.2]; exact ha
  | succ n ih =>
    intro h0
    have h : c.root (n + 1) ^ ℓ = c.root n := c.1.2 n
    rw [h0, zero_pow hℓ] at h
    exact ih h.symm

/-- `t_ℓ(σ)` is trivial exactly when `σ` fixes every `ϖ^{1/ℓⁿ}`, i.e. `k(ϖ^{1/ℓ^∞})`.
Catalogue: nt-def-the-maximal-pro-quotient-of-inertia-and-its-character-t. -/
theorem tameCharacter_eq_one_iff {k Ks : Type*} [Field k] [Field Ks] [Algebra k Ks]
    (A : ValuationSubring Ks) {ℓ : ℕ} (hℓ : ℓ ≠ 0) {ϖ : A.comap (algebraMap k Ks)}
    (hϖ : Irreducible ϖ) (c : CompatibleRoots Ks ℓ (algebraMap k Ks ϖ)) (σ : A.inertiaSubgroup k) :
    (A.tameCharacter hϖ c σ).flat = 1 ↔
      ∀ n, ((σ : A.decompositionSubgroup k) : Ks ≃ₐ[k] Ks) (c.root n) = c.root n := by
  have hϖ0 : algebraMap k Ks ϖ ≠ 0 :=
    (_root_.map_ne_zero _).2 fun h => hϖ.ne_zero (Subtype.ext h)
  have hr := root_ne_zero hℓ hϖ0 c
  constructor
  · intro h n
    have h' := congrArg (PerfectoidTilt.coeff n) h
    rw [map_one] at h'
    change ((σ : A.decompositionSubgroup k) : Ks ≃ₐ[k] Ks) (c.root n) * (c.root n)⁻¹ = 1 at h'
    exact (mul_inv_eq_one₀ (hr n)).1 h'
  · intro h
    apply Perfection.extMonoid
    intro n
    change ((σ : A.decompositionSubgroup k) : Ks ≃ₐ[k] Ks) (c.root n) * (c.root n)⁻¹ = 1
    rw [h n, mul_inv_cancel₀ (hr n)]

/-- Degenerate case `σ = 1`: the Kummer cocycle of the identity is trivial, `κ(1) = 1`.
Catalogue: nt-def-the-maximal-pro-quotient-of-inertia-and-its-character-t. -/
theorem kummerCocycle_one {k Ks : Type*} [Field k] [Field Ks] [Algebra k Ks] {ℓ : ℕ} {ϖ : k}
    (hϖ : ϖ ≠ 0) (c : CompatibleRoots Ks ℓ (algebraMap k Ks ϖ)) :
    (c.kummerCocycle hϖ 1).flat = 1 := by
  have hr : ∀ n, c.root n ≠ 0 := by
    rcases eq_or_ne ℓ 0 with rfl | hℓ
    · intro n h0
      have h : c.root (n + 1) ^ 0 = c.root n := c.1.2 n
      rw [pow_zero, h0] at h
      exact one_ne_zero h
    · exact root_ne_zero hℓ ((_root_.map_ne_zero _).2 hϖ) c
  apply Perfection.extMonoid
  intro n
  change (1 : Ks ≃ₐ[k] Ks) (c.root n) * (c.root n)⁻¹ = 1
  rw [AlgEquiv.one_apply, mul_inv_cancel₀ (hr n)]

/-- Degenerate case `ℓ = 1`: every compatible system of `1`-st roots is constant, so `t_ℓ = 1`
(every coordinate of `t_ℓ(σ)` is `1`).
Catalogue: nt-def-the-maximal-pro-quotient-of-inertia-and-its-character-t. -/
theorem tameCharacter_one_eq {k Ks : Type*} [Field k] [Field Ks] [Algebra k Ks]
    (A : ValuationSubring Ks) {ϖ : A.comap (algebraMap k Ks)} (hϖ : Irreducible ϖ)
    (c : CompatibleRoots Ks 1 (algebraMap k Ks ϖ)) (σ : A.inertiaSubgroup k) (n : ℕ) :
    (A.tameCharacter hϖ c σ).root n = 1 := by
  have hϖ0 : algebraMap k Ks ϖ ≠ 0 :=
    (_root_.map_ne_zero _).2 fun h => hϖ.ne_zero (Subtype.ext h)
  have hc : ∀ m, c.root m = algebraMap k Ks ϖ := by
    intro m
    induction m with
    | zero => exact c.2
    | succ m ih =>
      have h1 : c.root (m + 1) ^ 1 = c.root m := c.1.2 m
      rw [pow_one] at h1
      rw [h1, ih]
  have h := tameCharacter_root_mul A hϖ c σ n
  rw [hc, AlgEquiv.commutes] at h
  exact (mul_eq_right₀ hϖ0).1 h

/-- `ℚˣ` acting on `ℚ` by multiplication. -/
def scalarRep : Representation ℚ ℚˣ ℚ where
  toFun u := (u : ℚ) • LinearMap.id
  map_one' := by ext; simp
  map_mul' a b := by ext; simp [mul_comm]

/-- `scalarRep u v = u v`. -/
theorem scalarRep_apply (u : ℚˣ) (v : ℚ) : scalarRep u v = u * v := by
  rfl

/-- `reverse 1 = 1`. -/
theorem reverse_one_rat : (1 : ℚ[X]).reverse = 1 := by
  simpa using reverse_C (1 : ℚ)

/-- `(T - a).reverse = 1 - aT` over any field. -/
theorem reverse_X_sub_C_eq {E : Type*} [Field E] (a : E) :
    (X - C a : E[X]).reverse = 1 - C a * X := by
  have h1 : (1 : E[X]).reverse = 1 := by simpa using reverse_C (1 : E)
  have hX : (X : E[X]).reverse = 1 := by simpa [h1] using reverse_mul_X (1 : E[X])
  rw [sub_eq_add_neg, ← C_neg, reverse_add_C, hX, natDegree_X, pow_one, C_neg, neg_mul,
    ← sub_eq_add_neg]

/-- On a line over any field `E`, `c • 1` has characteristic polynomial `T - c`. -/
theorem charpoly_smul_one_of_finrank_one {E M : Type*} [Field E] [AddCommGroup M] [Module E M]
    [FiniteDimensional E M] (h : Module.finrank E M = 1) (f : M →ₗ[E] M) (c : E)
    (hf : f = c • 1) : f.charpoly = X - C c := by
  have h1 := LinearMap.charpoly_sub_smul f c
  rw [hf, sub_self, LinearMap.charpoly_zero, h, pow_one] at h1
  have h2 := congrArg (fun p => p.comp (X - C c)) h1
  simp only [X_comp, comp_assoc, add_comp, C_comp, sub_add_cancel, comp_X] at h2
  rw [hf]
  exact h2.symm

/-- On the zero space every endomorphism has characteristic polynomial `1`. -/
theorem charpoly_of_finrank_zero {M : Type*} [AddCommGroup M] [Module ℚ M] [FiniteDimensional ℚ M]
    (h : Module.finrank ℚ M = 0) (f : M →ₗ[ℚ] M) : f.charpoly = 1 :=
  (LinearMap.charpoly_monic f).natDegree_eq_zero.1 (by rw [LinearMap.charpoly_natDegree, h])

/-- A line over any field `E` on which `I` acts trivially and `Φ` acts by `c` has
`det(1 - TΦ | V^I) = 1 - cT`. -/
theorem eulerPolynomial_line {E G : Type*} [Field E] [Group G] (ρ : Representation E G E)
    (I : Subgroup G) [I.Normal] (Φ : G) (c : E) (hI : ∀ g : I, ρ g = 1) (hΦ : ρ Φ = c • 1) :
    Representation.eulerPolynomial ρ I Φ = 1 - C c * X := by
  have hinv : Representation.invariants (ρ.comp I.subtype) = ⊤ := by
    refine Submodule.eq_top_iff'.2 fun v => ?_
    rw [Representation.mem_invariants]
    intro g
    simp [hI g]
  have hfin : Module.finrank E (Representation.invariants (ρ.comp I.subtype)) = 1 := by
    rw [(LinearEquiv.ofEq _ _ hinv).finrank_eq, finrank_top, Module.finrank_self]
  rw [Representation.eulerPolynomial, charpoly_smul_one_of_finrank_one hfin _ c ?_,
    reverse_X_sub_C_eq]
  exact LinearMap.ext fun x => Subtype.ext (by simp [hΦ])

/-- For `I` trivial and `Φ` acting by `2` on `ℚ`, `det(1 - TΦ | V^I) = 1 - 2T` (not `T - 2`, not
`1 - T/2`).
Catalogue: nt-con-l-function-attached-to-an-adic-galois-representation. -/
theorem eulerPolynomial_scalarRep_bot :
    Representation.eulerPolynomial scalarRep ⊥ (Units.mk0 (2 : ℚ) two_ne_zero) = 1 - C 2 * X := by
  have hI : Representation.invariants (scalarRep.comp (⊥ : Subgroup ℚˣ).subtype) = ⊤ := by
    refine Submodule.eq_top_iff'.2 fun v => ?_
    rw [Representation.mem_invariants]
    rintro ⟨g, hg⟩
    rw [Subgroup.mem_bot] at hg
    subst hg
    simp
  have hfin : Module.finrank ℚ
      (Representation.invariants (scalarRep.comp (⊥ : Subgroup ℚˣ).subtype)) = 1 := by
    rw [(LinearEquiv.ofEq _ _ hI).finrank_eq, finrank_top, Module.finrank_self]
  rw [Representation.eulerPolynomial, charpoly_smul_one_of_finrank_one hfin _ 2 ?_,
    reverse_X_sub_C_eq]
  exact LinearMap.ext fun x => Subtype.ext rfl

/-- When `I` acts without invariants (`I = ℚˣ` acting by multiplication), `V^I = 0` and
`det(1 - TΦ | V^I) = 1`: the invariants, not all of `V`, are used.
Catalogue: nt-con-l-function-attached-to-an-adic-galois-representation. -/
theorem eulerPolynomial_scalarRep_top :
    Representation.eulerPolynomial scalarRep ⊤ (Units.mk0 (2 : ℚ) two_ne_zero) = 1 := by
  have hI : Representation.invariants (scalarRep.comp (⊤ : Subgroup ℚˣ).subtype) = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun v hv => ?_
    rw [Representation.mem_invariants] at hv
    have h := hv ⟨Units.mk0 2 two_ne_zero, Subgroup.mem_top _⟩
    simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, scalarRep_apply, Units.val_mk0] at h
    linarith
  have hfin : Module.finrank ℚ
      (Representation.invariants (scalarRep.comp (⊤ : Subgroup ℚˣ).subtype)) = 0 := by
    rw [(LinearEquiv.ofEq _ _ hI).finrank_eq, finrank_bot]
  rw [Representation.eulerPolynomial, charpoly_of_finrank_zero hfin, reverse_one_rat]

/-- The trivial one-dimensional representation has `det(1 - TΦ | V^I) = 1 - T` for every `Φ`.
Catalogue: nt-con-l-function-attached-to-an-adic-galois-representation. -/
theorem eulerPolynomial_trivial {G : Type*} [Group G] (I : Subgroup G) [I.Normal] (Φ : G) :
    Representation.eulerPolynomial (1 : Representation ℚ G ℚ) I Φ = 1 - X := by
  have hI : Representation.invariants ((1 : Representation ℚ G ℚ).comp I.subtype) = ⊤ := by
    refine Submodule.eq_top_iff'.2 fun v => ?_
    rw [Representation.mem_invariants]
    intro g
    rfl
  have hfin : Module.finrank ℚ
      (Representation.invariants ((1 : Representation ℚ G ℚ).comp I.subtype)) = 1 := by
    rw [(LinearEquiv.ofEq _ _ hI).finrank_eq, finrank_top, Module.finrank_self]
  rw [Representation.eulerPolynomial, charpoly_smul_one_of_finrank_one hfin _ 1 ?_,
    reverse_X_sub_C_eq]
  · simp
  · rw [one_smul]
    exact LinearMap.ext fun x => rfl

/-- The zero representation has Euler polynomial `1`. -/
theorem eulerPolynomial_fin_zero {G : Type*} [Group G] (ρ : Representation ℚ G (Fin 0 → ℚ))
    (I : Subgroup G) [I.Normal] (Φ : G) : Representation.eulerPolynomial ρ I Φ = 1 := by
  rw [Representation.eulerPolynomial, charpoly_of_finrank_zero, reverse_one_rat]
  exact Nat.eq_zero_of_le_zero ((Submodule.finrank_le _).trans (Module.finrank_fin_fun (R := ℚ)).le)

/-- The residue field of `ZMod 2` for its trivial valuation has `2` elements. -/
theorem card_residueField_top_zmod2 :
    Nat.card (IsLocalRing.ResidueField (⊤ : ValuationSubring (ZMod 2))) = 2 := by
  have hs := IsLocalRing.residue_surjective (R := (⊤ : ValuationSubring (ZMod 2)))
  have : Finite (IsLocalRing.ResidueField (⊤ : ValuationSubring (ZMod 2))) :=
    Finite.of_surjective _ hs
  have h1 := Finite.one_lt_card (α := IsLocalRing.ResidueField (⊤ : ValuationSubring (ZMod 2)))
  have h2 := Nat.card_le_card_of_surjective _ hs
  have h3 : Nat.card (⊤ : ValuationSubring (ZMod 2)) ≤ 2 :=
    (Finite.card_subtype_le _).trans (Nat.card_zmod 2).le
  omega

/-- At a place with residue field `𝔽₂` the trivial representation has local factor
`(1 - 2^{-s})⁻¹`, the Euler factor of `ζ`.
Catalogue: nt-con-l-function-attached-to-an-adic-galois-representation. -/
theorem localLFactor_trivial_zmod2 (s : ℂ) :
    Representation.galoisLocalLFactor (Rat.castHom ℂ)
      (1 : Representation ℚ (ZMod 2 ≃ₐ[ZMod 2] ZMod 2) ℚ) ⊤ s = (1 - (2 : ℂ) ^ (-s))⁻¹ := by
  have hq := card_residueField_top_zmod2
  have hex : ∃ (A : ValuationSubring (ZMod 2)) (Φ : A.decompositionSubgroup (ZMod 2)),
      A.comap (algebraMap (ZMod 2) (ZMod 2)) = ⊤ ∧
      ∀ x : A, Φ⁻¹ • x - x ^ Nat.card (IsLocalRing.ResidueField (⊤ : ValuationSubring (ZMod 2))) ∈
        IsLocalRing.maximalIdeal A := by
    refine ⟨⊤, 1, ?_, fun x => ?_⟩
    · exact ValuationSubring.ext _ _ fun x => by
        simp [ValuationSubring.mem_comap, ValuationSubring.mem_top]
    · rw [hq, inv_one, one_smul]
      have hx : x ^ 2 = x := Subtype.ext (ZMod.pow_card (x : ZMod 2))
      rw [hx, sub_self]
      exact zero_mem _
  rw [Representation.galoisLocalLFactor, dif_pos hex, MonoidHom.one_comp, eulerPolynomial_trivial]
  simp [hq]

/-- The local factor uses a GEOMETRIC Frobenius: if `ρ` is an unramified character of `Gal(Ks/K)`
with values in any coefficient field `E` (read in `ℂ` through `ι : E →+* ℂ`), taking the value `c`
on every geometric Frobenius `Φ` (`Φ⁻¹` acts as `x ↦ x^q` on the residue field) over `O`, then
`L_v(ρ, s) = (1 - ι(c) q^{-s})⁻¹`. Under an arithmetic Frobenius the value would be
`(1 - ι(c⁻¹) q^{-s})⁻¹`, which differs as soon as `c² ≠ 1`. The instance `localLFactor_omegaChar`
below (`𝔽₈/𝔽₂`, `E = ℂ`, `ρ(Φ) = ω`) is such a case, so the statement is false under an arithmetic
Frobenius; it also fails without the inverse or the reverse.
Catalogue: nt-con-l-function-attached-to-an-adic-galois-representation. -/
theorem localLFactor_unramified_line {E K Ks : Type*} [Field E] [Field K] [Field Ks]
    [Algebra K Ks] (ι : E →+* ℂ) (ρ : Representation E (Ks ≃ₐ[K] Ks) E) (O : ValuationSubring K)
    (c : E) (s : ℂ)
    (hex : ∃ (A : ValuationSubring Ks) (Φ : A.decompositionSubgroup K),
      A.comap (algebraMap K Ks) = O ∧
      ∀ x : A, Φ⁻¹ • x - x ^ Nat.card (IsLocalRing.ResidueField O) ∈ IsLocalRing.maximalIdeal A)
    (hI : ∀ (A : ValuationSubring Ks) (g : A.inertiaSubgroup K),
      ρ ((g : A.decompositionSubgroup K) : Ks ≃ₐ[K] Ks) = 1)
    (hΦ : ∀ (A : ValuationSubring Ks) (Φ : A.decompositionSubgroup K),
      A.comap (algebraMap K Ks) = O →
      (∀ x : A, Φ⁻¹ • x - x ^ Nat.card (IsLocalRing.ResidueField O) ∈
        IsLocalRing.maximalIdeal A) →
      ρ (Φ : Ks ≃ₐ[K] Ks) = c • 1) :
    Representation.galoisLocalLFactor ι ρ O s =
      (1 - ι c * (Nat.card (IsLocalRing.ResidueField O) : ℂ) ^ (-s))⁻¹ := by
  rw [Representation.galoisLocalLFactor, dif_pos hex]
  obtain ⟨hO, hfrob⟩ := hex.choose_spec.choose_spec
  have : (hex.choose.inertiaSubgroup K).Normal := MonoidHom.normal_ker _
  rw [eulerPolynomial_line _ _ _ c (fun g => hI _ g) (hΦ _ _ hO hfrob)]
  simp

/-- The field `𝔽₈`. -/
abbrev F8 := GaloisField 2 3

/-- The arithmetic Frobenius `x ↦ x²` of `𝔽₈/𝔽₂`. -/
noncomputable abbrev frob8 : F8 ≃ₐ[ZMod 2] F8 :=
  FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) F8

/-- `frob8 x = x²`. -/
theorem frob8_apply (x : F8) : frob8 x = x ^ 2 := by
  simp [frob8]

/-- The geometric Frobenius `frob8⁻¹` generates `Gal(𝔽₈/𝔽₂)`. -/
theorem mem_zpowers_frob8_inv (σ : F8 ≃ₐ[ZMod 2] F8) : σ ∈ Subgroup.zpowers frob8⁻¹ := by
  rw [Subgroup.zpowers_inv]
  obtain ⟨n, hn⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow (ZMod 2) F8).2 σ
  exact ⟨n.1, by simpa using hn⟩

/-- `frob8⁻¹` has order `3`. -/
theorem orderOf_frob8_inv : orderOf frob8⁻¹ = 3 := by
  rw [orderOf_inv, FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic,
    GaloisField.finrank 2 (by norm_num)]

/-- `ω = e^{2πi/3}` as a unit. -/
noncomputable def omegaUnit : ℂˣ :=
  (Complex.isPrimitiveRoot_exp 3 (by norm_num)).isUnit (by norm_num) |>.unit

/-- `ω` has order `3`. -/
theorem orderOf_omegaUnit : orderOf omegaUnit = 3 := by
  rw [← orderOf_units, omegaUnit, IsUnit.unit_spec]
  exact (Complex.isPrimitiveRoot_exp 3 (by norm_num)).eq_orderOf.symm

/-- The character of `Gal(𝔽₈/𝔽₂)` with values in `ℂ` sending the geometric Frobenius
`x ↦ x^{1/2}` to `ω`. -/
noncomputable def omegaChar : Representation ℂ (F8 ≃ₐ[ZMod 2] F8) ℂ :=
  (algebraMap ℂ (Module.End ℂ ℂ)).toMonoidHom.comp ((Units.coeHom ℂ).comp
    (monoidHomOfForallMemZpowers mem_zpowers_frob8_inv (g' := omegaUnit)
      (by rw [orderOf_omegaUnit, orderOf_frob8_inv])))

/-- `omegaChar` sends the geometric Frobenius to `ω`. -/
theorem omegaChar_frob8_inv : omegaChar frob8⁻¹ = (omegaUnit : ℂ) • 1 := by
  simp [omegaChar, Algebra.algebraMap_eq_smul_one]

/-- In a finite field, every valuation ring is the whole field. -/
theorem valuationSubring_finite_eq_top {F : Type*} [Field F] [Finite F] (A : ValuationSubring F) :
    A = ⊤ := by
  have := Fintype.ofFinite F
  have hinv : ∀ y : F, y ≠ 0 → y⁻¹ = y ^ (Fintype.card F - 2) := by
    intro y hy
    have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
    refine (eq_inv_of_mul_eq_one_left ?_).symm
    rw [← pow_succ, show Fintype.card F - 2 + 1 = Fintype.card F - 1 by omega]
    exact FiniteField.pow_card_sub_one_eq_one y hy
  refine ValuationSubring.ext _ _ fun x => ⟨fun _ => ValuationSubring.mem_top x, fun _ => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · exact A.zero_mem
  rcases A.mem_or_inv_mem x with h | h
  · exact h
  · rw [← inv_inv x, hinv _ (inv_ne_zero hx)]
    exact A.pow_mem h _

/-- In a valuation ring of a finite field the maximal ideal is `0`. -/
theorem mem_maximalIdeal_finite_iff {F : Type*} [Field F] [Finite F] (A : ValuationSubring F)
    (y : A) : y ∈ IsLocalRing.maximalIdeal A ↔ y = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ zero_mem _⟩
  by_contra hy
  have hy' : (y : F) ≠ 0 := fun h0 => hy (Subtype.ext h0)
  have hm : (y : F)⁻¹ ∈ A := by
    have h' : (y : F)⁻¹ ∈ (⊤ : ValuationSubring F) := ValuationSubring.mem_top _
    rwa [← valuationSubring_finite_eq_top A] at h'
  exact (IsLocalRing.mem_maximalIdeal _).1 h
    (isUnit_iff_exists_inv.2 ⟨⟨_, hm⟩, Subtype.ext (mul_inv_cancel₀ hy')⟩)

/-- The inertia group of a valuation ring of a finite field is trivial. -/
theorem inertia_finite_eq_one {K F : Type*} [Field K] [Field F] [Finite F] [Algebra K F]
    (A : ValuationSubring F) (g : A.inertiaSubgroup K) :
    ((g : A.decompositionSubgroup K) : F ≃ₐ[K] F) = 1 := by
  ext y
  have hyA : y ∈ A := by rw [valuationSubring_finite_eq_top A]; exact ValuationSubring.mem_top _
  have hg : (g : A.decompositionSubgroup K) • IsLocalRing.residue A ⟨y, hyA⟩ =
      IsLocalRing.residue A ⟨y, hyA⟩ := by
    have := g.2
    simp only [ValuationSubring.inertiaSubgroup, MonoidHom.mem_ker] at this
    exact congrArg (fun f : RingAut _ => f (IsLocalRing.residue A ⟨y, hyA⟩)) this
  rw [← IsLocalRing.ResidueField.residue_smul, ← sub_eq_zero, ← map_sub,
    IsLocalRing.residue_eq_zero_iff, mem_maximalIdeal_finite_iff, sub_eq_zero] at hg
  exact congrArg Subtype.val hg

/-- Over the trivial valuation of `𝔽₂`, the geometric Frobenii of `𝔽₈` are exactly
`x ↦ x^{1/2}`, the inverse of `x ↦ x²`. -/
theorem geomFrob_f8_iff (A : ValuationSubring F8) (Φ : A.decompositionSubgroup (ZMod 2)) :
    (∀ x : A, Φ⁻¹ • x - x ^ Nat.card (IsLocalRing.ResidueField (⊤ : ValuationSubring (ZMod 2))) ∈
      IsLocalRing.maximalIdeal A) ↔ (Φ : F8 ≃ₐ[ZMod 2] F8) = frob8⁻¹ := by
  rw [card_residueField_top_zmod2]
  constructor
  · intro h
    have hΦ : ((Φ⁻¹ : A.decompositionSubgroup (ZMod 2)) : F8 ≃ₐ[ZMod 2] F8) = frob8 := by
      ext y
      have hyA : y ∈ A := by
        rw [valuationSubring_finite_eq_top A]
        exact ValuationSubring.mem_top _
      have hy := (mem_maximalIdeal_finite_iff A _).1 (h ⟨y, hyA⟩)
      rw [sub_eq_zero] at hy
      rw [frob8_apply]
      exact congrArg Subtype.val hy
    rw [← inv_inv (Φ : F8 ≃ₐ[ZMod 2] F8), ← Subgroup.coe_inv, hΦ]
  · intro h x
    rw [mem_maximalIdeal_finite_iff, sub_eq_zero]
    apply Subtype.ext
    change ((Φ⁻¹ : A.decompositionSubgroup (ZMod 2)) : F8 ≃ₐ[ZMod 2] F8) x = (x : F8) ^ 2
    rw [Subgroup.coe_inv, h, inv_inv, frob8_apply]

/-- The geometric-Frobenius convention, semantically: for `𝔽₈/𝔽₂` at the trivial valuation of `𝔽₂`
(`q = 2`) and the character `ρ` of `Gal(𝔽₈/𝔽₂)` over `E = ℂ` with `ρ(Φ) = ω = e^{2πi/3}` on the
geometric Frobenius `Φ = (x ↦ x²)⁻¹`, the local factor is `(1 - ω 2^{-s})⁻¹`. With an arithmetic
Frobenius it would be `(1 - ω² 2^{-s})⁻¹`, a different function of `s`.
Catalogue: nt-con-l-function-attached-to-an-adic-galois-representation. -/
theorem localLFactor_omegaChar (s : ℂ) :
    Representation.galoisLocalLFactor (RingHom.id ℂ) omegaChar (⊤ : ValuationSubring (ZMod 2)) s =
      (1 - (omegaUnit : ℂ) * (2 : ℂ) ^ (-s))⁻¹ := by
  have hdec : ∀ σ : F8 ≃ₐ[ZMod 2] F8,
      σ ∈ (⊤ : ValuationSubring F8).decompositionSubgroup (ZMod 2) := fun σ =>
    MulAction.mem_stabilizer_iff.2 (valuationSubring_finite_eq_top _)
  have hex : ∃ (A : ValuationSubring F8) (Φ : A.decompositionSubgroup (ZMod 2)),
      A.comap (algebraMap (ZMod 2) F8) = ⊤ ∧
      ∀ x : A, Φ⁻¹ • x - x ^ Nat.card (IsLocalRing.ResidueField (⊤ : ValuationSubring (ZMod 2))) ∈
        IsLocalRing.maximalIdeal A :=
    ⟨⊤, ⟨frob8⁻¹, hdec _⟩, valuationSubring_finite_eq_top _, (geomFrob_f8_iff _ _).2 rfl⟩
  rw [Representation.galoisLocalLFactor, dif_pos hex]
  obtain ⟨-, hfrob⟩ := hex.choose_spec.choose_spec
  have : (hex.choose.inertiaSubgroup (ZMod 2)).Normal := MonoidHom.normal_ker _
  rw [eulerPolynomial_line _ _ _ (omegaUnit : ℂ)
    (fun g => by
      rw [MonoidHom.comp_apply, Subgroup.coe_subtype, inertia_finite_eq_one _ g, map_one])
    (by rw [MonoidHom.comp_apply, Subgroup.coe_subtype, (geomFrob_f8_iff _ _).1 hfrob,
      omegaChar_frob8_inv]), card_residueField_top_zmod2]
  simp

/-- The zero representation has every local factor `1` (the empty determinant).
Catalogue: nt-con-l-function-attached-to-an-adic-galois-representation. -/
theorem localLFactor_fin_zero {K Ks : Type*} [Field K] [Field Ks] [Algebra K Ks] (ι : ℚ →+* ℂ)
    (ρ : Representation ℚ (Ks ≃ₐ[K] Ks) (Fin 0 → ℚ)) (O : ValuationSubring K) (s : ℂ) :
    Representation.galoisLocalLFactor ι ρ O s = 1 := by
  unfold Representation.galoisLocalLFactor
  split_ifs
  · rw [eulerPolynomial_fin_zero]
    simp
  · rfl

/-- The zero representation has L-function `1`.
Catalogue: nt-con-l-function-attached-to-an-adic-galois-representation. -/
theorem lFunction_fin_zero {K Ks : Type*} [Field K] [Field Ks] [Algebra K Ks] (ι : ℚ →+* ℂ)
    (ρ : Representation ℚ (Ks ≃ₐ[K] Ks) (Fin 0 → ℚ)) (ℓ : ℕ) (s : ℂ) :
    Representation.galoisLFunction ι ρ ℓ s = 1 := by
  simp only [Representation.galoisLFunction, localLFactor_fin_zero, tprod_one]

/-- `ZMod 2` has no valuation ring other than itself. -/
theorem valuationSubring_zmod2_eq_top (O : ValuationSubring (ZMod 2)) : O = ⊤ := by
  have h2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  refine ValuationSubring.ext _ _ fun x => ⟨fun _ => ValuationSubring.mem_top x, fun _ => ?_⟩
  rcases h2 x with rfl | rfl
  exacts [O.zero_mem, O.one_mem]

/-- The product runs over the finite places only: `ZMod 2` has none (its trivial valuation is not a
place), so the L-function of the trivial representation is the empty product `1`, although the
trivial valuation carries the factor `(1 - 2^{-s})⁻¹`.
Catalogue: nt-con-l-function-attached-to-an-adic-galois-representation. -/
theorem lFunction_trivial_zmod2 (s : ℂ) :
    Representation.galoisLFunction (Rat.castHom ℂ)
      (1 : Representation ℚ (ZMod 2 ≃ₐ[ZMod 2] ZMod 2) ℚ) 3 s = 1 := by
  have : IsEmpty {O : ValuationSubring (ZMod 2) // O ≠ ⊤ ∧ IsUnit ((3 : ℕ) : O)} :=
    ⟨fun O => O.2.1 (valuationSubring_zmod2_eq_top O.1)⟩
  exact tprod_empty

end MonodromySanity
