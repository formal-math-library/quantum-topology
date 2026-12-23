import Canon.NumberTheory.LocalField.TotallyRamified
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Inverse

open IsLocalRing Polynomial

/-- `k⟦X⟧`, to be viewed as an algebra over `k⟦X⟧` through `X ↦ X²`: the extension
`k⟦X²⟧ ⊂ k⟦X⟧` of discrete valuation rings, with ramification index `2`. -/
def ExpandTwo (k : Type*) [Field k] : Type _ := PowerSeries k

namespace ExpandTwo

variable (k : Type*) [Field k]

/-- The ring structure of `k⟦X⟧`. -/
noncomputable instance : CommRing (ExpandTwo k) := inferInstanceAs (CommRing (PowerSeries k))

/-- `k⟦X⟧` is a domain. -/
instance : IsDomain (ExpandTwo k) := inferInstanceAs (IsDomain (PowerSeries k))

/-- `k⟦X⟧` is local. -/
instance : IsLocalRing (ExpandTwo k) := inferInstanceAs (IsLocalRing (PowerSeries k))

/-- `k⟦X⟧` is a Dedekind domain (a discrete valuation ring). -/
instance : IsDedekindDomain (ExpandTwo k) := inferInstanceAs (IsDedekindDomain (PowerSeries k))

/-- The algebra structure `k⟦X⟧ → k⟦X⟧`, `f(X) ↦ f(X²)`. -/
noncomputable instance : Algebra (PowerSeries k) (ExpandTwo k) :=
  @RingHom.toAlgebra (PowerSeries k) (ExpandTwo k) _ _
    (PowerSeries.expand 2 two_ne_zero : PowerSeries k →ₐ[k] PowerSeries k).toRingHom

/-- The uniformiser `X` of the top ring. -/
noncomputable def unif : ExpandTwo k := PowerSeries.X

/-- `X` is not a unit of `k⟦X⟧`. -/
theorem not_isUnit_X : ¬ IsUnit (PowerSeries.X : PowerSeries k) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]; simp

/-- `f(X) ↦ f(X²)` is a local homomorphism. -/
instance : IsLocalHom (algebraMap (PowerSeries k) (ExpandTwo k)) where
  map_nonunit a ha := by
    change IsUnit (PowerSeries.expand 2 two_ne_zero a : PowerSeries k) at ha
    rw [PowerSeries.isUnit_iff_constantCoeff, PowerSeries.constantCoeff_expand] at ha
    rwa [PowerSeries.isUnit_iff_constantCoeff]

/-- The ramification index of `k⟦X²⟧ ⊂ k⟦X⟧` is `2`. -/
theorem ramificationIdx_eq_two :
    (maximalIdeal (ExpandTwo k)).ramificationIdx (PowerSeries k) = 2 := by
  have hX : algebraMap (PowerSeries k) (ExpandTwo k) PowerSeries.X = unif k ^ 2 :=
    PowerSeries.expand_X 2 two_ne_zero
  have hmap : (maximalIdeal (PowerSeries k)).map (algebraMap (PowerSeries k) (ExpandTwo k)) =
      Ideal.span {unif k ^ 2} := by
    rw [PowerSeries.maximalIdeal_eq_span_X, Ideal.map_span, Set.image_singleton, hX]
  have hM : maximalIdeal (ExpandTwo k) = Ideal.span {unif k} :=
    PowerSeries.maximalIdeal_eq_span_X
  have hX0 : unif k ≠ 0 := PowerSeries.X_ne_zero
  have hXu : ¬ IsUnit (unif k) := not_isUnit_X k
  rw [← Ideal.ramificationIdx'_eq_ramificationIdx' (maximalIdeal (PowerSeries k)) _
    (by rw [hmap]; exact fun h => pow_ne_zero 2 hX0 (Ideal.span_singleton_eq_bot.1 h))]
  apply Ideal.ramificationIdx'_spec
  · rw [hmap, hM, Ideal.span_singleton_pow]
  · rw [hmap, hM, Ideal.span_singleton_pow, Ideal.span_singleton_le_span_singleton,
      pow_dvd_pow_iff hX0 hXu]
    omega

/-- The odd coefficients of `g(X²)` vanish. -/
theorem coeff_two_mul_add_one_expand (g : PowerSeries k) (m : ℕ) :
    PowerSeries.coeff (2 * m + 1) (PowerSeries.expand 2 two_ne_zero g) = 0 :=
  PowerSeries.coeff_expand_of_not_dvd _ _ _ (by omega)

/-- The even coefficients of `X h(X²)` vanish. -/
theorem coeff_two_mul_X_mul_expand (h : PowerSeries k) (m : ℕ) :
    PowerSeries.coeff (2 * m) (PowerSeries.X * PowerSeries.expand 2 two_ne_zero h) = 0 := by
  cases m with
  | zero => exact PowerSeries.coeff_zero_X_mul _
  | succ m =>
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring, PowerSeries.coeff_succ_X_mul]
    exact coeff_two_mul_add_one_expand k h m

/-- `k⟦X⟧ = k⟦X²⟧ ⊕ X k⟦X²⟧`: the map `(g, h) ↦ g(X²) + X h(X²)` is a linear equivalence, i.e.
`{1, X}` is a basis of `k⟦X⟧` over `k⟦X²⟧`. -/
noncomputable def prodEquiv :
    (PowerSeries k × PowerSeries k) ≃ₗ[PowerSeries k] ExpandTwo k where
  toFun gh := (PowerSeries.expand 2 two_ne_zero gh.1 +
    PowerSeries.X * PowerSeries.expand 2 two_ne_zero gh.2 : PowerSeries k)
  invFun f := (PowerSeries.mk fun n => PowerSeries.coeff (2 * n) (f : PowerSeries k),
    PowerSeries.mk fun n => PowerSeries.coeff (2 * n + 1) (f : PowerSeries k))
  map_add' a b := by
    change _ = (_ + _ : PowerSeries k)
    simp only [Prod.fst_add, Prod.snd_add, map_add]
    ring
  map_smul' a b := by
    change _ = (PowerSeries.expand 2 two_ne_zero a * _ : PowerSeries k)
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, map_mul]
    ring
  left_inv gh := by
    ext m
    · simp only [PowerSeries.coeff_mk, map_add, PowerSeries.coeff_expand_mul,
        coeff_two_mul_X_mul_expand, add_zero]
    · simp only [PowerSeries.coeff_mk, map_add, coeff_two_mul_add_one_expand,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_expand_mul, zero_add]
  right_inv f := by
    change (_ + _ : PowerSeries k) = f
    ext n
    obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
    · simp only [map_add, PowerSeries.coeff_expand_mul, PowerSeries.coeff_mk,
        coeff_two_mul_X_mul_expand, add_zero]
    · simp only [map_add, coeff_two_mul_add_one_expand, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_expand_mul, PowerSeries.coeff_mk, zero_add]

/-- `k⟦X⟧` is free of rank `2` over `k⟦X²⟧`, with basis `{1, X}`. -/
theorem finrank_eq_two : Module.finrank (PowerSeries k) (ExpandTwo k) = 2 := by
  rw [← (prodEquiv k).finrank_eq, Module.finrank_prod, Module.finrank_self]

end ExpandTwo

/-- The residue field of `𝔽_p⟦X⟧` has characteristic `p`. -/
theorem ringChar_residueField_powerSeries (p : ℕ) [Fact p.Prime] :
    ringChar (ResidueField (PowerSeries (ZMod p))) = p := by
  have : CharP (ResidueField (PowerSeries (ZMod p))) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) _).injective p
  exact ringChar.eq _ p

/-- The residue field of `𝔽_2` has characteristic `2`. -/
theorem ringChar_residueField_zmod_two : ringChar (ResidueField (ZMod 2)) = 2 := by
  have : CharP (ResidueField (ZMod 2)) 2 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 2) _).injective 2
  exact ringChar.eq _ 2

namespace Polynomial

variable {A K : Type*} [CommRing A] [IsLocalRing A] [CommRing K] [Algebra A K]

/-- `X^n - π` (`n ≥ 1`) is Eisenstein for `π ∈ 𝔪 ∖ 𝔪²`, e.g. a uniformiser of a discrete
valuation ring.
Catalogue: nt-def-eisenstein-polynomial. -/
theorem isEisenstein_X_pow_sub_C {π : A} (hπ : π ∈ maximalIdeal A)
    (hπ2 : π ∉ maximalIdeal A ^ 2) {n : ℕ} (hn : 0 < n) :
    (X ^ n - C (algebraMap A K π)).IsEisenstein A := by
  refine ⟨X ^ n - C π, by simp, ⟨?_, ?_, ?_⟩, by rwa [natDegree_X_pow_sub_C]⟩
  · rw [leadingCoeff_X_pow_sub_C hn]
    exact fun h => (maximalIdeal.isMaximal A).ne_top ((Ideal.eq_top_iff_one _).2 h)
  · intro m hm
    rw [natDegree_X_pow_sub_C] at hm
    rw [coeff_sub, coeff_X_pow, coeff_C, if_neg hm.ne]
    split_ifs <;> simp [hπ]
  · rw [coeff_sub, coeff_X_pow, if_neg hn.ne, coeff_C_zero, zero_sub, Ideal.neg_mem_iff]
    exact hπ2

/-- A constant polynomial (here `1`) is never Eisenstein: the degree must be positive.
Catalogue: nt-def-eisenstein-polynomial. -/
theorem not_isEisenstein_one [Nontrivial K] : ¬ (1 : K[X]).IsEisenstein A := by
  rintro ⟨g, hg, he, hdeg⟩
  have hu : IsUnit g.leadingCoeff := by
    by_contra h
    exact he.leading ((mem_maximalIdeal _).2 h)
  have : (g.map (algebraMap A K)).natDegree = g.natDegree :=
    natDegree_map_of_leadingCoeff_ne_zero _ (hu.map (algebraMap A K)).ne_zero
  rw [hg, natDegree_one] at this
  omega

/-- `X^n - π²` (`n ≥ 1`, `π ∈ 𝔪`) is not Eisenstein: its constant term lies in `𝔪²`.
Catalogue: nt-def-eisenstein-polynomial. -/
theorem not_isEisenstein_X_pow_sub_C_sq (hinj : Function.Injective (algebraMap A K)) {π : A}
    (hπ : π ∈ maximalIdeal A) {n : ℕ} (hn : 0 < n) :
    ¬ (X ^ n - C (algebraMap A K (π ^ 2))).IsEisenstein A := by
  rintro ⟨g, hg, he, -⟩
  have : g = X ^ n - C (π ^ 2) := map_injective _ hinj (by simpa using hg)
  apply he.notMem
  subst this
  rw [coeff_sub, coeff_X_pow, if_neg hn.ne, coeff_C_zero, zero_sub, Ideal.neg_mem_iff]
  exact Ideal.pow_mem_pow hπ 2

end Polynomial

namespace Algebra

/-- The trivial extension `A/A` of a local ring is totally ramified (`e = n = 1`).
Catalogue: nt-def-totally-ramified-extension. -/
theorem isTotallyRamified_self (A : Type*) [CommRing A] [IsLocalRing A] :
    IsTotallyRamified A A := by
  rw [IsTotallyRamified, Module.finrank_self]
  exact Ideal.ramificationIdx_eq_one _ _

/-- `ℂ/ℝ` is not totally ramified: `e = 1` but `n = 2`.
Catalogue: nt-def-totally-ramified-extension. -/
theorem not_isTotallyRamified_real_complex : ¬ IsTotallyRamified ℝ ℂ := by
  have : FormallyUnramified ℝ ℂ := FormallyUnramified.of_isSeparable ℝ ℂ
  rw [IsTotallyRamified, Complex.finrank_real_complex, Ideal.ramificationIdx_eq_one]
  decide

/-- `k⟦X⟧ / k⟦X²⟧` (`𝒪_L/𝒪_K` for `L = k((X))` over `K = k((X²))`, a quadratic extension of
complete discretely valued fields) is totally ramified: `e = n = 2`.
Catalogue: nt-def-totally-ramified-extension. -/
theorem isTotallyRamified_expandTwo (k : Type*) [Field k] :
    IsTotallyRamified (PowerSeries k) (ExpandTwo k) := by
  rw [IsTotallyRamified, ExpandTwo.ramificationIdx_eq_two, ExpandTwo.finrank_eq_two]

/-- An unramified extension (Mathlib's `Algebra.FormallyUnramified`: `e = 1` and separable
residue field extension) of local rings is tamely ramified.
Catalogue: nt-def-tamely-ramified-extension. -/
theorem isTamelyRamified_of_formallyUnramified (A B : Type*) [CommRing A] [IsLocalRing A]
    [CommRing B] [IsLocalRing B] [Algebra A B] [EssFiniteType A B] [FormallyUnramified A B] :
    IsTamelyRamified A B := by
  rw [IsTamelyRamified, IsWildlyRamified, Ideal.ramificationIdx_eq_one, Nat.dvd_one]
  exact CharP.ringChar_ne_one

/-- `k⟦X⟧ / k⟦X²⟧` with `k = 𝔽_3` (`e = 2`, `p = 3`) is tamely ramified.
Catalogue: nt-def-tamely-ramified-extension. -/
theorem isTamelyRamified_expandTwo_zmod_three :
    IsTamelyRamified (PowerSeries (ZMod 3)) (ExpandTwo (ZMod 3)) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [IsTamelyRamified, IsWildlyRamified, ExpandTwo.ramificationIdx_eq_two,
    ringChar_residueField_powerSeries]
  decide

/-- `k⟦X⟧ / k⟦X²⟧` with `k = 𝔽_2` (`e = p = 2`) is wildly ramified.
Catalogue: nt-def-wildly-ramified-extension. -/
theorem isWildlyRamified_expandTwo_zmod_two :
    IsWildlyRamified (PowerSeries (ZMod 2)) (ExpandTwo (ZMod 2)) := by
  rw [IsWildlyRamified, ExpandTwo.ramificationIdx_eq_two, ringChar_residueField_powerSeries]

/-- `k⟦X⟧ / k⟦X²⟧` with `k = 𝔽_2` (`e = p = 2`) is not tamely ramified.
Catalogue: nt-def-tamely-ramified-extension. -/
theorem not_isTamelyRamified_expandTwo_zmod_two :
    ¬ IsTamelyRamified (PowerSeries (ZMod 2)) (ExpandTwo (ZMod 2)) :=
  fun h => h isWildlyRamified_expandTwo_zmod_two

/-- `𝔽_4/𝔽_2` is not wildly ramified: `p = 2` divides the degree `n = 2` but not `e = 1`.
Catalogue: nt-def-wildly-ramified-extension. -/
theorem not_isWildlyRamified_galoisField : ¬ IsWildlyRamified (ZMod 2) (GaloisField 2 2) := by
  have : FormallyUnramified (ZMod 2) (GaloisField 2 2) := FormallyUnramified.of_isSeparable _ _
  rw [IsWildlyRamified, Ideal.ramificationIdx_eq_one, ringChar_residueField_zmod_two]
  decide

end Algebra

namespace Subfield

section Padic

variable (p : ℕ) [Fact p.Prime]

/-- `p` is not a unit of `ℤ_p`. -/
instance : Fact ¬IsUnit ((p : ℕ) : ℤ_[p]) :=
  ⟨by
    rw [PadicInt.not_isUnit_iff, PadicInt.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)⟩

/-- `ℤ_p` is `p`-adically complete. -/
instance : IsAdicComplete (Ideal.span {((p : ℕ) : ℤ_[p])}) ℤ_[p] :=
  PadicInt.maximalIdeal_eq_span_p (p := p) ▸ inferInstance

/-- Frobenius is surjective on `ℤ_p/p = 𝔽_p`. -/
theorem frobenius_surjective_modP_padicInt :
    Function.Surjective (frobenius (ModP ℤ_[p] p) p) := by
  intro y
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  refine ⟨Ideal.Quotient.mk _ x, ?_⟩
  have hmem : x ^ p - x ∈ RingHom.ker (PadicInt.toZMod (p := p)) := by
    rw [RingHom.mem_ker, map_sub, map_pow, ZMod.pow_card, sub_self]
  rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p] at hmem
  rw [frobenius_def, ← map_pow, Ideal.Quotient.eq]
  exact hmem

/-- `ℚ_p` is absolutely unramified: its maximal unramified subfield is all of `ℚ_p`.
Catalogue: nt-def-maximal-unramified-subextension. -/
theorem maxUnramified_padicInt : maxUnramified p ℤ_[p] ℚ_[p] = ⊤ := by
  rw [maxUnramified, (surjective_fontaineTheta (frobenius_surjective_modP_padicInt p)).range_eq,
    Set.image_univ, IsFractionRing.closure_range_algebraMap]

end Padic

/-- `K_0` contains the Teichmüller representatives: the untilt `x♯ ∈ 𝒪_K` of every `x ∈ 𝒪_K♭`.
Catalogue: nt-def-maximal-unramified-subextension. -/
theorem untilt_mem_maxUnramified (p : ℕ) [Fact p.Prime] (A K : Type*) [CommRing A]
    [Fact ¬IsUnit (p : A)] [IsAdicComplete (Ideal.span {(p : A)}) A] [Field K] [Algebra A K]
    (x : PreTilt A p) : algebraMap A K x.untilt ∈ maxUnramified p A K :=
  subset_closure ⟨_, ⟨WittVector.teichmuller p x, rfl⟩,
    by rw [WittVector.fontaineTheta_teichmuller]⟩

section CharP

variable (p : ℕ) [Fact p.Prime]

/-- `p = 0` is not a unit of `𝔽_p[X]`. -/
instance : Fact ¬IsUnit ((p : ℕ) : (ZMod p)[X]) :=
  ⟨by rw [CharP.cast_eq_zero]; exact not_isUnit_zero⟩

/-- `𝔽_p[X]` is complete for the `p`-adic (here trivial) topology. -/
instance : IsAdicComplete (Ideal.span {((p : ℕ) : (ZMod p)[X])}) (ZMod p)[X] := by
  rw [CharP.cast_eq_zero, Ideal.span_singleton_eq_bot.2 (rfl : (0 : (ZMod p)[X]) = 0)]
  infer_instance

/-- In `𝔽_p[X]` the image of Fontaine's `θ` consists of constants: it lands in the elements that
are `p^n`-th powers for every `n`. -/
theorem fontaineTheta_mem_range_C (w : WittVector p (PreTilt (ZMod p)[X] p)) :
    WittVector.fontaineTheta (ZMod p)[X] p w ∈ Set.range (C : ZMod p →+* (ZMod p)[X]) := by
  set a := WittVector.fontaineTheta (ZMod p)[X] p w
  set y := w.coeff 0
  have hpow : ∀ n, PreTilt.coeff 0 y = PreTilt.coeff n y ^ p ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [ih, pow_succ', pow_mul]
      exact congrArg (· ^ p ^ n) (Perfection.coeff_pow_p' y n).symm
  have hdvd : ∀ n, p ^ n ∣ a.natDegree := by
    intro n
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (PreTilt.coeff n y)
    have h := WittVector.mk_fontaineTheta w
    rw [hpow n, ← hb, ← map_pow, Ideal.Quotient.eq, Ideal.mem_span_singleton,
      CharP.cast_eq_zero, zero_dvd_iff, sub_eq_zero] at h
    rw [show a = b ^ p ^ n from h, natDegree_pow]
    exact dvd_mul_right _ _
  have h0 : a.natDegree = 0 :=
    Nat.eq_zero_of_dvd_of_lt (hdvd a.natDegree) (Nat.lt_pow_self (Fact.out : p.Prime).one_lt)
  exact ⟨a.coeff 0, (eq_C_of_natDegree_eq_zero h0).symm⟩

/-- In equal characteristic `p` the construction does not return all of `K`: for
`K = 𝔽_p(X) = Frac 𝔽_p[X]`, `K_0 ≠ K` (it is the prime field `𝔽_p`).
Catalogue: nt-def-maximal-unramified-subextension. -/
theorem maxUnramified_polynomial_ne_top :
    maxUnramified p (ZMod p)[X] (FractionRing (ZMod p)[X]) ≠ ⊤ := by
  set K := FractionRing (ZMod p)[X]
  have hle : maxUnramified p (ZMod p)[X] K ≤ ((algebraMap (ZMod p)[X] K).comp C).fieldRange := by
    rw [maxUnramified, closure_le]
    rintro _ ⟨a, ⟨w, rfl⟩, rfl⟩
    obtain ⟨c, hc⟩ := fontaineTheta_mem_range_C p w
    exact ⟨c, by rw [RingHom.comp_apply, hc]⟩
  intro htop
  obtain ⟨c, hc⟩ := hle (htop ▸ mem_top (algebraMap (ZMod p)[X] K X))
  have h := congrArg (coeff · 1) (IsFractionRing.injective (ZMod p)[X] K hc)
  simp at h

end CharP

end Subfield

namespace AddValuation

variable {L Γ : Type*} [Field L] [LinearOrderedAddCommMonoidWithTop Γ] (v : AddValuation L Γ)
  (E : Type*) [Field E] [Algebra E L]

/-- `Δ_E(a) = ∞` for `a ∈ E`.
Catalogue: nt-not-notation-e-for-the-minimal-distance-to-a-conjugate. -/
theorem conjugateDiscrepancy_algebraMap (a : E) :
    v.conjugateDiscrepancy E (algebraMap E L a) = ⊤ := by
  classical
  simp [conjugateDiscrepancy, minpoly.eq_X_sub_C]

/-- `Δ_E(α) ≠ ∞` for `α ∉ E` separable over `E` whose conjugates all lie in `L`.
Catalogue: nt-not-notation-e-for-the-minimal-distance-to-a-conjugate. -/
theorem conjugateDiscrepancy_ne_top [Nontrivial Γ] {α : L} (hsep : IsSeparable E α)
    (hspl : ((minpoly E α).map (algebraMap E L)).Splits)
    (hα : α ∉ (algebraMap E L).range) : v.conjugateDiscrepancy E α ≠ ⊤ := by
  classical
  have hint : IsIntegral E α := hsep.isIntegral
  have hdeg : 1 < (minpoly E α).natDegree := by
    have h1 := minpoly.natDegree_pos hint
    have h2 : (minpoly E α).natDegree ≠ 1 := fun h => hα (minpoly.natDegree_eq_one_iff.1 h)
    omega
  have hcard : 1 < ((minpoly E α).aroots L).toFinset.card := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots (Polynomial.Separable.map hsep)),
      hspl.natDegree_eq_card_roots.symm, natDegree_map]
    exact hdeg
  obtain ⟨β, hβ, hne⟩ := Finset.exists_mem_ne hcard α
  refine ne_top_of_le_ne_top ?_ (Finset.inf_le hβ)
  rw [Ne, top_iff]
  exact sub_ne_zero.2 hne

end AddValuation
