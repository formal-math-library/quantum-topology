import Canon.Lemmas.ComplementaryLemmas.GLTwoIwasawa.Local
import Canon.Lemmas.ComplementaryLemmas.GLTwoIwasawa.Witnesses.Rational
import Canon.NumberTheory.Automorphic.EisensteinSeries.GLTwo
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.NumberTheory.NumberField.AdeleRing
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.MeasureTheory.Measure.Haar.DistribChar
import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus

open MeasureTheory Matrix.GeneralLinearGroup
open scoped RestrictedProduct InnerProductSpace ComplexConjugate Topology
open Filter

noncomputable section

namespace Matrix.GeneralLinearGroup

/-- `d(a₁, a₂)` has `a₁` then `a₂` on the diagonal.
Catalogue: nt-con-the-isomorphism-ts-b-f-s-2-f-s-2-b. -/
theorem diagonalOfUnits_apply (R : Type*) [CommRing R] (a₁ a₂ : Rˣ) :
    (diagonalOfUnits R a₁ a₂ : Matrix (Fin 2) (Fin 2) R) 0 0 = a₁ ∧
      (diagonalOfUnits R a₁ a₂ : Matrix (Fin 2) (Fin 2) R) 1 1 = a₂ := by
  simp only [diagonalOfUnits, Fin.isValue, diagonal_apply_eq, cons_val_zero, cons_val_one,
    cons_val_fin_one, and_self]

/-- `w = (0 1; -1 0)` (Jacquet–Langlands' sign): `w₀₁ = 1`, `w₁₀ = -1`.
Catalogue: nt-con-local-intertwining-operator-for-principal-series-of-gl-2. -/
theorem weylElement_apply (R : Type*) [CommRing R] :
    (weylElement R : Matrix (Fin 2) (Fin 2) R) 0 1 = 1 ∧
      (weylElement R : Matrix (Fin 2) (Fin 2) R) 1 0 = -1 := by
  simp only [weylElement, Fin.isValue, of_apply, cons_val', cons_val_one, cons_val_fin_one,
    cons_val_zero, and_self]

/-- The Borel subgroup is upper triangular: it contains `n(x)` and not `w` (over a nonzero ring).
Catalogue: nt-con-eisenstein-series. -/
theorem upperRightHom_mem_borel_and_weyl_not_mem (R : Type*) [CommRing R] [Nontrivial R] (x : R) :
    upperRightHom x ∈ borelGLTwo R ∧ weylElement R ∉ borelGLTwo R := by
  refine ⟨by simp only [borelGLTwo, Fin.isValue, upperRightHom, AddChar.coe_mk, Subgroup.mem_mk,
    Submonoid.mem_mk, Subsemigroup.mem_mk, Set.mem_ofPred_eq, of_apply, cons_val', cons_val_zero,
    cons_val_fin_one, cons_val_one], ?_⟩
  simp only [borelGLTwo, Fin.isValue, weylElement, Subgroup.mem_mk, Submonoid.mem_mk,
    Subsemigroup.mem_mk, Set.mem_ofPred_eq, of_apply, cons_val', cons_val_zero, cons_val_fin_one,
    cons_val_one, neg_eq_zero, one_ne_zero, not_false_eq_true]

end Matrix.GeneralLinearGroup

namespace AutomorphicForm

variable {F A : Type*} [Field F] [CommRing A] [Algebra F A] [TopologicalSpace A]
  {η : Aˣ →* Circle}

omit [TopologicalSpace A] in
/-- `α^1(a) = |a|`: with `log|a| = log 2`, `α^1(a) = 2` (not `1/2`).
Catalogue: nt-con-the-set-p-of-equivalence-classes-of-pairs-of-characters-with. -/
theorem idelePow_one_of_log_two (ℓ : Aˣ →* Multiplicative ℝ) (a : Aˣ)
    (h : Multiplicative.toAdd (ℓ a) = Real.log 2) : idelePow ℓ 1 a = 2 := by
  rw [idelePow, h, one_mul, ← Complex.ofReal_exp, Real.exp_log (by norm_num)]
  norm_num

/-- `µ(a)ν(a) = η(a)`.
Catalogue: nt-con-the-set-p-of-equivalence-classes-of-pairs-of-characters-with. -/
theorem EisensteinPair.μ_mul_ν (p : EisensteinPair F η) (a : Aˣ) : p.μ a * p.ν a = η a := by
  rw [← MonoidHom.mul_apply, p.mul_eq]

/-- `η = µν` is trivial on `F^×`: it is an idèle class character.
Catalogue: nt-con-the-set-p-of-equivalence-classes-of-pairs-of-characters-with. -/
theorem EisensteinPair.η_algebraMap (p : EisensteinPair F η) (x : Fˣ) :
    η (Units.map (algebraMap F A : F →* A) x) = 1 := by
  rw [← p.μ_mul_ν, p.μ_algebraMap, p.ν_algebraMap, one_mul]

/-- A pair with `µ ≠ ν` is not fixed by the swap `(µ,ν) ↦ (ν,µ)`.
Catalogue: nt-con-the-hilbert-sum-l-over-p-the-representation-g-s-and-the-glob. -/
theorem EisensteinPair.swap_ne (p : EisensteinPair F η) (h : p.μ ≠ p.ν) : p.swap ≠ p :=
  fun e => h (congrArg EisensteinPair.ν e)

/-- The swap is an involution.
Catalogue: nt-con-the-hilbert-sum-l-over-p-the-representation-g-s-and-the-glob. -/
theorem EisensteinPair.swap_swap (p : EisensteinPair F η) : p.swap.swap = p :=
  rfl

/-- Twisting is reflexive (`r = 0`).
Catalogue: nt-con-the-set-p-of-equivalence-classes-of-pairs-of-characters-with. -/
theorem EisensteinPair.twist_refl (ℓ : Aˣ →* Multiplicative ℝ) (p : EisensteinPair F η) :
    p.Twist ℓ p :=
  ⟨0, fun a => by simp only [idelePow, zero_mul, Complex.exp_zero, mul_one, neg_zero, and_self]⟩

/-- Twisting preserves `µν`: `µα^r · να^{-r} = µν`.
Catalogue: nt-con-the-set-p-of-equivalence-classes-of-pairs-of-characters-with. -/
theorem EisensteinPair.Twist.mul_eq (ℓ : Aˣ →* Multiplicative ℝ) {p q : EisensteinPair F η}
    (h : p.Twist ℓ q) (a : Aˣ) : (q.μ a : ℂ) * q.ν a = p.μ a * p.ν a := by
  obtain ⟨r, hr⟩ := h
  rw [(hr a).1, (hr a).2, idelePow, idelePow]
  have : Complex.exp (r * (Multiplicative.toAdd (ℓ a) : ℝ)) *
      Complex.exp (-r * (Multiplicative.toAdd (ℓ a) : ℝ)) = 1 := by
    rw [← Complex.exp_add]; simp only [neg_mul, add_neg_cancel, Complex.exp_zero]
  linear_combination (p.μ a : ℂ) * p.ν a * this

/-- Two members of `P` in the same twisting class are equal.
Catalogue: nt-con-the-set-p-of-equivalence-classes-of-pairs-of-characters-with. -/
theorem EisensteinParameters.eq_of_twist {ℓ : Aˣ →* Multiplicative ℝ}
    (P : EisensteinParameters F ℓ η) {p q : EisensteinPair F η} (hp : p ∈ P.carrier)
    (hq : q ∈ P.carrier) (h : p.Twist ℓ q) : p = q :=
  (P.existsUnique p).unique ⟨hp, EisensteinPair.twist_refl ℓ p⟩ ⟨hq, h⟩

/-- If `(µ,ν) ∈ P` is twist-equivalent to `(ν,µ)` then `µ = ν` (the source's normalisation).
Catalogue: nt-con-the-set-p-of-equivalence-classes-of-pairs-of-characters-with. -/
theorem EisensteinParameters.μ_eq_ν_of_twist_swap {ℓ : Aˣ →* Multiplicative ℝ}
    (P : EisensteinParameters F ℓ η) {p : EisensteinPair F η} (hp : p ∈ P.carrier)
    (h : p.Twist ℓ p.swap) : p.μ = p.ν :=
  congrArg EisensteinPair.μ (P.eq_of_twist hp (P.swap_mem p hp) h)

/-- Test (the spherical class over `ℚ`, `η = 1`, any `ℓ`): `P` contains exactly one pair of the
twisting class of `(1,1)`, and that pair has `µ = ν`. (The unique member `q` of the class is
swap-stable: `(1,1) ~ q.swap` with `-r`, so `q.swap = q`.)
Catalogue: nt-con-the-set-p-of-equivalence-classes-of-pairs-of-characters-with. -/
theorem EisensteinParameters.existsUnique_twist_one
    (ℓ : (NumberField.AdeleRing ℤ ℚ)ˣ →* Multiplicative ℝ)
    (P : EisensteinParameters ℚ ℓ (1 : (NumberField.AdeleRing ℤ ℚ)ˣ →* Circle)) :
    ∃! q, q ∈ P.carrier ∧
      (⟨1, 1, fun _ => rfl, fun _ => rfl, mul_one 1, continuous_const, continuous_const⟩ :
        EisensteinPair ℚ (1 : (NumberField.AdeleRing ℤ ℚ)ˣ →* Circle)).Twist ℓ q ∧
      q.μ = q.ν := by
  obtain ⟨q, ⟨hq, hoq⟩, huniq⟩ := P.existsUnique
    ⟨1, 1, fun _ => rfl, fun _ => rfl, mul_one 1, continuous_const, continuous_const⟩
  have hswap : q.swap = q := by
    refine huniq _ ⟨P.swap_mem q hq, ?_⟩
    obtain ⟨r, hr⟩ := hoq
    exact ⟨-r, fun a => ⟨(hr a).2, by rw [neg_neg]; exact (hr a).1⟩⟩
  exact ⟨q, ⟨hq, hoq, congrArg EisensteinPair.ν hswap⟩, fun q' hq' => huniq q' ⟨hq'.1, hq'.2.1⟩⟩

variable [IsTopologicalRing A] [LocallyCompactSpace A]

namespace GL2Iwasawa

variable (I : GL2Iwasawa A)

/-- `log|a₁/a₂|` is right `K`-invariant.
Catalogue: nt-con-the-isomorphism-ts-b-f-s-2-f-s-2-b. -/
theorem height_mul_mem (g k : GL (Fin 2) A) (hk : k ∈ I.K) : I.height (g * k) = I.height g := by
  obtain ⟨x, a₁, a₂, k', hk', rfl⟩ := I.exists_eq g
  rw [mul_assoc _ k', I.height_mul, I.height_mul, I.height_mem _ (I.K.mul_mem hk' hk),
    I.height_mem _ hk']

/-- `ℓ = log|·|` depends on `A` alone: two Iwasawa data have the same `ℓ`.
Catalogue: nt-con-the-isomorphism-ts-b-f-s-2-f-s-2-b. -/
theorem ℓ_unique (I J : GL2Iwasawa A) : I.ℓ = J.ℓ :=
  MonoidHom.ext fun a => Multiplicative.toAdd.injective ((I.toAdd_ℓ a).trans (J.toAdd_ℓ a).symm)

/-- `log|a₁/a₂|` depends on `K` alone.
Catalogue: nt-con-the-isomorphism-ts-b-f-s-2-f-s-2-b. -/
theorem height_unique (I J : GL2Iwasawa A) (h : I.K = J.K) : I.height = J.height := by
  funext g
  obtain ⟨x, a₁, a₂, k, hk, rfl⟩ := I.exists_eq g
  rw [I.height_mul, J.height_mul, ℓ_unique I J, I.height_mem k hk, J.height_mem k (h ▸ hk)]

/-- `K` is compact, so it is not all of `GL₂(A)` when that group is not compact.
Catalogue: nt-con-the-isomorphism-ts-b-f-s-2-f-s-2-b. -/
theorem K_ne_top [NoncompactSpace (GL (Fin 2) A)] (I : GL2Iwasawa A) : I.K ≠ ⊤ := fun h =>
  noncompact_univ (GL (Fin 2) A) (by
    have := I.isMaximalCompact_K.1
    rwa [h, Subgroup.coe_top] at this)

/-- `K` is maximal, so it is all of `GL₂(A)` when that group is compact (`A` finite).
Catalogue: nt-con-the-isomorphism-ts-b-f-s-2-f-s-2-b. -/
theorem K_eq_top [CompactSpace (GL (Fin 2) A)] (I : GL2Iwasawa A) : I.K = ⊤ :=
  (I.isMaximalCompact_K.2 ⊤ isCompact_univ le_top).symm

/-- Over `ℝ`, `ℓ` is the logarithm of the usual absolute value: `ℓ(2) = log 2`.
Catalogue: nt-con-the-isomorphism-ts-b-f-s-2-f-s-2-b. -/
theorem toAdd_ℓ_real (I : GL2Iwasawa ℝ) (a : ℝˣ) :
    Multiplicative.toAdd (I.ℓ a) = Real.log |(a : ℝ)| := by
  rw [I.toAdd_ℓ, ComplementaryLemmas.GLTwoIwasawa.distribHaarChar_real, coe_nnnorm, Real.norm_eq_abs]

/-- Over `ℂ`, `ℓ` is the logarithm of the normalised absolute value `zz̄`: `ℓ(2) = log 4`.
Catalogue: nt-con-the-isomorphism-ts-b-f-s-2-f-s-2-b. -/
theorem toAdd_ℓ_complex (I : GL2Iwasawa ℂ) (a : ℂˣ) :
    Multiplicative.toAdd (I.ℓ a) = 2 * Real.log ‖(a : ℂ)‖ := by
  rw [I.toAdd_ℓ, ComplementaryLemmas.GLTwoIwasawa.distribHaarChar_complex, NNReal.coe_pow, coe_nnnorm,
    Real.log_pow, Nat.cast_ofNat]

/-- The induction is normalised: over `ℝ`, every `φ ∈ B(µ,ν)` has `φ(d(4,1)g) = 2 µ(4)ν(1) φ(g)`,
as `|4|^{1/2} = 2`.
Catalogue: nt-con-the-isomorphism-ts-b-f-s-2-f-s-2-b. -/
theorem principalSeries_real_four (I : GL2Iwasawa ℝ) {χ₁ χ₂ : ℝˣ → ℂ} {φ : GL (Fin 2) ℝ → ℂ}
    (hφ : φ ∈ I.principalSeries χ₁ χ₂) (g : GL (Fin 2) ℝ) :
    φ (diagonalOfUnits ℝ (Units.mk0 4 four_ne_zero) 1 * g) =
      2 * χ₁ (Units.mk0 4 four_ne_zero) * χ₂ 1 * φ g := by
  have h := hφ.1 0 (Units.mk0 4 four_ne_zero) 1 g
  have h4 : idelePow I.ℓ (1 / 2) (Units.mk0 4 four_ne_zero / 1) = 2 := by
    rw [div_one, idelePow, toAdd_ℓ_real, Units.val_mk0, abs_of_pos four_pos,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    rw [show (1 / 2 : ℂ) * (2 * (Real.log 2 : ℂ)) = (Real.log 2 : ℂ) by ring, ← Complex.ofReal_exp,
      Real.exp_log two_pos]
    norm_num
  rw [AddChar.map_zero_eq_one, one_mul, h4] at h
  rw [h]
  ring

/-- The spherical function `g ↦ |a₁/a₂|^{1/2}` lies in `B(1,1)`, which is therefore not zero.
Catalogue: nt-con-the-isomorphism-ts-b-f-s-2-f-s-2-b. -/
theorem exp_half_height_mem :
    (fun g => Complex.exp (1 / 2 * I.height g)) ∈
      I.principalSeries (fun _ => 1) (fun _ => 1) := by
  refine ⟨fun x a₁ a₂ g => ?_, ?_, ?_⟩
  · beta_reduce
    rw [I.height_mul, idelePow, map_div, toAdd_div, one_mul, one_mul, ← Complex.exp_add]
    push_cast
    ring_nf
  · refine Submodule.finiteDimensional_of_le
      (S₂ := Submodule.span ℂ {fun g => Complex.exp (1 / 2 * I.height g)})
      (Submodule.span_le.2 ?_)
    rintro _ ⟨k, rfl⟩
    refine Submodule.subset_span (funext fun g => ?_)
    beta_reduce
    rw [I.height_mul_mem g k k.2]
  · have := I.continuous_height
    fun_prop

/-- If `χ₁(1)χ₂(1) ≠ 1` then `B(χ₁, χ₂) = 0` (`d(1,1) = 1`).
Catalogue: nt-con-the-isomorphism-ts-b-f-s-2-f-s-2-b. -/
theorem principalSeries_eq_bot (χ₁ χ₂ : Aˣ → ℂ) (h : χ₁ 1 * χ₂ 1 ≠ 1) :
    I.principalSeries χ₁ χ₂ = ⊥ := by
  refine eq_bot_iff.2 fun φ hφ => (Submodule.mem_bot ℂ).2 (funext fun g => ?_)
  have h1 := hφ.1 0 1 1 g
  have hd : diagonalOfUnits A 1 1 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [diagonalOfUnits, Units.val_one, inv_one, Fin.zero_eta, Fin.isValue, Fin.mk_one,
        ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true, Matrix.diagonal_apply_eq,
        Matrix.diagonal_apply_ne, Nat.reduceAdd, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Matrix.one_apply_eq, Matrix.one_apply_ne]
  simp only [AddChar.map_zero_eq_one, hd, one_mul, div_one, idelePow, map_one, toAdd_one,
    Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h1
  have h2 : (1 - χ₁ 1 * χ₂ 1) * φ g = 0 := by linear_combination h1
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact absurd (by linear_combination -h3) h
  · exact h3

/-- `T_s⁻¹` carries `B(χ₁, χ₂)` into `B(χ₁α^{s/2}, χ₂α^{-s/2})`.
Catalogue: nt-con-the-isomorphism-ts-b-f-s-2-f-s-2-b. -/
theorem toFlat_symm_mem (χ₁ χ₂ : Aˣ → ℂ) (s : ℂ) {φ : GL (Fin 2) A → ℂ}
    (hφ : φ ∈ I.principalSeries χ₁ χ₂) :
    (I.toFlat s).symm φ ∈
      I.principalSeries (χ₁ * idelePow I.ℓ (s / 2)) (χ₂ * idelePow I.ℓ (-s / 2)) := by
  refine ⟨fun x a₁ a₂ g => ?_, ?_, ?_⟩
  · change Complex.exp (s / 2 * I.height _) * φ _ = _ * (Complex.exp (s / 2 * I.height g) * φ g)
    rw [I.height_mul, hφ.1]
    simp only [Pi.mul_apply, idelePow]
    push_cast
    rw [show s / 2 * (((Multiplicative.toAdd (I.ℓ a₁) : ℝ) : ℂ) -
      ((Multiplicative.toAdd (I.ℓ a₂) : ℝ) : ℂ) + (I.height g : ℂ)) =
        s / 2 * ((Multiplicative.toAdd (I.ℓ a₁) : ℝ) : ℂ) +
        -s / 2 * ((Multiplicative.toAdd (I.ℓ a₂) : ℝ) : ℂ) + s / 2 * (I.height g : ℂ) by ring,
      Complex.exp_add, Complex.exp_add]
    ring
  · have := hφ.2.1
    refine Submodule.finiteDimensional_of_le
      (S₂ := (Submodule.span ℂ (Set.range fun k : I.K => fun g => φ (g * k))).map
        (I.toFlat s).symm.toLinearMap) ?_
    rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    refine Submodule.subset_span ⟨fun g => φ (g * k), ⟨k, rfl⟩, funext fun g => ?_⟩
    change Complex.exp (s / 2 * I.height g) * φ (g * k) =
      Complex.exp (s / 2 * I.height (g * k)) * φ (g * k)
    rw [I.height_mul_mem g k k.2]
  · have := I.continuous_height
    have := hφ.2.2
    change Continuous fun g => Complex.exp (s / 2 * I.height g) * φ g
    fun_prop

/-- `ρ(k)`, `k ∈ K`, preserves `B(χ₁, χ₂)`.
Catalogue: nt-con-the-unitary-structure-on-b-f-s-2-f-s-2-for-s-purely-imaginar. -/
theorem rightTranslate_mem (χ₁ χ₂ : Aˣ → ℂ) (k : I.K) {φ : GL (Fin 2) A → ℂ}
    (hφ : φ ∈ I.principalSeries χ₁ χ₂) : rightTranslate (k : GL (Fin 2) A) φ ∈
      I.principalSeries χ₁ χ₂ := by
  refine ⟨fun x a₁ a₂ g => ?_, ?_, hφ.2.2.comp (continuous_mul_const (k : GL (Fin 2) A))⟩
  · change φ (_ * k) = _ * φ (g * k)
    rw [mul_assoc, hφ.1]
  · have := hφ.2.1
    refine Submodule.finiteDimensional_of_le
      (S₂ := Submodule.span ℂ (Set.range fun k : I.K => fun g => φ (g * k)))
      (Submodule.span_mono ?_)
    rintro _ ⟨k', rfl⟩
    exact ⟨k' * k, funext fun g => by
      simp only [Subgroup.coe_mul, rightTranslate, LinearMap.coe_mk, AddHom.coe_mk, mul_assoc]⟩

omit [TopologicalSpace A] [IsTopologicalRing A] [LocallyCompactSpace A] in
/-- `ρ(h₁h₂) = ρ(h₁)ρ(h₂)`: right translation is a representation (`(ρ(g)φ)(h) = φ(hg)`).
Catalogue: nt-con-the-unitary-structure-on-b-f-s-2-f-s-2-for-s-purely-imaginar. -/
theorem _root_.AutomorphicForm.rightTranslate_mul (h₁ h₂ : GL (Fin 2) A) :
    rightTranslate (h₁ * h₂) = rightTranslate h₁ ∘ₗ rightTranslate h₂ :=
  LinearMap.ext fun φ => funext fun g => congrArg φ (mul_assoc g h₁ h₂).symm

/-- On `K`, `ρ(k, µ, ν, s) = T_sρ(k)T_s⁻¹` is plain right translation (`T_s` commutes with `K`).
Catalogue: nt-con-the-unitary-structure-on-b-f-s-2-f-s-2-for-s-purely-imaginar. -/
theorem flatTranslate_of_mem (s : ℂ) {k : GL (Fin 2) A} (hk : k ∈ I.K)
    (φ : GL (Fin 2) A → ℂ) : I.flatTranslate s k φ = rightTranslate k φ := by
  funext g
  change Complex.exp (-(s / 2) * I.height g) *
    (Complex.exp (s / 2 * I.height (g * k)) * φ (g * k)) = φ (g * k)
  rw [I.height_mul_mem g k hk, ← mul_assoc, ← Complex.exp_add, neg_mul, neg_add_cancel,
    Complex.exp_zero, one_mul]

/-- With `M(s) = id`, `N(s) = T_{-s}T_s⁻¹` is multiplication by `|a₁/a₂|^s`.
Catalogue: nt-not-t-conjugated-global-intertwining-operator-n-s. -/
theorem conjugatedIntertwining_id (s : ℂ) (φ : GL (Fin 2) A → ℂ) (g : GL (Fin 2) A) :
    I.conjugatedIntertwining (fun _ => id) s φ g = Complex.exp (s * I.height g) * φ g := by
  change Complex.exp (-(-s / 2) * I.height g) * (Complex.exp (s / 2 * I.height g) * φ g) = _
  rw [← mul_assoc, ← Complex.exp_add]
  ring_nf

/-- Degenerate: `T_0 = 1`, so `N(0) = M(0)`.
Catalogue: nt-not-t-conjugated-global-intertwining-operator-n-s. -/
theorem conjugatedIntertwining_zero (M : ℂ → (GL (Fin 2) A → ℂ) → GL (Fin 2) A → ℂ)
    (φ : GL (Fin 2) A → ℂ) : I.conjugatedIntertwining M 0 φ = M 0 φ := by
  have e : (I.toFlat 0).symm φ = φ := funext fun g => by
    change Complex.exp (0 / 2 * I.height g) * φ g = φ g
    rw [zero_div, zero_mul, Complex.exp_zero, one_mul]
  funext g
  change Complex.exp (-(-0 / 2) * I.height g) * M 0 ((I.toFlat 0).symm φ) g = _
  rw [e, neg_zero, zero_div, neg_zero, zero_mul, Complex.exp_zero, one_mul]

/-- With `M(s) = id`, `M'(s) = T_{-s}⁻¹N'(s)T_s` is multiplication by `log|a₁/a₂|`
(`N(s) = |a₁/a₂|^s`).
Catalogue: nt-con-global-intertwining-operator-m-s. -/
theorem intertwiningDeriv_id (s : ℂ) (φ : GL (Fin 2) A → ℂ) (g : GL (Fin 2) A) :
    I.intertwiningDeriv (fun _ => id) s φ g = I.height g * φ g := by
  have hd : deriv (fun t => I.conjugatedIntertwining (fun _ => id) t (I.toFlat s φ) g) s =
      Complex.exp (s * I.height g) * I.height g * I.toFlat s φ g := by
    simp only [conjugatedIntertwining_id]
    exact (HasDerivAt.deriv (HasDerivAt.mul_const (HasDerivAt.cexp
      (HasDerivAt.mul_const (hasDerivAt_id s) (I.height g : ℂ))) _)).trans
      (by simp only [id_eq, one_mul])
  change Complex.exp (-s / 2 * I.height g) *
    deriv (fun t => I.conjugatedIntertwining (fun _ => id) t (I.toFlat s φ) g) s = _
  rw [hd]
  change Complex.exp (-s / 2 * I.height g) * (Complex.exp (s * I.height g) * I.height g *
    (Complex.exp (-(s / 2) * I.height g) * φ g)) = _
  have h1 : Complex.exp (-s / 2 * I.height g) * Complex.exp (s * I.height g) *
      Complex.exp (-(s / 2) * I.height g) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_zero]
    congr 1
    ring
  linear_combination (I.height g * φ g) * h1

/-- `R(s)` is determined on `Re s ≥ 0` by the integral for `Re s > 0` (continuation).
Catalogue: nt-con-local-intertwining-operator-for-principal-series-of-gl-2. -/
theorem _root_.AutomorphicForm.LocalIntertwining.flat_eq {Kv : Type*} [Field Kv]
    [TopologicalSpace Kv] [IsTopologicalRing Kv] [LocallyCompactSpace Kv] [MeasurableSpace Kv]
    [BorelSpace Kv] {I : GL2Iwasawa Kv} {μ ν : Kvˣ → ℂ} {L ε : ℂ → ℂ} {dx : Measure Kv}
    [dx.IsAddHaarMeasure]
    (R₁ R₂ : LocalIntertwining I μ ν L ε dx) {φ : GL (Fin 2) Kv → ℂ}
    (hφ : φ ∈ I.principalSeries μ ν) (g : GL (Fin 2) Kv) {s : ℂ} (hs : 0 ≤ s.re) :
    I.toFlat (-s) (R₁.R s ((I.toFlat s).symm φ)) g =
      I.toFlat (-s) (R₂.R s ((I.toFlat s).symm φ)) g := by
  refine Set.EqOn.of_subset_closure (s := {s : ℂ | 0 < s.re}) (fun t ht => ?_)
    (R₁.continuousOn φ hφ g) (R₂.continuousOn φ hφ g)
    (fun t (ht : 0 < t.re) => (le_of_lt ht : 0 ≤ t.re))
    (by rw [Complex.closure_setOfPred_lt_re]) hs
  have hm := I.toFlat_symm_mem μ ν t hφ
  have : R₁.R t ((I.toFlat t).symm φ) = R₂.R t ((I.toFlat t).symm φ) :=
    funext fun g' => (R₁.eq_integral t ht _ hm g').trans (R₂.eq_integral t ht _ hm g').symm
  simp only [this]

/-- Normalisation `L(1+s)/L(s) · ε(1-s)⁻¹`: with `L(t) = t`, `ε(t) = t + 2` and `s = 1` the factor
is `(2/1) · 2⁻¹ = 1` (`L(s)/L(1+s)` would give `1/4`, an uninverted `ε` would give `4`).
Catalogue: nt-con-local-intertwining-operator-for-principal-series-of-gl-2. -/
theorem _root_.AutomorphicForm.LocalIntertwining.R_one_of_normalisation {Kv : Type*} [Field Kv]
    [TopologicalSpace Kv] [IsTopologicalRing Kv] [LocallyCompactSpace Kv] [MeasurableSpace Kv]
    [BorelSpace Kv] {I : GL2Iwasawa Kv} {μ ν : Kvˣ → ℂ} {dx : Measure Kv} [dx.IsAddHaarMeasure]
    (T : LocalIntertwining I μ ν (fun t => t) (fun t => t + 2) dx) {φ : GL (Fin 2) Kv → ℂ}
    (hφ : φ ∈ I.principalSeries (μ * idelePow I.ℓ (1 / 2)) (ν * idelePow I.ℓ (-1 / 2)))
    (g : GL (Fin 2) Kv) :
    T.R 1 φ g = ∫ x, φ (weylElement Kv * upperRightHom x * g) ∂dx := by
  rw [T.eq_integral 1 (by norm_num) φ hφ g]
  norm_num

/-- Degenerate: with `ε ≡ 0` (so `ε(1-s)⁻¹ = 0`), `R(s) = 0` on the principal series, `Re s > 0`.
Catalogue: nt-con-local-intertwining-operator-for-principal-series-of-gl-2. -/
theorem _root_.AutomorphicForm.LocalIntertwining.R_eq_zero_of_ε_zero {Kv : Type*} [Field Kv]
    [TopologicalSpace Kv] [IsTopologicalRing Kv] [LocallyCompactSpace Kv] [MeasurableSpace Kv]
    [BorelSpace Kv] {I : GL2Iwasawa Kv} {μ ν : Kvˣ → ℂ} {L : ℂ → ℂ} {dx : Measure Kv}
    [dx.IsAddHaarMeasure] (T : LocalIntertwining I μ ν L (fun _ => 0) dx) {s : ℂ} (hs : 0 < s.re)
    {φ : GL (Fin 2) Kv → ℂ}
    (hφ : φ ∈ I.principalSeries (μ * idelePow I.ℓ (s / 2)) (ν * idelePow I.ℓ (-s / 2)))
    (g : GL (Fin 2) Kv) : T.R s φ g = 0 := by
  rw [T.eq_integral s hs φ hφ g]
  simp only [inv_zero, mul_zero, zero_mul]

end GL2Iwasawa

/-- Two Eisenstein series agree for `Re s > 1` (both are the series there).
Catalogue: nt-con-eisenstein-series. -/
theorem EisensteinSeries.eq_of_one_lt_re {I : GL2Iwasawa A} {p : EisensteinPair F η}
    (E₁ E₂ : EisensteinSeries F I p) {φ : GL (Fin 2) A → ℂ}
    (hφ : φ ∈ I.principalSeries (fun a => (p.μ a : ℂ)) (fun a => (p.ν a : ℂ))) {s : ℂ}
    (hs : 1 < s.re) (g : GL (Fin 2) A) : E₁.E φ s g = E₂.E φ s g :=
  (E₁.eq_tsum φ hφ s hs g).trans (E₂.eq_tsum φ hφ s hs g).symm

/-- Uniqueness: two Eisenstein series on the same data agree at every `s` (they agree for
`Re s > 1`, hence off a discrete set, and both are meromorphic in normal form).
Catalogue: nt-con-eisenstein-series. -/
theorem EisensteinSeries.eq_of_mem {I : GL2Iwasawa A} {p : EisensteinPair F η}
    (E₁ E₂ : EisensteinSeries F I p) {φ : GL (Fin 2) A → ℂ}
    (hφ : φ ∈ I.principalSeries (fun a => (p.μ a : ℂ)) (fun a => (p.ν a : ℂ))) (s : ℂ)
    (g : GL (Fin 2) A) : E₁.E φ s g = E₂.E φ s g := by
  have h₁ := E₁.meromorphicNFOn φ hφ g
  have h₂ := E₂.meromorphicNFOn φ hφ g
  set f : ℂ → ℂ := fun t => E₁.E φ t g - E₂.E φ t g with hf
  have hmer : MeromorphicOn f Set.univ := h₁.meromorphicOn.sub h₂.meromorphicOn
  have htop2 : meromorphicOrderAt f 2 = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    have hU : {t : ℂ | 1 < t.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [nhdsWithin_le_nhds hU] with t ht
    show E₁.E φ t g - E₂.E φ t g = 0
    rw [E₁.eq_tsum φ hφ t ht g, E₂.eq_tsum φ hφ t ht g, sub_self]
  have htop : meromorphicOrderAt f s = ⊤ := by
    by_contra h
    exact hmer.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ
      (Set.mem_univ s) (Set.mem_univ 2) h htop2
  have hne : (fun t => E₁.E φ t g) =ᶠ[𝓝[≠] s] fun t => E₂.E φ t g := by
    filter_upwards [meromorphicOrderAt_eq_top_iff.1 htop] with t ht
    exact sub_eq_zero.1 ht
  exact (((h₁ (Set.mem_univ s)).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
    (h₂ (Set.mem_univ s))).1 hne).eq_of_nhds

/-- Degenerate: the Eisenstein series of the zero section vanishes at every `s` (the series is `0`
for `Re s > 1`, and the normal form pins the continuation).
Catalogue: nt-con-eisenstein-series. -/
theorem EisensteinSeries.E_zero {I : GL2Iwasawa A} {p : EisensteinPair F η}
    (E : EisensteinSeries F I p) (s : ℂ) (g : GL (Fin 2) A) : E.E 0 s g = 0 := by
  have h₀ : (0 : GL (Fin 2) A → ℂ) ∈
      I.principalSeries (fun a => (p.μ a : ℂ)) (fun a => (p.ν a : ℂ)) := Submodule.zero_mem _
  have h₁ := E.meromorphicNFOn 0 h₀ g
  set f : ℂ → ℂ := fun t => E.E 0 t g with hf
  have htop2 : meromorphicOrderAt f 2 = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    have hU : {t : ℂ | 1 < t.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [nhdsWithin_le_nhds hU] with t ht
    show E.E 0 t g = 0
    rw [E.eq_tsum 0 h₀ t ht g, map_zero]
    exact tsum_zero
  have htop : meromorphicOrderAt f s = ⊤ := by
    by_contra h
    exact h₁.meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ
      (Set.mem_univ s) (Set.mem_univ 2) h htop2
  have hne : f =ᶠ[𝓝[≠] s] fun _ => 0 := meromorphicOrderAt_eq_top_iff.1 htop
  exact ((h₁ (Set.mem_univ s)).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
    analyticAt_const.meromorphicNFAt).1 hne |>.eq_of_nhds

/-- Additivity off the poles: where `s ↦ E(g, φ, s)` and `s ↦ E(g, ψ, s)` are analytic (and the
series converge for `Re s > 1`), `E(g, φ + ψ, s) = E(g, φ, s) + E(g, ψ, s)`. At a common pole with
cancelling residues the normal form gives `0` on the left, so `E` is not a linear map.
Catalogue: nt-con-eisenstein-series. -/
theorem EisensteinSeries.E_add_of_analyticAt {I : GL2Iwasawa A} {p : EisensteinPair F η}
    (E : EisensteinSeries F I p) {φ ψ : GL (Fin 2) A → ℂ}
    (hφ : φ ∈ I.principalSeries (fun a => (p.μ a : ℂ)) (fun a => (p.ν a : ℂ)))
    (hψ : ψ ∈ I.principalSeries (fun a => (p.μ a : ℂ)) (fun a => (p.ν a : ℂ)))
    (g : GL (Fin 2) A)
    (hsφ : ∀ t : ℂ, 1 < t.re → Summable fun γ : Quotient (QuotientGroup.rightRel (borelGLTwo F)) =>
      (I.toFlat t).symm φ (map (n := Fin 2) (algebraMap F A) γ.out * g))
    (hsψ : ∀ t : ℂ, 1 < t.re → Summable fun γ : Quotient (QuotientGroup.rightRel (borelGLTwo F)) =>
      (I.toFlat t).symm ψ (map (n := Fin 2) (algebraMap F A) γ.out * g))
    {s : ℂ} (h₁ : AnalyticAt ℂ (fun t => E.E φ t g) s)
    (h₂ : AnalyticAt ℂ (fun t => E.E ψ t g) s) :
    E.E (φ + ψ) s g = E.E φ s g + E.E ψ s g := by
  have hφψ := Submodule.add_mem _ hφ hψ
  have hm := E.meromorphicNFOn (φ + ψ) hφψ g
  set f : ℂ → ℂ := fun t => E.E (φ + ψ) t g - (E.E φ t g + E.E ψ t g) with hf
  have hmer : MeromorphicOn f Set.univ := hm.meromorphicOn.sub
    ((E.meromorphicNFOn φ hφ g).meromorphicOn.add (E.meromorphicNFOn ψ hψ g).meromorphicOn)
  have htop2 : meromorphicOrderAt f 2 = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    have hU : {t : ℂ | 1 < t.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [nhdsWithin_le_nhds hU] with t ht
    show E.E (φ + ψ) t g - (E.E φ t g + E.E ψ t g) = 0
    rw [E.eq_tsum _ hφψ t ht g, E.eq_tsum φ hφ t ht g, E.eq_tsum ψ hψ t ht g,
      ← (hsφ t ht).tsum_add (hsψ t ht), map_add, sub_eq_zero]
    rfl
  have htop : meromorphicOrderAt f s = ⊤ := by
    by_contra h
    exact hmer.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ
      (Set.mem_univ s) (Set.mem_univ 2) h htop2
  have hne : (fun t => E.E (φ + ψ) t g) =ᶠ[𝓝[≠] s] fun t => E.E φ t g + E.E ψ t g := by
    filter_upwards [meromorphicOrderAt_eq_top_iff.1 htop] with t ht
    exact sub_eq_zero.1 ht
  exact ((hm (Set.mem_univ s)).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
    (h₁.add h₂).meromorphicNFAt).1 hne |>.eq_of_nhds

/-- Automorphy for `Re s > 1`: `E(γg, φ, s) = E(g, φ, s)` for `γ ∈ GL₂(F)`. The summand depends only
on the coset `B_Fγ` (`µ`, `ν` and `ℓ` are trivial on `F^×`), and `γ' ↦ γ'γ` permutes `B_F\G_F`.
Catalogue: nt-con-eisenstein-series. -/
theorem EisensteinSeries.E_map_mul_of_one_lt_re {I : GL2Iwasawa A} {p : EisensteinPair F η}
    (E : EisensteinSeries F I p) {φ : GL (Fin 2) A → ℂ}
    (hφ : φ ∈ I.principalSeries (fun a => (p.μ a : ℂ)) (fun a => (p.ν a : ℂ))) {s : ℂ}
    (hs : 1 < s.re) (γ : GL (Fin 2) F) (g : GL (Fin 2) A) :
    E.E φ s (map (n := Fin 2) (algebraMap F A) γ * g) = E.E φ s g := by
  have hψ := I.toFlat_symm_mem _ _ s hφ
  have hinv : ∀ b ∈ borelGLTwo F, ∀ h : GL (Fin 2) A,
      (I.toFlat s).symm φ (map (n := Fin 2) (algebraMap F A) b * h) = (I.toFlat s).symm φ h := by
    intro b hb h
    have hb' : (b : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 := hb
    have hdet : (b : Matrix (Fin 2) (Fin 2) F).det ≠ 0 := by
      rw [← Matrix.GeneralLinearGroup.val_det_apply]; exact Units.ne_zero _
    rw [Matrix.det_fin_two, hb', mul_zero, sub_zero] at hdet
    set u₁ := Units.mk0 _ (left_ne_zero_of_mul hdet)
    set u₂ := Units.mk0 _ (right_ne_zero_of_mul hdet)
    have hdec : map (n := Fin 2) (algebraMap F A) b =
        upperRightHom (algebraMap F A ((b : Matrix (Fin 2) (Fin 2) F) 0 1 /
          (b : Matrix (Fin 2) (Fin 2) F) 1 1)) *
        diagonalOfUnits A (Units.map (algebraMap F A : F →* A) u₁)
          (Units.map (algebraMap F A : F →* A) u₂) := by
      ext i j
      fin_cases i <;> fin_cases j
      · simp only [Matrix.GeneralLinearGroup.map_apply, upperRightHom, diagonalOfUnits, u₁, u₂,
          Fin.zero_eta, Fin.isValue, AddChar.coe_mk, Units.val_mul, Matrix.mul_apply,
          Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_fin_one, Matrix.cons_val_one, Matrix.diagonal_apply_eq,
          Matrix.diagonal_apply_ne _ (show (1 : Fin 2) ≠ 0 by decide), one_mul, mul_zero,
          add_zero, Units.coe_map, MonoidHom.coe_coe, Units.val_mk0]
      · simp only [Matrix.GeneralLinearGroup.map_apply, upperRightHom, diagonalOfUnits, u₁, u₂,
          Fin.zero_eta, Fin.isValue, Fin.mk_one, AddChar.coe_mk, Units.val_mul, Matrix.mul_apply,
          Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_fin_one, Matrix.cons_val_one, Matrix.diagonal_apply_eq,
          Matrix.diagonal_apply_ne _ (show (0 : Fin 2) ≠ 1 by decide), mul_zero, zero_add,
          Units.coe_map, MonoidHom.coe_coe, Units.val_mk0, ← map_mul,
          div_mul_cancel₀ _ (right_ne_zero_of_mul hdet)]
      · simp only [Matrix.GeneralLinearGroup.map_apply, upperRightHom, diagonalOfUnits, u₁, u₂,
          Fin.zero_eta, Fin.isValue, Fin.mk_one, AddChar.coe_mk, Units.val_mul, Matrix.mul_apply,
          Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_fin_one, Matrix.cons_val_one, Matrix.diagonal_apply_eq,
          Matrix.diagonal_apply_ne, ne_eq, one_ne_zero, not_false_eq_true, zero_mul, mul_zero,
          add_zero, hb', map_zero]
      · simp only [Matrix.GeneralLinearGroup.map_apply, upperRightHom, diagonalOfUnits, u₁, u₂,
          Fin.isValue, Fin.mk_one, AddChar.coe_mk, Units.val_mul, Matrix.mul_apply,
          Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_fin_one, Matrix.cons_val_one, Matrix.diagonal_apply_eq, zero_mul,
          one_mul, zero_add, Units.coe_map, MonoidHom.coe_coe, Units.val_mk0]
    rw [hdec, hψ.1]
    simp only [Pi.mul_apply, idelePow, map_div, E.ℓ_algebraMap, p.μ_algebraMap, p.ν_algebraMap,
      div_one, toAdd_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, Circle.coe_one,
      mul_one, one_mul]
  have hrep : ∀ γ₁ γ₂ : GL (Fin 2) F, QuotientGroup.rightRel (borelGLTwo F) γ₁ γ₂ →
      ∀ h : GL (Fin 2) A, (I.toFlat s).symm φ (map (n := Fin 2) (algebraMap F A) γ₂ * h) =
        (I.toFlat s).symm φ (map (n := Fin 2) (algebraMap F A) γ₁ * h) := by
    intro γ₁ γ₂ hr h
    rw [QuotientGroup.rightRel_apply] at hr
    rw [show map (n := Fin 2) (algebraMap F A) γ₂ = map (n := Fin 2) (algebraMap F A)
        (γ₂ * γ₁⁻¹) * map (n := Fin 2) (algebraMap F A) γ₁ by
      rw [← map_mul, inv_mul_cancel_right], mul_assoc, hinv _ hr]
  let e : Quotient (QuotientGroup.rightRel (borelGLTwo F)) ≃
      Quotient (QuotientGroup.rightRel (borelGLTwo F)) :=
    { toFun := Quotient.map' (· * γ) fun a b hab => by
        rw [QuotientGroup.rightRel_apply] at hab ⊢
        rwa [mul_inv_rev, mul_assoc, mul_inv_cancel_left]
      invFun := Quotient.map' (· * γ⁻¹) fun a b hab => by
        rw [QuotientGroup.rightRel_apply] at hab ⊢
        rwa [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
      left_inv := fun c => by
        induction c using Quotient.inductionOn'
        simp only [Quotient.map'_mk'', mul_inv_cancel_right]
      right_inv := fun c => by
        induction c using Quotient.inductionOn'
        simp only [Quotient.map'_mk'', inv_mul_cancel_right] }
  rw [E.eq_tsum φ hφ s hs, E.eq_tsum φ hφ s hs,
    ← e.tsum_eq fun c => (I.toFlat s).symm φ (map (n := Fin 2) (algebraMap F A) c.out * g)]
  refine tsum_congr fun c => ?_
  have hc : e c = Quotient.mk _ (c.out * γ) := by
    conv_lhs => rw [← Quotient.out_eq c]
    rfl
  rw [← mul_assoc, ← map_mul]
  exact hrep _ _ (hc ▸ Quotient.mk_out (s := QuotientGroup.rightRel (borelGLTwo F)) _) g

/-- Sign of the constant term: where `E(ng, T_sφ, s)` vanishes on `N_A g`, `M(s)φ(g) = -φ(g)`.
Catalogue: nt-con-intertwining-operator-constant-term-of-an-eisenstein-series. -/
theorem EisensteinSeries.constantTermOperator_of_vanish [MeasurableSpace A] [BorelSpace A]
    {I : GL2Iwasawa A}
    {p : EisensteinPair F η} (E : EisensteinSeries F I p)
    (dn : Measure (A ⧸ (algebraMap F A).range.toAddSubgroup)) [dn.IsAddHaarMeasure]
    [IsProbabilityMeasure dn] (s : ℂ)
    (φ : GL (Fin 2) A → ℂ) (g : GL (Fin 2) A)
    (h : ∀ x : A, E.E (I.toFlat s φ) s (upperRightHom x * g) = 0) :
    E.constantTermOperator dn s φ g = -φ g := by
  simp only [EisensteinSeries.constantTermOperator, h, integral_zero, zero_sub]

/-- `dn` has mass `1`: where `E(ng, T_sφ, s) = c` on `N_A g`, `M(s)φ(g) = c - φ(g)`.
Catalogue: nt-con-intertwining-operator-constant-term-of-an-eisenstein-series. -/
theorem EisensteinSeries.constantTermOperator_of_const [MeasurableSpace A] [BorelSpace A]
    {I : GL2Iwasawa A}
    {p : EisensteinPair F η} (E : EisensteinSeries F I p)
    (dn : Measure (A ⧸ (algebraMap F A).range.toAddSubgroup)) [dn.IsAddHaarMeasure]
    [IsProbabilityMeasure dn] (s : ℂ)
    (φ : GL (Fin 2) A → ℂ) (g : GL (Fin 2) A) (c : ℂ)
    (h : ∀ x : A, E.E (I.toFlat s φ) s (upperRightHom x * g) = c) :
    E.constantTermOperator dn s φ g = c - φ g := by
  simp only [EisensteinSeries.constantTermOperator, h, integral_const, probReal_univ, one_smul]

/-- Degenerate: `M(s)0 = 0`.
Catalogue: nt-con-intertwining-operator-constant-term-of-an-eisenstein-series. -/
theorem EisensteinSeries.constantTermOperator_zero [MeasurableSpace A] [BorelSpace A]
    {I : GL2Iwasawa A}
    {p : EisensteinPair F η} (E : EisensteinSeries F I p)
    (dn : Measure (A ⧸ (algebraMap F A).range.toAddSubgroup)) [dn.IsAddHaarMeasure]
    [IsProbabilityMeasure dn] (s : ℂ)
    (g : GL (Fin 2) A) : E.constantTermOperator dn s 0 g = 0 := by
  simp only [EisensteinSeries.constantTermOperator, map_zero, E.E_zero, Pi.zero_apply,
    integral_zero, sub_zero]

/-- `dn` is invariant: for `Re s > 1` and `T_sφ ∈ B(µ,ν)`, `g ↦ M(s)φ(g) + φ(g)` (the constant term
of `E(·, T_sφ, s)`) is left `N_A`-invariant, `M(s)φ(n(y)g) + φ(n(y)g) = M(s)φ(g) + φ(g)`. A
non-invariant `dn` (a point mass) falsifies it.
Catalogue: nt-con-intertwining-operator-constant-term-of-an-eisenstein-series. -/
theorem EisensteinSeries.constantTermOperator_upperRightHom_mul [MeasurableSpace A]
    [BorelSpace A] {I : GL2Iwasawa A} {p : EisensteinPair F η} (E : EisensteinSeries F I p)
    (dn : Measure (A ⧸ (algebraMap F A).range.toAddSubgroup)) [dn.IsAddHaarMeasure]
    [IsProbabilityMeasure dn] {s : ℂ} (hs : 1 < s.re) {φ : GL (Fin 2) A → ℂ}
    (hφ : I.toFlat s φ ∈ I.principalSeries (fun a => (p.μ a : ℂ)) (fun a => (p.ν a : ℂ)))
    (y : A) (g : GL (Fin 2) A) :
    E.constantTermOperator dn s φ (upperRightHom y * g) + φ (upperRightHom y * g) =
      E.constantTermOperator dn s φ g + φ g := by
  have hF : ∀ (x : F) (a : A), E.E (I.toFlat s φ) s (upperRightHom (algebraMap F A x + a) * g) =
      E.E (I.toFlat s φ) s (upperRightHom a * g) := by
    intro x a
    have hmap : upperRightHom (algebraMap F A x) =
        map (n := Fin 2) (algebraMap F A) (upperRightHom x) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [upperRightHom_apply, Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Matrix.GeneralLinearGroup.map_apply, map_one, map_zero]
    rw [AddChar.map_add_eq_mul, hmap, mul_assoc]
    exact E.E_map_mul_of_one_lt_re hφ hs _ _
  have hmeas : ∀ c : A ⧸ (algebraMap F A).range.toAddSubgroup, Measurable (c + ·) := by
    intro c
    induction c using QuotientAddGroup.induction_on with
    | H c =>
      exact measurable_from_quotient.2 (measurable_quotient_mk''.comp (measurable_const_add c))
  have : MeasurableAdd (A ⧸ (algebraMap F A).range.toAddSubgroup) :=
    ⟨hmeas, fun c => by simpa only [add_comm] using hmeas c⟩
  have key : ∀ x : A ⧸ (algebraMap F A).range.toAddSubgroup,
      E.E (I.toFlat s φ) s (upperRightHom (Quotient.out x) * (upperRightHom y * g)) =
        E.E (I.toFlat s φ) s (upperRightHom (Quotient.out (x + (y : A ⧸ _))) * g) := by
    intro x
    have hx : ((Quotient.out x + y : A) : A ⧸ (algebraMap F A).range.toAddSubgroup) =
        ((Quotient.out (x + (y : A ⧸ _)) : A) : A ⧸ (algebraMap F A).range.toAddSubgroup) := by
      rw [QuotientAddGroup.mk_add, QuotientAddGroup.out_eq', QuotientAddGroup.out_eq']
    obtain ⟨t, ht⟩ := RingHom.mem_range.1 (QuotientAddGroup.eq.1 hx)
    rw [show Quotient.out (x + (y : A ⧸ _)) = algebraMap F A t + (Quotient.out x + y) by
      rw [ht]; abel, hF, AddChar.map_add_eq_mul, mul_assoc]
  simp only [EisensteinSeries.constantTermOperator, sub_add_cancel, key]
  exact integral_add_right_eq_self (fun x : A ⧸ (algebraMap F A).range.toAddSubgroup =>
    E.E (I.toFlat s φ) s (upperRightHom (Quotient.out x) * g)) _

omit [IsTopologicalRing A] [LocallyCompactSpace A] in
/-- With `Λ(t, χ) = t`, `m(s)` scales by `(1-s)/(1+s)`.
Catalogue: nt-con-normalizing-factor-of-the-global-intertwining-operator-for-e. -/
theorem EisensteinParameters.normalizingFactor_id {ℓ : Aˣ →* Multiplicative ℝ}
    (P : EisensteinParameters F ℓ η) (s : ℂ) (Φ : P.carrier → GL (Fin 2) A → ℂ) (p : P.carrier) :
    P.normalizingFactor (fun _ t => t) s Φ p = ((1 - s) / (1 + s)) • Φ p :=
  rfl

omit [IsTopologicalRing A] [LocallyCompactSpace A] in
open scoped Classical in
/-- With `Λ(χ, t) = t` at `χ = νµ⁻¹` and `1` elsewhere, on a pair with `µν⁻¹ ≠ νµ⁻¹`, `m(s)` scales
by `1 - s`: the numerator is read at `νµ⁻¹`, the denominator at `µν⁻¹`.
Catalogue: nt-con-normalizing-factor-of-the-global-intertwining-operator-for-e. -/
theorem EisensteinParameters.normalizingFactor_of_ne {ℓ : Aˣ →* Multiplicative ℝ}
    (P : EisensteinParameters F ℓ η) (s : ℂ) (Φ : P.carrier → GL (Fin 2) A → ℂ) (p : P.carrier)
    (h : p.1.μ * p.1.ν⁻¹ ≠ p.1.ν * p.1.μ⁻¹) :
    P.normalizingFactor (fun χ t => if χ = p.1.ν * p.1.μ⁻¹ then t else 1) s Φ p =
      (1 - s) • Φ p := by
  simp only [EisensteinParameters.normalizingFactor, if_neg h, div_one, if_true]

omit [IsTopologicalRing A] [LocallyCompactSpace A] in
/-- Degenerate: with `Λ ≡ 1`, `m(s)` is the identity.
Catalogue: nt-con-normalizing-factor-of-the-global-intertwining-operator-for-e. -/
theorem EisensteinParameters.normalizingFactor_one {ℓ : Aˣ →* Multiplicative ℝ}
    (P : EisensteinParameters F ℓ η) (s : ℂ) (Φ : P.carrier → GL (Fin 2) A → ℂ) :
    P.normalizingFactor (fun _ _ => 1) s Φ = Φ :=
  funext fun p => by simp only [EisensteinParameters.normalizingFactor, div_one, one_smul]

/-- Test (the spherical pair over `ℚ`): at `(µ,ν) = (1,1)` with `Λ(1, ·) = ξ` (the completed
Riemann zeta function), `m(s)` multiplies by `ξ(1-s)/ξ(1+s) = ξ(s)/ξ(1+s)`.
Catalogue: nt-con-normalizing-factor-of-the-global-intertwining-operator-for-e. -/
theorem EisensteinParameters.normalizingFactor_spherical
    {ℓ : (NumberField.AdeleRing ℤ ℚ)ˣ →* Multiplicative ℝ}
    (P : EisensteinParameters ℚ ℓ (1 : (NumberField.AdeleRing ℤ ℚ)ˣ →* Circle)) (p : P.carrier)
    (hp : p.1.μ = 1 ∧ p.1.ν = 1) (Λ : ((NumberField.AdeleRing ℤ ℚ)ˣ →* Circle) → ℂ → ℂ)
    (hΛ : Λ 1 = completedRiemannZeta) (s : ℂ)
    (Φ : P.carrier → GL (Fin 2) (NumberField.AdeleRing ℤ ℚ) → ℂ) :
    P.normalizingFactor Λ s Φ p =
      (completedRiemannZeta s / completedRiemannZeta (1 + s)) • Φ p := by
  simp only [EisensteinParameters.normalizingFactor, hp.1, hp.2, inv_one, mul_one, hΛ,
    completedRiemannZeta_one_sub]

/-- With no places, `M(s)` is the scalar `Λ₁(1-s)/Λ₂(1+s)`.
Catalogue: nt-con-global-intertwining-operator-m-s. -/
theorem globalIntertwining_of_isEmpty {V : Type*} [IsEmpty V] {Kv : V → Type*}
    [∀ v, Field (Kv v)] [∀ v, TopologicalSpace (Kv v)] [∀ v, IsTopologicalRing (Kv v)]
    [∀ v, LocallyCompactSpace (Kv v)] [∀ v, MeasurableSpace (Kv v)] [∀ v, BorelSpace (Kv v)]
    (O : ∀ v, Subring (Kv v))
    {I : ∀ v, GL2Iwasawa (Kv v)} {μ ν : ∀ v, (Kv v)ˣ → ℂ} {L ε : V → ℂ → ℂ}
    {dx : ∀ v, Measure (Kv v)} [∀ v, (dx v).IsAddHaarMeasure]
    (R : ∀ v, LocalIntertwining (I v) (μ v) (ν v) (L v) (ε v) (dx v))
    (Λ₁ Λ₂ : ℂ → ℂ) (s : ℂ) (φ : ∀ v, GL (Fin 2) (Kv v) → ℂ)
    (g : GL (Fin 2) (Πʳ v, [Kv v, O v])) :
    globalIntertwining O R Λ₁ Λ₂ s φ g = Λ₁ (1 - s) / Λ₂ (1 + s) := by
  simp only [globalIntertwining, tprod_empty, mul_one]

/-- The local operators enter as a product over the places: with finitely many places, a local
factor killing `φ_{v₀}` kills `M(s)(⊗φ_v)`.
Catalogue: nt-con-global-intertwining-operator-m-s. -/
theorem globalIntertwining_eq_zero {V : Type*} [Fintype V] {Kv : V → Type*}
    [∀ v, Field (Kv v)] [∀ v, TopologicalSpace (Kv v)] [∀ v, IsTopologicalRing (Kv v)]
    [∀ v, LocallyCompactSpace (Kv v)] [∀ v, MeasurableSpace (Kv v)] [∀ v, BorelSpace (Kv v)]
    (O : ∀ v, Subring (Kv v))
    {I : ∀ v, GL2Iwasawa (Kv v)} {μ ν : ∀ v, (Kv v)ˣ → ℂ} {L ε : V → ℂ → ℂ}
    {dx : ∀ v, Measure (Kv v)} [∀ v, (dx v).IsAddHaarMeasure]
    (R : ∀ v, LocalIntertwining (I v) (μ v) (ν v) (L v) (ε v) (dx v)) (Λ₁ Λ₂ : ℂ → ℂ) (s : ℂ)
    (φ : ∀ v, GL (Fin 2) (Kv v) → ℂ) (v₀ : V) (h : (R v₀).R s (φ v₀) = 0)
    (g : GL (Fin 2) (Πʳ v, [Kv v, O v])) : globalIntertwining O R Λ₁ Λ₂ s φ g = 0 := by
  rw [globalIntertwining, tprod_fintype,
    Finset.prod_eq_zero (Finset.mem_univ v₀) (by rw [h]; rfl), mul_zero]

/-- Test (hypothesis form; the concrete form over `ℚ` needs a real-place `LocalIntertwining`):
for the unramified `B(1,1)` (`µ_v = ν_v = 1`, `ε_v = 1`), if each local operator sends the
spherical vector `φ⁰_{v,s}` to `φ⁰_{v,-s}`, then with `Λ₁ = Λ₂ = ξ`,
`M(s)φ⁰_s = ξ(1-s)/ξ(1+s) · ⊗_v φ⁰_{v,-s}`.
Catalogue: nt-con-global-intertwining-operator-m-s. -/
theorem globalIntertwining_spherical {V : Type*} {Kv : V → Type*} [∀ v, Field (Kv v)]
    [∀ v, TopologicalSpace (Kv v)] [∀ v, IsTopologicalRing (Kv v)]
    [∀ v, LocallyCompactSpace (Kv v)] [∀ v, MeasurableSpace (Kv v)] [∀ v, BorelSpace (Kv v)]
    (O : ∀ v, Subring (Kv v)) {I : ∀ v, GL2Iwasawa (Kv v)} {L : V → ℂ → ℂ}
    {dx : ∀ v, Measure (Kv v)} [∀ v, (dx v).IsAddHaarMeasure]
    (R : ∀ v, LocalIntertwining (I v) (fun _ => 1) (fun _ => 1) (L v) (fun _ => 1) (dx v))
    {s : ℂ} (φ0 : ℂ → ∀ v, GL (Fin 2) (Kv v) → ℂ)
    (hR : ∀ v h, (R v).R s (φ0 s v) h = φ0 (-s) v h)
    (g : GL (Fin 2) (Πʳ v, [Kv v, O v])) :
    globalIntertwining O R completedRiemannZeta completedRiemannZeta s (φ0 s) g =
      completedRiemannZeta (1 - s) / completedRiemannZeta (1 + s) *
        ∏' v, φ0 (-s) v (gl2Component Kv O v g) := by
  simp only [globalIntertwining, hR]

omit [IsTopologicalRing A] [LocallyCompactSpace A] in
/-- With `M(µ,ν,s) = id`, `M(s)` on `L̂(s)` moves the `(µ,ν)`-component to `(ν,µ)`.
Catalogue: nt-con-the-hilbert-sum-l-over-p-the-representation-g-s-and-the-glob. -/
theorem EisensteinParameters.swapOperator_id {ℓ : Aˣ →* Multiplicative ℝ}
    (P : EisensteinParameters F ℓ η) (Φ : P.carrier → GL (Fin 2) A → ℂ) (q : P.carrier) :
    P.swapOperator (fun _ => id) Φ q = Φ ⟨q.1.swap, P.swap_mem _ q.2⟩ :=
  rfl

omit [IsTopologicalRing A] [LocallyCompactSpace A] in
/-- The `(ν,µ)`-component of `M(s)Φ` is `M(µ,ν,s)` applied to the `(µ,ν)`-component.
Catalogue: nt-con-the-hilbert-sum-l-over-p-the-representation-g-s-and-the-glob. -/
theorem EisensteinParameters.swapOperator_swap {ℓ : Aˣ →* Multiplicative ℝ}
    (P : EisensteinParameters F ℓ η) (M : P.carrier → (GL (Fin 2) A → ℂ) → GL (Fin 2) A → ℂ)
    (Φ : P.carrier → GL (Fin 2) A → ℂ) (q : P.carrier) :
    P.swapOperator M Φ ⟨q.1.swap, P.swap_mem q.1 q.2⟩ = M q (Φ q) :=
  rfl

omit [IsTopologicalRing A] [LocallyCompactSpace A] in
/-- With every `M(µ,ν,s) = id`, applying `M(s)` twice is the identity.
Catalogue: nt-con-the-hilbert-sum-l-over-p-the-representation-g-s-and-the-glob. -/
theorem EisensteinParameters.swapOperator_id_id {ℓ : Aˣ →* Multiplicative ℝ}
    (P : EisensteinParameters F ℓ η) (Φ : P.carrier → GL (Fin 2) A → ℂ) :
    P.swapOperator (fun _ => id) (P.swapOperator (fun _ => id) Φ) = Φ :=
  rfl

open scoped Classical in
/-- A single `φ ∈ B(µ,ν)` placed at `(µ,ν)` lies in `L̂`.
Catalogue: nt-con-the-hilbert-sum-l-over-p-the-representation-g-s-and-the-glob. -/
theorem EisensteinParameters.single_mem_algebraicSum (I : GL2Iwasawa A)
    (P : EisensteinParameters F I.ℓ η) (p : P.carrier) {φ : GL (Fin 2) A → ℂ}
    (hφ : φ ∈ I.principalSeries (fun a => (p.1.μ a : ℂ)) (fun a => (p.1.ν a : ℂ))) :
    Pi.single p φ ∈ P.algebraicSum I := by
  refine ⟨(Set.finite_singleton p).subset Pi.support_single_subset, fun q => ?_⟩
  by_cases h : q = p
  · subst h; rw [Pi.single_eq_same]; exact hφ
  · rw [Pi.single_eq_of_ne h]; exact Submodule.zero_mem _

/-- `ρ(g, s)` acts on each component by `ρ(g, µ, ν, s)`.
Catalogue: nt-con-the-hilbert-sum-l-over-p-the-representation-g-s-and-the-glob. -/
theorem EisensteinParameters.flatAction_apply (I : GL2Iwasawa A)
    (P : EisensteinParameters F I.ℓ η) (s : ℂ) (g : GL (Fin 2) A)
    (Φ : P.carrier → GL (Fin 2) A → ℂ) (p : P.carrier) :
    P.flatAction I s g Φ p = I.flatTranslate s g (Φ p) :=
  rfl

variable [MeasurableSpace (GL (Fin 2) A)] [BorelSpace (GL (Fin 2) A)]

/-- `B̂(χ₁, χ₂)` is closed in `L²(K)`.
Catalogue: nt-con-the-unitary-structure-on-b-f-s-2-f-s-2-for-s-purely-imaginar. -/
theorem GL2Iwasawa.isClosed_completion (I : GL2Iwasawa A) (dk : Measure I.K) [dk.IsHaarMeasure]
    [IsProbabilityMeasure dk] (χ₁ χ₂ : Aˣ → ℂ) :
    IsClosed (I.completion dk χ₁ χ₂ : Set (Lp ℂ 2 dk)) :=
  Submodule.isClosed_topologicalClosure _

/-- Degenerate: `B(χ₁, χ₂) = 0` forces `B̂(χ₁, χ₂) = 0`.
Catalogue: nt-con-the-unitary-structure-on-b-f-s-2-f-s-2-for-s-purely-imaginar. -/
theorem GL2Iwasawa.completion_eq_bot (I : GL2Iwasawa A) (dk : Measure I.K) [dk.IsHaarMeasure]
    [IsProbabilityMeasure dk] (χ₁ χ₂ : Aˣ → ℂ)
    (h : I.principalSeries χ₁ χ₂ = ⊥) : I.completion dk χ₁ χ₂ = ⊥ := by
  refine eq_bot_iff.2 (Submodule.topologicalClosure_minimal _ ?_
    (by rw [Submodule.bot_coe]; exact isClosed_singleton))
  rintro f ⟨φ, hφ, hf⟩
  rw [h, Submodule.mem_bot] at hφ
  subst hφ
  rw [Submodule.mem_bot, Lp.eq_zero_iff_ae_eq_zero]
  exact hf

/-- The `(µ,ν)`-component of an element of `L` vanishes when `B(µ,ν) = 0`.
Catalogue: nt-con-the-hilbert-sum-l-over-p-the-representation-g-s-and-the-glob. -/
theorem EisensteinParameters.hilbertSum_apply_eq_zero (I : GL2Iwasawa A)
    (P : EisensteinParameters F I.ℓ η) (dk : Measure I.K) [dk.IsHaarMeasure]
    [IsProbabilityMeasure dk] (y : P.hilbertSum I dk) (p : P.carrier)
    (h : I.principalSeries (fun a => (p.1.μ a : ℂ)) (fun a => (p.1.ν a : ℂ)) = ⊥) :
    (y p : Lp ℂ 2 dk) = 0 := by
  exact (Submodule.eq_bot_iff _).1 (GL2Iwasawa.completion_eq_bot I dk _ _ h) _ (y p).2

/-- `L` is complete (each `B̂(µ,ν)` is a closed subspace of `L²(K)`).
Catalogue: nt-con-the-hilbert-sum-l-over-p-the-representation-g-s-and-the-glob. -/
theorem EisensteinParameters.hilbertSum_completeSpace (I : GL2Iwasawa A)
    (P : EisensteinParameters F I.ℓ η) (dk : Measure I.K) [dk.IsHaarMeasure]
    [IsProbabilityMeasure dk] : CompleteSpace (P.hilbertSum I dk) := by
  have : ∀ q : P.carrier,
      CompleteSpace (I.completion dk (fun a => (q.1.μ a : ℂ)) fun a => (q.1.ν a : ℂ)) :=
    fun q => (I.isClosed_completion dk _ _).completeSpace_coe
  infer_instance

/-- Square-integrable restrictions of elements of `B(χ₁, χ₂)` lie in `B̂(χ₁, χ₂)`.
Catalogue: nt-con-the-unitary-structure-on-b-f-s-2-f-s-2-for-s-purely-imaginar. -/
theorem GL2Iwasawa.toLp_mem_completion (I : GL2Iwasawa A) (dk : Measure I.K) [dk.IsHaarMeasure]
    [IsProbabilityMeasure dk] (χ₁ χ₂ : Aˣ → ℂ)
    {φ : GL (Fin 2) A → ℂ} (hφ : φ ∈ I.principalSeries χ₁ χ₂)
    (hm : MemLp (fun k : I.K => φ k) 2 dk) : hm.toLp _ ∈ I.completion dk χ₁ χ₂ :=
  subset_closure ⟨φ, hφ, hm.coeFn_toLp⟩

open scoped Classical in
/-- When some element represents the pairing, `φ̃(s)` does.
Catalogue: nt-con-the-map-s-from-a-to-the-eisenstein-hilbert-space-h. -/
theorem EisensteinParameters.eisensteinTransform_spec (I : GL2Iwasawa A)
    (P : EisensteinParameters F I.ℓ η) (dk : Measure I.K) [dk.IsHaarMeasure]
    [IsProbabilityMeasure dk] (E : ∀ p : P.carrier, EisensteinSeries F I p.1)
    (ω : Measure (Quotient (QuotientGroup.rightRel (gl2RationalCentre F A))))
    (hω : ∀ (h : GL (Fin 2) A) (f : GL (Fin 2) A → ℂ),
      (∀ z ∈ gl2RationalCentre F A, ∀ g, f (z * g) = f g) →
        ∫ q, f (q.out * h) ∂ω = ∫ q, f q.out ∂ω) (c : ℝ)
    (φ : GL (Fin 2) A → ℂ) (s : ℂ)
    (h : ∃ x : P.hilbertSum I dk, ∀ (y : P.hilbertSum I dk)
      (φ' : P.carrier → GL (Fin 2) A → ℂ), (Function.support φ').Finite →
      (∀ p, φ' p ∈ I.principalSeries (fun a => (p.1.μ a : ℂ)) (fun a => (p.1.ν a : ℂ)) ∧
        ((y p : Lp ℂ 2 dk) : I.K → ℂ) =ᵐ[dk] fun k => φ' p k) →
      ⟪y, x⟫_ℂ = (2 * c)⁻¹ * ∫ q, φ q.out * conj (∑ᶠ p, (E p).E (φ' p) s q.out) ∂ω) :
    ∀ (y : P.hilbertSum I dk) (φ' : P.carrier → GL (Fin 2) A → ℂ),
      (Function.support φ').Finite →
      (∀ p, φ' p ∈ I.principalSeries (fun a => (p.1.μ a : ℂ)) (fun a => (p.1.ν a : ℂ)) ∧
        ((y p : Lp ℂ 2 dk) : I.K → ℂ) =ᵐ[dk] fun k => φ' p k) →
      ⟪y, P.eisensteinTransform I dk E ω hω c φ s⟫_ℂ =
        (2 * c)⁻¹ * ∫ q, φ q.out * conj (∑ᶠ p, (E p).E (φ' p) s q.out) ∂ω := by
  rw [EisensteinParameters.eisensteinTransform, dif_pos h]
  exact h.choose_spec

/-- Degenerate: `0̃(s)` is orthogonal to every `φ' ∈ L̂` (the law is linear in `φ`).
Catalogue: nt-con-the-map-s-from-a-to-the-eisenstein-hilbert-space-h. -/
theorem EisensteinParameters.inner_eisensteinTransform_zero (I : GL2Iwasawa A)
    (P : EisensteinParameters F I.ℓ η) (dk : Measure I.K) [dk.IsHaarMeasure]
    [IsProbabilityMeasure dk] (E : ∀ p : P.carrier, EisensteinSeries F I p.1)
    (ω : Measure (Quotient (QuotientGroup.rightRel (gl2RationalCentre F A))))
    (hω : ∀ (h : GL (Fin 2) A) (f : GL (Fin 2) A → ℂ),
      (∀ z ∈ gl2RationalCentre F A, ∀ g, f (z * g) = f g) →
        ∫ q, f (q.out * h) ∂ω = ∫ q, f q.out ∂ω) (c : ℝ) (s : ℂ)
    (y : P.hilbertSum I dk) (φ' : P.carrier → GL (Fin 2) A → ℂ)
    (hfin : (Function.support φ').Finite)
    (hy : ∀ p, φ' p ∈ I.principalSeries (fun a => (p.1.μ a : ℂ)) (fun a => (p.1.ν a : ℂ)) ∧
        ((y p : Lp ℂ 2 dk) : I.K → ℂ) =ᵐ[dk] fun k => φ' p k) :
    ⟪y, P.eisensteinTransform I dk E ω hω c 0 s⟫_ℂ = 0 := by
  unfold EisensteinParameters.eisensteinTransform
  split_ifs with h
  · rw [h.choose_spec y φ' hfin hy]
    simp only [Pi.zero_apply, zero_mul, integral_zero, mul_zero]
  · exact inner_zero_right y

open scoped Classical in
/-- Linearity in `φ`: when an element represents the pairing for `φ`, `φ̃(a • φ)(s)` pairs with
every `φ' ∈ L̂` as `a • φ̃(φ)(s)` does (`φ` sits in the linear slot of `⟪·,·⟫`, `φ'` in the
conjugate-linear one).
Catalogue: nt-con-the-map-s-from-a-to-the-eisenstein-hilbert-space-h. -/
theorem EisensteinParameters.inner_eisensteinTransform_smul (I : GL2Iwasawa A)
    (P : EisensteinParameters F I.ℓ η) (dk : Measure I.K) [dk.IsHaarMeasure]
    [IsProbabilityMeasure dk] (E : ∀ p : P.carrier, EisensteinSeries F I p.1)
    (ω : Measure (Quotient (QuotientGroup.rightRel (gl2RationalCentre F A))))
    (hω : ∀ (h : GL (Fin 2) A) (f : GL (Fin 2) A → ℂ),
      (∀ z ∈ gl2RationalCentre F A, ∀ g, f (z * g) = f g) →
        ∫ q, f (q.out * h) ∂ω = ∫ q, f q.out ∂ω) (c : ℝ)
    (φ : GL (Fin 2) A → ℂ) (s a : ℂ)
    (h : ∃ x : P.hilbertSum I dk, ∀ (y : P.hilbertSum I dk)
      (φ' : P.carrier → GL (Fin 2) A → ℂ), (Function.support φ').Finite →
      (∀ p, φ' p ∈ I.principalSeries (fun a => (p.1.μ a : ℂ)) (fun a => (p.1.ν a : ℂ)) ∧
        ((y p : Lp ℂ 2 dk) : I.K → ℂ) =ᵐ[dk] fun k => φ' p k) →
      ⟪y, x⟫_ℂ = (2 * c)⁻¹ * ∫ q, φ q.out * conj (∑ᶠ p, (E p).E (φ' p) s q.out) ∂ω)
    (y : P.hilbertSum I dk) (φ' : P.carrier → GL (Fin 2) A → ℂ)
    (hfin : (Function.support φ').Finite)
    (hy : ∀ p, φ' p ∈ I.principalSeries (fun a => (p.1.μ a : ℂ)) (fun a => (p.1.ν a : ℂ)) ∧
        ((y p : Lp ℂ 2 dk) : I.K → ℂ) =ᵐ[dk] fun k => φ' p k) :
    ⟪y, P.eisensteinTransform I dk E ω hω c (a • φ) s⟫_ℂ =
      a * ⟪y, P.eisensteinTransform I dk E ω hω c φ s⟫_ℂ := by
  have h' : ∃ x : P.hilbertSum I dk, ∀ (y : P.hilbertSum I dk)
      (φ' : P.carrier → GL (Fin 2) A → ℂ), (Function.support φ').Finite →
      (∀ p, φ' p ∈ I.principalSeries (fun a => (p.1.μ a : ℂ)) (fun a => (p.1.ν a : ℂ)) ∧
        ((y p : Lp ℂ 2 dk) : I.K → ℂ) =ᵐ[dk] fun k => φ' p k) →
      ⟪y, x⟫_ℂ = (2 * c)⁻¹ * ∫ q, (a • φ) q.out * conj (∑ᶠ p, (E p).E (φ' p) s q.out) ∂ω := by
    refine ⟨a • h.choose, fun y φ' hfin hy => ?_⟩
    rw [inner_smul_right, h.choose_spec y φ' hfin hy]
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]
    ring
  rw [P.eisensteinTransform_spec I dk E ω hω c (a • φ) s h' y φ' hfin hy,
    P.eisensteinTransform_spec I dk E ω hω c φ s h y φ' hfin hy]
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]
  ring

/-- The one-point measure on `Unit`. -/
abbrev diracUnit : Measure Unit := Measure.dirac ()

instance : MeasurableNeg Unit := ⟨measurable_const' fun _ _ => rfl⟩

instance : diracUnit.IsNegInvariant :=
  ⟨by rw [Measure.neg, Measure.map_dirac' (measurable_const' fun _ _ => rfl)]⟩

/-- On a one-point `X` with `N = -1`, the functional equation `φ(-t) = -φ(t)` forces `H = 0`.
Catalogue: nt-con-the-hilbert-space-h-of-eisenstein-data. -/
theorem eisensteinDataSpace_neg_eq_bot :
    eisensteinDataSpace (L := ℂ) diracUnit (fun _ => -ContinuousLinearMap.id ℂ ℂ) = ⊥ := by
  refine eq_bot_iff.2 fun f hf => (Submodule.mem_bot ℂ).2 ?_
  have hf' : ∀ᵐ t ∂diracUnit, f (-t) = (-ContinuousLinearMap.id ℂ ℂ) (f t) := hf
  rw [Lp.eq_zero_iff_ae_eq_zero]
  filter_upwards [hf'] with t ht
  rw [show -t = t from Subsingleton.elim _ _] at ht
  rw [show (-ContinuousLinearMap.id ℂ ℂ) (f t) = -f t from rfl] at ht
  show f t = 0
  linear_combination ht / 2

/-- Degenerate: on a one-point `X` with `N = 1`, the functional equation is automatic: `H = L²`.
Catalogue: nt-con-the-hilbert-space-h-of-eisenstein-data. -/
theorem eisensteinDataSpace_id_eq_top :
    eisensteinDataSpace (L := ℂ) diracUnit (fun _ => ContinuousLinearMap.id ℂ ℂ) = ⊤ :=
  eq_top_iff.2 fun f _ =>
    show ∀ᵐ t ∂diracUnit, f (-t) = ContinuousLinearMap.id ℂ ℂ (f t) from
      ae_of_all _ fun t => by rw [show -t = t from Subsingleton.elim _ _]; rfl

/-- With `N ≡ 0` the functional equation forces `φ = 0`: `H = 0`.
Catalogue: nt-con-the-hilbert-space-h-of-eisenstein-data. -/
theorem eisensteinDataSpace_zero {X L : Type*} [AddGroup X] [MeasurableSpace X] [MeasurableNeg X]
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] (μ : Measure X) [μ.IsNegInvariant] :
    eisensteinDataSpace μ (fun _ => (0 : L →L[ℂ] L)) = ⊥ := by
  refine eq_bot_iff.2 fun f hf => (Submodule.mem_bot ℂ).2 ?_
  have h : ∀ᵐ t ∂μ, (f : X → L) (-t) = 0 := hf
  have h' := (Measure.measurePreserving_neg μ).quasiMeasurePreserving.ae h
  rw [Lp.eq_zero_iff_ae_eq_zero]
  filter_upwards [h'] with t ht
  simpa only [neg_neg, Pi.zero_apply] using ht

/-- The Iwasawa datum over the zero ring `PUnit` (degenerate; helper for the witness below). -/
def punitIwasawa : GL2Iwasawa PUnit.{1} where
  K := ⊤
  isMaximalCompact_K := ⟨Set.Subsingleton.isCompact fun _ _ _ _ => Units.ext (Matrix.ext fun _ _ =>
    rfl), fun _ _ h => top_le_iff.1 h⟩
  ℓ := 1
  toAdd_ℓ a := by simp [Subsingleton.elim a 1]
  height := 0
  exists_eq g := ⟨0, 1, 1, g, Subgroup.mem_top g, Units.ext (Matrix.ext fun _ _ => rfl)⟩
  height_mul _ _ _ _ := by
    simp only [Pi.zero_apply, MonoidHom.one_apply, toAdd_one, sub_self, add_zero]
  height_mem _ _ := rfl
  continuous_height := continuous_const

/-- The pair `(1, 1)` over the zero ring (degenerate; helper for the witness below). -/
def punitPair : EisensteinPair ℚ (1 : PUnit.{1}ˣ →* Circle) :=
  ⟨1, 1, fun _ => rfl, fun _ => rfl, mul_one 1, continuous_const, continuous_const⟩

/-- DEGENERATE witness: over the zero ring `A = PUnit` every `T_s⁻¹φ` is the constant `φ(1)`, and
`E(g, φ, s) = #(B_ℚ\G_ℚ) · φ(g)` (`Nat.card`, which is `0` for the infinite `ℙ¹(ℚ)`) is the
`tsum` and constant in `s`. It shows the fields are jointly satisfiable, nothing else.
Catalogue: nt-con-eisenstein-series. -/
def punitEisensteinSeries : EisensteinSeries ℚ punitIwasawa punitPair where
  E φ _ g := (Nat.card (Quotient (QuotientGroup.rightRel (borelGLTwo ℚ))) : ℂ) * φ g
  ℓ_algebraMap _ := rfl
  eq_tsum φ _ s _ g := by
    have h : ∀ γ : Quotient (QuotientGroup.rightRel (borelGLTwo ℚ)),
        (punitIwasawa.toFlat s).symm φ (map (n := Fin 2) (algebraMap ℚ PUnit.{1}) γ.out * g) =
          φ g := fun γ => by
      rw [show map (n := Fin 2) (algebraMap ℚ PUnit.{1}) γ.out * g = g from
        Units.ext (Matrix.ext fun _ _ => rfl)]
      change Complex.exp (s / 2 * ((0 : ℝ) : ℂ)) * φ g = φ g
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
    simp only [h, tsum_const, nsmul_eq_mul]
  meromorphicNFOn _ _ _ _ _ := analyticAt_const.meromorphicNFAt

end AutomorphicForm

namespace AutomorphicForm.GLTwoPrep

open Matrix ComplementaryLemmas.GLTwoIwasawa

/-- `O(2)` inside `GL₂(ℝ)`: the image of the unitary (orthogonal) matrices. -/
def orthogonalTwo : Subgroup (GL (Fin 2) ℝ) :=
  (Unitary.toUnits : unitary (Matrix (Fin 2) (Fin 2) ℝ) →* GL (Fin 2) ℝ).range

/-- `log|·|` on `ℝˣ`. -/
def logAbs : ℝˣ →* Multiplicative ℝ where
  toFun a := Multiplicative.ofAdd (Real.log |(a : ℝ)|)
  map_one' := by simp
  map_mul' a b := by
    rw [← ofAdd_add, Units.val_mul, abs_mul,
      Real.log_mul (abs_ne_zero.2 a.ne_zero) (abs_ne_zero.2 b.ne_zero)]

/-- `log|a₁/a₂|` for `g = n(x)d(a₁,a₂)k`: `log|det g| - log(g₁₀² + g₁₁²)`. -/
def realHeight (g : GL (Fin 2) ℝ) : ℝ :=
  Real.log |(g : Matrix (Fin 2) (Fin 2) ℝ).det| -
    Real.log ((g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2 + (g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ^ 2)

theorem bottomRow_pos (g : GL (Fin 2) ℝ) :
    0 < (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2 + (g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ^ 2 := by
  have hdet : (g : Matrix (Fin 2) (Fin 2) ℝ).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero
  rw [Matrix.det_fin_two] at hdet
  set c := (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0
  set d := (g : Matrix (Fin 2) (Fin 2) ℝ) 1 1
  by_contra h
  have h0 : c = 0 := by nlinarith [sq_nonneg c, sq_nonneg d]
  have h1 : d = 0 := by nlinarith [sq_nonneg c, sq_nonneg d]
  exact hdet (by rw [h0, h1]; ring)

theorem det_ne_zero (g : GL (Fin 2) ℝ) : (g : Matrix (Fin 2) (Fin 2) ℝ).det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero

theorem continuous_logAbs : Continuous logAbs :=
  continuous_ofAdd.comp ((continuous_abs.comp Units.continuous_val).log
    fun a => abs_ne_zero.2 a.ne_zero)

/-- The rotation `(d/r, -c/r; c/r, d/r)`, `r = √(c² + d²)`, as an orthogonal matrix. -/
def rotation (c d : ℝ) (h : 0 < c ^ 2 + d ^ 2) : unitary (Matrix (Fin 2) (Fin 2) ℝ) :=
  ⟨!![d / √(c ^ 2 + d ^ 2), -c / √(c ^ 2 + d ^ 2); c / √(c ^ 2 + d ^ 2), d / √(c ^ 2 + d ^ 2)],
    by
      have hr : √(c ^ 2 + d ^ 2) ≠ 0 := (Real.sqrt_pos.2 h).ne'
      have hr2 : √(c ^ 2 + d ^ 2) ^ 2 = c ^ 2 + d ^ 2 := Real.sq_sqrt h.le
      rw [Unitary.mem_iff]
      constructor <;>
      · ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose] <;>
          field_simp <;> (try simp only [hr2]) <;> ring⟩

theorem upper_mul_diag_mul (x : ℝ) (a₁ a₂ : ℝˣ) (g : GL (Fin 2) ℝ) :
    ((upperRightHom x * diagonalOfUnits ℝ a₁ a₂ * g : GL (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ) =
      !![(a₁ : ℝ), x * a₂; 0, a₂] * (g : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [Units.val_mul, Units.val_mul]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [upperRightHom, diagonalOfUnits, Matrix.mul_apply, Fin.sum_univ_two]

/-- The Iwasawa decomposition `GL₂(ℝ) = N D O(2)`. -/
theorem real_exists_iwasawa (g : GL (Fin 2) ℝ) : ∃ (x : ℝ) (a₁ a₂ : ℝˣ), ∃ k ∈ orthogonalTwo,
    g = upperRightHom x * diagonalOfUnits ℝ a₁ a₂ * k := by
  set c := (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 with hc
  set d := (g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 with hd
  have h := bottomRow_pos g
  have hr : √(c ^ 2 + d ^ 2) ≠ 0 := (Real.sqrt_pos.2 h).ne'
  have hr2 : √(c ^ 2 + d ^ 2) ^ 2 = c ^ 2 + d ^ 2 := Real.sq_sqrt h.le
  have hdet := det_ne_zero g
  rw [Matrix.det_fin_two] at hdet
  refine ⟨((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * c + (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1 * d) /
      (c ^ 2 + d ^ 2),
    Units.mk0 ((g : Matrix (Fin 2) (Fin 2) ℝ).det / √(c ^ 2 + d ^ 2))
      (div_ne_zero (det_ne_zero g) hr), Units.mk0 _ hr,
    Unitary.toUnits (rotation c d h), ⟨_, rfl⟩, ?_⟩
  ext i j
  rw [upper_mul_diag_mul]
  have hcd : c ^ 2 + d ^ 2 ≠ 0 := h.ne'
  fin_cases i <;> fin_cases j <;>
    simp [rotation, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two, ← hc, ← hd] <;>
    field_simp <;> (try simp only [hr2]) <;> ring

/-- The Iwasawa datum of `GL₂(ℝ)`: `K = O(2)`, `ℓ = log|·|`, `height = log|a₁/a₂|`
(`GL₂(ℝ) = N D O(2)`, Jacquet–Langlands §16.1, p. 270).
Catalogue: nt-con-the-isomorphism-ts-b-f-s-2-f-s-2-b. -/
def realIwasawa_prepWitness : GL2Iwasawa ℝ where
  K := orthogonalTwo
  isMaximalCompact_K := isMaximalCompact_orthogonal
  ℓ := logAbs
  toAdd_ℓ a := by
    rw [distribHaarChar_real, coe_nnnorm, Real.norm_eq_abs]
    rfl
  height := realHeight
  exists_eq := real_exists_iwasawa
  height_mul x a₁ a₂ g := by
    have h := bottomRow_pos g
    have hg := det_ne_zero g
    simp only [realHeight, upper_mul_diag_mul, logAbs, MonoidHom.coe_mk, OneHom.coe_mk,
      toAdd_ofAdd, Matrix.det_mul, Matrix.det_fin_two_of]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
      zero_mul, zero_add, mul_zero, sub_zero]
    have ha₁ := a₁.ne_zero
    have ha₂ := a₂.ne_zero
    rw [show ((a₂ : ℝ) * (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0) ^ 2 +
        ((a₂ : ℝ) * (g : Matrix (Fin 2) (Fin 2) ℝ) 1 1) ^ 2 =
        |(a₂ : ℝ)| ^ 2 * ((g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2 +
          (g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ^ 2) by rw [sq_abs]; ring,
      abs_mul, abs_mul, Real.log_mul (by positivity) h.ne', Real.log_pow,
      Real.log_mul (by positivity) (abs_ne_zero.2 hg),
      Real.log_mul (by positivity) (by positivity)]
    push_cast
    ring
  height_mem k hk := by
    obtain ⟨u, rfl⟩ := hk
    have h1 := Unitary.coe_star_mul_self u
    have h2 := Unitary.coe_mul_star_self u
    change Real.log |(u : Matrix (Fin 2) (Fin 2) ℝ).det| - Real.log
      ((u : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2 + (u : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ^ 2) = 0
    have e1 := congrFun (congrFun h2 1) 1
    have e2 := congrArg Matrix.det h1
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose] at e1 e2
    have : |(u : Matrix (Fin 2) (Fin 2) ℝ).det| = 1 := by
      rcases mul_self_eq_one_iff.1 e2 with h | h <;> simp [h]
    rw [this, show (u : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2 + (u : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ^ 2
      = 1 by linear_combination e1]
    simp
  continuous_height := by
    have hv : Continuous fun g : GL (Fin 2) ℝ => (g : Matrix (Fin 2) (Fin 2) ℝ) :=
      Units.continuous_val
    exact ((continuous_abs.comp hv.matrix_det).log fun g => abs_ne_zero.2 (det_ne_zero g)).sub
      ((((hv.matrix_elem 1 0).pow 2).add ((hv.matrix_elem 1 1).pow 2)).log
        fun g => (bottomRow_pos g).ne')

/-- The pair `(µ, ν) = (1, 1)` of idèle class characters of `ℚ` (`η = 1`) on `𝔸_ℚ`: the
parameter of the spherical Eisenstein series `E(g, s)` (Jacquet–Langlands §16.1, p. 270).
Catalogue: nt-con-the-set-p-of-equivalence-classes-of-pairs-of-characters-with. -/
def trivialPair_prepWitness :
    EisensteinPair ℚ (1 : (NumberField.AdeleRing ℤ ℚ)ˣ →* Circle) where
  μ := 1
  ν := 1
  μ_algebraMap _ := rfl
  ν_algebraMap _ := rfl
  mul_eq := mul_one 1
  continuous_μ := continuous_const
  continuous_ν := continuous_const

section Parameters

variable {F A : Type*} [Field F] [CommRing A] [Algebra F A] [TopologicalSpace A]
  {η : Aˣ →* Circle} (ℓ : Aˣ →* Multiplicative ℝ)

omit [TopologicalSpace A] in
theorem idelePow_add (r r' : ℂ) (a : Aˣ) :
    idelePow ℓ (r + r') a = idelePow ℓ r a * idelePow ℓ r' a := by
  simp [idelePow, add_mul, Complex.exp_add]

omit [TopologicalSpace A] in
theorem idelePow_neg_mul (r : ℂ) (a : Aˣ) : idelePow ℓ r a * idelePow ℓ (-r) a = 1 := by
  rw [← idelePow_add, add_neg_cancel]; simp [idelePow]

omit [TopologicalSpace A] in
theorem idelePow_neg (r : ℂ) (a : Aˣ) : idelePow ℓ (-r) a = (idelePow ℓ r a)⁻¹ := by
  simp [idelePow, neg_mul, Complex.exp_neg]

theorem swap_swap (p : EisensteinPair F η) : p.swap.swap = p := rfl

theorem twist_symm {p q : EisensteinPair F η} (h : p.Twist ℓ q) : q.Twist ℓ p := by
  obtain ⟨r, hr⟩ := h
  refine ⟨-r, fun a => ⟨?_, ?_⟩⟩
  · rw [(hr a).1, mul_assoc, idelePow_neg_mul, mul_one]
  · rw [(hr a).2, mul_assoc, neg_neg, mul_comm (idelePow ℓ (-r) a), idelePow_neg_mul, mul_one]

theorem twist_trans {p q t : EisensteinPair F η} (h₁ : p.Twist ℓ q) (h₂ : q.Twist ℓ t) :
    p.Twist ℓ t := by
  obtain ⟨r, hr⟩ := h₁
  obtain ⟨r', hr'⟩ := h₂
  refine ⟨r + r', fun a => ⟨?_, ?_⟩⟩
  · rw [(hr' a).1, (hr a).1, mul_assoc, ← idelePow_add]
  · rw [(hr' a).2, (hr a).2, mul_assoc, ← idelePow_add, neg_add]

theorem twist_swap {p q : EisensteinPair F η} (h : p.Twist ℓ q) : p.swap.Twist ℓ q.swap := by
  obtain ⟨r, hr⟩ := h
  exact ⟨-r, fun a => ⟨(hr a).2, by rw [neg_neg]; exact (hr a).1⟩⟩

/-- The twisting equivalence `(µ,ν) ~ (µα^r, να^{-r})`. -/
def twistSetoid : Setoid (EisensteinPair F η) :=
  ⟨fun p q => p.Twist ℓ q, ⟨EisensteinPair.twist_refl ℓ, twist_symm ℓ, twist_trans ℓ⟩⟩

theorem swap_eq_self {p : EisensteinPair F η} (h : p.μ = p.ν) : p.swap = p := by
  cases p
  simp only [EisensteinPair.swap] at h ⊢
  subst h
  rfl

/-- The unitary character `a ↦ exp(i θ ℓ(a))`. -/
def circleChar (θ : ℝ) : Aˣ →* Circle where
  toFun a := Circle.exp (θ * Multiplicative.toAdd (ℓ a))
  map_one' := by simp [Circle.exp_zero]
  map_mul' a b := by simp [toAdd_mul, mul_add, Circle.exp_add]

theorem continuous_circleChar (hℓc : Continuous ℓ) (θ : ℝ) : Continuous (circleChar ℓ θ) :=
  Circle.exp.continuous.comp (continuous_const.mul (continuous_toAdd.comp hℓc))

/-- A class stable under the swap contains a pair with `µ = ν` (when `ℓ` is trivial on `F^×`). -/
theorem exists_balanced (hℓc : Continuous ℓ)
    (hℓ : ∀ x : Fˣ, ℓ (Units.map (algebraMap F A : F →* A) x) = 1)
    {p : EisensteinPair F η} (h : p.Twist ℓ p.swap) :
    ∃ q : EisensteinPair F η, p.Twist ℓ q ∧ q.swap = q := by
  obtain ⟨r, hr⟩ := h
  have hre : ∀ a, r.re * Multiplicative.toAdd (ℓ a) = 0 := by
    intro a
    have h1 := congrArg norm (hr a).1
    simp only [EisensteinPair.swap, norm_mul, Circle.norm_coe, one_mul, idelePow,
      Complex.norm_exp, Complex.re_mul_ofReal] at h1
    exact (Real.exp_eq_one_iff _).1 h1.symm
  set χ := circleChar ℓ (r.im / 2) with hχ
  have hχF : ∀ x : Fˣ, χ (Units.map (algebraMap F A : F →* A) x) = 1 := by
    intro x; simp [hχ, circleChar, hℓ x, Circle.exp_zero]
  let q : EisensteinPair F η :=
    { μ := p.μ * χ
      ν := p.ν * χ⁻¹
      μ_algebraMap := fun x => by simp [p.μ_algebraMap x, hχF x]
      ν_algebraMap := fun x => by simp [p.ν_algebraMap x, hχF x]
      mul_eq := by rw [mul_mul_mul_comm, mul_inv_cancel, mul_one, p.mul_eq]
      continuous_μ := p.continuous_μ.mul (continuous_circleChar ℓ hℓc _)
      continuous_ν := p.continuous_ν.mul (continuous_circleChar ℓ hℓc _).inv }
  have hχa : ∀ a, (χ a : ℂ) = idelePow ℓ (r.im / 2 * Complex.I) a := by
    intro a
    simp only [hχ, circleChar, MonoidHom.coe_mk, OneHom.coe_mk, Circle.coe_exp, idelePow]
    congr 1; push_cast; ring
  have hkey : ∀ a, idelePow ℓ r a =
      idelePow ℓ (r.im / 2 * Complex.I) a * idelePow ℓ (r.im / 2 * Complex.I) a := by
    intro a
    rw [← idelePow_add]
    simp only [idelePow]
    congr 1
    apply Complex.ext <;> simp [hre a]
  refine ⟨q, ⟨r.im / 2 * Complex.I, fun a => ⟨?_, ?_⟩⟩, swap_eq_self ?_⟩
  · simp [q, hχa]
  · simp only [q, MonoidHom.mul_apply, MonoidHom.inv_apply, Circle.coe_mul, Circle.coe_inv, hχa]
    rw [idelePow_neg]
  · ext a
    simp only [q, MonoidHom.mul_apply, MonoidHom.inv_apply, Circle.coe_mul, Circle.coe_inv, hχa]
    have h1 : (p.ν a : ℂ) = p.μ a * idelePow ℓ r a := (hr a).1
    rw [h1, hkey]
    field_simp [(Complex.exp_ne_zero _ : idelePow ℓ (r.im / 2 * Complex.I) a ≠ 0)]

open Classical in
/-- A set `P` of representatives of the twisting classes, closed under the swap, exists as soon
as `ℓ` is continuous and trivial on `F^×`. -/
theorem nonempty_eisensteinParameters (hℓc : Continuous ℓ)
    (hℓ : ∀ x : Fˣ, ℓ (Units.map (algebraMap F A : F →* A) x) = 1) :
    Nonempty (EisensteinParameters F ℓ η) := by
  let S := twistSetoid (F := F) (η := η) ℓ
  let σ : Quotient S → Quotient S := Quotient.map EisensteinPair.swap fun _ _ => twist_swap ℓ
  have hσ : ∀ p, σ (Quotient.mk S p) = Quotient.mk S p.swap := fun _ => rfl
  have hσσ : ∀ c, σ (σ c) = c := by
    intro c; induction c using Quotient.inductionOn; rfl
  have hbal : ∀ c, σ c = c → ∃ q : EisensteinPair F η, Quotient.mk S q = c ∧ q.swap = q := by
    intro c hc
    induction c using Quotient.inductionOn with
    | h p =>
      have : p.Twist ℓ p.swap := twist_symm ℓ (Quotient.exact (hσ p ▸ hc))
      obtain ⟨q, hq, hq'⟩ := exists_balanced ℓ hℓc hℓ this
      exact ⟨q, Quotient.sound (twist_symm ℓ hq), hq'⟩
  let _ : LinearOrder (Quotient S) := WellOrderingRel.isWellOrder.linearOrder
  let rep : Quotient S → EisensteinPair F η := fun c =>
    if hc : σ c = c then (hbal c hc).choose
    else if min c (σ c) = c then c.out else (σ c).out.swap
  have hrep : ∀ c, Quotient.mk S (rep c) = c := by
    intro c
    by_cases hc : σ c = c
    · simp only [rep, dif_pos hc]; exact (hbal c hc).choose_spec.1
    · simp only [rep, dif_neg hc]
      split_ifs
      · exact Quotient.out_eq c
      · rw [← hσ, Quotient.out_eq, hσσ]
  have hrepσ : ∀ c, rep (σ c) = (rep c).swap := by
    intro c
    by_cases hc : σ c = c
    · rw [hc]; simp only [rep, dif_pos hc]; exact (hbal c hc).choose_spec.2.symm
    · have hc' : σ (σ c) ≠ σ c := by rw [hσσ]; exact Ne.symm hc
      have hmin : min (σ c) (σ (σ c)) = min c (σ c) := by rw [hσσ, min_comm]
      simp only [rep, dif_neg hc, dif_neg hc', hmin]
      rcases min_choice c (σ c) with h | h
      · simp [h, Ne.symm hc, hσσ]
      · simp [h, hc, swap_swap]
  refine ⟨⟨Set.range rep, fun p => ⟨rep (Quotient.mk S p), ⟨⟨_, rfl⟩, ?_⟩, ?_⟩, ?_⟩⟩
  · exact twist_symm ℓ (Quotient.exact (hrep _))
  · rintro _ ⟨⟨c, rfl⟩, h⟩
    have : Quotient.mk S (rep c) = Quotient.mk S p := Quotient.sound (twist_symm ℓ h)
    rw [hrep] at this
    rw [this]
  · rintro _ ⟨c, rfl⟩
    exact ⟨σ c, hrepσ c⟩

end Parameters

/-- `ℓ(a, b) = log|a| - log|b|` on `(ℝ × ℝ)ˣ`: continuous, non-trivial, and trivial on the diagonal
`ℝˣ` (the image of `F^×`, `F = ℝ`), the two-place analogue of the product formula. -/
def productLog : (ℝ × ℝ)ˣ →* Multiplicative ℝ :=
  logAbs.comp (Units.map (MonoidHom.fst ℝ ℝ)) / logAbs.comp (Units.map (MonoidHom.snd ℝ ℝ))

open Filter Topology
open scoped Pointwise

/-- The Borel σ-algebra of `ℚ_p` (a local instance here). -/
def padicMeasurableSpacePrep (p : ℕ) [Fact p.Prime] : MeasurableSpace ℚ_[p] := borel ℚ_[p]

theorem padicBorelSpacePrep (p : ℕ) [Fact p.Prime] :
    @BorelSpace ℚ_[p] _ (padicMeasurableSpacePrep p) :=
  @BorelSpace.mk ℚ_[p] _ (padicMeasurableSpacePrep p) rfl

attribute [local instance] padicMeasurableSpacePrep padicBorelSpacePrep

theorem upper_mul_diag_mul' {R : Type*} [CommRing R] (x : R) (a₁ a₂ : Rˣ) (g : GL (Fin 2) R) :
    ((upperRightHom x * diagonalOfUnits R a₁ a₂ * g : GL (Fin 2) R) :
      Matrix (Fin 2) (Fin 2) R) =
      !![(a₁ : R), x * a₂; 0, a₂] * (g : Matrix (Fin 2) (Fin 2) R) := by
  rw [Units.val_mul, Units.val_mul]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [upperRightHom, diagonalOfUnits, Matrix.mul_apply, Fin.sum_univ_two]

/-- `height(gk) = height(g)` for `k ∈ K`. -/
theorem iwasawa_height_mul_mem {A : Type*} [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] [LocallyCompactSpace A] (I : GL2Iwasawa A) (g : GL (Fin 2) A) {k : GL (Fin 2) A}
    (hk : k ∈ I.K) : I.height (g * k) = I.height g := by
  obtain ⟨x, a₁, a₂, k', hk', rfl⟩ := I.exists_eq g
  rw [mul_assoc, I.height_mul, I.height_mul, I.height_mem _ (I.K.mul_mem hk' hk),
    I.height_mem _ hk']

/-- A unit-ball argument: if every power of `h` lies within `1/8` of `1`, then `h = 1`. -/
theorem eq_one_of_forall_norm_pow_sub_one_le {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    (h : R) (H : ∀ n : ℕ, ‖h ^ n - 1‖ ≤ 1 / 8) : h = 1 := by
  by_contra hne
  set E := h - 1 with hE
  set δ := ‖E‖ with hδ
  have hδpos : 0 < δ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hδle : δ ≤ 1 / 8 := by simpa [hδ, hE] using H 1
  have key : ∀ n : ℕ, ‖h ^ n - 1 - (n : ℂ) • E‖ ≤ (1 + δ) ^ n - 1 - n * δ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have e : h ^ (n + 1) - 1 - ((n + 1 : ℕ) : ℂ) • E =
          (h ^ n - 1 - (n : ℂ) • E) + (h ^ n - 1 - (n : ℂ) • E) * E + ((n : ℂ) • E) * E := by
        have : h = 1 + E := by rw [hE]; abel
        rw [pow_succ, this]; push_cast; rw [add_smul, one_smul]; noncomm_ring
      rw [e]
      have h1 := norm_mul_le (h ^ n - 1 - (n : ℂ) • E) E
      have h2 := norm_mul_le ((n : ℂ) • E) E
      rw [norm_smul, Complex.norm_natCast] at h2
      have h3 := norm_add₃_le (a := h ^ n - 1 - (n : ℂ) • E)
        (b := (h ^ n - 1 - (n : ℂ) • E) * E) (c := ((n : ℂ) • E) * E)
      have hn0 := norm_nonneg (h ^ n - 1 - (n : ℂ) • E)
      rw [← hδ] at h1 h2
      push_cast
      rw [pow_succ]
      nlinarith [mul_le_mul_of_nonneg_right ih hδpos.le]
  set n : ℕ := ⌈1 / (4 * δ)⌉₊
  have hn1 : 1 / (4 * δ) ≤ n := Nat.le_ceil _
  have hn2 : (n : ℝ) < 1 / (4 * δ) + 1 := Nat.ceil_lt_add_one (by positivity)
  set t : ℝ := n * δ
  have ht1 : 1 / 4 ≤ t := by
    have := mul_le_mul_of_nonneg_right hn1 hδpos.le
    rwa [show 1 / (4 * δ) * δ = 1 / 4 by field_simp] at this
  have ht2 : t ≤ 3 / 8 := by
    have := mul_lt_mul_of_pos_right hn2 hδpos
    rw [add_mul, show 1 / (4 * δ) * δ = 1 / 4 by field_simp] at this
    linarith
  have hexp : (1 + δ) ^ n ≤ Real.exp t := by
    calc (1 + δ) ^ n ≤ Real.exp δ ^ n := by
          gcongr; linarith [Real.add_one_le_exp δ]
      _ = Real.exp t := by rw [← Real.exp_nat_mul]
  have hexp2 : Real.exp t - 1 - t ≤ t ^ 2 :=
    (le_abs_self _).trans
      (Real.abs_exp_sub_one_sub_id_le (by rw [abs_le]; constructor <;> linarith))
  have hk := key n
  have hnE : ‖(n : ℂ) • E‖ = t := by rw [norm_smul, Complex.norm_natCast]
  have htri := norm_sub_norm_le ((n : ℂ) • E) (-(h ^ n - 1 - (n : ℂ) • E))
  rw [norm_neg, show (n : ℂ) • E - -(h ^ n - 1 - (n : ℂ) • E) = h ^ n - 1 by abel, hnE] at htri
  have := H n
  nlinarith

section Measure

variable (p : ℕ) [hp : Fact p.Prime]

/-- The shell `{x : |x|_p = p^n}`. -/
def padicShell (n : ℕ) : Set ℚ_[p] := {x | ‖x‖ = (p : ℝ) ^ n}

/-- `p` as a unit of `ℚ_p`. -/
def padicUnitP : ℚ_[p]ˣ := Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.2 hp.out.ne_zero)

theorem padic_one_lt_p : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt

theorem padic_closedBall_eq_biUnion :
    Metric.closedBall (0 : ℚ_[p]) 1 =
      ⋃ a ∈ Finset.range p, (fun x => x + -(a : ℚ_[p])) ⁻¹' Metric.ball 0 1 := by
  ext x
  simp only [Metric.mem_closedBall, dist_zero_right, Set.mem_iUnion, Finset.mem_range,
    Set.mem_preimage, Metric.mem_ball, exists_prop, ← sub_eq_add_neg]
  constructor
  · intro hx
    obtain ⟨n, hn, hmem⟩ := PadicInt.exists_mem_range (⟨x, hx⟩ : ℤ_[p])
    refine ⟨n, hn, ?_⟩
    have := PadicInt.mem_nonunits.1 ((IsLocalRing.mem_maximalIdeal _).1 hmem)
    exact this
  · rintro ⟨a, -, ha⟩
    calc ‖x‖ = ‖(x - a) + a‖ := by ring_nf
      _ ≤ max ‖x - a‖ ‖(a : ℚ_[p])‖ := Padic.nonarchimedean _ _
      _ ≤ 1 := max_le ha.le (by exact_mod_cast Padic.norm_int_le_one (p := p) a)

theorem padic_measure_closedBall :
    (Measure.addHaar : Measure ℚ_[p]) (Metric.closedBall 0 1) =
      p * (Measure.addHaar : Measure ℚ_[p]) (Metric.ball 0 1) := by
  rw [padic_closedBall_eq_biUnion, measure_biUnion_finset]
  · simp only [measure_preimage_add_right, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  · intro a ha b hb hab
    refine Set.disjoint_left.2 fun x hxa hxb => hab ?_
    simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right, ← sub_eq_add_neg] at hxa hxb
    have h : ‖(((b : ℤ) - a : ℤ) : ℚ_[p])‖ < 1 := by
      push_cast
      calc ‖(b : ℚ_[p]) - a‖ = ‖(x - a) + -(x - b)‖ := by ring_nf
        _ ≤ max ‖x - a‖ ‖-(x - b)‖ := Padic.nonarchimedean _ _
        _ < 1 := max_lt hxa (by rwa [norm_neg])
    rw [Padic.norm_intCast_lt_one_iff] at h
    have ha' : a < p := Finset.mem_range.1 ha
    have hb' : b < p := Finset.mem_range.1 hb
    have := Int.eq_zero_of_abs_lt_dvd h (by rw [abs_lt]; constructor <;> omega)
    omega
  · intro a _
    exact measurableSet_preimage (measurable_add_const _) Metric.isOpen_ball.measurableSet

theorem padicUnitP_smul_closedBall :
    padicUnitP p • Metric.closedBall (0 : ℚ_[p]) 1 = Metric.ball 0 1 := by
  ext x
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  rw [Set.mem_smul_set_iff_inv_smul_mem, Units.smul_def]
  simp only [padicUnitP, Units.val_inv_eq_inv_val, Units.val_mk0, smul_eq_mul,
    Metric.mem_closedBall, dist_zero_right, Metric.mem_ball, norm_mul, norm_inv, Padic.norm_p,
    inv_inv]
  have := Padic.norm_le_pow_iff_norm_lt_pow_add_one x (-1)
  rw [_root_.zpow_neg_one, show (-1 : ℤ) + 1 = 0 by norm_num, zpow_zero] at this
  rw [← this, ← le_div_iff₀' hp0, one_div]

theorem padic_distribHaarChar_p :
    distribHaarChar ℚ_[p] (padicUnitP p) = (p : NNReal)⁻¹ := by
  have hpos : (Measure.addHaar : Measure ℚ_[p]) (Metric.closedBall 0 1) ≠ 0 :=
    ((IsUltrametricDist.isOpen_closedBall 0 one_ne_zero).measure_pos _
      ⟨0, Metric.mem_closedBall_self zero_le_one⟩).ne'
  have hfin : (Measure.addHaar : Measure ℚ_[p]) (Metric.closedBall 0 1) ≠ ⊤ :=
    (isCompact_closedBall 0 1).measure_lt_top.ne
  refine distribHaarChar_eq_of_measure_smul_eq_mul hpos hfin ?_
  rw [padicUnitP_smul_closedBall, padic_measure_closedBall, ← mul_assoc]
  have hp0 : (p : ENNReal) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  rw [ENNReal.coe_inv (by exact_mod_cast hp.out.ne_zero), ENNReal.coe_natCast,
    ENNReal.inv_mul_cancel hp0 (ENNReal.natCast_ne_top p), one_mul]

/-- The content of a unit of `ℚ_p` is its `p`-adic absolute value. -/
theorem padic_distribHaarChar (a : ℚ_[p]ˣ) : distribHaarChar ℚ_[p] a = ‖(a : ℚ_[p])‖₊ := by
  have ha := Padic.norm_eq_zpow_neg_valuation a.ne_zero
  rw [distribHaarChar_eq_of_norm_eq (b := padicUnitP p ^ (a : ℚ_[p]).valuation) (by
    rw [Units.val_zpow_eq_zpow_val, padicUnitP, Units.val_mk0, Padic.norm_p_zpow, ha]),
    map_zpow, padic_distribHaarChar_p, _root_.inv_zpow']
  exact NNReal.eq (by simp [ha])

theorem padicShell_eq (n : ℕ) : padicShell p n = (padicUnitP p ^ n)⁻¹ • padicShell p 0 := by
  ext x
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  rw [Set.mem_smul_set_iff_inv_smul_mem, inv_inv, Units.smul_def]
  simp only [padicShell, padicUnitP, Units.val_pow_eq_pow_val, Units.val_mk0, smul_eq_mul,
    Set.mem_ofPred_eq, norm_mul, Padic.norm_p_pow, pow_zero, _root_.zpow_neg, zpow_natCast]
  have hpn : (0 : ℝ) < (p : ℝ) ^ n := by positivity
  constructor
  · intro h; rw [h, inv_mul_cancel₀ hpn.ne']
  · intro h; field_simp at h; linarith

theorem padic_measure_shell (n : ℕ) :
    (Measure.addHaar : Measure ℚ_[p]) (padicShell p n) =
      (p : ENNReal) ^ n * (Measure.addHaar : Measure ℚ_[p]) (padicShell p 0) := by
  rw [padicShell_eq p n, ← distribHaarChar_mul, map_inv, map_pow, padic_distribHaarChar_p,
    ← inv_pow, inv_inv]
  push_cast
  rfl

theorem padic_measure_shell_zero_lt_top :
    (Measure.addHaar : Measure ℚ_[p]) (padicShell p 0) < ⊤ := by
  refine lt_of_le_of_lt (measure_mono ?_) (isCompact_closedBall (0 : ℚ_[p]) 1).measure_lt_top
  intro x hx; simp [padicShell] at hx; simp [hx]

theorem measurableSet_padicShell (n : ℕ) : MeasurableSet (padicShell p n) :=
  measurableSet_eq_fun continuous_norm.measurable measurable_const

end Measure

section Padic

variable (p : ℕ) [Fact p.Prime]

theorem padic_norm_add_le_one {a b : ℚ_[p]} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a + b‖ ≤ 1 :=
  (Padic.nonarchimedean a b).trans (max_le ha hb)

theorem padic_norm_mul_le_one {a b : ℚ_[p]} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a * b‖ ≤ 1 := by
  rw [norm_mul]; exact mul_le_one₀ ha (norm_nonneg _) hb

/-- `GL₂(ℤ_p)`: integral entries and unit determinant. -/
def padicIntegralGL : Subgroup (GL (Fin 2) ℚ_[p]) where
  carrier := {g | (∀ i j, ‖(g : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j‖ ≤ 1) ∧
    ‖(g : Matrix (Fin 2) (Fin 2) ℚ_[p]).det‖ = 1}
  one_mem' := by
    refine ⟨fun i j => ?_, by simp⟩
    fin_cases i <;> fin_cases j <;> simp
  mul_mem' {g h} hg hh := by
    refine ⟨fun i j => ?_, by rw [Units.val_mul, Matrix.det_mul, norm_mul, hg.2, hh.2, one_mul]⟩
    rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
    exact padic_norm_add_le_one p (padic_norm_mul_le_one p (hg.1 _ _) (hh.1 _ _))
      (padic_norm_mul_le_one p (hg.1 _ _) (hh.1 _ _))
  inv_mem' {g} hg := by
    have hd : (g : Matrix (Fin 2) (Fin 2) ℚ_[p]).det ≠ 0 := by
      intro h; have h2 := hg.2; rw [h, norm_zero] at h2; exact zero_ne_one h2
    refine ⟨fun i j => ?_, ?_⟩
    · rw [Matrix.coe_units_inv, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, norm_mul,
        Ring.inverse_eq_inv', norm_inv, hg.2, inv_one, one_mul, Matrix.adjugate_fin_two]
      fin_cases i <;> fin_cases j <;> simp [hg.1]
    · rw [Matrix.coe_units_inv, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', norm_inv, hg.2,
        inv_one]

/-- `log|·|_p` on `ℚ_pˣ`. -/
def padicLogNorm : ℚ_[p]ˣ →* Multiplicative ℝ where
  toFun a := Multiplicative.ofAdd (Real.log ‖(a : ℚ_[p])‖)
  map_one' := by simp
  map_mul' a b := by
    rw [← ofAdd_add, Units.val_mul, norm_mul,
      Real.log_mul (norm_ne_zero_iff.2 a.ne_zero) (norm_ne_zero_iff.2 b.ne_zero)]

/-- `max(|c|, |d|)` for the bottom row `(c, d)` of `g`. -/
def padicRowNorm (g : GL (Fin 2) ℚ_[p]) : ℝ :=
  max ‖(g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 0‖ ‖(g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1‖

theorem padic_det_ne_zero (g : GL (Fin 2) ℚ_[p]) : (g : Matrix (Fin 2) (Fin 2) ℚ_[p]).det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero

theorem padicRowNorm_pos (g : GL (Fin 2) ℚ_[p]) : 0 < padicRowNorm p g := by
  have hdet := padic_det_ne_zero p g
  rw [Matrix.det_fin_two] at hdet
  by_contra h
  have h0 : (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 0 = 0 :=
    norm_le_zero_iff.1 ((le_max_left _ _).trans (not_lt.1 h))
  have h1 : (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1 = 0 :=
    norm_le_zero_iff.1 ((le_max_right _ _).trans (not_lt.1 h))
  exact hdet (by rw [h0, h1]; ring)

/-- `log|a₁/a₂|` for `g = n(x)d(a₁,a₂)k`: `log|det g| - 2 log max(|c|, |d|)`. -/
def padicHeight (g : GL (Fin 2) ℚ_[p]) : ℝ :=
  Real.log ‖(g : Matrix (Fin 2) (Fin 2) ℚ_[p]).det‖ - 2 * Real.log (padicRowNorm p g)

/-- `(1 0; c 1)`. -/
def padicLower (c : ℚ_[p]) : GL (Fin 2) ℚ_[p] :=
  ⟨!![1, 0; c, 1], !![1, 0; -c, 1], by simp [Matrix.one_fin_two], by simp [Matrix.one_fin_two]⟩

/-- `(0 -1; 1 c)` with inverse `(c 1; -1 0)`. -/
def padicWeylLower (c : ℚ_[p]) : GL (Fin 2) ℚ_[p] :=
  ⟨!![0, -1; 1, c], !![c, 1; -1, 0], by simp [Matrix.one_fin_two],
    by simp [Matrix.one_fin_two]⟩

theorem padicLower_mem {c : ℚ_[p]} (hc : ‖c‖ ≤ 1) : padicLower p c ∈ padicIntegralGL p := by
  refine ⟨fun i j => ?_, by simp [padicLower, Matrix.det_fin_two]⟩
  fin_cases i <;> fin_cases j <;> simp [padicLower, hc]

theorem padicWeylLower_mem {c : ℚ_[p]} (hc : ‖c‖ ≤ 1) :
    padicWeylLower p c ∈ padicIntegralGL p := by
  refine ⟨fun i j => ?_, by simp [padicWeylLower, Matrix.det_fin_two]⟩
  fin_cases i <;> fin_cases j <;> simp [padicWeylLower, hc]

theorem padic_eq_of_lower_eq_zero (b : GL (Fin 2) ℚ_[p])
    (hb : (b : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 0 = 0) :
    ∃ (x : ℚ_[p]) (a₁ a₂ : ℚ_[p]ˣ), b = upperRightHom x * diagonalOfUnits ℚ_[p] a₁ a₂ := by
  have hdet := padic_det_ne_zero p b
  rw [Matrix.det_fin_two, hb, mul_zero, sub_zero] at hdet
  have h0 := left_ne_zero_of_mul hdet
  have h1 := right_ne_zero_of_mul hdet
  refine ⟨(b : Matrix (Fin 2) (Fin 2) ℚ_[p]) 0 1 / (b : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1,
    Units.mk0 _ h0, Units.mk0 _ h1, ?_⟩
  ext i j
  rw [← mul_one (upperRightHom _ * _), upper_mul_diag_mul']
  fin_cases i <;> fin_cases j <;> simp [hb]; field_simp

theorem padic_exists_iwasawa (g : GL (Fin 2) ℚ_[p]) : ∃ (x : ℚ_[p]) (a₁ a₂ : ℚ_[p]ˣ),
    ∃ k ∈ padicIntegralGL p, g = upperRightHom x * diagonalOfUnits ℚ_[p] a₁ a₂ * k := by
  set c := (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 0 with hc
  set d := (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1 with hd
  have hpos := padicRowNorm_pos p g
  rcases le_or_gt ‖c‖ ‖d‖ with h | h
  · have hd0 : d ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at h
      simp [padicRowNorm, ← hc, ← hd, h0, norm_le_zero_iff.1 h] at hpos
    have hk : ‖c / d‖ ≤ 1 := by
      rw [norm_div]; exact div_le_one_of_le₀ h (norm_nonneg _)
    obtain ⟨x, a₁, a₂, hb⟩ := padic_eq_of_lower_eq_zero p (g * (padicLower p (c / d))⁻¹) (by
      simp [padicLower, Matrix.mul_apply, Fin.sum_univ_two, ← hc, ← hd]; field_simp; ring)
    exact ⟨x, a₁, a₂, _, padicLower_mem p hk, by rw [← hb, inv_mul_cancel_right]⟩
  · have hc0 : c ≠ 0 := by
      intro h0; rw [h0, norm_zero] at h; linarith [norm_nonneg d]
    have hk : ‖d / c‖ ≤ 1 := by
      rw [norm_div]; exact div_le_one_of_le₀ h.le (norm_nonneg _)
    obtain ⟨x, a₁, a₂, hb⟩ := padic_eq_of_lower_eq_zero p
      (g * (padicWeylLower p (d / c))⁻¹) (by
        simp [padicWeylLower, Matrix.mul_apply, Fin.sum_univ_two, ← hc, ← hd]; field_simp; ring)
    exact ⟨x, a₁, a₂, _, padicWeylLower_mem p hk, by rw [← hb, inv_mul_cancel_right]⟩

theorem padicRowNorm_mem {k : GL (Fin 2) ℚ_[p]} (hk : k ∈ padicIntegralGL p) :
    padicRowNorm p k = 1 := by
  refine le_antisymm (max_le (hk.1 _ _) (hk.1 _ _)) ?_
  by_contra h
  push Not at h
  have h0 := (le_max_left _ _).trans_lt h
  have h1 := (le_max_right _ _).trans_lt h
  have := hk.2
  rw [Matrix.det_fin_two, sub_eq_add_neg] at this
  have hlt : ‖(k : Matrix (Fin 2) (Fin 2) ℚ_[p]) 0 0 * (k : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1 +
      -((k : Matrix (Fin 2) (Fin 2) ℚ_[p]) 0 1 * (k : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 0)‖ < 1 := by
    refine (Padic.nonarchimedean _ _).trans_lt (max_lt ?_ ?_)
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hk.1 0 0)).trans_lt h1
    · rw [norm_neg, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hk.1 0 1)).trans_lt h0
  linarith

theorem continuous_padicHeight : Continuous (padicHeight p) := by
  have hv : Continuous fun g : GL (Fin 2) ℚ_[p] => (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) :=
    Units.continuous_val
  have he : ∀ i j, Continuous fun g : GL (Fin 2) ℚ_[p] => (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j :=
    fun i j => (continuous_apply j).comp ((continuous_apply i).comp hv)
  refine Continuous.sub (Continuous.log (hv.matrix_det.norm) fun g =>
      norm_ne_zero_iff.2 (padic_det_ne_zero p g))
    (continuous_const.mul (Continuous.log ((he 1 0).norm.max (he 1 1).norm) fun g =>
      (padicRowNorm_pos p g).ne'))

theorem isOpen_padicIntegralGL : IsOpen (padicIntegralGL p : Set (GL (Fin 2) ℚ_[p])) := by
  have hv : Continuous fun g : GL (Fin 2) ℚ_[p] => (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) :=
    Units.continuous_val
  have : (padicIntegralGL p : Set (GL (Fin 2) ℚ_[p])) =
      (⋂ i, ⋂ j, (fun g : GL (Fin 2) ℚ_[p] => (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j) ⁻¹'
        Metric.closedBall 0 1) ∩
      (fun g : GL (Fin 2) ℚ_[p] => (g : Matrix (Fin 2) (Fin 2) ℚ_[p]).det) ⁻¹'
        Metric.sphere 0 1 := by
    ext g; simp [padicIntegralGL]
  rw [this]
  exact (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    (IsUltrametricDist.isOpen_closedBall 0 one_ne_zero).preimage
      ((continuous_apply j).comp ((continuous_apply i).comp hv))).inter
    ((IsUltrametricDist.isOpen_sphere 0 one_ne_zero).preimage hv.matrix_det)

/-- `GL₂(ℤ_p)` is compact. -/
theorem isCompact_padicIntegralGL : IsCompact (padicIntegralGL p : Set (GL (Fin 2) ℚ_[p])) := by
  let S : Submonoid (Matrix (Fin 2) (Fin 2) ℚ_[p]) :=
    { carrier := {M | ∀ i j, ‖M i j‖ ≤ 1}
      one_mem' := ((padicIntegralGL p).one_mem).1
      mul_mem' := fun {M N} hM hN i j => by
        rw [Matrix.mul_apply, Fin.sum_univ_two]
        exact padic_norm_add_le_one p (padic_norm_mul_le_one p (hM _ _) (hN _ _))
          (padic_norm_mul_le_one p (hM _ _) (hN _ _)) }
  have hS : (S : Set (Matrix (Fin 2) (Fin 2) ℚ_[p])) =
      Set.univ.pi fun _ => Set.univ.pi fun _ => Metric.closedBall (0 : ℚ_[p]) 1 :=
    Set.ext fun M => ⟨fun h i _ j _ => by simpa using h i j,
      fun h i j => by simpa using h i trivial j trivial⟩
  refine isCompact_of_isClosed_of_mem (S := S) ?_
    (Subgroup.isClosed_of_isOpen _ (isOpen_padicIntegralGL p)) fun g hg => hg.1
  rw [hS]
  exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _

/-- `GL₂(ℤ_p)` is a maximal compact subgroup of `GL₂(ℚ_p)`: a compact group that contains it and
`(1 x; 0 1)` with `|x| > 1` would contain `diag(x, x⁻¹)`. -/
theorem isMaximalCompact_padicIntegralGL : (padicIntegralGL p).IsMaximalCompact := by
  refine isMaximalCompact_of_upperTriangular (isCompact_padicIntegralGL p) (fun g => ?_)
    fun L hL hKL b hb h0 h1 h2 => ?_
  · obtain ⟨x, a₁, a₂, k, hk, rfl⟩ := padic_exists_iwasawa p g
    refine ⟨_, ?_, k, hk, rfl⟩
    rw [← mul_one (upperRightHom x * _), upper_mul_diag_mul', Units.val_one, mul_one]
    rfl
  · obtain ⟨x, a₁, a₂, rfl⟩ := padic_eq_of_lower_eq_zero p b h0
    rw [← mul_one (upperRightHom x * _), upper_mul_diag_mul', Units.val_one, mul_one] at h1 h2
    have h1' : ‖(a₁ : ℚ_[p])‖ = 1 := h1
    have h2' : ‖(a₂ : ℚ_[p])‖ = 1 := h2
    have hdK : diagonalOfUnits ℚ_[p] a₁ a₂ ∈ padicIntegralGL p := by
      refine ⟨fun i j => ?_, by simp [diagonalOfUnits, h1', h2']⟩
      fin_cases i <;> fin_cases j <;> simp [diagonalOfUnits, h1', h2']
    have hx : upperRightHom x ∈ L := by
      have := L.mul_mem hb (L.inv_mem (hKL hdK))
      rwa [mul_inv_cancel_right] at this
    refine (padicIntegralGL p).mul_mem ?_ hdK
    have hx1 : ‖x‖ ≤ 1 := by
      by_contra hx1
      have hx2 : 1 < ‖x‖ := not_le.1 hx1
      have hx0 : x ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans hx2)
      have hxi : ‖x⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hx2.le
      set d := diagonalOfUnits ℚ_[p] (Units.mk0 x hx0) (Units.mk0 x hx0)⁻¹ with hd
      have e : d = (padicLower p x⁻¹)⁻¹ * upperRightHom x * padicWeylLower p x⁻¹ := by
        rw [mul_assoc, eq_inv_mul_iff_mul_eq]
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [hd, padicLower, padicWeylLower, upperRightHom, diagonalOfUnits, Matrix.mul_apply,
            Fin.sum_univ_two, hx0]
      have hdL : d ∈ L := by
        rw [e]
        exact L.mul_mem (L.mul_mem (L.inv_mem (hKL (padicLower_mem p hxi))) hx)
          (hKL (padicWeylLower_mem p hxi))
      have := (norm_diag_le_one hL hdL (by simp [hd, diagonalOfUnits])).1
      simp [hd, diagonalOfUnits] at this
      exact hx1 this
    refine ⟨fun i j => ?_, by simp [upperRightHom, Matrix.det_fin_two]⟩
    fin_cases i <;> fin_cases j <;> simp [upperRightHom, hx1]

/-- The Iwasawa datum of `GL₂(ℚ_p)`: `K = GL₂(ℤ_p)`, `ℓ = log|·|_p`, `height = log|a₁/a₂|`. -/
def padicIwasawa : GL2Iwasawa ℚ_[p] where
  K := padicIntegralGL p
  isMaximalCompact_K := isMaximalCompact_padicIntegralGL p
  ℓ := padicLogNorm p
  toAdd_ℓ a := by
    rw [padic_distribHaarChar, coe_nnnorm]
    rfl
  height := padicHeight p
  exists_eq := padic_exists_iwasawa p
  height_mul x a₁ a₂ g := by
    have hg := padic_det_ne_zero p g
    have hr := padicRowNorm_pos p g
    have ha₁ := norm_pos_iff.2 a₁.ne_zero
    have ha₂ := norm_pos_iff.2 a₂.ne_zero
    have hrow : padicRowNorm p (upperRightHom x * diagonalOfUnits ℚ_[p] a₁ a₂ * g) =
        ‖(a₂ : ℚ_[p])‖ * padicRowNorm p g := by
      simp only [padicRowNorm, upper_mul_diag_mul', Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one, zero_mul, zero_add, norm_mul]
      exact (mul_max_of_nonneg _ _ (norm_nonneg _)).symm
    simp only [padicHeight, hrow, upper_mul_diag_mul', Matrix.det_mul, Matrix.det_fin_two_of,
      mul_zero, sub_zero, norm_mul, padicLogNorm, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
    rw [Real.log_mul (by positivity) (norm_ne_zero_iff.2 hg), Real.log_mul ha₁.ne' ha₂.ne',
      Real.log_mul ha₂.ne' hr.ne']
    ring
  height_mem k hk := by
    simp [padicHeight, padicRowNorm_mem p hk, hk.2]
  continuous_height := continuous_padicHeight p

end Padic

section Smooth

variable (p : ℕ) [Fact p.Prime]

/-- The flat principal series `B(1, 1)` of `GL₂(ℚ_p)`. -/
abbrev padicB : Submodule ℂ (GL (Fin 2) ℚ_[p] → ℂ) :=
  (padicIwasawa p).principalSeries (fun _ => 1) (fun _ => 1)

theorem padicLower_add (c c' : ℚ_[p]) :
    padicLower p (c + c') = padicLower p c * padicLower p c' := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [padicLower, Matrix.mul_apply, Fin.sum_univ_two]

theorem padicLower_zero : padicLower p 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [padicLower]

theorem continuous_padicLower : Continuous (padicLower p) := by
  rw [Units.continuous_iff]
  constructor <;>
  · refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j <;> simp [padicLower] <;> fun_prop

theorem padic_norm_natCast_mul_le (n : ℕ) (c : ℚ_[p]) : ‖(n : ℚ_[p]) * c‖ ≤ ‖c‖ := by
  rw [norm_mul]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  exact_mod_cast Padic.norm_int_le_one (p := p) n

/-- A `K`-finite continuous `φ ∈ B(1, 1)` is invariant under `g ↦ (1 0; c 1) g` for small `c`
(no small subgroups in `GL(V)`, `V` the span of the `K`-translates of `φ`); so is the height. -/
theorem padicB_smooth {φ : GL (Fin 2) ℚ_[p] → ℂ} (hφ : φ ∈ padicB p) (g : GL (Fin 2) ℚ_[p]) :
    ∃ δ > 0, ∀ c : ℚ_[p], ‖c‖ < δ → φ (padicLower p c * g) = φ g ∧
      padicHeight p (padicLower p c * g) = padicHeight p g := by
  classical
  set K := padicIntegralGL p
  set kc : ℚ_[p] → GL (Fin 2) ℚ_[p] := fun c => g⁻¹ * padicLower p c * g with hkc
  have hkc_cont : Continuous kc :=
    (continuous_const.mul (continuous_padicLower p)).mul continuous_const
  have hkc_add : ∀ c c', kc (c + c') = kc c * kc c' := by
    intro c c'; simp only [hkc, padicLower_add]; group
  have hkc0 : kc 0 = 1 := by simp [hkc, padicLower_zero]
  have hkcg : ∀ c, g * kc c = padicLower p c * g := by
    intro c; simp only [hkc]; group
  obtain ⟨δ₀, hδ₀, hball⟩ : ∃ δ₀ > 0, Metric.ball 0 δ₀ ⊆ kc ⁻¹' K :=
    Metric.mem_nhds_iff.1 (hkc_cont.continuousAt.preimage_mem_nhds
      (by rw [hkc0]; exact (isOpen_padicIntegralGL p).mem_nhds K.one_mem))
  set V := Submodule.span ℂ (Set.range fun k : (padicIwasawa p).K => fun y => φ (y * k)) with hV
  have : FiniteDimensional ℂ V := hφ.2.1
  have hVst : ∀ k ∈ K, ∀ v ∈ V, rightTranslate k v ∈ V := by
    intro k hk v hv
    have hle : V.map (rightTranslate k) ≤ V := by
      rw [hV, Submodule.map_span_le]
      rintro _ ⟨k', rfl⟩
      exact Submodule.subset_span ⟨⟨k, hk⟩ * k', by
        funext y; simp [rightTranslate, mul_assoc]⟩
    exact hle ⟨v, hv, rfl⟩
  have hVc : ∀ v ∈ V, Continuous v := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      exact hφ.2.2.comp (continuous_id.mul continuous_const)
    | zero => exact continuous_const
    | add x y _ _ hx hy => exact hx.add hy
    | smul a x _ hx => exact continuous_const.mul hx
  have hφV : φ ∈ V := Submodule.subset_span ⟨1, by funext y; simp⟩
  let τ : ℚ_[p] → V →ₗ[ℂ] V := fun c =>
    if hc : kc c ∈ K then (rightTranslate (kc c)).restrict (hVst _ hc) else LinearMap.id
  have hτ : ∀ c (hc : kc c ∈ K) (v : V),
      ((τ c v : V) : GL (Fin 2) ℚ_[p] → ℂ) = fun y => (v : GL (Fin 2) ℚ_[p] → ℂ) (y * kc c) := by
    intro c hc v; simp only [τ, dif_pos hc]; rfl
  let e := (Module.finBasis ℂ V).equivFun
  let T : ℚ_[p] → ((Fin (Module.finrank ℂ V) → ℂ) →L[ℂ] (Fin (Module.finrank ℂ V) → ℂ)) :=
    fun c => LinearMap.toContinuousLinearMap (e.toLinearMap ∘ₗ τ c ∘ₗ e.symm.toLinearMap)
  have hT : ∀ c v, T c v = e (τ c (e.symm v)) := fun _ _ => rfl
  have hτmul : ∀ c c', kc c ∈ K → kc c' ∈ K → kc (c + c') ∈ K →
      ∀ v, τ (c + c') v = τ c (τ c' v) := by
    intro c c' hc hc' hcc' v
    apply Subtype.ext
    rw [hτ _ hcc', hτ _ hc, hτ _ hc', hkc_add]
    funext y; simp [mul_assoc]
  have hT0 : T 0 = 1 := by
    have h1 : kc 0 ∈ K := by rw [hkc0]; exact K.one_mem
    ext v i
    have : τ 0 (e.symm v) = e.symm v := Subtype.ext (by rw [hτ _ h1, hkc0]; simp)
    simp [hT, this]
  have hTcont : ContinuousAt T 0 := by
    have : ContinuousOn T (Metric.ball 0 δ₀) := by
      rw [continuousOn_clm_apply]
      intro v
      have hw : ContinuousOn (fun c => τ c (e.symm v)) (Metric.ball 0 δ₀) := by
        rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
        refine ContinuousOn.congr
          (f := fun c y => ((e.symm v : V) : GL (Fin 2) ℚ_[p] → ℂ) (y * kc c)) ?_ ?_
        · exact (continuous_pi fun y =>
            (hVc _ (e.symm v).2).comp (continuous_const.mul hkc_cont)).continuousOn
        · intro c hc; exact hτ c (hball hc) _
      exact (LinearMap.continuous_of_finiteDimensional e.toLinearMap).comp_continuousOn hw
    exact this.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ₀))
  obtain ⟨δ₁, hδ₁, hδ₁'⟩ := Metric.continuousAt_iff.1 hTcont (1 / 8) (by norm_num)
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, fun c hc => ?_⟩
  have hmem : ∀ n : ℕ, kc ((n : ℚ_[p]) * c) ∈ K := fun n => hball (by
    rw [Metric.mem_ball, dist_zero_right]
    exact (padic_norm_natCast_mul_le p n c).trans_lt (hc.trans_le (min_le_left _ _)))
  have hpow : ∀ n : ℕ, T ((n : ℚ_[p]) * c) = T c ^ n := by
    intro n
    induction n with
    | zero => simp [hT0]
    | succ n ih =>
      have hc1 : kc c ∈ K := by simpa using hmem 1
      rw [pow_succ, ← ih]
      refine ContinuousLinearMap.ext fun v => ?_
      show e (τ _ (e.symm v)) = e (τ _ (e.symm (e (τ c (e.symm v)))))
      rw [LinearEquiv.symm_apply_apply, Nat.cast_succ, add_mul, one_mul, hτmul _ _ (hmem n) hc1 (by
          simpa [add_mul] using hmem (n + 1))]
  have hTc : T c = 1 := eq_one_of_forall_norm_pow_sub_one_le (T c) fun n => by
    rw [← hpow, ← hT0, ← dist_eq_norm]
    refine (hδ₁' ?_).le
    rw [dist_zero_right]
    exact (padic_norm_natCast_mul_le p n c).trans_lt (hc.trans_le (min_le_right _ _))
  have hkK : kc c ∈ K := by simpa using hmem 1
  have hτc : τ c ⟨φ, hφV⟩ = ⟨φ, hφV⟩ := by
    have := congrArg (fun A => e.symm (A (e ⟨φ, hφV⟩))) hTc
    simpa [hT] using this
  have hφeq : φ (g * kc c) = φ g := by
    have := congrArg (fun v : V => (v : GL (Fin 2) ℚ_[p] → ℂ) g) hτc
    simpa [hτ c hkK] using this
  rw [hkcg] at hφeq
  refine ⟨hφeq, ?_⟩
  have := iwasawa_height_mul_mem (padicIwasawa p) g hkK
  rwa [hkcg] at this

end Smooth

section Intertwining

variable (p : ℕ) [hp : Fact p.Prime]

/-- `p^{-s}`. -/
def padicQ (s : ℂ) : ℂ := Complex.exp (-s * Real.log p)

/-- The local `L`-factor `L(s, 1) = (1 - p^{-s})⁻¹` of the trivial character of `ℚ_pˣ`. -/
def padicL (s : ℂ) : ℂ := (1 - padicQ p s)⁻¹

omit hp in
theorem norm_padicQ (s : ℂ) : ‖padicQ p s‖ = Real.exp (-s.re * Real.log p) := by
  rw [padicQ, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.neg_re, Complex.neg_im]
  ring_nf

theorem norm_padicQ_lt_one {s : ℂ} (hs : 0 < s.re) : ‖padicQ p s‖ < 1 := by
  rw [norm_padicQ, ← Real.exp_zero]
  have := Real.log_pos (padic_one_lt_p p)
  exact Real.exp_lt_exp.2 (by nlinarith)

theorem one_sub_padicQ_ne_zero {s : ℂ} (hs : 0 < s.re) : 1 - padicQ p s ≠ 0 := by
  intro h
  have := norm_padicQ_lt_one p hs
  rw [← sub_eq_zero.1 h, norm_one] at this
  exact lt_irrefl _ this

omit hp in
theorem continuous_padicQ : Continuous (padicQ p) := by
  unfold padicQ; fun_prop

theorem padic_pow_mul_exp (k : ℕ) (t : ℂ) :
    (((p : ℝ) ^ k : ℝ) : ℂ) * Complex.exp (-(1 + t) * ((k : ℝ) * Real.log p : ℝ)) =
      padicQ p t ^ k := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have : ((p : ℝ) ^ k : ℝ) = Real.exp (k * Real.log p) := by
    rw [← Real.log_pow, Real.exp_log (by positivity)]
  rw [this, Complex.ofReal_exp, ← Complex.exp_add, padicQ, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- `σ = vol{|x| = 1}`. -/
def padicSigma : ℝ := (Measure.addHaar : Measure ℚ_[p]).real (padicShell p 0)

theorem padic_compl_closedBall (N : ℕ) :
    (Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ N))ᶜ = ⋃ n : ℕ, padicShell p (N + 1 + n) := by
  have h1 := padic_one_lt_p p
  ext x
  simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le, Set.mem_iUnion,
    padicShell, Set.mem_ofPred_eq]
  constructor
  · intro hx
    have hx0 : x ≠ 0 := by rintro rfl; simp at hx; linarith [pow_pos (zero_lt_one.trans h1) N]
    rw [Padic.norm_eq_zpow_neg_valuation hx0] at hx ⊢
    have hlt : (N : ℤ) < -x.valuation := by
      rwa [← zpow_natCast, zpow_lt_zpow_iff_right₀ h1] at hx
    refine ⟨(-x.valuation - N - 1).toNat, ?_⟩
    rw [← zpow_natCast]
    congr 1
    push_cast
    omega
  · rintro ⟨n, hn⟩
    rw [hn]
    exact pow_lt_pow_right₀ h1 (by omega)

theorem padic_shell_const (k : ℕ) (t : ℂ) :
    Set.EqOn (fun x : ℚ_[p] => Complex.exp (-(1 + t) * Real.log ‖x‖))
      (fun _ => Complex.exp (-(1 + t) * ((k : ℝ) * Real.log p : ℝ))) (padicShell p k) := by
  intro x hx
  simp only [padicShell, Set.mem_ofPred_eq] at hx
  simp only [hx, Real.log_pow]

theorem padic_measureReal_shell (k : ℕ) :
    (Measure.addHaar : Measure ℚ_[p]).real (padicShell p k) = (p : ℝ) ^ k * padicSigma p := by
  rw [measureReal_def, padic_measure_shell, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_natCast, padicSigma, measureReal_def]

theorem padic_integral_shell (k : ℕ) (t : ℂ) :
    ∫ x in padicShell p k, Complex.exp (-(1 + t) * Real.log ‖x‖) ∂Measure.addHaar =
      padicSigma p * padicQ p t ^ k := by
  rw [setIntegral_congr_fun (measurableSet_padicShell p k) (padic_shell_const p k t),
    setIntegral_const, padic_measureReal_shell, ← padic_pow_mul_exp, Complex.real_smul]
  push_cast
  ring

theorem padic_integral_norm_shell (k : ℕ) (t : ℂ) :
    ∫ x in padicShell p k, ‖Complex.exp (-(1 + t) * Real.log ‖x‖)‖ ∂Measure.addHaar =
      padicSigma p * ‖padicQ p t‖ ^ k := by
  rw [setIntegral_congr_fun (measurableSet_padicShell p k)
    (fun x hx => congrArg norm (padic_shell_const p k t hx)), setIntegral_const,
    padic_measureReal_shell, ← norm_pow, ← padic_pow_mul_exp, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), smul_eq_mul]
  ring

theorem padicSigma_nonneg : 0 ≤ padicSigma p := measureReal_nonneg

/-- The tail `∫_{|x| > p^N} |x|^{-1-t} dx = σ p^{-(N+1)t}/(1 - p^{-t})`, `Re t > 0`. -/
theorem padic_tail (N : ℕ) {t : ℂ} (ht : 0 < t.re) :
    IntegrableOn (fun x : ℚ_[p] => Complex.exp (-(1 + t) * Real.log ‖x‖))
        (Metric.closedBall 0 ((p : ℝ) ^ N))ᶜ Measure.addHaar ∧
      ∫ x in (Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ N))ᶜ,
          Complex.exp (-(1 + t) * Real.log ‖x‖) ∂Measure.addHaar =
        padicSigma p * padicQ p t ^ (N + 1) / (1 - padicQ p t) := by
  have hq := norm_padicQ_lt_one p ht
  rw [padic_compl_closedBall]
  have hint : IntegrableOn (fun x : ℚ_[p] => Complex.exp (-(1 + t) * Real.log ‖x‖))
      (⋃ n : ℕ, padicShell p (N + 1 + n)) Measure.addHaar := by
    refine integrableOn_iUnion_of_summable_integral_norm (fun n => ?_) ?_
    · refine (integrableOn_const ?_).congr_fun (padic_shell_const p _ t).symm
        (measurableSet_padicShell p _)
      rw [padic_measure_shell]
      exact ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top p))
        (padic_measure_shell_zero_lt_top p).ne
    · simp only [padic_integral_norm_shell, pow_add, ← mul_assoc]
      exact (summable_geometric_of_lt_one (norm_nonneg _) hq).mul_left _
  refine ⟨hint, ?_⟩
  rw [integral_iUnion (fun n => measurableSet_padicShell p _) ?_ hint]
  · simp only [padic_integral_shell, pow_add, ← mul_assoc]
    rw [((hasSum_geometric_of_norm_lt_one hq).mul_left _).tsum_eq, div_eq_mul_inv]
  · intro m n hmn
    refine Set.disjoint_left.2 fun x hm hn => hmn ?_
    simp only [padicShell, Set.mem_ofPred_eq] at hm hn
    have := pow_right_injective₀ (by exact_mod_cast hp.out.pos : (0 : ℝ) < p)
      (by exact_mod_cast hp.out.ne_one) (hm.symm.trans hn)
    omega

theorem padicIwasawa_toFlat_symm_apply (t : ℂ) (φ : GL (Fin 2) ℚ_[p] → ℂ)
    (y : GL (Fin 2) ℚ_[p]) :
    ((padicIwasawa p).toFlat t).symm φ y = Complex.exp (t / 2 * padicHeight p y) * φ y := rfl

theorem padicIwasawa_toFlat_apply (t : ℂ) (φ : GL (Fin 2) ℚ_[p] → ℂ) (y : GL (Fin 2) ℚ_[p]) :
    (padicIwasawa p).toFlat t φ y = Complex.exp (-(t / 2) * padicHeight p y) * φ y := rfl

theorem continuous_upperRightHom :
    Continuous fun x : ℚ_[p] => (upperRightHom x : GL (Fin 2) ℚ_[p]) := by
  rw [Units.continuous_iff]
  constructor
  · refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j <;> simp [upperRightHom] <;> fun_prop
  · simp_rw [← AddChar.map_neg_eq_inv]
    refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j <;> simp [upperRightHom] <;> fun_prop

/-- `w n(x) g = n(-1/x) d(-1/x, -x) (1 0; 1/x 1) g`. -/
theorem padic_weyl_decomp {x : ℚ_[p]} (hx : x ≠ 0) (g : GL (Fin 2) ℚ_[p]) :
    weylElement ℚ_[p] * upperRightHom x * g = upperRightHom (-x⁻¹) *
      diagonalOfUnits ℚ_[p] (Units.mk0 (-x⁻¹) (by simpa using hx))
        (Units.mk0 (-x) (neg_ne_zero.2 hx)) *
      (padicLower p x⁻¹ * g) := by
  rw [← mul_assoc]
  congr 1
  ext i j
  rw [upper_mul_diag_mul']
  fin_cases i <;> fin_cases j <;>
    simp [weylElement, upperRightHom, padicLower, Matrix.mul_apply, Fin.sum_univ_two] <;>
    (try field_simp) <;> (try ring_nf)

/-- The integrand `x ↦ φ_t(w n(x) g)`, `φ_t = T_t⁻¹ φ`. -/
def padicIntegrand (φ : GL (Fin 2) ℚ_[p] → ℂ) (t : ℂ) (g : GL (Fin 2) ℚ_[p]) (x : ℚ_[p]) : ℂ :=
  ((padicIwasawa p).toFlat t).symm φ (weylElement ℚ_[p] * upperRightHom x * g)

theorem padicIntegrand_tail {φ : GL (Fin 2) ℚ_[p] → ℂ} (hφ : φ ∈ padicB p)
    {g : GL (Fin 2) ℚ_[p]} {δ : ℝ} (hδ : ∀ c : ℚ_[p], ‖c‖ < δ → φ (padicLower p c * g) = φ g ∧
      padicHeight p (padicLower p c * g) = padicHeight p g)
    {x : ℚ_[p]} (hx0 : x ≠ 0) (hx : ‖x⁻¹‖ < δ) (t : ℂ) :
    padicIntegrand p φ t g x =
      Complex.exp (-(1 + t) * Real.log ‖x‖) * ((padicIwasawa p).toFlat t).symm φ g := by
  obtain ⟨h1, h2⟩ := hδ _ hx
  have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hh := (padicIwasawa p).height_mul (-x⁻¹) (Units.mk0 (-x⁻¹) (by simpa using hx0))
    (Units.mk0 (-x) (neg_ne_zero.2 hx0)) (padicLower p x⁻¹ * g)
  have hφ1 := hφ.1 (-x⁻¹) (Units.mk0 (-x⁻¹) (by simpa using hx0))
    (Units.mk0 (-x) (neg_ne_zero.2 hx0)) (padicLower p x⁻¹ * g)
  change padicHeight p _ = _ at hh
  simp only [padicIntegrand, padicIwasawa_toFlat_symm_apply, padic_weyl_decomp p hx0, hh, hφ1,
    h1, idelePow]
  simp only [padicIwasawa, padicLogNorm, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd,
    Units.val_div_eq_div_val, Units.val_mk0, norm_div, norm_neg, norm_inv,
    Real.log_div (inv_ne_zero hx'.ne') hx'.ne', Real.log_inv, one_mul]
  rw [← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  push_cast
  rw [h2]
  ring

/-- `T_{-t}(L(1+t)/L(t) ∫ φ_t(w n(x) ·) dx)` at `g`: the flat value of the normalised operator. -/
def padicFlatValue (φ : GL (Fin 2) ℚ_[p] → ℂ) (t : ℂ) (g : GL (Fin 2) ℚ_[p]) : ℂ :=
  Complex.exp (t / 2 * padicHeight p g) *
    (padicL p (1 + t) / padicL p t * ∫ x, padicIntegrand p φ t g x ∂Measure.addHaar)

omit hp in
theorem padicL_div (t : ℂ) :
    padicL p (1 + t) / padicL p t = (1 - padicQ p t) / (1 - padicQ p (1 + t)) := by
  rw [padicL, padicL, inv_div_inv]

/-- The continuation: for `φ ∈ B(1,1)` and `g`, the flat value agrees on `Re t > 0` with a
function continuous on `Re t > -1` (the pole of `∫` at `p^{-t} = 1` cancels against `L(t)⁻¹`). -/
theorem padic_continuation {φ : GL (Fin 2) ℚ_[p] → ℂ} (hφ : φ ∈ padicB p)
    (g : GL (Fin 2) ℚ_[p]) : ∃ G : ℂ → ℂ, ContinuousOn G {t | -1 < t.re} ∧
      ∀ t : ℂ, 0 < t.re → Integrable (padicIntegrand p φ t g) Measure.addHaar ∧
        padicFlatValue p φ t g = G t := by
  obtain ⟨δ, hδ, hδ'⟩ := padicB_smooth p hφ g
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (1 / δ) (padic_one_lt_p p)
  set B := Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ N) with hB
  have hcont : Continuous (Function.uncurry fun t x => padicIntegrand p φ t g x) := by
    have hw : Continuous fun x : ℚ_[p] => weylElement ℚ_[p] * upperRightHom x * g :=
      (continuous_const.mul (continuous_upperRightHom p)).mul continuous_const
    simp only [Function.uncurry_def, padicIntegrand, padicIwasawa_toFlat_symm_apply]
    exact (Complex.continuous_exp.comp ((continuous_fst.div_const _).mul
      (Complex.continuous_ofReal.comp ((continuous_padicHeight p).comp
        (hw.comp continuous_snd))))).mul (hφ.2.2.comp (hw.comp continuous_snd))
  have hC : Continuous fun t => ∫ x in B, padicIntegrand p φ t g x ∂Measure.addHaar :=
    continuous_parametric_integral_of_continuous hcont (isCompact_closedBall _ _)
  have hne : ∀ t : ℂ, -1 < t.re → 1 - padicQ p (1 + t) ≠ 0 := fun t ht =>
    one_sub_padicQ_ne_zero p (by simp; linarith)
  refine ⟨fun t => Complex.exp (t / 2 * padicHeight p g) *
    ((1 - padicQ p t) / (1 - padicQ p (1 + t)) *
        ∫ x in B, padicIntegrand p φ t g x ∂Measure.addHaar +
      ((padicIwasawa p).toFlat t).symm φ g * padicSigma p * padicQ p t ^ (N + 1) /
        (1 - padicQ p (1 + t))), ?_, ?_⟩
  · have hq1 : Continuous fun t => 1 - padicQ p (1 + t) :=
      continuous_const.sub ((continuous_padicQ p).comp (continuous_const.add continuous_id))
    have hflat : Continuous fun t => ((padicIwasawa p).toFlat t).symm φ g := by
      simp only [padicIwasawa_toFlat_symm_apply]; fun_prop
    refine ((Complex.continuous_exp.comp (by fun_prop)).continuousOn).mul
      (ContinuousOn.add ?_ ?_)
    · refine ContinuousOn.mul ?_ hC.continuousOn
      exact ((continuous_const.sub (continuous_padicQ p)).continuousOn).div hq1.continuousOn
        fun t ht => hne t ht
    · exact ((hflat.mul continuous_const).mul ((continuous_padicQ p).pow _)).continuousOn.div
        hq1.continuousOn fun t ht => hne t ht
  · intro t ht
    obtain ⟨htail1, htail2⟩ := padic_tail p N ht
    have heq : Set.EqOn (padicIntegrand p φ t g)
        (fun x => Complex.exp (-(1 + t) * Real.log ‖x‖) * ((padicIwasawa p).toFlat t).symm φ g)
        Bᶜ := by
      intro x hx
      simp only [hB, Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hx
      have hpN : (0 : ℝ) < (p : ℝ) ^ N := pow_pos (zero_lt_one.trans (padic_one_lt_p p)) N
      have hx0 : x ≠ 0 := by rintro rfl; simp at hx; linarith
      refine padicIntegrand_tail p hφ hδ' hx0 ?_ t
      rw [norm_inv]
      calc ‖x‖⁻¹ < ((p : ℝ) ^ N)⁻¹ := inv_strictAnti₀ hpN hx
        _ < δ := by
          rw [inv_lt_comm₀ hpN hδ]; rwa [one_div] at hN
    have hmB : MeasurableSet B := measurableSet_closedBall
    have hint_c : IntegrableOn (padicIntegrand p φ t g) Bᶜ Measure.addHaar :=
      IntegrableOn.congr_fun (Integrable.mul_const htail1 _) heq.symm hmB.compl
    have hint_B : IntegrableOn (padicIntegrand p φ t g) B Measure.addHaar :=
      (hcont.comp (Continuous.prodMk_right t)).continuousOn.integrableOn_compact
        (isCompact_closedBall _ _)
    have hint : Integrable (padicIntegrand p φ t g) Measure.addHaar := by
      rw [← integrableOn_univ, ← Set.union_compl_self B]
      exact hint_B.union hint_c
    refine ⟨hint, ?_⟩
    rw [padicFlatValue, ← integral_add_compl hmB hint, setIntegral_congr_fun hmB.compl heq,
      integral_mul_const, htail2, padicL_div]
    have h1 := one_sub_padicQ_ne_zero p ht
    have h2 := hne t (by linarith)
    field_simp

end Intertwining

section Operator

variable (p : ℕ) [hp : Fact p.Prime]

theorem padicFlatValue_add {φ ψ : GL (Fin 2) ℚ_[p] → ℂ} (hφ : φ ∈ padicB p) (hψ : ψ ∈ padicB p)
    {t : ℂ} (ht : 0 < t.re) (g : GL (Fin 2) ℚ_[p]) :
    padicFlatValue p (φ + ψ) t g = padicFlatValue p φ t g + padicFlatValue p ψ t g := by
  obtain ⟨G₁, -, hG₁⟩ := padic_continuation p hφ g
  obtain ⟨G₂, -, hG₂⟩ := padic_continuation p hψ g
  have e : padicIntegrand p (φ + ψ) t g =
      fun x => padicIntegrand p φ t g x + padicIntegrand p ψ t g x := by
    funext x; simp [padicIntegrand, map_add]
  simp only [padicFlatValue, e, integral_add (hG₁ t ht).1 (hG₂ t ht).1]
  ring

theorem padicFlatValue_smul (c : ℂ) (φ : GL (Fin 2) ℚ_[p] → ℂ) (t : ℂ) (g : GL (Fin 2) ℚ_[p]) :
    padicFlatValue p (c • φ) t g = c * padicFlatValue p φ t g := by
  have e : padicIntegrand p (c • φ) t g = fun x => c * padicIntegrand p φ t g x := by
    funext x; simp [padicIntegrand, map_smul]
  simp only [padicFlatValue, e, integral_const_mul]
  ring

omit hp in
theorem padic_tendsto_of {F G : ℂ → ℂ} (hG : ContinuousOn G {t | -1 < t.re})
    (hFG : ∀ t : ℂ, 0 < t.re → F t = G t) {s : ℂ} (hs : 0 ≤ s.re) :
    Tendsto F (𝓝[{t | 0 < t.re}] s) (𝓝 (G s)) := by
  have hGs : ContinuousAt G s := hG.continuousAt
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by show -1 < s.re; linarith))
  refine (hGs.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht using (hFG t ht).symm

omit hp in
theorem padic_neBot {s : ℂ} (hs : 0 ≤ s.re) : (𝓝[{t : ℂ | 0 < t.re}] s).NeBot :=
  mem_closure_iff_nhdsWithin_neBot.1 (by rw [Complex.closure_setOfPred_lt_re]; exact hs)

/-- The flat operator `N(s) = T_{-s} R(s) T_s⁻¹` on `B(1, 1)`: the normalised integral for
`Re s > 0`, its limit from `Re s > 0` on `Re s = 0`. -/
def padicFlatOp (s : ℂ) : padicB p →ₗ[ℂ] (GL (Fin 2) ℚ_[p] → ℂ) where
  toFun φ g := if 0 < s.re then padicFlatValue p φ s g else
    if s.re = 0 then limUnder (𝓝[{t : ℂ | 0 < t.re}] s) (fun t => padicFlatValue p φ t g) else 0
  map_add' φ ψ := by
    funext g
    simp only [Submodule.coe_add, Pi.add_apply]
    split_ifs with h1 h2
    · exact padicFlatValue_add p φ.2 ψ.2 h1 g
    · have := padic_neBot (s := s) h2.ge
      obtain ⟨G₁, hG₁, hF₁⟩ := padic_continuation p φ.2 g
      obtain ⟨G₂, hG₂, hF₂⟩ := padic_continuation p ψ.2 g
      have hT₁ := padic_tendsto_of hG₁ (fun t ht => (hF₁ t ht).2) h2.ge
      have hT₂ := padic_tendsto_of hG₂ (fun t ht => (hF₂ t ht).2) h2.ge
      rw [hT₁.limUnder_eq, hT₂.limUnder_eq]
      refine ((hT₁.add hT₂).congr' ?_).limUnder_eq
      filter_upwards [self_mem_nhdsWithin] with t ht using
        (padicFlatValue_add p φ.2 ψ.2 ht g).symm
    · simp
  map_smul' c φ := by
    funext g
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs with h1 h2
    · exact padicFlatValue_smul p c _ s g
    · have := padic_neBot (s := s) h2.ge
      obtain ⟨G₁, hG₁, hF₁⟩ := padic_continuation p φ.2 g
      have hT₁ := padic_tendsto_of hG₁ (fun t ht => (hF₁ t ht).2) h2.ge
      rw [hT₁.limUnder_eq]
      refine ((hT₁.const_mul c).congr' ?_).limUnder_eq
      filter_upwards with t using (padicFlatValue_smul p c _ t g).symm
    · simp

/-- A linear extension of `N(s)` from `B(1, 1)` to all functions on `GL₂(ℚ_p)`. -/
def padicExt (s : ℂ) : (GL (Fin 2) ℚ_[p] → ℂ) →ₗ[ℂ] (GL (Fin 2) ℚ_[p] → ℂ) :=
  Classical.choose (LinearMap.exists_extend (padicFlatOp p s))

theorem padicExt_apply (s : ℂ) {φ : GL (Fin 2) ℚ_[p] → ℂ} (hφ : φ ∈ padicB p) :
    padicExt p s φ = padicFlatOp p s ⟨φ, hφ⟩ :=
  LinearMap.congr_fun (Classical.choose_spec (LinearMap.exists_extend (padicFlatOp p s)))
    ⟨φ, hφ⟩

theorem padic_toFlat_mem {s : ℂ} {φ : GL (Fin 2) ℚ_[p] → ℂ}
    (hφ : φ ∈ (padicIwasawa p).principalSeries ((fun _ => 1) * idelePow (padicIwasawa p).ℓ (s / 2))
      ((fun _ => 1) * idelePow (padicIwasawa p).ℓ (-s / 2))) :
    (padicIwasawa p).toFlat s φ ∈ padicB p := by
  refine ⟨fun x a₁ a₂ y => ?_, ?_, ?_⟩
  · have hh := (padicIwasawa p).height_mul x a₁ a₂ y
    change padicHeight p _ = _ - _ + padicHeight p y at hh
    simp only [padicIwasawa_toFlat_apply, hh, hφ.1 x a₁ a₂ y, Pi.mul_apply, idelePow, one_mul]
    set A := Multiplicative.toAdd ((padicIwasawa p).ℓ a₁)
    set B := Multiplicative.toAdd ((padicIwasawa p).ℓ a₂)
    have e : Complex.exp (-(s / 2) * ((A - B + padicHeight p y : ℝ) : ℂ)) *
        (Complex.exp (s / 2 * A) * Complex.exp (-s / 2 * B)) =
        Complex.exp (-(s / 2) * (padicHeight p y : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [← e]
    ring
  · have := hφ.2.1
    refine Submodule.finiteDimensional_of_le
      (S₂ := (Submodule.span ℂ (Set.range fun k : (padicIwasawa p).K => fun y => φ (y * k))).map
        ((padicIwasawa p).toFlat s).toLinearMap) (Submodule.span_le.2 ?_)
    rintro _ ⟨k, rfl⟩
    refine ⟨_, Submodule.subset_span ⟨k, rfl⟩, funext fun y => ?_⟩
    have hk := iwasawa_height_mul_mem (padicIwasawa p) y k.2
    change padicHeight p _ = padicHeight p _ at hk
    simp only [LinearEquiv.coe_coe, padicIwasawa_toFlat_apply, hk]
  · show Continuous fun y => Complex.exp (-(s / 2) * (padicHeight p y : ℂ)) * φ y
    exact (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_padicHeight p)))).mul hφ.2.2

/-- The local intertwining operator of the unramified principal series `B(1, 1)` of `GL₂(ℚ_p)`:
`K = GL₂(ℤ_p)`, `µ = ν = 1`, `L(s) = (1 - p^{-s})⁻¹`, `ε = 1`, `dx` a Haar measure;
`R(s) = L(1+s)/L(s) ∫ φ(w n(x) g) dx` for `Re s > 0`, continued to `Re s = 0` on flat sections. -/
def padicIntertwining :
    LocalIntertwining (padicIwasawa p) (fun _ => 1) (fun _ => 1) (padicL p) (fun _ => 1)
      Measure.addHaar where
  R s := ((padicIwasawa p).toFlat (-s)).symm.toLinearMap ∘ₗ padicExt p s ∘ₗ
    ((padicIwasawa p).toFlat s).toLinearMap
  eq_integral s hs φ hφ g := by
    have hm := padic_toFlat_mem p hφ
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, padicExt_apply p s hm]
    rw [padicIwasawa_toFlat_symm_apply]
    simp only [padicFlatOp, LinearMap.coe_mk, AddHom.coe_mk, if_pos hs, padicFlatValue,
      padicIntegrand, LinearEquiv.symm_apply_apply]
    rw [← mul_assoc, ← Complex.exp_add, show -s / 2 * (padicHeight p g : ℂ) +
      s / 2 * (padicHeight p g : ℂ) = 0 by ring, Complex.exp_zero, one_mul, inv_one, mul_one]
  continuousOn φ hφ g := by
    obtain ⟨G, hG, hFG⟩ := padic_continuation p hφ g
    refine (hG.mono fun t (ht : 0 ≤ t.re) => (by show -1 < t.re; linarith)).congr
      fun s (hs : 0 ≤ s.re) => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      padicExt_apply p s hφ]
    simp only [padicFlatOp, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs with h1 h2
    · exact (hFG s h1).2
    · have := padic_neBot hs
      exact (padic_tendsto_of hG (fun t ht => (hFG t ht).2) hs).limUnder_eq
    · exact absurd (lt_of_le_of_ne hs (Ne.symm h2)) h1

end Operator

end AutomorphicForm.GLTwoPrep

namespace AutomorphicForm

open GLTwoPrep

/-- A set `P` of representatives of pairs of characters of `(ℝ × ℝ)ˣ` trivial on `ℝˣ`, with
`µν = 1`, modulo twisting by the non-trivial `ℓ = productLog` (`ℓ(2, 1) = log 2 ≠ 0`, so twisting
is not equality and each class is the family `(µα^{it}, να^{-it})`), closed under the swap.
Such a set exists (`nonempty_eisensteinParameters`); one is chosen here.
Catalogue: nt-con-the-set-p-of-equivalence-classes-of-pairs-of-characters-with. -/
def productParameters_prepWitness :
    EisensteinParameters ℝ productLog (1 : (ℝ × ℝ)ˣ →* Circle) :=
  Classical.choice <| nonempty_eisensteinParameters _
    (show Continuous fun u => logAbs (Units.map (MonoidHom.fst ℝ ℝ) u) /
        logAbs (Units.map (MonoidHom.snd ℝ ℝ) u) from
      (continuous_logAbs.comp (Continuous.units_map _ continuous_fst)).div'
        (continuous_logAbs.comp (Continuous.units_map _ continuous_snd)))
    fun x => show logAbs _ / logAbs _ = 1 from div_eq_one.2 (congrArg logAbs (Units.ext rfl))

open NumberField ComplementaryLemmas.GLTwoIwasawa in
open NT.Witnesses.NumberTheory.Automorphic.JacquetLanglands.TraceFormula in
/-- The source's own case: the Iwasawa data of `GL₂(𝔸_ℚ)` with `K = O(2) × ∏_p GL₂(ℤ_p)`.
Catalogue: nt-con-the-isomorphism-ts-b-f-s-2-f-s-2-b. -/
def ratAdelicIwasawa : GL2Iwasawa (AdeleRing ℤ ℚ) where
  K := ratAdelicMaximalCompact
  isMaximalCompact_K := isMaximalCompact_ratAdelicMaximalCompact
  ℓ :=
    { toFun := fun a => .ofAdd (Real.log (distribHaarChar (AdeleRing ℤ ℚ) a))
      map_one' := by rw [map_one, NNReal.coe_one, Real.log_one, ofAdd_zero]
      map_mul' := fun a b => by
        rw [map_mul, NNReal.coe_mul, Real.log_mul (NNReal.coe_ne_zero.2 distribHaarChar_pos.ne')
          (NNReal.coe_ne_zero.2 distribHaarChar_pos.ne'), ofAdd_add] }
  toAdd_ℓ _ := rfl
  height := existsUnique_ratHeight.exists.choose
  exists_eq := exists_eq_mul_mem
  height_mul := existsUnique_ratHeight.exists.choose_spec.2.1
  height_mem := existsUnique_ratHeight.exists.choose_spec.2.2
  continuous_height := existsUnique_ratHeight.exists.choose_spec.1

attribute [local instance] GLTwoPrep.padicMeasurableSpacePrep GLTwoPrep.padicBorelSpacePrep

/-- The normalised local intertwining operator of the unramified principal series `B(1, 1)` of
`GL₂(ℚ₂)`: `K = GL₂(ℤ₂)`, `µ = ν = 1`, `L(s) = (1 - 2^{-s})⁻¹`, `ε = 1`, `dx` Haar;
`R(s) = L(1+s)/L(s) ∫ φ(w n(x) g) dx` for `Re s > 0`, continued to `Re s = 0` on flat sections
(Jacquet–Langlands p. 275, the unramified local factor at a finite place).
Catalogue: nt-con-local-intertwining-operator-for-principal-series-of-gl-2. -/
def padicTwoIntertwining_prepWitness :
    LocalIntertwining (padicIwasawa 2) (fun _ => 1) (fun _ => 1) (padicL 2) (fun _ => 1)
      Measure.addHaar :=
  padicIntertwining 2

namespace LocalIntertwining

variable {Kv : Type*} [Field Kv] [TopologicalSpace Kv] [IsTopologicalRing Kv]
  [LocallyCompactSpace Kv] [MeasurableSpace Kv] [BorelSpace Kv] {I : GL2Iwasawa Kv}
  {μ ν : Kvˣ → ℂ} {L ε : ℂ → ℂ} {dx : Measure Kv} [dx.IsAddHaarMeasure]

/-- `R'(s)` depends on the operators `R(t)` with `Re t ≥ 0` alone, those that are given.
Catalogue: nt-con-global-intertwining-operator-m-s. -/
theorem derivR_congr {T T' : LocalIntertwining I μ ν L ε dx}
    (h : ∀ t : ℂ, 0 ≤ t.re → T.R t = T'.R t) {s : ℂ} (hs : 0 ≤ s.re) :
    T.derivR s = T'.derivR s := by
  funext φ
  refine congrArg (I.toFlat (-s)).symm (funext fun g => derivWithin_congr (fun t ht => ?_) ?_)
  · simp only [GL2Iwasawa.conjugatedIntertwining, h t ht]
  · simp only [GL2Iwasawa.conjugatedIntertwining, h s hs]

/-- Where the operators are differentiable, `R'(s)` is the usual derivative, as for `M'(s)`.
Catalogue: nt-con-global-intertwining-operator-m-s. -/
theorem derivR_eq (T : LocalIntertwining I μ ν L ε dx) {s : ℂ} (hs : 0 ≤ s.re)
    {φ : GL (Fin 2) Kv → ℂ} (h : ∀ g, DifferentiableAt ℂ
      (fun t => I.conjugatedIntertwining (fun t => T.R t) t (I.toFlat s φ) g) s) :
    T.derivR s φ = I.intertwiningDeriv (fun t => T.R t) s φ := by
  refine congrArg (I.toFlat (-s)).symm (funext fun g => (h g).derivWithin ?_)
  refine uniqueDiffWithinAt_convex_of_isRCLikeNormedField (convex_halfSpace_re_ge 0) ?_
    (subset_closure hs)
  rw [Complex.interior_setOf_le_re]
  exact ⟨1, by simp⟩

end LocalIntertwining

end AutomorphicForm
