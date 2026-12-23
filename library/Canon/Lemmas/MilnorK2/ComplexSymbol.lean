/-
A symbol of the complex numbers with values in the roots of unity.
-/
import Canon.Lemmas.MilnorK2.AlgebraicallyClosed
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# A symbol of the complex numbers

Two derivations `D` and `E` of `ℂ` give the homomorphism
`{a, b} ↦ (D a · E b - E a · D b) / (a b)` from `K₂(ℂ)` to `ℂ`. With a rational functional and the
exponential it yields a homomorphism from `K₂(ℂ)` onto the roots of unity.

## Main results

* `exists_derivation_of_isTranscendenceBasis`: derivations dual to a transcendence basis of `ℂ`.
* `MilnorK2.exists_surjective_complex`: a homomorphism onto the roots of unity whose kernel is not
  divisible.
-/

open TensorProduct KaehlerDifferential MvPolynomial in
/-- For each member of a transcendence basis of `ℂ` there is a derivation that is one there and
vanishes on the others. -/
theorem exists_derivation_of_isTranscendenceBasis {ι : Type} {x : ι → ℂ}
    (hx : IsTranscendenceBasis ℚ x) (i : ι) :
    ∃ D : Derivation ℚ ℂ ℂ, D (x i) = 1 ∧ ∀ j, j ≠ i → D (x j) = 0 := by
  classical
  let : Algebra (MvPolynomial ι ℚ) ℂ := (aeval x).toAlgebra
  have hinj : Function.Injective (algebraMap (MvPolynomial ι ℚ) ℂ) := hx.1
  have : FaithfulSMul (MvPolynomial ι ℚ) ℂ := (faithfulSMul_iff_algebraMap_injective _ ℂ).2 hinj
  let : Algebra (FractionRing (MvPolynomial ι ℚ)) ℂ := FractionRing.liftAlgebra _ ℂ
  have : IsScalarTower ℚ (MvPolynomial ι ℚ) ℂ := .of_algebraMap_eq fun q => by
    simp [RingHom.algebraMap_toAlgebra]
  have : Algebra.IsAlgebraic (MvPolynomial ι ℚ) ℂ :=
    (Algebra.isAlgebraic_ringHom_iff_of_comp_eq hx.1.aevalEquiv (RingEquiv.refl ℂ) (by
      ext <;> simp [RingHom.algebraMap_toAlgebra])).1 hx.isAlgebraic
  have : Algebra.IsAlgebraic (FractionRing (MvPolynomial ι ℚ)) ℂ :=
    (IsFractionRing.comap_isAlgebraic_iff (A := MvPolynomial ι ℚ)).1 this
  have : Algebra.FormallyEtale (MvPolynomial ι ℚ) ℂ :=
    have := Algebra.FormallyEtale.of_isLocalization (Rₘ := FractionRing (MvPolynomial ι ℚ))
      (nonZeroDivisors (MvPolynomial ι ℚ))
    have := Algebra.FormallyEtale.of_isSeparable (FractionRing (MvPolynomial ι ℚ)) ℂ
    .comp _ (FractionRing (MvPolynomial ι ℚ)) ℂ
  let b := (mvPolynomialBasis ℚ ι).baseChange ℂ
  let e := tensorKaehlerEquivOfFormallyEtale ℚ (MvPolynomial ι ℚ) ℂ
  have hD : ∀ j, b.coord i (e.symm (D ℚ ℂ (x j))) = if j = i then 1 else 0 := fun j => by
    have : x j = algebraMap (MvPolynomial ι ℚ) ℂ (X j) := (aeval_X x j).symm
    rw [this, tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]
    simp [b, Finsupp.single_apply]
  exact ⟨((b.coord i) ∘ₗ e.symm.toLinearMap).compDer (D ℚ ℂ), by simpa using hD i,
    fun j hj => by simpa [hj] using hD j⟩

namespace MilnorK2

open TensorProduct Additive Complex

open scoped Real

/-- There is a homomorphism from `K₂(ℂ)` onto the roots of unity with an element of the kernel that
is not twice another one. As `K₂(ℂ)` is divisible, it is the `n`-fold of an element of `K₂(ℂ)` for
every positive `n`. -/
theorem exists_surjective_complex : ∃ f : MilnorK2 ℂ →+ Additive (CommGroup.torsion ℂˣ),
    Function.Surjective f ∧ ∃ w ∈ f.ker, ∀ w' ∈ f.ker, 2 • w' ≠ w := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ ℂ
  have : Nontrivial s := by
    rw [← Cardinal.one_lt_iff_nontrivial,
      ← IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hs
        Cardinal.mkRat.le (by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum),
      Cardinal.mk_complex]
    exact Cardinal.one_lt_aleph0.trans Cardinal.aleph0_lt_continuum
  obtain ⟨i, j, hij⟩ := exists_pair_ne s
  obtain ⟨D, hDi, hD⟩ := exists_derivation_of_isTranscendenceBasis hs i
  obtain ⟨E, hEj, hE⟩ := exists_derivation_of_isTranscendenceBasis hs j
  let l : Derivation ℚ ℂ ℂ → Additive ℂˣ →+ ℂ := fun D =>
    AddMonoidHom.mk' (fun a => D (toMul a : ℂˣ) / (toMul a : ℂˣ)) fun a b => by
      have ha := (toMul a).ne_zero
      have hb := (toMul b).ne_zero
      simp
      field_simp
      ring
  let B : Additive ℂˣ →+ Additive ℂˣ →+ ℂ :=
    AddMonoidHom.mk' (fun a => (AddMonoidHom.mulLeft (l D a)).comp (l E) -
      (AddMonoidHom.mulLeft (l E a)).comp (l D)) fun a b => by ext c; simp; ring
  let L : MilnorK2 ℂ →+ ℂ := QuotientAddGroup.lift _ (TensorProduct.liftAddHom B
    fun m a b => by simp [B]; ring) <| (AddSubgroup.closure_le _).2 <| by
    rintro _ ⟨x, h, rfl⟩
    have hx := x.ne_zero
    simp [B, l]
    field_simp
    ring
  have hi : (i : ℂ) ≠ 0 := hs.1.ne_zero i
  have hj : (j : ℂ) ≠ 0 := hs.1.ne_zero j
  have hL : L (symbol (ofMul (Units.mk0 _ hi)) (ofMul (Units.mk0 _ hj))) = (i * j : ℂ)⁻¹ := by
    show D i / i * (E j / j) - E i / i * (D j / j) = _
    rw [hDi, hEj, hE i hij, hD j hij.symm]
    field_simp
    ring
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective
    (LinearMap.toSpanSingleton ℚ ℂ (i * j : ℂ)⁻¹)
    (LinearMap.ker_toSpanSingleton ℚ (inv_ne_zero (mul_ne_zero hi hj)))
  obtain ⟨w₀, hw₀⟩ : ∃ w₀, g (L w₀) = 1 := ⟨_, by
    rw [hL]
    simpa using LinearMap.congr_fun hg 1⟩
  have he : ∀ q : ℚ, exp (2 * π * I * q) ^ q.den = 1 := fun q => by
    rw [← exp_nat_mul, exp_eq_one_iff]
    refine ⟨q.num, ?_⟩
    have : (q.den : ℂ) * q = q.num := by exact_mod_cast Rat.den_mul_eq_num q
    linear_combination 2 * π * I * this
  let e : ℚ →+ Additive (CommGroup.torsion ℂˣ) := AddMonoidHom.mk' (fun q =>
      ofMul ⟨Units.mk0 (exp (2 * π * I * q)) (exp_ne_zero _), (CommGroup.mem_torsion _).2
        (isOfFinOrder_iff_pow_eq_one.2 ⟨q.den, q.pos, Units.ext (he q)⟩)⟩) fun p q =>
    Subtype.ext (Units.ext (by
      show exp (2 * π * I * (p + q : ℚ)) = exp (2 * π * I * p) * exp (2 * π * I * q)
      rw [← exp_add]
      push_cast
      ring_nf))
  refine ⟨e.comp (g.toAddMonoidHom.comp L), fun t => ?_, w₀, ?_, fun w' hw' h => ?_⟩
  · obtain ⟨n, hn, ht⟩ := isOfFinOrder_iff_pow_eq_one.1 ((CommGroup.mem_torsion _).1 (toMul t).2)
    have : NeZero n := ⟨hn.ne'⟩
    obtain ⟨k, -, hk⟩ := (Complex.mem_rootsOfUnity n _).1 ht
    obtain ⟨d, hd, -⟩ := exists_divide (F := ℂ) hn
    have hgd : (n : ℚ) * g (L (d w₀)) = 1 := by
      rw [← nsmul_eq_mul, ← map_nsmul, ← map_nsmul, hd, hw₀]
    refine ⟨k • d w₀, Subtype.ext (Units.ext (Eq.trans ?_ hk))⟩
    show exp (2 * π * I * (g (L (k • d w₀)) : ℚ)) = _
    rw [map_nsmul, map_nsmul, eq_div_of_mul_eq (by exact_mod_cast hn.ne') ((mul_comm _ _).trans hgd)]
    simp [div_eq_mul_inv]
  · refine Subtype.ext (Units.ext ?_)
    show exp (2 * π * I * (g (L w₀) : ℚ)) = 1
    rw [hw₀]
    simp
  · have h' : exp (2 * π * I * (g (L w') : ℚ)) = 1 :=
      congrArg (fun t : Additive (CommGroup.torsion ℂˣ) =>
        (((toMul t : CommGroup.torsion ℂˣ) : ℂˣ) : ℂ)) hw'
    have hg' : g (L w') * 2 = 1 := by
      rw [← hw₀, ← h, map_nsmul, map_nsmul, nsmul_eq_mul, mul_comm]
      rfl
    rw [eq_div_of_mul_eq two_ne_zero hg'] at h'
    have : exp (π * I) = 1 := by
      rw [← h']
      congr 1
      push_cast
      ring
    rw [exp_pi_mul_I] at this
    norm_num at this

end MilnorK2
