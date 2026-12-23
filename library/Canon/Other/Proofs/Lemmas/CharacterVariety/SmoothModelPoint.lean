import Canon.Other.Proofs.CharacterVariety.IdealPoint
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.EssentialFiniteness
import Mathlib.RingTheory.NoetherNormalization

/-!
# The local rings of a curve are discrete valuation rings

The function field of an affine curve over `ℂ` has transcendence degree at most one, and a
valuation subring of such a field that contains the constants is a discrete valuation ring unless
it is the whole field. So every point of a smooth model of a curve carries a discrete valuation, and
only finitely many of them are ideal points.
-/

open Polynomial IsDedekindDomain

namespace Canon.CharacterVariety

universe u

/-- A polynomial ring that embeds integrally in a domain of dimension at most one has at most
one variable. -/
theorem card_le_one_of_isIntegral_of_ringKrullDim_le {s : ℕ} {A : Type*} [CommRing A] [IsDomain A]
    [Algebra (MvPolynomial (Fin s) ℂ) A] [Algebra.IsIntegral (MvPolynomial (Fin s) ℂ) A]
    (hg : Function.Injective (algebraMap (MvPolynomial (Fin s) ℂ) A)) (hA : ringKrullDim A ≤ 1) :
    s ≤ 1 := by
  by_contra hs
  set i : Fin s := ⟨0, by omega⟩
  set j : Fin s := ⟨1, by omega⟩
  set e₁ : MvPolynomial (Fin s) ℂ →ₐ[ℂ] MvPolynomial (Fin s) ℂ :=
    MvPolynomial.aeval fun k => if k = i then 0 else MvPolynomial.X k
  set e₂ : MvPolynomial (Fin s) ℂ →ₐ[ℂ] ℂ := MvPolynomial.aeval fun _ => (0 : ℂ)
  have he : e₂.comp e₁ = e₂ := by
    ext k
    by_cases hk : k = i <;> simp [e₁, e₂, hk]
  have hle : RingHom.ker e₁ ≤ RingHom.ker e₂ := fun f hf => by
    rw [RingHom.mem_ker, ← DFunLike.congr_fun he f, AlgHom.comp_apply, RingHom.mem_ker.mp hf,
      map_zero]
  have h1 := RingHom.ker_isPrime e₁
  have h2 := RingHom.ker_isPrime e₂
  have hbot : (⊥ : Ideal A).comap (algebraMap (MvPolynomial (Fin s) ℂ) A) = ⊥ :=
    Ideal.comap_bot_of_injective _ hg
  obtain ⟨Q₁, -, hQ₁p, hQ₁⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker e₁)
    (⊥ : Ideal A) (hbot.trans_le bot_le)
  obtain ⟨Q₂, hQ, hQ₂p, hQ₂⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker e₂)
    Q₁ (hQ₁.trans_le hle)
  have hQ₁0 : Q₁ ≠ ⊥ := fun h0 => by
    subst h0
    have hi : MvPolynomial.X i ∈ (⊥ : Ideal (MvPolynomial (Fin s) ℂ)) :=
      hbot ▸ hQ₁ ▸ (RingHom.mem_ker.mpr (by simp [e₁]) : MvPolynomial.X i ∈ RingHom.ker e₁)
    exact MvPolynomial.X_ne_zero i (Ideal.mem_bot.mp hi)
  have : Ring.KrullDimLE 1 A := Ring.krullDimLE_iff.mpr hA
  have hm := Ideal.IsPrime.isMaximal_of_ne_bot hQ₁p hQ₁0
  rw [← hm.eq_of_le hQ₂p.ne_top hQ] at hQ₂
  have hj : MvPolynomial.X j ∈ RingHom.ker e₁ :=
    (hQ₁.symm.trans hQ₂).ge (RingHom.mem_ker.mpr (by simp [e₂]))
  simp [e₁, show j ≠ i by simp [i, j], MvPolynomial.X_ne_zero] at hj

/-- A finitely generated domain over `ℂ` of dimension at most one has transcendence degree at
most one. -/
theorem trdeg_le_one_of_ringKrullDim_le {A : Type u} [CommRing A] [IsDomain A] [Algebra ℂ A]
    [Algebra.FiniteType ℂ A] (hA : ringKrullDim A ≤ 1) : Algebra.trdeg ℂ A ≤ 1 := by
  obtain ⟨s, g, hg, hint⟩ := exists_integral_inj_algHom_of_fg ℂ A
  algebraize [g.toRingHom]
  have : Algebra.IsIntegral (MvPolynomial (Fin s) ℂ) A := ⟨hint⟩
  have : IsScalarTower ℂ (MvPolynomial (Fin s) ℂ) A :=
    IsScalarTower.of_algebraMap_eq fun c => (g.commutes c).symm
  have hg' : Function.Injective (algebraMap (MvPolynomial (Fin s) ℂ) A) := hg
  have : FaithfulSMul (MvPolynomial (Fin s) ℂ) A :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hg'
  have := lift_trdeg_add_eq ℂ (MvPolynomial (Fin s) ℂ) (A := A)
  rw [MvPolynomial.trdeg_of_isDomain, trdeg_eq_zero] at this
  simp only [Cardinal.lift_natCast, Cardinal.lift_zero, add_zero, Cardinal.mk_fin] at this
  have h1 : s ≤ 1 := card_le_one_of_isIntegral_of_ringKrullDim_le hg' hA
  rw [← Cardinal.lift_id'.{0, u} (Algebra.trdeg ℂ A), ← this]
  exact_mod_cast h1

/-- A valuation subring, other than the whole field, that contains a Dedekind domain with that
field of fractions is the localisation at the prime of its elements of positive valuation. -/
theorem exists_valuationSubringAtPrime_eq {B K : Type*} [CommRing B] [IsDedekindDomain B] [Field K]
    [Algebra B K] [IsFractionRing B K] (O : ValuationSubring K) (hB : ∀ b, algebraMap B K b ∈ O)
    (hO : O ≠ ⊤) :
    ∃ v : HeightOneSpectrum B, v.valuationSubringAtPrime K = O ∧
      ∀ b, b ∈ v.asIdeal ↔ O.valuation (algebraMap B K b) < 1 := by
  let ι : B →+* O := (algebraMap B K).codRestrict O.toSubring hB
  have hmem : ∀ b, b ∈ (IsLocalRing.maximalIdeal O).comap ι ↔
      O.valuation (algebraMap B K b) < 1 := fun b => O.valuation_lt_one_iff (ι b)
  have hinv : ∀ s, s ∉ (IsLocalRing.maximalIdeal O).comap ι →
      (algebraMap B K s)⁻¹ ∈ O := fun s hs => by
    obtain ⟨u, hu⟩ : IsUnit (ι s) := IsLocalRing.notMem_maximalIdeal.mp hs
    have : (algebraMap B K s)⁻¹ = ((u⁻¹ : Oˣ) : O) := inv_eq_of_mul_eq_one_right
      (congrArg Subtype.val (show ι s * (u⁻¹ : Oˣ) = 1 by rw [← hu, Units.mul_inv]))
    exact this ▸ SetLike.coe_mem _
  let v : HeightOneSpectrum B := ⟨_, Ideal.IsPrime.comap ι, fun h => hO (top_le_iff.mp fun x _ => by
    obtain ⟨a, s, hs, rfl⟩ := IsFractionRing.div_surjective B x
    rw [div_eq_mul_inv]
    refine mul_mem (hB a) (hinv s ?_)
    rw [h, Ideal.mem_bot]
    exact nonZeroDivisors.ne_zero hs)⟩
  refine ⟨v, ValuationSubring.eq_of_le_of_ne_top _ ?_ hO, hmem⟩
  rintro x ⟨a, s, hs, rfl⟩
  exact mul_mem (hB a) (hinv s hs)

/-- In a field finitely generated over `ℂ` of transcendence degree at most one, every
transcendental element lies in a Dedekind domain with that field of fractions which is contained
in every valuation subring that contains the constants and the element. -/
theorem exists_isDedekindDomain_le {K : Type u} [Field K] [Algebra ℂ K]
    [Algebra.EssFiniteType ℂ K] (hK : Algebra.trdeg ℂ K ≤ 1) {z : K} (htr : Transcendental ℂ z) :
    ∃ B : Subalgebra ℂ K, IsDedekindDomain B ∧ IsFractionRing B K ∧ z ∈ B ∧
      ∀ O : ValuationSubring K, (∀ c, algebraMap ℂ K c ∈ O) → z ∈ O → ∀ b ∈ B, b ∈ O := by
  have hind : AlgebraicIndependent ℂ (fun _ : Unit => z) :=
    algebraicIndependent_unique_type_iff.mpr htr
  have hbasis : IsTranscendenceBasis ℂ (fun _ : Unit => z) :=
    hind.isTranscendenceBasis_of_lift_trdeg_le_of_finite (by simpa using hK)
  have halg := hbasis.isAlgebraic
  let φ := aeval (R := ℂ) z
  let : Algebra ℂ[X] K := φ.toRingHom.toAlgebra
  have hφ : Function.Injective (algebraMap ℂ[X] K) := transcendental_iff_injective.mp htr
  have : FaithfulSMul ℂ[X] K := (faithfulSMul_iff_algebraMap_injective _ _).mpr hφ
  have : IsScalarTower ℂ ℂ[X] K := IsScalarTower.of_algebraMap_eq fun c => (φ.commutes c).symm
  have halgX : Algebra.IsAlgebraic ℂ[X] K := by
    have hr : Algebra.adjoin ℂ (Set.range fun _ : Unit => z) = φ.range := by
      rw [Set.range_const, Algebra.adjoin_singleton_eq_range_aeval]
    rw [hr] at halg
    exact ⟨fun x => IsAlgebraic.of_ringHom_of_comp_eq φ.rangeRestrict.toRingHom (RingHom.id K)
      (halg.isAlgebraic x) (φ.rangeRestrict_surjective) Function.injective_id (by ext <;> rfl)⟩
  let : Algebra (RatFunc ℂ) K := RatFunc.liftAlgebra ℂ K
  have : IsScalarTower ℂ[X] (RatFunc ℂ) K := RatFunc.isScalarTower_liftAlgebra _ _
  have : IsScalarTower ℂ (RatFunc ℂ) K := IsScalarTower.to₁₃₄ ℂ ℂ[X] (RatFunc ℂ) K
  have : Algebra.IsAlgebraic (RatFunc ℂ) K :=
    Algebra.IsAlgebraic.extendScalars (R := ℂ[X]) (IsFractionRing.injective ℂ[X] (RatFunc ℂ))
  have : Algebra.EssFiniteType (RatFunc ℂ) K := Algebra.EssFiniteType.of_comp ℂ _ _
  have : FiniteDimensional (RatFunc ℂ) K := Algebra.finite_of_essFiniteType_of_isAlgebraic
  let B := integralClosure ℂ[X] K
  have : IsDedekindDomain B := IsIntegralClosure.isDedekindDomain ℂ[X] (RatFunc ℂ) K B
  have : IsFractionRing B K := integralClosure.isFractionRing_of_finite_extension (RatFunc ℂ) K
  refine ⟨B.restrictScalars ℂ, inferInstanceAs (IsDedekindDomain B),
    inferInstanceAs (IsFractionRing B K),
    ⟨_, monic_X_sub_C (X : ℂ[X]), by simp [φ, RingHom.algebraMap_toAlgebra]⟩,
    fun O hC hzO b hb => ?_⟩
  have hX : ∀ p : ℂ[X], algebraMap ℂ[X] K p ∈ O := fun p => by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | monomial n c =>
      show φ (monomial n c) ∈ O
      rw [aeval_monomial]
      exact mul_mem (hC c) (pow_mem hzO n)
  let : Algebra ℂ[X] O := ((algebraMap ℂ[X] K).codRestrict O.toSubring hX).toAlgebra
  have : IsScalarTower ℂ[X] O K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hv : Valuation.Integers O.valuation O :=
    ⟨Subtype.coe_injective, O.valuation_le_one,
      fun x hx => ⟨⟨x, O.mem_of_valuation_le_one x hx⟩, rfl⟩⟩
  exact O.mem_of_valuation_le_one _ (hv.mem_of_integral (hb : IsIntegral ℂ[X] b).tower_top)

/-- An element that generates no units of a valuation subring containing the constants is
transcendental over them. -/
theorem transcendental_of_inv_notMem {K : Type u} [Field K] [Algebra ℂ K] {O : ValuationSubring K}
    (hC : ∀ c : ℂ, algebraMap ℂ K c ∈ O) {z : K} (hz : z⁻¹ ∉ O) : Transcendental ℂ z :=
  fun halg => by
    obtain ⟨c, rfl⟩ : z ∈ (algebraMap ℂ K).range :=
      minpoly.mem_range_of_degree_eq_one ℂ z
        (IsAlgClosed.degree_eq_one_of_irreducible ℂ (minpoly.irreducible halg.isIntegral))
    exact hz (map_inv₀ (algebraMap ℂ K) c ▸ hC c⁻¹)

/-- In a field finitely generated over `ℂ` of transcendence degree at most one, every valuation
subring other than the whole field that contains the constants is a discrete valuation ring. -/
theorem isDiscreteValuationRing_of_trdeg_le_one {K : Type u} [Field K] [Algebra ℂ K]
    [Algebra.EssFiniteType ℂ K] (hK : Algebra.trdeg ℂ K ≤ 1) (O : ValuationSubring K)
    (hC : ∀ c : ℂ, algebraMap ℂ K c ∈ O) (hO : O ≠ ⊤) : IsDiscreteValuationRing O := by
  obtain ⟨w, hw⟩ : ∃ w, w ∉ O := by
    by_contra! h
    exact hO (SetLike.ext fun x => ⟨fun _ => trivial, fun _ => h x⟩)
  have hwO : w⁻¹ ∈ O := (O.mem_or_inv_mem w).resolve_left hw
  obtain ⟨B, _, _, -, hB⟩ := exists_isDedekindDomain_le hK
    (transcendental_of_inv_notMem hC (z := w⁻¹) (by rwa [inv_inv]))
  obtain ⟨v, rfl, -⟩ := exists_valuationSubringAtPrime_eq O (fun b : B => hB O hC hwO b b.2) hO
  exact IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain B v.ne_bot _

/-- In such a field only finitely many valuation subrings containing the constants give a fixed
element positive valuation. -/
theorem finite_setOf_valuationSubring_inv_notMem {K : Type u} [Field K] [Algebra ℂ K]
    [Algebra.EssFiniteType ℂ K] (hK : Algebra.trdeg ℂ K ≤ 1) (z : K) :
    {O : ValuationSubring K | (∀ c : ℂ, algebraMap ℂ K c ∈ O) ∧ z⁻¹ ∉ O}.Finite := by
  rcases Set.eq_empty_or_nonempty
      {O : ValuationSubring K | (∀ c : ℂ, algebraMap ℂ K c ∈ O) ∧ z⁻¹ ∉ O} with h | ⟨O₀, hC₀, h₀⟩
  · rw [h]; exact Set.finite_empty
  obtain ⟨B, _, _, hzB, hB⟩ := exists_isDedekindDomain_le hK (transcendental_of_inv_notMem hC₀ h₀)
  have hz0 : (⟨z, hzB⟩ : B) ≠ 0 := fun h => h₀ (by
    rw [show z = 0 from congrArg Subtype.val h, inv_zero]; exact zero_mem _)
  refine (((Ideal.finite_factors (I := Ideal.span {(⟨z, hzB⟩ : B)})
    (by simpa using hz0)).image fun v => v.valuationSubringAtPrime K)).subset ?_
  rintro O ⟨hC, hz⟩
  have hzO : z ∈ O := (O.mem_or_inv_mem z).resolve_right hz
  obtain ⟨v, hv, hmem⟩ := exists_valuationSubringAtPrime_eq O (fun b : B => hB O hC hzO b b.2)
    fun h => hz (h ▸ trivial)
  refine ⟨v, Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr ((hmem _).mpr ?_)), hv⟩
  refine lt_of_le_of_ne (O.valuation_le_one ⟨z, hzO⟩) fun h1 => hz (O.mem_of_valuation_le_one _ ?_)
  rw [map_inv₀, show O.valuation z = 1 from h1, inv_one]

/-- The residue field of a prime with quotient of finite type over `ℂ` is finitely generated as a
field. -/
instance essFiniteType_residueField {R : Type u} [CommRing R] [Algebra ℂ R] (P : Ideal R)
    [P.IsPrime]
    [Algebra.FiniteType ℂ (R ⧸ P)] : Algebra.EssFiniteType ℂ P.ResidueField :=
  have := Algebra.EssFiniteType.of_isLocalization P.ResidueField (nonZeroDivisors (R ⧸ P))
  Algebra.EssFiniteType.comp ℂ (R ⧸ P) P.ResidueField

/-- The function field of a curve has transcendence degree at most one. -/
theorem trdeg_residueField_le_one {R : Type u} [CommRing R] [Algebra ℂ R] {P : Ideal R}
    [P.IsPrime] (h : IsCurve P) : Algebra.trdeg ℂ P.ResidueField ≤ 1 := by
  have := h.finiteType
  have : Algebra.IsAlgebraic (R ⧸ P) P.ResidueField :=
    IsLocalization.isAlgebraic _ (nonZeroDivisors _)
  rw [← trdeg_add_eq ℂ (R ⧸ P) (A := P.ResidueField), trdeg_eq_zero (R := R ⧸ P), add_zero]
  exact trdeg_le_one_of_ringKrullDim_le h.dim_eq_one.le

/-- The local ring of a point of the smooth model of a curve is a discrete valuation ring. -/
theorem IsSmoothModelPoint.isDiscreteValuationRing {R : Type u} [CommRing R] [Algebra ℂ R]
    {P : Ideal R} [P.IsPrime] {O : ValuationSubring P.ResidueField}
    (h : IsSmoothModelPoint P O) : IsDiscreteValuationRing O := by
  have := h.isCurve.finiteType
  exact isDiscreteValuationRing_of_trdeg_le_one (trdeg_residueField_le_one h.isCurve) O
    h.algebraMap_mem h.ne_top
/-- A curve has only finitely many ideal points. -/
theorem finite_setOf_isIdealPoint {R : Type u} [CommRing R] [Algebra ℂ R] (P : Ideal R)
    [P.IsPrime] : {O : ValuationSubring P.ResidueField | IsIdealPoint P O}.Finite := by
  rcases Set.eq_empty_or_nonempty {O : ValuationSubring P.ResidueField | IsIdealPoint P O} with
    h | ⟨O₀, h₀⟩
  · rw [h]; exact Set.finite_empty
  have := h₀.isCurve.finiteType
  obtain ⟨s, hs⟩ := (inferInstance : Algebra.FiniteType ℂ (R ⧸ P)).out
  refine Set.Finite.subset (s.finite_toSet.biUnion fun a _ =>
    finite_setOf_valuationSubring_inv_notMem (trdeg_residueField_le_one h₀.isCurve)
      (algebraMap (R ⧸ P) P.ResidueField a)⁻¹) fun O hO => ?_
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, inv_inv, exists_prop]
  by_contra! hall
  obtain ⟨f, hf⟩ := hO.exists_pole
  refine hf (show algebraMap (R ⧸ P) P.ResidueField (Ideal.Quotient.mk P f) ∈ O from ?_)
  have hf' : Ideal.Quotient.mk P f ∈ Algebra.adjoin ℂ (s : Set (R ⧸ P)) := hs ▸ trivial
  generalize Ideal.Quotient.mk P f = a at hf' ⊢
  induction hf' using Algebra.adjoin_induction with
  | mem x hx => exact hall x hx hO.algebraMap_mem
  | algebraMap c => rw [← IsScalarTower.algebraMap_apply]; exact hO.algebraMap_mem c
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

end Canon.CharacterVariety
