import Canon.NumberTheory.LocalField.Ramification
import Mathlib.Algebra.Ring.Action.End
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.FieldTheory.SeparableDegree
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.RingTheory.Ideal.Norm.RelNorm
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.PowerSeries.Inverse

open NumberField

namespace Ideal

section RamificationIdx

variable {S : Type*} [CommRing S] (q : Ideal S) (R : Type*) [CommRing R] [Algebra R S] [q.IsPrime]

/-- The prime-to-`p` part `e'` of a nonzero ramification index is prime to the residue
characteristic `p`.
Catalogue: nt-not-ramification-index-and-residue-degree. -/
theorem not_dvd_tameRamificationIdx (hp : (ringChar (q.under R).ResidueField).Prime)
    (he : q.ramificationIdx R ≠ 0) :
    ¬ ringChar (q.under R).ResidueField ∣ q.tameRamificationIdx R := by
  rw [tameRamificationIdx]
  exact Nat.not_dvd_ordCompl hp he

/-- `e = e' · p^{v_p(e)}`: the ramification index is the product of its prime-to-`p` part and its
`p`-part.
Catalogue: nt-not-ramification-index-and-residue-degree. -/
theorem tameRamificationIdx_mul_wildRamificationIdx :
    q.tameRamificationIdx R * q.wildRamificationIdx R = q.ramificationIdx R := by
  rw [tameRamificationIdx, wildRamificationIdx, mul_comm]
  exact Nat.ordProj_mul_ordCompl_eq_self _ _

/-- If the ramification index is prime to the residue characteristic (tame ramification), its
`p`-part is `1`.
Catalogue: nt-not-ramification-index-and-residue-degree. -/
theorem wildRamificationIdx_eq_one_of_not_dvd
    (h : ¬ ringChar (q.under R).ResidueField ∣ q.ramificationIdx R) :
    q.wildRamificationIdx R = 1 := by
  rw [wildRamificationIdx, Nat.factorization_eq_zero_of_not_dvd h, pow_zero]

end RamificationIdx

/-- The residue characteristic at a prime containing a prime number `p` is `p`. -/
theorem ringChar_residueField_of_natCast_mem {R : Type*} [CommRing R] (I : Ideal R) [I.IsPrime]
    (p : ℕ) (hp : p.Prime) (h : (p : R) ∈ I) : ringChar I.ResidueField = p := by
  have h0 : ((p : ℕ) : I.ResidueField) = 0 := by
    rw [← map_natCast (algebraMap R I.ResidueField), Ideal.algebraMap_residueField_eq_zero]
    exact h
  exact (hp.eq_one_or_self_of_dvd _ (ringChar.dvd h0)).resolve_left CharP.ringChar_ne_one

/-- In `ℚ(ζ_{p^{k+1}})` the prime `(ζ - 1)` over `p` has `e = p^k (p - 1)`, with
prime-to-`p` part `e' = p - 1` and `p`-part `p^k`.
Catalogue: nt-not-ramification-index-and-residue-degree. -/
theorem tame_wild_ramificationIdx_zeta_sub_one (p k : ℕ) [hp : Fact p.Prime] {K : Type*}
    [Field K] [NumberField K] [IsCyclotomicExtension {p ^ (k + 1)} ℚ K] {ζ : K}
    (hζ : IsPrimitiveRoot ζ (p ^ (k + 1))) :
    haveI := IsCyclotomicExtension.Rat.isPrime_span_zeta_sub_one p k hζ
    (span {hζ.toInteger - 1}).tameRamificationIdx ℤ = p - 1 ∧
      (span {hζ.toInteger - 1}).wildRamificationIdx ℤ = p ^ k := by
  have := IsCyclotomicExtension.Rat.isPrime_span_zeta_sub_one p k hζ
  have hchar : ringChar ((span {hζ.toInteger - 1}).under ℤ).ResidueField = p := by
    refine ringChar_residueField_of_natCast_mem _ p hp.out ?_
    rw [Ideal.under_def, Ideal.mem_comap, map_natCast]
    exact IsCyclotomicExtension.Rat.p_mem_span_zeta_sub_one p k hζ
  have h2 := hp.out.two_le
  have hfac : (p ^ k * (p - 1)).factorization p = k := by
    rw [Nat.factorization_mul (pow_ne_zero _ hp.out.ne_zero) (by omega), Finsupp.add_apply,
      hp.out.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)),
      add_zero]
  simp only [tameRamificationIdx, wildRamificationIdx,
    IsCyclotomicExtension.Rat.ramificationIdx_span_zeta_sub_one p k hζ, hchar, hfac]
  exact ⟨Nat.mul_div_cancel_left _ (pow_pos hp.out.pos _), trivial⟩

section RamificationGroup

variable {B : Type*} [CommRing B] (G : Type*) [Group G] [MulSemiringAction G B] (P : Ideal B)

/-- `G_0` is Mathlib's inertia subgroup `{σ | σ(x) ≡ x mod P}`.
Catalogue: nt-def-inertia-subgroup-and-wild-inertia-subgroup. -/
theorem ramificationGroup_zero : ramificationGroup G P 0 = inertia G P := by
  simp only [ramificationGroup, zero_add, Int.toNat_one, pow_one]

/-- `G_{-1} = G`.
Catalogue: nt-def-inertia-subgroup-and-wild-inertia-subgroup. -/
theorem ramificationGroup_neg_one : ramificationGroup G P (-1) = ⊤ := by
  ext σ
  simp only [ramificationGroup, Int.reduceNeg, neg_add_cancel, Int.toNat_zero, pow_zero,
    one_eq_top, Submodule.top_toAddSubgroup, AddSubgroup.mem_inertia, AddSubgroup.mem_top,
    implies_true, Subgroup.mem_top]

/-- The wild inertia group is contained in the inertia group: `G_1 ⊆ G_0`.
Catalogue: nt-def-inertia-subgroup-and-wild-inertia-subgroup. -/
theorem wildInertia_le_inertia : wildInertia G P ≤ inertia G P := by
  intro σ hσ x
  have hx : σ • x - x ∈ P ^ 2 := hσ x
  exact Ideal.pow_le_self two_ne_zero hx

end RamificationGroup

/-- `√-3 ∈ ℤ[√-3]`. -/
abbrev sqrtNegThree : ℤ√(-3) := ⟨0, 1⟩

/-- Conjugation `√-3 ↦ -√-3` lies in `G_0` at `(√-3)` (the ramified prime over `3`).
Catalogue: nt-def-inertia-subgroup-and-wild-inertia-subgroup. -/
theorem star_mem_ramificationGroup_zero :
    (starRingAut : RingAut (ℤ√(-3))) ∈
      ramificationGroup (RingAut (ℤ√(-3))) (span {sqrtNegThree}) 0 := by
  rw [ramificationGroup_zero]
  intro x
  change starRingAut • x - x ∈ span {sqrtNegThree}
  rw [Ideal.mem_span_singleton']
  refine ⟨⟨-2 * x.im, 0⟩, ?_⟩
  ext
  · simp only [Int.reduceNeg, neg_mul, Zsqrtd.re_mul, mul_zero, mul_one, add_zero,
      RingAut.smul_def, starRingAut_apply, Zsqrtd.re_sub, Zsqrtd.re_star, sub_self]
  · simp only [Int.reduceNeg, neg_mul, Zsqrtd.im_mul, mul_one, mul_zero, add_zero,
      RingAut.smul_def, starRingAut_apply, Zsqrtd.im_sub, Zsqrtd.im_star]
    ring

/-- Conjugation is NOT in `G_1` at `(√-3)`: `ℤ[√-3]` is tamely ramified at `3`.
Catalogue: nt-def-inertia-subgroup-and-wild-inertia-subgroup. -/
theorem star_not_mem_wildInertia :
    (starRingAut : RingAut (ℤ√(-3))) ∉ wildInertia (RingAut (ℤ√(-3))) (span {sqrtNegThree}) := by
  intro h
  have hx : starRingAut • sqrtNegThree - sqrtNegThree ∈ span {sqrtNegThree} ^ 2 := h sqrtNegThree
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hx
  obtain ⟨c, hc⟩ := hx
  have him := congrArg Zsqrtd.im hc
  simp only [Int.reduceNeg, RingAut.smul_def, starRingAut_apply, Zsqrtd.star_mk, Zsqrtd.im_sub,
    Int.reduceSub, sq, Zsqrtd.im_mul, Zsqrtd.re_mul, mul_zero, mul_one, zero_add, neg_mul,
    add_zero, zero_mul, neg_inj] at him
  omega

end Ideal

namespace Field

/-- `ℂ` is a separable closure of `ℝ`. -/
private instance isSepClosure_real_complex : IsSepClosure ℝ ℂ :=
  ⟨inferInstance, Algebra.IsAlgebraic.isSeparable_of_perfectField⟩

/-- At a place where `K` is already complete (`K_v = K`, `σ = id`) the decomposition subgroup is
all of `G_K`.
Catalogue: nt-def-decomposition-group-3. -/
theorem decompositionSubgroup_self (K Ks : Type*) [Field K] [Field Ks] [Algebra K Ks]
    [IsSepClosure K Ks] : decompositionSubgroup K (AlgHom.id K Ks) = ⊤ := by
  ext g
  simp only [Subgroup.mem_top, iff_true, mem_decompositionSubgroup]
  exact ⟨g, fun _ => rfl⟩

/-- At a complex place of `ℝ` (`K_v = ℂ`) the decomposition subgroup of `Gal(ℂ/ℝ)` is trivial:
complex conjugation is not in it.
Catalogue: nt-def-decomposition-group-3. -/
theorem decompositionSubgroup_complex : decompositionSubgroup ℂ (AlgHom.id ℝ ℂ) = ⊥ := by
  ext g
  simp only [Subgroup.mem_bot, mem_decompositionSubgroup, AlgHom.id_apply]
  constructor
  · rintro ⟨τ, h⟩
    ext x
    have hτ : τ x = x := by
      have hc := τ.commutes x
      simp only [Algebra.algebraMap_self, RingHom.id_apply] at hc
      exact hc
    rw [h, hτ, AlgEquiv.one_apply]
  · rintro rfl
    exact ⟨1, fun _ => rfl⟩

end Field

namespace IntermediateField

/-- With the trivial valuation (`𝒪_K = K`) every finite separable extension is unramified:
`K^ur` is the separable closure of `K` in `Ks`.
Catalogue: nt-def-maximal-unramified-extension. -/
theorem maxUnramified_self (K Ks : Type*) [Field K] [Field Ks] [Algebra K Ks] :
    maxUnramified K K Ks = separableClosure K Ks := by
  apply le_antisymm
  · refine iSup_le fun L => iSup_le fun hL => iSup_le fun hU => ?_
    have hint : integralClosure K L = ⊤ := integralClosure_eq_top_iff.mpr inferInstance
    have : Algebra.FormallyUnramified K L :=
      .of_equiv ((Subalgebra.equivOfEq _ _ hint).trans Subalgebra.topEquiv)
    exact (le_separableClosure_iff K Ks L).mpr (Algebra.FormallyUnramified.isSeparable K L)
  · intro x hx
    have hsep : IsSeparable K x := (mem_separableClosure_iff).mp hx
    have hfin : FiniteDimensional K K⟮x⟯ := adjoin.finiteDimensional hsep.isIntegral
    have : Algebra.IsSeparable K K⟮x⟯ :=
      (isSeparable_adjoin_simple_iff_isSeparable K Ks).mpr hsep
    have hint : integralClosure K K⟮x⟯ = ⊤ := integralClosure_eq_top_iff.mpr inferInstance
    have : Algebra.FormallyUnramified K K⟮x⟯ := Algebra.FormallyUnramified.of_isSeparable K K⟮x⟯
    have hU : Algebra.FormallyUnramified K (integralClosure K K⟮x⟯) :=
      .of_equiv (Subalgebra.topEquiv.symm.trans (Subalgebra.equivOfEq _ _ hint.symm))
    have hle : K⟮x⟯ ≤ maxUnramified K K Ks :=
      le_iSup_of_le K⟮x⟯ (le_iSup_of_le hfin (le_iSup_of_le hU le_rfl))
    exact hle (mem_adjoin_simple_self K x)

/-- Unramified implies tamely ramified: `K^ur ⊆ K^tame` (when the rings of integers of finite
subextensions are essentially of finite type over `𝒪_K`).
Catalogue: nt-def-maximal-unramified-extension. -/
theorem maxUnramified_le_maxTamelyRamified (A K Ks : Type*) [CommRing A] [Field K] [Field Ks]
    [Algebra A K] [Algebra K Ks] [Algebra A Ks] [IsScalarTower A K Ks]
    (hft : ∀ L : IntermediateField K Ks, FiniteDimensional K L →
      Algebra.EssFiniteType A (integralClosure A L)) :
    maxUnramified A K Ks ≤ maxTamelyRamified A K Ks := by
  refine iSup_le fun L => iSup_le fun hL => iSup_le fun hU => ?_
  refine le_iSup_of_le L (le_iSup_of_le hL (le_iSup_of_le ?_ le_rfl))
  intro Q _
  have := hft L hL
  have : Algebra.IsUnramifiedAt A Q := inferInstance
  refine ⟨?_, ?_⟩
  · rw [Ideal.wildRamificationIdx, Ideal.ramificationIdx_eq_one Q A]
    simp only [Nat.factorization_one, Finsupp.coe_zero, Pi.zero_apply, pow_zero]
  · let := Localization.AtPrime.algebraOfLiesOver (Q.under A) Q
    exact (inferInstance : Algebra.IsSeparable (Q.under A).ResidueField Q.ResidueField)

/-- With the trivial valuation every finite separable extension is tamely ramified:
`K^s ⊆ K^tame`.
Catalogue: nt-def-maximal-unramified-extension. -/
theorem separableClosure_le_maxTamelyRamified (K Ks : Type*) [Field K] [Field Ks]
    [Algebra K Ks] : separableClosure K Ks ≤ maxTamelyRamified K K Ks := by
  rw [← maxUnramified_self]
  refine maxUnramified_le_maxTamelyRamified K K Ks fun L hL => ?_
  have hint : integralClosure K L = ⊤ := integralClosure_eq_top_iff.mpr inferInstance
  have : Module.Finite K (integralClosure K L) := Module.Finite.equiv
    (Subalgebra.topEquiv.symm.trans (Subalgebra.equivOfEq _ _ hint.symm)).toLinearEquiv
  infer_instance

/-- With the trivial valuation (`𝒪_K = K`) a finite extension is tamely ramified exactly when it is
separable (the residue extension at the only maximal ideal `⊥` of `𝒪_L = L` is `L/K`): `K^tame`
is the separable closure of `K` in `Ks`, so it excludes every inseparable element.
Catalogue: nt-def-maximal-unramified-extension. -/
theorem maxTamelyRamified_self (K Ks : Type*) [Field K] [Field Ks] [Algebra K Ks] :
    maxTamelyRamified K K Ks = separableClosure K Ks := by
  refine le_antisymm ?_ (separableClosure_le_maxTamelyRamified K Ks)
  refine iSup_le fun L => iSup_le fun hL => iSup_le fun hT => ?_
  have hint : integralClosure K L = ⊤ := integralClosure_eq_top_iff.mpr inferInstance
  let e : integralClosure K L ≃ₐ[K] L :=
    (Subalgebra.equivOfEq _ _ hint).trans Subalgebra.topEquiv
  have hF : IsField (integralClosure K L) := e.toMulEquiv.isField (Field.toIsField L)
  have : (⊥ : Ideal (integralClosure K L)).IsMaximal := Ring.isField_iff_maximal_bot.mp hF
  obtain ⟨-, hsep⟩ := hT ⊥
  let Q : Ideal (integralClosure K L) := ⊥
  let := Localization.AtPrime.algebraOfLiesOver (Q.under K) Q
  have : Algebra.IsSeparable K (Q.under K).ResidueField := by
    have : (Q.under K).IsMaximal := by
      rw [(Q.under K).eq_bot_of_prime]
      exact Ideal.bot_isMaximal
    let f : K ≃ₐ[K] (Q.under K).ResidueField := AlgEquiv.ofBijective (Algebra.ofId K _)
      ⟨(algebraMap K _).injective, Ideal.algebraMap_residueField_surjective (Q.under K)⟩
    exact Algebra.IsSeparable.of_algHom K K f.symm.toAlgHom
  have : Algebra.IsSeparable K Q.ResidueField :=
    Algebra.IsSeparable.trans K (Q.under K).ResidueField Q.ResidueField
  have : Algebra.IsSeparable K L := Algebra.IsSeparable.of_algHom K Q.ResidueField
    ((IsScalarTower.toAlgHom K (integralClosure K L) Q.ResidueField).comp e.symm.toAlgHom)
  exact (le_separableClosure_iff K Ks L).mpr this

end IntermediateField

/-- For a number field `K`, `δ_{𝒪_K/ℤ}` is the ideal generated by Mathlib's discriminant `d_K`.
Catalogue: nt-def-discriminant. -/
theorem discriminantIdeal_ringOfIntegers (K : Type*) [Field K] [NumberField K] :
    discriminantIdeal ℤ (𝓞 K) = Ideal.span {NumberField.discr K} := by
  classical
  rw [discriminantIdeal, NumberField.discr_eq_discr]

/-- `δ = N(𝔇)` for `𝒪_K/ℤ`, `K` a number field: the discriminant ideal is the norm of the
different.
Catalogue: nt-def-discriminant. -/
theorem discriminantIdeal_eq_relNorm_differentIdeal (K : Type*) [Field K] [NumberField K] :
    discriminantIdeal ℤ (𝓞 K) = Ideal.relNorm ℤ (differentIdeal ℤ (𝓞 K)) := by
  rw [discriminantIdeal_ringOfIntegers, Ideal.relNorm_int,
    NumberField.absNorm_differentIdeal K (𝓞 K), Int.span_natAbs]

/-- A finite separable field extension has unit discriminant: `δ_{L/K} = (1)`.
Catalogue: nt-def-discriminant. -/
theorem discriminantIdeal_eq_top_of_isSeparable (K L : Type*) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] : discriminantIdeal K L = ⊤ := by
  classical
  rw [discriminantIdeal, Ideal.span_singleton_eq_top]
  exact Algebra.discr_isUnit_of_basis (b := Module.Free.chooseBasis K L)

namespace IsDiscreteValuationRing

/-- `e(ℤ_p) = 1`.
Catalogue: nt-def-absolute-ramification-index. -/
theorem absoluteRamificationIdx_padicInt (p : ℕ) [Fact p.Prime] :
    absoluteRamificationIdx ℤ_[p] = 1 := by
  have : CharP (IsLocalRing.ResidueField ℤ_[p]) p :=
    charP_of_injective_ringHom (f := (PadicInt.residueField (p := p)).symm.toRingHom)
      (PadicInt.residueField (p := p)).symm.injective p
  rw [absoluteRamificationIdx, ringChar.eq (IsLocalRing.ResidueField ℤ_[p]) p]
  exact addVal_uniformizer PadicInt.irreducible_p

/-- A discrete valuation ring of characteristic `p > 0` has `e = ∞`.
Catalogue: nt-def-absolute-ramification-index. -/
theorem absoluteRamificationIdx_eq_top_of_charP (A : Type*) [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] (p : ℕ) [hp : Fact p.Prime] [CharP A p] :
    absoluteRamificationIdx A = ⊤ := by
  have h0 : ((p : ℕ) : IsLocalRing.ResidueField A) = 0 := by
    rw [← map_natCast (IsLocalRing.residue A), CharP.cast_eq_zero, map_zero]
  have hc : ringChar (IsLocalRing.ResidueField A) = p :=
    (hp.out.eq_one_or_self_of_dvd _ (ringChar.dvd h0)).resolve_left CharP.ringChar_ne_one
  rw [absoluteRamificationIdx, hc, CharP.cast_eq_zero, addVal_zero]

/-- `ℤ_p` is absolutely unramified.
Catalogue: nt-def-absolutely-unramified. -/
theorem isAbsolutelyUnramified_padicInt (p : ℕ) [Fact p.Prime] :
    IsAbsolutelyUnramified ℤ_[p] :=
  absoluteRamificationIdx_padicInt p

/-- A discrete valuation ring of characteristic `p > 0` is not absolutely unramified.
Catalogue: nt-def-absolutely-unramified. -/
theorem not_isAbsolutelyUnramified_of_charP (A : Type*) [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] (p : ℕ) [Fact p.Prime] [CharP A p] :
    ¬ IsAbsolutelyUnramified A := by
  rw [IsAbsolutelyUnramified, absoluteRamificationIdx_eq_top_of_charP A p]
  exact ENat.top_ne_one

/-- `A` is absolutely unramified iff the residue characteristic `p` is a uniformiser.
Catalogue: nt-def-absolutely-unramified. -/
theorem isAbsolutelyUnramified_iff_irreducible (A : Type*) [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] :
    IsAbsolutelyUnramified A ↔ Irreducible ((ringChar (IsLocalRing.ResidueField A) : ℕ) : A) := by
  obtain ⟨ϖ, hϖ⟩ := exists_irreducible A
  rw [IsAbsolutelyUnramified, absoluteRamificationIdx, ← addVal_uniformizer hϖ,
    addVal_eq_iff_associated]
  exact ⟨fun h => h.symm.irreducible hϖ, fun h => associated_of_irreducible A h hϖ⟩

end IsDiscreteValuationRing

namespace Ideal

/-- At `ℚ(i) = ℚ(ζ₄)`, the prime `(ζ₄ - 1)` over `2`: `e = 2`, so `e' = 1` and the `2`-part
is `2` (a definition swapping the two parts gives `2` and `1`).
Catalogue: nt-not-ramification-index-and-residue-degree. -/
theorem tame_wild_ramificationIdx_cyclotomic_four (K : Type) [Field K] [NumberField K]
    [IsCyclotomicExtension {2 ^ (1 + 1)} ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ (2 ^ (1 + 1))) :
    haveI := IsCyclotomicExtension.Rat.isPrime_span_zeta_sub_one 2 1 hζ
    (span {hζ.toInteger - 1}).tameRamificationIdx ℤ = 1 ∧
      (span {hζ.toInteger - 1}).wildRamificationIdx ℤ = 2 :=
  tame_wild_ramificationIdx_zeta_sub_one 2 1 hζ

/-- Conjugation of `ℤ[√-3]` is not in `G_1` at `(√-3)`, with the prime written out: `3` is tamely
ramified.
Catalogue: nt-def-inertia-subgroup-and-wild-inertia-subgroup. -/
theorem star_not_mem_wildInertia_span_sqrt_neg_three :
    (starRingAut : RingAut (ℤ√(-3))) ∉
      wildInertia (RingAut (ℤ√(-3))) (span {(⟨0, 1⟩ : ℤ√(-3))}) :=
  star_not_mem_wildInertia

end Ideal

namespace Field

/-- Complex conjugation is not in the decomposition subgroup of `Gal(ℂ/ℝ)` at the complex place,
with the separable closure `ℂ/ℝ` written out.
Catalogue: nt-def-decomposition-group-3. -/
theorem decompositionSubgroup_complex_eq_bot :
    letI : IsSepClosure ℝ ℂ := ⟨inferInstance, Algebra.IsAlgebraic.isSeparable_of_perfectField⟩
    decompositionSubgroup ℂ (AlgHom.id ℝ ℂ) = ⊥ :=
  decompositionSubgroup_complex

end Field

namespace IntermediateField

/-- With the trivial valuation on `ℚ`, `i ∈ ℚ^tame` inside `ℂ`: `ℚ(i)/ℚ` is separable with residue
characteristic `0`.
Catalogue: nt-def-maximal-unramified-extension. -/
theorem I_mem_maxTamelyRamified_rat : Complex.I ∈ maxTamelyRamified ℚ ℚ ℂ := by
  refine separableClosure_le_maxTamelyRamified ℚ ℂ (mem_separableClosure_iff.mpr ?_)
  have hI : IsIntegral ℚ Complex.I := ⟨Polynomial.X ^ 2 + 1, by monicity!, by simp⟩
  exact (minpoly.irreducible hI).separable

end IntermediateField

/-- `ℤ × ℤ` is étale over `ℤ`: its discriminant ideal is `(1)` (the trace of the trace matrix, a
sum of squares of a basis' coordinates, is at least `2`).
Catalogue: nt-def-discriminant. -/
theorem discriminantIdeal_int_prod : discriminantIdeal ℤ (ℤ × ℤ) = ⊤ := by
  classical
  rw [discriminantIdeal, Ideal.span_singleton_eq_top]
  let b := Module.Free.chooseBasis ℤ (ℤ × ℤ)
  let e := (Module.Basis.finTwoProd ℤ).reindex (b.indexEquiv (Module.Basis.finTwoProd ℤ)).symm
  have h1 : Algebra.discr ℤ b = (e.toMatrix b).det ^ 2 * Algebra.discr ℤ e := by
    rw [← Algebra.discr_of_matrix_vecMul, e.toMatrix_map_vecMul]
  have h2 : IsUnit (e.toMatrix b).det := by
    rw [← LinearMap.toMatrix_id_eq_basis_toMatrix b e]
    exact LinearEquiv.isUnit_det (LinearEquiv.refl ℤ _) b e
  have h3 : Algebra.discr ℤ e = 1 := by
    rw [Module.Basis.coe_reindex, Algebra.discr_reindex, Algebra.discr_def]
    simp [Matrix.det_fin_two, Algebra.traceMatrix_apply, Algebra.traceForm_apply,
      Algebra.trace_prod_apply]
  rw [h1, h3, mul_one]
  exact h2.pow 2

namespace IsDiscreteValuationRing

/-- `ℚ⟦X⟧` (residue characteristic `0`, so `e = ∞`) is not absolutely unramified.
Catalogue: nt-def-absolutely-unramified. -/
theorem not_isAbsolutelyUnramified_powerSeries_rat :
    ¬ IsAbsolutelyUnramified (PowerSeries ℚ) := by
  have : CharZero (IsLocalRing.ResidueField (PowerSeries ℚ)) :=
    charZero_of_injective_ringHom
      ((IsLocalRing.residue (PowerSeries ℚ)).comp (algebraMap ℚ (PowerSeries ℚ))).injective
  rw [IsAbsolutelyUnramified, absoluteRamificationIdx, ringChar.eq_zero, Nat.cast_zero,
    addVal_zero]
  exact ENat.top_ne_one

end IsDiscreteValuationRing

namespace LocalFieldRamificationFallback

open Ideal

/-- Test for the fallback row of `Ideal.ramificationGroup`: at `i = 1` (guard `0 ≤ i + 1`
holds) the ramification group of `ℤ[√-3]` at `(√-3)` is not the fallback value `⊤`, since
conjugation is not in it. -/
theorem ramificationGroup_one_sqrtNegThree_ne_top :
    ramificationGroup (RingAut (ℤ√(-3))) (span {sqrtNegThree}) 1 ≠ ⊤ := by
  intro h
  apply star_not_mem_wildInertia
  change _ ∈ ramificationGroup (RingAut (ℤ√(-3))) (span {sqrtNegThree}) 1
  rw [h]
  exact Subgroup.mem_top _

end LocalFieldRamificationFallback
