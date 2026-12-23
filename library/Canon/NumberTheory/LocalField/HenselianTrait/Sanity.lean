import Canon.NumberTheory.LocalField.HenselianTrait
import Canon.NumberTheory.LocalField.Inertia
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Polynomial.RationalRoot

namespace IsLocalRing

variable (R L : Type*) [CommRing R] [IsLocalRing R] [CommRing L] [Algebra R L]

/-- `𝔪_{R'}` is a radical ideal, so `R'/𝔪_{R'}` is reduced (it is the residue field `k̄` when `R`
is henselian); the extended ideal `𝔪_R R'` is not radical as soon as `R'` is ramified over `R`.
Catalogue: rt-def-galois-group-inertia-subgroup-local-field. -/
theorem integralClosureMaximalIdeal_isRadical : (integralClosureMaximalIdeal R L).IsRadical :=
  Ideal.radical_isRadical _

/-- For `R = K` a field and `L` a field, `𝔪_{R'} = ⊥`: the trivial valuation has residue field
`R'/𝔪_{R'} = R'` itself.
Catalogue: rt-def-galois-group-inertia-subgroup-local-field. -/
theorem integralClosureMaximalIdeal_of_field (K L : Type*) [Field K] [Field L] [Algebra K L] :
    integralClosureMaximalIdeal K L = ⊥ := by
  rw [integralClosureMaximalIdeal, maximalIdeal_eq_bot, Ideal.map_bot,
    Ideal.radical_bot_of_isReduced]

/-- `𝔪_{R'}` is stable under every group of `R`-linear ring automorphisms of `L` (in particular
under `Gal(L/K)`), so that `Gal(L/K)` acts on `k̄ = R'/𝔪_{R'}`.
Catalogue: rt-def-galois-group-inertia-subgroup-local-field. -/
theorem smul_mem_integralClosureMaximalIdeal {G : Type*} [Group G] [MulSemiringAction G L]
    [SMulCommClass G R L] (g : G) {x : integralClosure R L}
    (hx : x ∈ integralClosureMaximalIdeal R L) : g • x ∈ integralClosureMaximalIdeal R L := by
  obtain ⟨n, hn⟩ := hx
  refine ⟨n, ?_⟩
  have key : ((maximalIdeal R).map (algebraMap R (integralClosure R L))).map
      (MulSemiringAction.toAlgHom R (integralClosure R L) g : integralClosure R L →+*
        integralClosure R L) = (maximalIdeal R).map (algebraMap R (integralClosure R L)) := by
    rw [Ideal.map_map, AlgHom.comp_algebraMap]
  rw [← smul_pow', ← key]
  exact Ideal.mem_map_of_mem _ hn

/-- `𝔪_{R'}` lies over `𝔪_R`: the image of `𝔪_R` in `R'` lies in `𝔪_{R'}`. With
`integralClosureMaximalIdeal_of_field` this excludes both `𝔪_{R'} := ⊥` (which would make the
inertia group trivial for every `R`) and `𝔪_{R'} := ⊤`.
Catalogue: rt-def-galois-group-inertia-subgroup-local-field. -/
theorem algebraMap_mem_integralClosureMaximalIdeal {r : R} (hr : r ∈ maximalIdeal R) :
    algebraMap R (integralClosure R L) r ∈ integralClosureMaximalIdeal R L :=
  Ideal.le_radical (Ideal.mem_map_of_mem _ hr)

end IsLocalRing

namespace HenselianLocalRing

open IsLocalRing

variable (R K Ks : Type*) [CommRing R] [HenselianLocalRing R] [Field K] [Algebra R K] [Field Ks]
  [Algebra K Ks] [Algebra R Ks] [IsScalarTower R K Ks] [IsSepClosure K Ks]

/-- The inertia group is a normal subgroup of `G = Gal(Ks/K)` (the kernel of `G → Gal(k̄/k)`).
Catalogue: rt-def-galois-group-inertia-subgroup-local-field. -/
theorem inertiaGroup_normal : (inertiaGroup R K Ks).Normal where
  conj_mem σ hσ τ := by
    have hσ' : ∀ x, σ • x - x ∈ integralClosureMaximalIdeal R Ks := hσ
    show ∀ x, (τ * σ * τ⁻¹) • x - x ∈ integralClosureMaximalIdeal R Ks
    intro x
    have h := smul_mem_integralClosureMaximalIdeal R Ks τ (hσ' (τ⁻¹ • x))
    rwa [smul_sub, smul_inv_smul, ← mul_smul, ← mul_smul] at h

/-- Degenerate case `R = K` a field (the trivial valuation, every extension unramified with
residue field itself): the inertia group is trivial.
Catalogue: rt-def-galois-group-inertia-subgroup-local-field. -/
theorem inertiaGroup_eq_bot_of_field (K Ks : Type*) [Field K] [Field Ks] [Algebra K Ks]
    [IsSepClosure K Ks] : inertiaGroup K K Ks = ⊥ := by
  rw [eq_bot_iff]
  intro σ hσ
  have hσ' : ∀ x, σ • x - x ∈ integralClosureMaximalIdeal K Ks := hσ
  rw [Subgroup.mem_bot]
  ext y
  have h := hσ' ⟨y, Algebra.IsSeparable.isIntegral K y⟩
  rw [integralClosureMaximalIdeal_of_field, Ideal.mem_bot, sub_eq_zero] at h
  simpa [AlgEquiv.smul_def] using congrArg Subtype.val h

/-- `ℂ` is an algebraic closure of `ℝ` (helper instance: `ℂ` is a separable closure of `ℝ`). -/
instance isAlgClosure_real_complex : IsAlgClosure ℝ ℂ :=
  ⟨Complex.isAlgClosed, Algebra.IsAlgebraic.of_finite ℝ ℂ⟩

/-- Complex conjugation is not in the inertia group of the field `ℝ` (trivial valuation) in
`Gal(ℂ/ℝ)`: it moves `i`, and the residue field of the normalisation is `ℂ` itself.
Catalogue: rt-def-galois-group-inertia-subgroup-local-field. -/
theorem conjAe_notMem_inertiaGroup :
    (Complex.conjAe : Field.absoluteGaloisGroupOf ℝ ℂ) ∉ inertiaGroup ℝ ℝ ℂ := by
  intro h
  have h' : ∀ x, (Complex.conjAe : Field.absoluteGaloisGroupOf ℝ ℂ) • x - x ∈
      integralClosureMaximalIdeal ℝ ℂ := h
  have hI := h' ⟨Complex.I, Algebra.IsIntegral.isIntegral Complex.I⟩
  rw [integralClosureMaximalIdeal_of_field, Ideal.mem_bot, sub_eq_zero] at hI
  have := congrArg Subtype.val hI
  norm_num [AlgEquiv.smul_def, Complex.ext_iff] at this

end HenselianLocalRing

open IsLocalRing in
/-- A complete local ring is henselian (helper; Mathlib's `IsAdicComplete.henselianRing` gives
only `HenselianRing R (maximalIdeal R)`, from which `HenselianLocalRing.TFAE` recovers this). -/
theorem IsAdicComplete.henselianLocalRing (R : Type*) [CommRing R] [IsLocalRing R]
    [IsAdicComplete (maximalIdeal R) R] : HenselianLocalRing R := by
  refine ((HenselianLocalRing.TFAE R).out 1 0).mp ?_
  intro f hf a₀ h₁ h₂
  obtain ⟨b, rfl⟩ := residue_surjective a₀
  rw [← ResidueField.algebraMap_eq, Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval,
    ResidueField.algebraMap_eq] at h₁ h₂
  have hb : f.eval b ∈ maximalIdeal R := (residue_eq_zero_iff _).mp h₁
  have hu : IsUnit (Ideal.Quotient.mk (maximalIdeal R) (f.derivative.eval b)) :=
    isUnit_iff_ne_zero.mpr h₂
  obtain ⟨a, ha, hab⟩ := HenselianRing.is_henselian f hf b hb hu
  exact ⟨a, ha, by rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff]; exact hab⟩

/-- `ℤ_p` is a henselian local ring (helper instance: Mathlib does not infer it). -/
instance PadicInt.henselianLocalRing (p : ℕ) [Fact p.Prime] : HenselianLocalRing ℤ_[p] :=
  IsAdicComplete.henselianLocalRing ℤ_[p]

namespace PadicAlgCl

open IsLocalRing
open scoped Valued

variable (p : ℕ) [Fact p.Prime]

/-- An element of `ℚ̄_p` is integral over `ℤ_p` iff its spectral norm is at most `1`:
the minimal polynomial over `ℚ_p` has coefficients in `ℤ_p` iff its spectral value is `≤ 1`. -/
theorem isIntegral_padicInt_iff (x : PadicAlgCl p) : IsIntegral ℤ_[p] x ↔ ‖x‖ ≤ 1 := by
  have hx : IsIntegral ℚ_[p] x := Algebra.IsIntegral.isIntegral x
  rw [← spectralNorm_eq, spectralNorm, spectralValue_le_one_iff (minpoly.monic hx)]
  constructor
  · intro h n
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ_[p] h, Polynomial.coeff_map]
    exact PadicInt.norm_le_one _
  · intro h
    have hl : minpoly ℚ_[p] x ∈ Polynomial.lifts (algebraMap ℤ_[p] ℚ_[p]) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      exact fun n => ⟨⟨_, h n⟩, rfl⟩
    obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hl (minpoly.monic hx)
    refine ⟨q, hqm, ?_⟩
    rw [IsScalarTower.algebraMap_eq ℤ_[p] ℚ_[p] (PadicAlgCl p), ← Polynomial.eval₂_map, hq,
      ← Polynomial.aeval_def]
    exact minpoly.aeval ℚ_[p] x

/-- The norm on `ℚ̄_p` extends the norm of `ℤ_p`. -/
theorem norm_algebraMap_padicInt (r : ℤ_[p]) : ‖algebraMap ℤ_[p] (PadicAlgCl p) r‖ = ‖r‖ := by
  rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (PadicAlgCl p)]
  exact norm_extends p _

/-- For `R = ℤ_p`, `𝔪_{R'}` is the open unit ball of `R' = integralClosure ℤ_p ℚ̄_p`. -/
theorem mem_integralClosureMaximalIdeal_iff (x : integralClosure ℤ_[p] (PadicAlgCl p)) :
    x ∈ integralClosureMaximalIdeal ℤ_[p] (PadicAlgCl p) ↔ ‖(x : PadicAlgCl p)‖ < 1 := by
  have hle : ∀ y : integralClosure ℤ_[p] (PadicAlgCl p), ‖(y : PadicAlgCl p)‖ ≤ 1 :=
    fun y => (isIntegral_padicInt_iff p _).mp y.2
  let J : Ideal (integralClosure ℤ_[p] (PadicAlgCl p)) :=
    { carrier := {y | ‖(y : PadicAlgCl p)‖ < 1}
      add_mem' := fun {a b} ha hb => by
        show ‖(a : PadicAlgCl p) + b‖ < 1
        exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ha hb)
      zero_mem' := by
        show ‖((0 : integralClosure ℤ_[p] (PadicAlgCl p)) : PadicAlgCl p)‖ < 1
        simp
      smul_mem' := fun c y hy => by
        show ‖(c : PadicAlgCl p) * y‖ < 1
        rw [norm_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (hle c)) hy }
  constructor
  · rintro ⟨n, hn⟩
    have hmap : (maximalIdeal ℤ_[p]).map
        (algebraMap ℤ_[p] (integralClosure ℤ_[p] (PadicAlgCl p))) ≤ J := by
      rw [Ideal.map_le_iff_le_comap]
      intro r hr
      change ‖algebraMap ℤ_[p] (PadicAlgCl p) r‖ < 1
      rw [norm_algebraMap_padicInt]
      exact PadicInt.mem_nonunits.mp hr
    have h := hmap hn
    change ‖((x ^ n : integralClosure ℤ_[p] (PadicAlgCl p)) : PadicAlgCl p)‖ < 1 at h
    rw [SubmonoidClass.coe_pow, norm_pow] at h
    by_contra hx
    exact absurd h (not_lt.mpr (one_le_pow₀ (not_lt.mp hx)))
  · intro hx
    have hp0 : (0 : ℝ) < ‖(p : PadicAlgCl p)‖ := by
      rw [norm_pos_iff]; exact_mod_cast (Fact.out : p.Prime).ne_zero
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hp0 hx
    have hpne : (p : PadicAlgCl p) ≠ 0 := norm_pos_iff.mp hp0
    have hy : IsIntegral ℤ_[p] ((x : PadicAlgCl p) ^ n / p) := by
      rw [isIntegral_padicInt_iff, norm_div, norm_pow]
      exact (div_lt_one hp0).mpr hn |>.le
    refine ⟨n, ?_⟩
    have hxn : x ^ n = algebraMap ℤ_[p] (integralClosure ℤ_[p] (PadicAlgCl p)) p * ⟨_, hy⟩ := by
      apply Subtype.ext
      push_cast
      field_simp
    rw [hxn]
    refine Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ?_)
    rw [PadicInt.maximalIdeal_eq_span_p]
    exact Ideal.mem_span_singleton_self _

/-- `𝒪[ℚ̄_p]` is the closed unit ball. -/
theorem mem_integers_iff (x : PadicAlgCl p) : x ∈ 𝒪[PadicAlgCl p] ↔ ‖x‖ ≤ 1 := by
  change Valued.v x ≤ 1 ↔ _
  rw [valuation_def, ← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one]

/-- `𝓂[ℚ̄_p]` is the open unit ball. -/
theorem mem_maximalIdeal_integers_iff (y : 𝒪[PadicAlgCl p]) :
    y ∈ maximalIdeal 𝒪[PadicAlgCl p] ↔ ‖(y : PadicAlgCl p)‖ < 1 := by
  have hy : Valued.v (y : PadicAlgCl p) ≤ 1 := y.2
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    (Valuation.integer.integers _).isUnit_iff_valuation_eq_one]
  change Valued.v (y : PadicAlgCl p) ≠ 1 ↔ _
  rw [← hy.lt_iff_ne, valuation_def, ← NNReal.coe_lt_coe, coe_nnnorm, NNReal.coe_one]

end PadicAlgCl

open scoped Valued in
/-- For the henselian trait `ℤ_p`, the inertia group `I ⊂ Gal(ℚ̄_p/ℚ_p)` is Canon's
`PadicAlgCl.inertia p` (nt-def-inertia-group). The normalisation `integralClosure ℤ_p ℚ̄_p` is
the closed unit ball `𝒪[ℚ̄_p]`, and `𝔪_{R'} = rad(p R')` is the open unit ball `𝓂[ℚ̄_p]`.
Catalogue: rt-def-galois-group-inertia-subgroup-local-field. -/
theorem HenselianLocalRing.inertiaGroup_padicInt_eq_inertia (p : ℕ) [Fact p.Prime] :
    HenselianLocalRing.inertiaGroup ℤ_[p] ℚ_[p] (PadicAlgCl p) = PadicAlgCl.inertia p := by
  ext σ
  constructor
  · intro h x
    have hx : IsIntegral ℤ_[p] (x : PadicAlgCl p) :=
      (PadicAlgCl.isIntegral_padicInt_iff p _).mpr ((PadicAlgCl.mem_integers_iff p _).mp x.2)
    have h' := (PadicAlgCl.mem_integralClosureMaximalIdeal_iff p _).mp (h ⟨_, hx⟩)
    rw [Submodule.mem_toAddSubgroup, PadicAlgCl.mem_maximalIdeal_integers_iff]
    exact h'
  · intro h x
    have hx : (x : PadicAlgCl p) ∈ 𝒪[PadicAlgCl p] :=
      (PadicAlgCl.mem_integers_iff p _).mpr ((PadicAlgCl.isIntegral_padicInt_iff p _).mp x.2)
    have h' := (PadicAlgCl.mem_maximalIdeal_integers_iff p _).mp (h ⟨_, hx⟩)
    rw [Submodule.mem_toAddSubgroup, PadicAlgCl.mem_integralClosureMaximalIdeal_iff]
    exact h'

namespace IsDiscreteValuationRing.LocalReciprocityMap

open IsLocalRing

variable {R K Ks : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [IsAdicComplete (maximalIdeal R) R] [Finite (ResidueField R)] [Field K] [Algebra R K]
  [IsFractionRing R K] [Field Ks] [Algebra K Ks] [Algebra R Ks] [IsScalarTower R K Ks]
  [IsSepClosure K Ks] (ρ : LocalReciprocityMap R K Ks)

/-- Deligne's normalisation is the inverse of Serre's: a lift `σ` of `i_K(π⁻¹)`, `π` a
uniformiser, acts on `k̄` as the arithmetic Frobenius `x ↦ x^q`.
Catalogue: rt-def-local-reciprocity-map. -/
theorem arithmeticFrobenius_of_inv (π : R) (hπ : Irreducible π)
    (σ : Field.absoluteGaloisGroupOf K Ks)
    (hσ : (QuotientGroup.mk σ : TopologicalAbelianization (Field.absoluteGaloisGroupOf K Ks)) =
      ρ.toMonoidHom (Units.mk0 (algebraMap R K π)
        ((map_ne_zero_iff _ (IsFractionRing.injective R K)).2 hπ.ne_zero))⁻¹)
    (x : integralClosure R Ks) :
    σ • x - x ^ Nat.card (ResidueField R) ∈ integralClosureMaximalIdeal R Ks := by
  have h := ρ.geometricFrobenius π hπ σ⁻¹ (by rw [QuotientGroup.mk_inv, hσ, map_inv, inv_inv]) x
  simpa only [inv_inv] using h

/-- The image of a unit `u ∈ R^×` lies in the image of inertia: every lift of `i_K(u)` acts
trivially on `k̄` (uniformisers differ by units, and all go to geometric Frobenius elements).
Catalogue: rt-def-local-reciprocity-map. -/
theorem mem_inertiaGroup_of_unit [HenselianLocalRing R] (u : Rˣ)
    (σ : Field.absoluteGaloisGroupOf K Ks)
    (hσ : (QuotientGroup.mk σ : TopologicalAbelianization (Field.absoluteGaloisGroupOf K Ks)) =
      ρ.toMonoidHom (Units.map (algebraMap R K : R →* K) u)) :
    σ ∈ HenselianLocalRing.inertiaGroup R K Ks := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨τ, hτ⟩ := QuotientGroup.mk_surjective (ρ.toMonoidHom (Units.mk0 (algebraMap R K π)
    ((map_ne_zero_iff _ (IsFractionRing.injective R K)).2 hπ.ne_zero)))
  have huπ : Irreducible ((u : R) * π) := (irreducible_units_mul u).2 hπ
  have h1 := ρ.geometricFrobenius _ huπ (σ * τ) (by
    rw [QuotientGroup.mk_mul, hσ, hτ, ← map_mul]
    congr 1
    ext
    simp)
  have h2 := ρ.geometricFrobenius π hπ τ hτ
  have key : ∀ y, σ⁻¹ • y - y ∈ integralClosureMaximalIdeal R Ks := fun y => by
    have h := Ideal.sub_mem _ (h1 y) (h2 y)
    rw [sub_sub_sub_cancel_right] at h
    have h' := smul_mem_integralClosureMaximalIdeal R Ks τ h
    rwa [mul_inv_rev, smul_sub, smul_smul, mul_inv_cancel_left, smul_inv_smul] at h'
  have hinv : σ⁻¹ ∈ HenselianLocalRing.inertiaGroup R K Ks := key
  simpa only [inv_inv] using (HenselianLocalRing.inertiaGroup R K Ks).inv_mem hinv

include ρ in
/-- Non-instance: a local reciprocity map forces `G_K^ab` to be infinite (`i_K` is injective on
the infinite group `K^×`), so no finite Galois group, e.g. the degenerate `Ks = K`, carries one.
Catalogue: rt-def-local-reciprocity-map. -/
theorem infinite_topologicalAbelianization :
    Infinite (TopologicalAbelianization (Field.absoluteGaloisGroupOf K Ks)) := by
  have : Infinite R := by
    by_contra h
    rw [not_infinite_iff_finite] at h
    exact IsDiscreteValuationRing.not_a_field R
      ((isField_iff_maximalIdeal_eq).mp (Finite.isField_of_domain R))
  have : Infinite K := Infinite.of_injective _ (IsFractionRing.injective R K)
  have : Infinite Kˣ := by
    by_contra h
    rw [not_infinite_iff_finite] at h
    have hs : Function.Surjective (fun u : Option Kˣ => u.elim (0 : K) Units.val) := by
      intro x
      by_cases hx : x = 0
      · exact ⟨none, hx.symm⟩
      · exact ⟨some (Units.mk0 x hx), rfl⟩
    have := Finite.of_surjective _ hs
    exact not_finite K
  exact Infinite.of_injective _ ρ.injective

/-- Norm compatibility: for `L/K` finite abelian Galois inside `Ks`, `i_K(N_{L/K} L^×)` lies in
the image of `Gal(Ks/L)` in `G_K^ab`, so `i_K` followed by restriction to `L` kills the norms.
Catalogue: rt-def-local-reciprocity-map. -/
theorem exists_mem_fixingSubgroup_norm (L : IntermediateField K Ks) [FiniteDimensional K L]
    [IsGalois K L] (hL : ∀ a b : L ≃ₐ[K] L, a * b = b * a) (x : Lˣ) :
    ∃ σ ∈ L.fixingSubgroup,
      (QuotientGroup.mk σ : TopologicalAbelianization (Field.absoluteGaloisGroupOf K Ks)) =
        ρ.toMonoidHom (Units.map (Algebra.norm K : L →* K) x) := by
  obtain ⟨σ, hσ⟩ :=
    QuotientGroup.mk_surjective (ρ.toMonoidHom (Units.map (Algebra.norm K : L →* K) x))
  exact ⟨σ, fun y => ρ.normCompatible L hL x σ hσ y, hσ⟩

end IsDiscreteValuationRing.LocalReciprocityMap
