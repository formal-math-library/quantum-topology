import Canon.NumberTheory.ClassFieldTheory.FunctionField
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Localization.AsSubring
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.Topology.Algebra.Valued.ValuativeRel

noncomputable section

open FunctionField Polynomial

open scoped Valued

namespace NT.Witnesses.NumberTheory.ClassFieldTheory.FunctionField

section Valuation

variable {L : Type*} [Field L]

/-- An element integral over a ring whose image lies in a valuation subring `W` lies in `W`. -/
theorem mem_of_isIntegral (W : ValuationSubring L) {R : Type*} [CommRing R] [Algebra R L]
    (hR : ∀ r : R, algebraMap R L r ∈ W) {x : L} (hx : IsIntegral R x) : x ∈ W := by
  let _ : Algebra R W := ((algebraMap R L).codRestrict W hR).toAlgebra
  have : IsScalarTower R W L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp (hx.tower_top (A := W))
  exact hy ▸ y.2

/-- A proper valuation subring of `L` does not contain the image of a ring over which `L` is
integral. -/
theorem not_forall_mem_of_ne_top (W : ValuationSubring L) (hW : W ≠ ⊤) {R : Type*} [CommRing R]
    [Algebra R L] [Algebra.IsIntegral R L] : ¬ ∀ r : R, algebraMap R L r ∈ W := fun hR =>
  hW (eq_top_iff.2 fun x _ => mem_of_isIntegral W hR (Algebra.IsIntegral.isIntegral x))

/-- Cofinality: if `L` is integral over `E`, every value `w(y)`, `y ≠ 0`, is bounded below by the
value of a nonzero element of `E`. -/
theorem exists_valuation_le (W : ValuationSubring L) {E : Type*} [Field E] [Algebra E L]
    [Algebra.IsIntegral E L] {y : L} (hy : y ≠ 0) :
    ∃ c : E, c ≠ 0 ∧ W.valuation (algebraMap E L c) ≤ W.valuation y := by
  by_cases h1 : 1 ≤ W.valuation y
  · exact ⟨1, one_ne_zero, by simpa using h1⟩
  replace h1 := not_le.mp h1
  by_contra! H
  have hlt : ∀ d : E, W.valuation (algebraMap E L d * y) < 1 := by
    intro d
    by_cases hd : d = 0
    · simp [hd]
    have hd' : W.valuation (algebraMap E L d) ≠ 0 := by simp [hd]
    have := H d⁻¹ (inv_ne_zero hd)
    rw [map_inv₀, map_inv₀] at this
    rw [map_mul, mul_comm]
    calc W.valuation y * W.valuation (algebraMap E L d)
        < (W.valuation (algebraMap E L d))⁻¹ * W.valuation (algebraMap E L d) :=
          mul_lt_mul_of_pos_right this (zero_lt_iff.2 hd')
      _ = 1 := inv_mul_cancel₀ hd'
  have hz : IsIntegral E y⁻¹ := Algebra.IsIntegral.isIntegral _
  let _ : Invertible y⁻¹ := invertibleOfNonzero (inv_ne_zero hy)
  have hp : eval₂ (algebraMap E L) y (minpoly E y⁻¹).reverse = 0 := by
    have := (eval₂_reverse_eq_zero_iff (algebraMap E L) y⁻¹ (minpoly E y⁻¹)).2
      (minpoly.aeval E y⁻¹)
    simpa using this
  have h0 : (minpoly E y⁻¹).reverse.coeff 0 = 1 := by
    rw [coeff_zero_reverse, (minpoly.monic hz).leadingCoeff]
  rw [← X_mul_divX_add (minpoly E y⁻¹).reverse, h0, eval₂_add, eval₂_mul, eval₂_X, eval₂_C,
    map_one] at hp
  have hsum : W.valuation (y * eval₂ (algebraMap E L) y (minpoly E y⁻¹).reverse.divX) < 1 := by
    rw [eval₂_eq_sum_range, Finset.mul_sum]
    refine Valuation.map_sum_lt _ one_ne_zero fun i _ => ?_
    rw [show y * (algebraMap E L ((minpoly E y⁻¹).reverse.divX.coeff i) * y ^ i) =
      (algebraMap E L ((minpoly E y⁻¹).reverse.divX.coeff i) * y) * y ^ i by ring, map_mul,
      map_pow]
    exact mul_lt_one_of_lt_of_le (hlt _) (pow_le_one₀ zero_le h1.le)
  rw [eq_neg_of_add_eq_zero_left hp, Valuation.map_neg, map_one] at hsum
  exact lt_irrefl _ hsum

variable {F : Type*} [Field F]

/-- The valuation of `w ∩ F` is equivalent to the restriction of the valuation of `w`. -/
theorem comap_valuation_lt_iff (f : F →+* L) (W : ValuationSubring L) (a b : F) :
    (W.comap f).valuation a < (W.comap f).valuation b ↔
      W.valuation (f a) < W.valuation (f b) := by
  have h : (W.comap f).valuation.IsEquiv (W.valuation.comap f) :=
    Valuation.isEquiv_iff_val_le_one.2 fun {x} => by
      rw [ValuationSubring.valuation_le_one_iff, Valuation.comap_apply,
        ValuationSubring.valuation_le_one_iff, ValuationSubring.mem_comap]
  exact h.lt_iff_lt

/-- `x` is a nonunit of `w ∩ F` iff its image is a nonunit of `w`. -/
theorem mem_comap_nonunits_iff (f : F →+* L) (W : ValuationSubring L) (x : F) :
    x ∈ (W.comap f).nonunits ↔ f x ∈ W.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff]
  simpa using comap_valuation_lt_iff f W x 1

/-- In `WithVal v`, the canonical valuation compares as `v`. -/
theorem withVal_valuation_lt_iff {R Γ : Type*} [Field R] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation R Γ) (a b : WithVal v) :
    ValuativeRel.valuation (WithVal v) a < ValuativeRel.valuation (WithVal v) b ↔
      v a.ofVal < v b.ofVal := by
  rw [← (ValuativeRel.valuation (WithVal v)).vlt_iff_lt, (WithVal.valuation v).vlt_iff_lt]
  rfl

/-- `F → L` is uniformly continuous for the valuations of `w ∩ F` and `w`, when `L` is integral
over a subfield `E` of `F`. -/
theorem uniformContinuous_map (f : F →+* L) (W : ValuationSubring L) {E : Type*} [Field E]
    [Algebra E F] [Algebra E L] (hf : ∀ c, f (algebraMap E F c) = algebraMap E L c)
    [Algebra.IsIntegral E L] :
    UniformContinuous (WithVal.map (W.comap f).valuation W.valuation f) := by
  refine uniformContinuous_of_continuousAt_zero _ ?_
  rw [ContinuousAt, map_zero, (IsValuativeTopology.hasBasis_nhds_zero' _).tendsto_iff
    (IsValuativeTopology.hasBasis_nhds_zero' _)]
  intro γ hγ
  obtain ⟨y, rfl⟩ := ValuativeRel.valuation_surjective γ
  have hy : y.ofVal ≠ 0 := by
    intro h
    apply hγ
    rw [show y = 0 by simpa using h, map_zero]
  obtain ⟨c, hc0, hc⟩ := exists_valuation_le W (E := E) hy
  refine ⟨ValuativeRel.valuation _ (WithVal.toVal (W.comap f).valuation (algebraMap E F c)),
    ?_, fun x hx => ?_⟩
  · rw [Ne, ValuativeRel.valuation_eq_zero_iff, ValuativeRel.vle_zero_iff]
    simpa using hc0
  · simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [withVal_valuation_lt_iff] at hx ⊢
    rw [comap_valuation_lt_iff] at hx
    rw [hf] at hx
    exact lt_of_lt_of_le hx hc

/-- The completion of `F → L` maps the integers of `F_{w ∩ F}` into those of `L_w`. -/
theorem map_mem_integers (f : F →+* L) (W : ValuationSubring L)
    (hu : UniformContinuous (WithVal.map (W.comap f).valuation W.valuation f))
    (x : (W.comap f).valuation.Completion) (hx : x ∈ 𝒪[(W.comap f).valuation.Completion]) :
    UniformSpace.Completion.map (WithVal.map (W.comap f).valuation W.valuation f) x ∈
      𝒪[W.valuation.Completion] := by
  have hopen := Valued.isOpen_integer (W.comap f).valuation.Completion
  have hclosed := (Valued.isClosed_integer W.valuation.Completion).preimage
    (UniformSpace.Completion.continuous_map (f := WithVal.map (W.comap f).valuation W.valuation f))
  refine (closure_minimal ?_ hclosed) ((UniformSpace.Completion.denseRange_coe
    (α := WithVal (W.comap f).valuation)).open_subset_closure_inter hopen hx)
  rintro _ ⟨hmem, ⟨a, rfl⟩⟩
  simp only [Set.mem_preimage, SetLike.mem_coe, Valuation.mem_integer_iff] at hmem ⊢
  rw [UniformSpace.Completion.map_coe hu, Valued.valuedCompletion_apply] at *
  change W.valuation (f a.ofVal) ≤ 1
  change (W.comap f).valuation a.ofVal ≤ 1 at hmem
  rw [ValuationSubring.valuation_le_one_iff] at hmem ⊢
  exact hmem

end Valuation

section Finite

variable (A E L : Type*) [CommRing A] [IsDedekindDomain A] [Field E] [Field L]
  [Algebra A E] [IsFractionRing A E] [Algebra E L] [Algebra A L]
  [FiniteDimensional E L] [Algebra.IsSeparable E L]

include E in
/-- Only finitely many proper valuation subrings of `L` contain the image of the Dedekind domain
`A` and have a prescribed set `P` of nonunits on it: each is the localisation of the integral
closure `B` of `A` in `L` at a nonzero prime of `B` containing a fixed nonzero element. -/
theorem finite_valuationSubring
    (hAEL : ∀ a : A, algebraMap A L a = algebraMap E L (algebraMap A E a)) (P : A → Prop) :
    {W : ValuationSubring L | W ≠ ⊤ ∧ (∀ a : A, algebraMap A L a ∈ W) ∧
      ∀ a : A, (algebraMap A L a ∈ W.nonunits ↔ P a)}.Finite := by
  classical
  have : IsScalarTower A E L := IsScalarTower.of_algebraMap_eq hAEL
  set S := {W : ValuationSubring L | W ≠ ⊤ ∧ (∀ a : A, algebraMap A L a ∈ W) ∧
      ∀ a : A, (algebraMap A L a ∈ W.nonunits ↔ P a)} with hS
  rcases S.eq_empty_or_nonempty with h | ⟨W₀, hW₀⟩
  · rw [h]; exact Set.finite_empty
  have hinj : Function.Injective (algebraMap A L) := by
    rw [IsScalarTower.algebraMap_eq A E L]
    exact (algebraMap E L).injective.comp (IsFractionRing.injective A E)
  obtain ⟨a₀, ha₀, hPa₀⟩ : ∃ a₀ : A, a₀ ≠ 0 ∧ P a₀ := by
    by_contra! H
    refine not_forall_mem_of_ne_top W₀ hW₀.1 (R := E) fun e => ?_
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := A) e
    have hbu : algebraMap A L b ∉ W₀.nonunits := fun h =>
      H b (nonZeroDivisors.ne_zero hb) ((hW₀.2.2 b).1 h)
    rw [map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
      div_eq_mul_inv]
    refine mul_mem (hW₀.2.1 a) ?_
    by_contra hinv
    exact hbu (W₀.mem_nonunits_iff_or.2 (Or.inr hinv))
  let B := integralClosure A L
  have : IsDedekindDomain B := integralClosure.isDedekindDomain A E L
  have : IsFractionRing B L := integralClosure.isFractionRing_of_finite_extension E L
  have hBW : ∀ W ∈ S, ∀ b : B, (b : L) ∈ W := fun W hW b => mem_of_isIntegral W hW.2.1 b.2
  let ψ : ∀ W ∈ S, B →+* W := fun W hW => (algebraMap B L).codRestrict W (hBW W hW)
  let PW : ∀ W ∈ S, Ideal B := fun W hW => (IsLocalRing.maximalIdeal W).comap (ψ W hW)
  have hPW : ∀ W (hW : W ∈ S) (b : B), b ∈ PW W hW ↔ (b : L) ∈ W.nonunits := fun W hW b =>
    (W.coe_mem_nonunits_iff (a := ψ W hW b)).symm
  have ha₀B0 : algebraMap A B a₀ ≠ 0 := fun h => ha₀ (hinj (by
    rw [IsScalarTower.algebraMap_apply A B L, h, map_zero, map_zero]))
  have ha₀B : ∀ W (hW : W ∈ S), algebraMap A B a₀ ∈ PW W hW := fun W hW =>
    (hPW W hW _).2 (by
      change algebraMap B L (algebraMap A B a₀) ∈ _
      rw [← IsScalarTower.algebraMap_apply A B L]
      exact (hW.2.2 a₀).2 hPa₀)
  have hPne : ∀ W (hW : W ∈ S), PW W hW ≠ ⊥ := fun W hW h => ha₀B0 (by
    have := ha₀B W hW; rwa [h, Ideal.mem_bot] at this)
  have key : ∀ W₁ (h₁ : W₁ ∈ S) W₂ (h₂ : W₂ ∈ S), PW W₁ h₁ = PW W₂ h₂ → W₁ ≤ W₂ := by
    intro W₁ h₁ W₂ h₂ hP
    set Q := PW W₁ h₁ with hQ
    let R := Localization.subalgebra.ofField L Q.primeCompl Q.primeCompl_le_nonZeroDivisors
    have hR : ∀ x, x ∈ R ↔ ∃ (b s : B) (_ : s ∈ Q.primeCompl),
        x = algebraMap B L b * (algebraMap B L s)⁻¹ := fun x => Iff.rfl
    have hsub : ∀ W (hW : W ∈ S), PW W hW = Q → ∀ x ∈ R,
        x ∈ W ∧ (x⁻¹ ∉ R → x ∈ W.nonunits) := by
      intro W hW hWQ x hx
      obtain ⟨b, s, hs, rfl⟩ := (hR x).1 hx
      have hsW : (algebraMap B L s)⁻¹ ∈ W := by
        have : (s : L) ∉ W.nonunits := fun h => hs (hWQ ▸ (hPW W hW s).2 h)
        by_contra hinv
        exact this (W.mem_nonunits_iff_or.2 (Or.inr hinv))
      refine ⟨mul_mem (hBW W hW b) hsW, fun hinv => ?_⟩
      have hbQ : b ∈ Q := by
        by_contra hb
        exact hinv ((hR _).2 ⟨s, b, hb, by rw [mul_inv, inv_inv, mul_comm]⟩)
      rw [← hWQ] at hbQ
      have hb := (hPW W hW b).1 hbQ
      rw [ValuationSubring.mem_nonunits_iff] at hb ⊢
      rw [map_mul]
      exact mul_lt_one_of_lt_of_le hb ((W.valuation_le_one_iff _).2 hsW)
    have : IsDiscreteValuationRing R :=
      IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain B (hPne W₁ h₁) R
    have : FaithfulSMul R L :=
      (faithfulSMul_iff_algebraMap_injective R L).2 Subtype.val_injective
    have : IsFractionRing R L := IsFractionRing.of_field R L fun z => by
      obtain ⟨b, s, -, rfl⟩ := IsFractionRing.div_surjective (A := B) z
      exact ⟨⟨_, R.algebraMap_mem b⟩, ⟨_, R.algebraMap_mem s⟩, rfl⟩
    intro x hx
    rcases ValuationRing.isInteger_or_isInteger R x with ⟨r, hr⟩ | ⟨r, hr⟩
    · rw [← hr]
      exact (hsub W₂ h₂ hP.symm _ r.2).1
    · by_cases hxR : x ∈ R
      · exact (hsub W₂ h₂ hP.symm x hxR).1
      exfalso
      have hx' : x⁻¹ ∈ R := by rw [← hr]; exact r.2
      have hn := (hsub W₁ h₁ rfl x⁻¹ hx').2 (by rwa [inv_inv])
      rcases eq_or_ne x 0 with rfl | hx0
      · exact hxR (zero_mem R)
      rw [ValuationSubring.mem_nonunits_iff] at hn
      have := mul_lt_one_of_lt_of_le hn ((W₁.valuation_le_one_iff x).2 hx)
      rw [← map_mul, inv_mul_cancel₀ hx0, map_one] at this
      exact lt_irrefl _ this
  let T := {v : IsDedekindDomain.HeightOneSpectrum B |
    v.asIdeal ∣ Ideal.span {algebraMap A B a₀}}
  have hT : T.Finite := Ideal.finite_factors (by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact ha₀B0)
  have : Finite T := hT.to_subtype
  let Φ : S → T := fun W => ⟨⟨PW W.1 W.2, inferInstance, hPne W.1 W.2⟩, by
    change PW W.1 W.2 ∣ _
    rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
    exact ha₀B W.1 W.2⟩
  have hΦ : Function.Injective Φ := fun W₁ W₂ h => by
    have hP : PW W₁.1 W₁.2 = PW W₂.1 W₂.2 :=
      congrArg (fun v : T => v.1.asIdeal) h
    exact Subtype.ext (le_antisymm (key _ W₁.2 _ W₂.2 hP) (key _ W₂.2 _ W₁.2 hP.symm))
  exact Set.finite_coe_iff.1 (Finite.of_injective Φ hΦ)

end Finite

section RatFunc

variable (Fq : Type*) [Field Fq]

/-- The algebra structure `𝔽[X] → 𝔽(t)`, `X ↦ s`. -/
abbrev evalAlgebra (s : RatFunc Fq) : Algebra Fq[X] (RatFunc Fq) := (aeval s).toRingHom.toAlgebra

theorem aeval_X_eq (p : Fq[X]) :
    aeval (RatFunc.X : RatFunc Fq) p = algebraMap Fq[X] (RatFunc Fq) p := by
  rw [← RatFunc.algebraMap_X, aeval_algebraMap_apply, aeval_X_left_apply]

/-- `p(t) = t^{deg p} · p^{rev}(t⁻¹)`. -/
theorem aeval_inv_X_reverse (p : Fq[X]) :
    aeval (RatFunc.X⁻¹ : RatFunc Fq) p.reverse * RatFunc.X ^ p.natDegree =
      algebraMap Fq[X] (RatFunc Fq) p := by
  let _ : Invertible (RatFunc.X : RatFunc Fq) := invertibleOfNonzero RatFunc.X_ne_zero
  have := eval₂_reverse_mul_pow (algebraMap Fq (RatFunc Fq)) (RatFunc.X : RatFunc Fq) p
  rw [← aeval_X_eq, aeval_def, aeval_def]
  simpa using this

/-- `p(t⁻¹) = t^{-deg p} · p^{rev}(t)`. -/
theorem aeval_inv_X (p : Fq[X]) :
    aeval (RatFunc.X⁻¹ : RatFunc Fq) p =
      algebraMap Fq[X] (RatFunc Fq) p.reverse * RatFunc.X⁻¹ ^ p.natDegree := by
  let _ : Invertible (RatFunc.X⁻¹ : RatFunc Fq) :=
    invertibleOfNonzero (inv_ne_zero RatFunc.X_ne_zero)
  have := eval₂_reverse_mul_pow (algebraMap Fq (RatFunc Fq)) (RatFunc.X⁻¹ : RatFunc Fq) p
  rw [← aeval_X_eq, aeval_def, aeval_def]
  simpa using this.symm

theorem isFractionRing_eval {s : RatFunc Fq} (hs : s = RatFunc.X ∨ s = RatFunc.X⁻¹) :
    letI := evalAlgebra Fq s
    IsFractionRing Fq[X] (RatFunc Fq) := by
  have hstd := IsFractionRing.injective Fq[X] (RatFunc Fq)
  have hinj : Function.Injective (aeval s : Fq[X] →ₐ[Fq] RatFunc Fq) := by
    rcases hs with rfl | rfl
    · intro p q h
      simp only [aeval_X_eq] at h
      exact hstd h
    · refine (injective_iff_map_eq_zero
        (aeval (R := Fq) (RatFunc.X⁻¹ : RatFunc Fq)).toRingHom).2 fun p hp => ?_
      change aeval (R := Fq) (RatFunc.X⁻¹ : RatFunc Fq) p = 0 at hp
      rw [aeval_inv_X, mul_eq_zero] at hp
      rcases hp with hp | hp
      · exact reverse_eq_zero.1 (hstd (hp.trans (map_zero _).symm))
      · exact absurd (pow_eq_zero_iff'.1 hp).1 (inv_ne_zero RatFunc.X_ne_zero)
  have hsurj : ∀ z : RatFunc Fq, ∃ c d : Fq[X], aeval s d ≠ 0 ∧ z = aeval s c / aeval s d := by
    intro z
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := Fq[X]) z
    have hb' : algebraMap Fq[X] (RatFunc Fq) b ≠ 0 := fun h =>
      nonZeroDivisors.ne_zero hb (hstd (h.trans (map_zero _).symm))
    rcases hs with rfl | rfl
    · exact ⟨a, b, by rwa [aeval_X_eq], by rw [aeval_X_eq, aeval_X_eq]⟩
    · have hX : (RatFunc.X : RatFunc Fq) ≠ 0 := RatFunc.X_ne_zero
      have hb0 : aeval (RatFunc.X⁻¹ : RatFunc Fq) b.reverse ≠ 0 := by
        intro h0
        have := aeval_inv_X_reverse Fq b
        rw [h0, zero_mul] at this
        exact hb' this.symm
      refine ⟨a.reverse * X ^ b.natDegree, b.reverse * X ^ a.natDegree, ?_, ?_⟩
      · rw [map_mul, map_pow, aeval_X]
        exact mul_ne_zero hb0 (pow_ne_zero _ (inv_ne_zero hX))
      rw [← aeval_inv_X_reverse Fq a, ← aeval_inv_X_reverse Fq b, map_mul, map_mul, map_pow,
        map_pow, aeval_X, inv_pow, inv_pow]
      field_simp
  let _ := evalAlgebra Fq s
  refine (isLocalization_iff _ _).2 ⟨fun y => IsUnit.mk0 _ fun h =>
    nonZeroDivisors.ne_zero y.2 (hinj (h.trans (map_zero _).symm)), fun z => ?_,
    fun {x y} h => ⟨1, by rw [hinj h]⟩⟩
  obtain ⟨c, d, hd, rfl⟩ := hsurj z
  have hd0 : d ≠ 0 := by rintro rfl; exact hd (map_zero _)
  exact ⟨(c, ⟨d, mem_nonZeroDivisors_of_ne_zero hd0⟩), div_mul_cancel₀ _ hd⟩

end RatFunc

section System

universe u

variable {Fq Ks : Type u} [Field Fq] [Field Ks] [Algebra (RatFunc Fq) Ks] [Algebra Fq Ks]
  [IsScalarTower Fq (RatFunc Fq) Ks] [Algebra.IsSeparable (RatFunc Fq) Ks]
  {F L : FiniteSubext (RatFunc Fq) Ks}

/-- The inclusion `F → L`. -/
abbrev incl (h : F ≤ L) : F.1 →+* L.1 := (IntermediateField.inclusion h).toRingHom

omit [Algebra Fq Ks] [IsScalarTower Fq (RatFunc Fq) Ks] [Algebra.IsSeparable (RatFunc Fq) Ks] in
theorem incl_algebraMap (h : F ≤ L) (c : RatFunc Fq) :
    incl h (algebraMap (RatFunc Fq) F.1 c) = algebraMap (RatFunc Fq) L.1 c :=
  (IntermediateField.inclusion h).commutes c

omit [Algebra.IsSeparable (RatFunc Fq) Ks] in
theorem incl_algebraMap_const (h : F ≤ L) (c : Fq) :
    incl h (algebraMap Fq F.1 c) = algebraMap Fq L.1 c :=
  Subtype.ext rfl

/-- The place `w ∩ F` of `F` under a place `w` of `L`. -/
def comapPlace (h : F ≤ L) (w : Place Fq L.1) : Place Fq F.1 :=
  ⟨w.1.comap (incl h), fun htop => by
    have : FiniteDimensional (RatFunc Fq) L.1 := L.2
    refine not_forall_mem_of_ne_top w.1 w.2.1 (R := RatFunc Fq) fun c => ?_
    rw [← incl_algebraMap h c, ← ValuationSubring.mem_comap, htop]
    exact ValuationSubring.mem_top _, fun c => by
    rw [ValuationSubring.mem_comap, incl_algebraMap_const]
    exact w.2.2 c⟩

theorem uniformContinuous_incl (h : F ≤ L) (w : Place Fq L.1) :
    UniformContinuous (WithVal.map (comapPlace h w).valuation w.valuation (incl h)) := by
  have : FiniteDimensional (RatFunc Fq) L.1 := L.2
  exact uniformContinuous_map (incl h) w.1 (E := RatFunc Fq) (incl_algebraMap h)

/-- Above each place of `F` lie finitely many places of `L`. -/
theorem finite_comapPlace (h : F ≤ L) (v : Place Fq F.1) :
    (comapPlace h ⁻¹' {v}).Finite := by
  obtain ⟨s, hs, hsv⟩ : ∃ s : RatFunc Fq, (s = RatFunc.X ∨ s = RatFunc.X⁻¹) ∧
      algebraMap (RatFunc Fq) F.1 s ∈ v.1 := by
    rcases v.1.mem_or_inv_mem (algebraMap (RatFunc Fq) F.1 RatFunc.X) with hv | hv
    · exact ⟨_, Or.inl rfl, hv⟩
    · exact ⟨_, Or.inr rfl, by rwa [map_inv₀]⟩
  let _ : Algebra Fq[X] (RatFunc Fq) := evalAlgebra Fq s
  have : IsFractionRing Fq[X] (RatFunc Fq) := isFractionRing_eval Fq hs
  let _ : Algebra Fq[X] L.1 :=
    ((algebraMap (RatFunc Fq) L.1).comp (algebraMap Fq[X] (RatFunc Fq))).toAlgebra
  have : FiniteDimensional (RatFunc Fq) L.1 := L.2
  have : Algebra.IsSeparable (RatFunc Fq) L.1 :=
    Algebra.isSeparable_tower_bot_of_isSeparable (RatFunc Fq) L.1 Ks
  have hmemF : ∀ a : Fq[X], algebraMap (RatFunc Fq) F.1 (aeval s a) ∈ v.1 := by
    intro a
    induction a using Polynomial.induction_on with
    | C c =>
      rw [aeval_C, ← IsScalarTower.algebraMap_apply]
      exact v.2.2 c
    | add p q hp hq => rw [map_add, map_add]; exact add_mem hp hq
    | monomial n c hn =>
      rw [pow_succ, ← mul_assoc, map_mul, map_mul, aeval_X]
      exact mul_mem hn hsv
  refine ((finite_valuationSubring Fq[X] (RatFunc Fq) L.1 (fun _ => rfl) fun a =>
    algebraMap (RatFunc Fq) F.1 (aeval s a) ∈ v.1.nonunits).preimage
      Subtype.val_injective.injOn).subset fun w hw => ?_
  have hc : w.1.comap (incl h) = v.1 := congrArg Subtype.val (show comapPlace h w = v from hw)
  have hal : ∀ a : Fq[X], algebraMap Fq[X] L.1 a =
      incl h (algebraMap (RatFunc Fq) F.1 (aeval s a)) := fun a =>
    (incl_algebraMap h _).symm
  refine ⟨w.2.1, fun a => ?_, fun a => ?_⟩
  · rw [hal, ← ValuationSubring.mem_comap, hc]
    exact hmemF a
  · rw [hal, ← mem_comap_nonunits_iff, hc]

/-- `A_F → A_L`: the `w`-component is the completion of `F → L` applied to the
`(w ∩ F)`-component. -/
def adeleMap (h : F ≤ L) : AdeleRing Fq F.1 →+* AdeleRing Fq L.1 :=
  RestrictedProduct.mapAlongRingHom (fun v : Place Fq F.1 => v.Completion)
    (fun w : Place Fq L.1 => w.Completion) (comapPlace h)
    (Filter.Tendsto.cofinite_of_finite_preimage_singleton (finite_comapPlace h))
    (fun w => UniformSpace.Completion.mapRingHom _ (uniformContinuous_incl h w).continuous)
    (Filter.Eventually.of_forall fun w x hx =>
      map_mem_integers (incl h) w.1 (uniformContinuous_incl h w) x hx)

/-- `J_F → J_L`. -/
def ideleMap (h : F ≤ L) : IdeleGroup Fq F.1 →* IdeleGroup Fq L.1 :=
  Units.map (adeleMap h).toMonoidHom

theorem ideleMap_apply (h : F ≤ L) (a : IdeleGroup Fq F.1) (v : Place Fq F.1)
    (w : Place Fq L.1) (hw : w.1.comap (incl h) = v.1) :
    (ideleMap h a : AdeleRing Fq L.1) w = UniformSpace.Completion.map
      (WithVal.map v.valuation w.valuation (incl h)) ((a : AdeleRing Fq F.1) v) := by
  obtain rfl : comapPlace h w = v := Subtype.ext hw
  rfl

variable (Fq Ks) in
/-- The idèle system of `K = 𝔽(t)` in `K^s`: `J_F → J_L` completes `F → L` at every place. -/
def ideleSystem : IdeleSystem Fq (RatFunc Fq) Ks where
  map F L h := ideleMap h
  map_self F h a := by
    apply Units.ext
    ext w : 1
    rw [ideleMap_apply h a w w (ValuationSubring.ext _ _ fun _ => Iff.rfl)]
    exact congrFun UniformSpace.Completion.map_id _
  map_map F L M h₁ h₂ a := by
    apply Units.ext
    ext w : 1
    rw [ideleMap_apply (h₁.trans h₂) a (comapPlace h₁ (comapPlace h₂ w)) w
        (ValuationSubring.ext _ _ fun _ => Iff.rfl),
      ideleMap_apply h₂ _ (comapPlace h₂ w) w rfl,
      ideleMap_apply h₁ a (comapPlace h₁ (comapPlace h₂ w)) (comapPlace h₂ w) rfl]
    exact congrFun (UniformSpace.Completion.map_comp (uniformContinuous_incl h₂ w)
      (uniformContinuous_incl h₁ (comapPlace h₂ w))) _
  map_apply F L h a v w hw := ideleMap_apply h a v w hw
  map_principal F L h := by
    rintro a ⟨c, hc⟩
    refine ⟨incl h c, fun w => ?_⟩
    rw [ideleMap_apply h a (comapPlace h w) w rfl, hc]
    exact UniformSpace.Completion.map_coe (uniformContinuous_incl h w) _

end System

/-- The idèle system of `K = 𝔽₂(t)`, the function field of `ℙ¹` over `k = 𝔽₂`, in its separable
closure `K^s` (milne-adt, Appendix A, p. 132): `J_F → J_L` is the completion
`F_{w ∩ F} → L_w` of the inclusion `F ⊆ L` at every place `w` of `L`. -/
def ideleSystemF2 :
    IdeleSystem (ZMod 2) (RatFunc (ZMod 2)) (SeparableClosure (RatFunc (ZMod 2))) :=
  ideleSystem _ _

def M : IdeleSystem (ZMod 2) (RatFunc (ZMod 2)) (SeparableClosure (RatFunc (ZMod 2))) :=
  ideleSystemF2

end NT.Witnesses.NumberTheory.ClassFieldTheory.FunctionField
