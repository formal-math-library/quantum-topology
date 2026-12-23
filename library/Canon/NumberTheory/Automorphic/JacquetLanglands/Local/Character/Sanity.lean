import Canon.NumberTheory.Automorphic.JacquetLanglands.Local.Character

open MeasureTheory
open scoped NNReal ENNReal

noncomputable section

namespace IsNonarchimedeanLocalField.GLTwo

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [MeasurableSpace (GL (Fin 2) F)] [BorelSpace (GL (Fin 2) F)]

/-- `haar F` is finite on compact sets (it is a Haar measure, or `0`). -/
theorem haar_isFiniteMeasureOnCompacts : IsFiniteMeasureOnCompacts (haar F) := by
  unfold haar
  split_ifs with h
  · have := h.choose_spec.1
    infer_instance
  · exact ⟨fun _ _ => by simp only [Measure.coe_zero, Pi.zero_apply, ENNReal.zero_lt_top]⟩

/-- On a finite-dimensional space `Tr π(f)` is Mathlib's trace of `π(f)`.
Catalogue: nt-def-character-of-a-representation-harish-chandra-character. -/
theorem HeckeRep.trace_eq_linearMapTrace {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (π : HeckeRep F V) (f : heckeAlgebra F) :
    π.trace f = LinearMap.trace ℂ V (π.act f) := by
  rw [HeckeRep.trace, ← LinearMap.trace_comp_comm']
  exact congrArg (LinearMap.trace ℂ V) (LinearMap.ext fun _ => rfl)

/-- If `π(f)` is a rank-one projection `x ↦ φ(x) v` (`φ(v) = 1`) of any space `V` (also an
infinite-dimensional one), then `Tr π(f) = 1`.
Catalogue: nt-def-character-of-a-representation-harish-chandra-character. -/
theorem HeckeRep.trace_eq_one_of_act_eq_rankOne {V : Type*} [AddCommGroup V] [Module ℂ V]
    (π : HeckeRep F V) (f : heckeAlgebra F) (φ : Module.Dual ℂ V) (v : V) (hφ : φ v = 1)
    (hf : π.act f = LinearMap.toSpanSingleton ℂ V v ∘ₗ φ) :
    π.trace f = 1 := by
  have hv : v ≠ 0 := fun h => by simp only [h, map_zero, zero_ne_one] at hφ
  have hr : LinearMap.range (π.act f) = LinearMap.range (LinearMap.toSpanSingleton ℂ V v) := by
    rw [hf, LinearMap.range_comp_of_range_eq_top]
    exact LinearMap.range_eq_top.mpr fun c =>
      ⟨c • v, by simp only [map_smul, hφ, smul_eq_mul, mul_one]⟩
  have : FiniteDimensional ℂ (LinearMap.range (π.act f)) := by rw [hr]; infer_instance
  have hid : (π.act f).rangeRestrict ∘ₗ (LinearMap.range (π.act f)).subtype = LinearMap.id := by
    refine LinearMap.ext fun x => Subtype.ext ?_
    obtain ⟨w, hw⟩ := x
    obtain ⟨y, rfl⟩ := LinearMap.mem_range.mp hw
    show π.act f (π.act f y) = π.act f y
    rw [hf]
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.toSpanSingleton_apply, map_smul,
      hφ, one_smul]
  have hd : Module.finrank ℂ (LinearMap.range (π.act f)) = 1 := by
    rw [hr, LinearMap.finrank_range_of_inj (f := LinearMap.toSpanSingleton ℂ V v)
      (smul_left_injective ℂ hv), Module.finrank_self]
  rw [HeckeRep.trace, hid]
  exact (LinearMap.trace_id ℂ (M := LinearMap.range (π.act f))).trans (by rw [hd, Nat.cast_one])

/-- The junk value: if `π(f)V` is infinite dimensional, then `Tr π(f) = 0`.
Catalogue: nt-def-character-of-a-representation-harish-chandra-character. -/
theorem HeckeRep.trace_eq_zero_of_not_finiteDimensional {V : Type*} [AddCommGroup V]
    [Module ℂ V] (π : HeckeRep F V) (f : heckeAlgebra F)
    (h : ¬ FiniteDimensional ℂ (LinearMap.range (π.act f))) : π.trace f = 0 := by
  rw [HeckeRep.trace, LinearMap.trace,
    dif_neg fun ⟨s, ⟨b⟩⟩ => h (Module.Finite.of_basis b)]
  rfl

/-- A one-dimensional `π` with `π(f) = ∫ f(g) dg` (the trivial representation) has character `1`.
Catalogue: nt-def-character-of-a-representation-harish-chandra-character. -/
theorem HeckeRep.isCharacter_one_of_act_eq_integral [IsNonarchimedeanLocalField F]
    (π : HeckeRep F ℂ)
    (hπ : ∀ f : heckeAlgebra F,
      π.act f = (∫ g, (f : GL (Fin 2) F → ℂ) g ∂haar F) • LinearMap.id) :
    π.IsCharacter fun _ => 1 := by
  have := haar_isFiniteMeasureOnCompacts (F := F)
  intro f
  have hf : IsLocallyConstant (f : GL (Fin 2) F → ℂ) ∧ HasCompactSupport (f : GL (Fin 2) F → ℂ) :=
    f.2
  simp only [mul_one]
  refine ⟨hf.1.continuous.integrable_of_hasCompactSupport hf.2, ?_⟩
  rw [HeckeRep.trace_eq_linearMapTrace, hπ]
  simp only [map_smul, LinearMap.trace_id, Module.finrank_self, Nat.cast_one, smul_eq_mul, mul_one]

/-- Whenever `π` has a character, `χ_π` is one.
Catalogue: nt-def-character-of-a-representation-harish-chandra-character. -/
theorem HeckeRep.isCharacter_character {V : Type*} [AddCommGroup V] [Module ℂ V]
    {π : HeckeRep F V} {χ : GL (Fin 2) F → ℂ} (h : π.IsCharacter χ) :
    π.IsCharacter π.character := by
  unfold HeckeRep.character
  split_ifs with hc
  · exact hc.choose_spec
  · exact absurd ⟨χ, h⟩ hc

end IsNonarchimedeanLocalField.GLTwo

namespace AutomorphicForm

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {E : Type*} [CommRing E] [Algebra F E] [MeasurableSpace E]

/-- On a measurable set `S` of units with `|ν(x)|_F = c` on `S`, `µ_B(S) = c⁻¹ µ_E(S)` (when the
units of `E` form a measurable set).
Catalogue: nt-con-the-invariant-measure-b-on-a-cartan-subgroup-bf. -/
theorem cartanMeasure_apply_of_forall_norm_eq (μE : Measure E)
    (hU : MeasurableSet (Set.range (Units.val : Eˣ → E))) {S : Set Eˣ} (hS : MeasurableSet S)
    (c : ℝ≥0)
    (hc : ∀ x ∈ S, IsNonarchimedeanLocalField.normalizedAbsValue F (Algebra.norm F (x : E)) = c) :
    cartanMeasure F μE S = (c : ℝ≥0∞)⁻¹ * μE ((↑) '' S) := by
  have he : MeasurableEmbedding (Units.val : Eˣ → E) :=
    { injective := fun _ _ h => Units.ext h
      measurable := comap_measurable _
      measurableSet_image' := by
        intro s hs
        obtain ⟨t, ht, rfl⟩ := hs
        rw [Set.image_preimage_eq_inter_range]
        exact ht.inter hU }
  have hd : ∀ x ∈ S, ((IsNonarchimedeanLocalField.normalizedAbsValue F
      (Algebra.norm F (x : E)) : ℝ≥0∞))⁻¹ = (c : ℝ≥0∞)⁻¹ := fun x hx => by rw [hc x hx]
  rw [cartanMeasure, withDensity_apply _ hS, setLIntegral_congr_fun hS hd, setLIntegral_const,
    he.comap_apply]

/-- `µ_E = 0` gives `µ_B = 0`.
Catalogue: nt-con-the-invariant-measure-b-on-a-cartan-subgroup-bf. -/
theorem cartanMeasure_zero : cartanMeasure F (0 : Measure E) = 0 := by
  rw [cartanMeasure, Measure.comap_zero, withDensity_zero_left]

end AutomorphicForm

namespace MeasureTheory.Measure

section General

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] {B : Subgroup G}

/-- Whenever a quotient of `ω` by `µ_B` exists, `quotientMeasure ω µ_B` is one.
Catalogue: nt-con-quotient-fubini-measure-on-a-homogeneous-space. -/
theorem isQuotientMeasure_quotientMeasure {ω : Measure G} {μB : Measure B}
    {ωB : Measure (Quotient (QuotientGroup.rightRel B))} (h : IsQuotientMeasure ω μB ωB) :
    IsQuotientMeasure ω μB (quotientMeasure ω μB) := by
  unfold quotientMeasure
  split_ifs with hc
  · exact hc.choose_spec
  · exact absurd ⟨ωB, h⟩ hc

end General

section Finite

variable {G : Type*} [Group G] [Finite G] [TopologicalSpace G]
  [MeasurableSpace G] [DiscreteMeasurableSpace G] (B : Subgroup G)

/-- `B\G × B ≃ G`, `(q, b) ↦ b · q.out`. -/
def rightCosetProdEquiv : Quotient (QuotientGroup.rightRel B) × B ≃ G where
  toFun p := (p.2 : G) * p.1.out
  invFun g := (Quotient.mk _ g, ⟨g * (Quotient.mk (QuotientGroup.rightRel B) g).out⁻¹,
    QuotientGroup.rightRel_apply.mp (Quotient.mk_out g)⟩)
  left_inv := by
    rintro ⟨q, b⟩
    have hq : Quotient.mk (QuotientGroup.rightRel B) ((b : G) * q.out) = q := by
      conv_rhs => rw [← Quotient.out_eq q]
      exact Quotient.sound (QuotientGroup.rightRel_apply.mpr (by
        rw [mul_inv_rev, mul_inv_cancel_left]; exact B.inv_mem b.2))
    refine Prod.ext hq (Subtype.ext ?_)
    show (b : G) * q.out * (Quotient.mk (QuotientGroup.rightRel B) ((b : G) * q.out)).out⁻¹ = b
    rw [hq, mul_inv_cancel_right]
  right_inv g := inv_mul_cancel_right g _

/-- On a finite group, counting measure on `B\G` is the quotient of counting measure on `G` by
counting measure on `B`, for every subgroup `B` (normal or not).
Catalogue: nt-con-quotient-fubini-measure-on-a-homogeneous-space. -/
theorem isQuotientMeasure_count :
    IsQuotientMeasure (Measure.count : Measure G) (Measure.count : Measure B)
      (Measure.count : Measure (Quotient (QuotientGroup.rightRel B))) := by
  classical
  have := Fintype.ofFinite G
  intro f _ _
  simp only [integral_count]
  rw [← (rightCosetProdEquiv B).sum_comp f, Fintype.sum_prod_type]
  rfl

omit [DiscreteMeasurableSpace G] in
/-- On a nonempty finite group the zero measure is not a quotient of counting measure by
counting measure.
Catalogue: nt-con-quotient-fubini-measure-on-a-homogeneous-space. -/
theorem not_isQuotientMeasure_zero [Nonempty G] :
    ¬ IsQuotientMeasure (Measure.count : Measure G) (Measure.count : Measure B) 0 := by
  classical
  have := Fintype.ofFinite G
  intro h
  have h1 := h (fun _ => 1) continuous_const
    (IsCompact.of_isClosed_subset isCompact_univ (isClosed_tsupport _) (Set.subset_univ _))
  simp only [integral_const, count_real_univ, Nat.card_eq_fintype_card, Complex.real_smul,
    Complex.ofReal_natCast, mul_one, measureReal_zero, Pi.zero_apply, zero_smul, Nat.cast_eq_zero,
    Fintype.card_ne_zero] at h1

end Finite

end MeasureTheory.Measure

namespace WeilRep

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {K : Type*} [Ring K] [TopologicalSpace K] (ν : K →* F) [MeasurableSpace Kˣ]
  [MeasurableSingletonClass Kˣ] {U : Type*} [AddCommGroup U] [Module ℂ U]
  (Ω : Representation ℂ Kˣ U)

/-- Against the point mass at `h₀`, `Z(α_F^s ⊗ Ω, Φ; u, ũ) = |ν(h₀)|^s Φ(h₀) ⟨Ω(h₀)u, ũ⟩`.
Catalogue: nt-con-the-matrix-coefficient-zeta-integrals-z-f-s-u-and-z-f-s-u. -/
theorem matrixCoeffZeta_dirac (h₀ : Kˣ) (s : ℂ) (Φ : compactlySupportedLocallyConstant K ℂ)
    (u : U) (ũ : Module.Dual ℂ U) :
    matrixCoeffZeta F ν (Measure.dirac h₀) Ω s Φ u ũ =
      ((IsNonarchimedeanLocalField.normalizedAbsValue F (ν h₀) : ℝ) : ℂ) ^ s *
        (Φ : K → ℂ) h₀ * ũ (Ω h₀ u) := by
  rw [matrixCoeffZeta, integral_dirac]

/-- Against the point mass at `h₀`, `Z(α_F^s ⊗ Ω̃, Φ; ũ, u) = |ν(h₀)|^s Φ(h₀) ⟨Ω(h₀⁻¹)u, ũ⟩`.
Catalogue: nt-con-the-matrix-coefficient-zeta-integrals-z-f-s-u-and-z-f-s-u. -/
theorem matrixCoeffZetaDual_dirac (h₀ : Kˣ) (s : ℂ) (Φ : compactlySupportedLocallyConstant K ℂ)
    (ũ : Module.Dual ℂ U) (u : U) :
    matrixCoeffZetaDual F ν (Measure.dirac h₀) Ω s Φ ũ u =
      ((IsNonarchimedeanLocalField.normalizedAbsValue F (ν h₀) : ℝ) : ℂ) ^ s *
        (Φ : K → ℂ) h₀ * ũ (Ω h₀⁻¹ u) := by
  rw [matrixCoeffZetaDual, integral_dirac, Representation.dual_apply,
    Module.Dual.transpose_apply, LinearMap.comp_apply]

omit [MeasurableSingletonClass Kˣ] in
/-- A divergent integral is `0`: against `∞ · d^×h`, `Z(α_F^s ⊗ Ω, Φ; u, ũ) = 0` for every `Φ`,
`u`, `ũ` and `s`.
Catalogue: nt-con-the-matrix-coefficient-zeta-integrals-z-f-s-u-and-z-f-s-u. -/
theorem matrixCoeffZeta_top_smul (dh : Measure Kˣ) (s : ℂ)
    (Φ : compactlySupportedLocallyConstant K ℂ) (u : U) (ũ : Module.Dual ℂ U) :
    matrixCoeffZeta F ν ((⊤ : ℝ≥0∞) • dh) Ω s Φ u ũ = 0 := by
  rw [matrixCoeffZeta, integral_smul_measure, ENNReal.toReal_top, zero_smul]

omit [MeasurableSingletonClass Kˣ] in
/-- A divergent integral is `0`: against `∞ · d^×h`, `Z(α_F^s ⊗ Ω̃, Φ; ũ, u) = 0` for every `Φ`,
`ũ`, `u` and `s`.
Catalogue: nt-con-the-matrix-coefficient-zeta-integrals-z-f-s-u-and-z-f-s-u. -/
theorem matrixCoeffZetaDual_top_smul (dh : Measure Kˣ) (s : ℂ)
    (Φ : compactlySupportedLocallyConstant K ℂ) (ũ : Module.Dual ℂ U) (u : U) :
    matrixCoeffZetaDual F ν ((⊤ : ℝ≥0∞) • dh) Ω s Φ ũ u = 0 := by
  rw [matrixCoeffZetaDual, integral_smul_measure, ENNReal.toReal_top, zero_smul]

omit [MeasurableSingletonClass Kˣ] in
/-- `Z(α_F^s ⊗ Ω̃, Φ; ũ, u)` is `Z(α_F^s ⊗ Ω', Φ; ũ, ⟨u, ·⟩)` for the representation
`Ω' = Ω̃` on `Ũ`: the two integrals use one pairing.
Catalogue: nt-con-the-matrix-coefficient-zeta-integrals-z-f-s-u-and-z-f-s-u. -/
theorem matrixCoeffZetaDual_eq_matrixCoeffZeta_dual (dh : Measure Kˣ) (s : ℂ)
    (Φ : compactlySupportedLocallyConstant K ℂ) (ũ : Module.Dual ℂ U) (u : U) :
    matrixCoeffZetaDual F ν dh Ω s Φ ũ u =
      matrixCoeffZeta F ν dh Ω.dual s Φ ũ (Module.Dual.eval ℂ U u) :=
  rfl

end WeilRep
