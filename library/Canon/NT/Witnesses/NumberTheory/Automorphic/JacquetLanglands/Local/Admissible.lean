import Canon.NumberTheory.Automorphic.JacquetLanglands.Local.Admissible
import Canon.NumberTheory.Automorphic.JacquetLanglands.Local.Admissible.Sanity
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.ValuativeRel

noncomputable section

open MeasureTheory ValuativeRel IsNonarchimedeanLocalField.GLTwo

namespace NT.Witnesses.NumberTheory.Automorphic.JacquetLanglands.Local.Admissible

/-- On `ℚ_[p]` the valuative order is the order of norms. -/
lemma valuation_lt_iff {p : ℕ} [Fact p.Prime] (a b : ℚ_[p]) :
    valuation ℚ_[p] a < valuation ℚ_[p] b ↔ ‖a‖ < ‖b‖ := by
  rw [← (valuation ℚ_[p]).vlt_iff_lt, (Padic.mulValuation (p := p)).vlt_iff_lt]
  have h1p : 1 < (p : ℝ) := mod_cast (Fact.out : p.Prime).one_lt
  by_cases hb : b = 0
  · simp [hb]
  by_cases ha : a = 0
  · simp [ha, hb]
  rw [Padic.norm_eq_zpow_neg_valuation ha, Padic.norm_eq_zpow_neg_valuation hb,
    zpow_lt_zpow_iff_right₀ h1p]
  simp only [Padic.mulValuation, ha, hb, Valuation.coe_mk, MonoidWithZeroHom.coe_mk,
    ZeroHom.coe_mk, if_false]
  exact WithZero.exp_lt_exp

/-- The metric topology of `ℚ_[p]` is the valuative one. -/
instance isValuativeTopology {p : ℕ} [Fact p.Prime] : IsValuativeTopology ℚ_[p] where
  mem_nhds_iff {s x} := by
    rw [Metric.mem_nhds_iff]
    constructor
    · rintro ⟨ε, hε, hs⟩
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (Padic.norm_p_lt_one (p := p))
      have hy : ((p : ℚ_[p]) ^ n) ≠ 0 :=
        pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
      refine ⟨Units.mk0 (valuation ℚ_[p] ((p : ℚ_[p]) ^ n)) (by simpa using hy), ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      apply hs
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact ((valuation_lt_iff z _).1 hz).trans (by rwa [norm_pow])
    · rintro ⟨γ, hγ⟩
      obtain ⟨y, hy⟩ := valuation_surjective (γ : ValueGroupWithZero ℚ_[p])
      have hy0 : y ≠ 0 := by
        rintro rfl
        exact γ.ne_zero (by rw [← hy, map_zero])
      refine ⟨‖y‖, norm_pos_iff.2 hy0, fun w hw => hγ ⟨w - x, ?_, add_sub_cancel _ _⟩⟩
      show valuation ℚ_[p] (w - x) < γ
      rw [← hy, valuation_lt_iff, ← dist_eq_norm]
      exact hw

/-- `ℚ_[p]` is a non-archimedean local field. -/
instance isNonarchimedeanLocalField {p : ℕ} [Fact p.Prime] : IsNonarchimedeanLocalField ℚ_[p] where

/-- `GL(2, ℚ₂)`. -/
abbrev G : Type := GL (Fin 2) ℚ_[2]

/-- `M₂(ℚ₂)`. -/
abbrev M : Type := Matrix (Fin 2) (Fin 2) ℚ_[2]

/-- `M₂(ℚ₂) = ℚ₂⁴` is locally compact. -/
instance : LocallyCompactSpace M := inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → ℚ_[2]))

/-- `M₂(ℚ₂)` is second countable. -/
instance : SecondCountableTopology M :=
  inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℚ_[2]))

/-- `M₂(ℚ₂)ᵐᵒᵖ` is locally compact. -/
instance : LocallyCompactSpace Mᵐᵒᵖ :=
  MulOpposite.opHomeomorph.symm.isClosedEmbedding.locallyCompactSpace

/-- `M₂(ℚ₂)ᵐᵒᵖ` is second countable. -/
instance : SecondCountableTopology Mᵐᵒᵖ :=
  TopologicalSpace.secondCountableTopology_induced _ _ MulOpposite.unop

/-- `GL(2, ℚ₂) ⊆ M₂(ℚ₂) × M₂(ℚ₂)ᵐᵒᵖ` is second countable. -/
instance : SecondCountableTopology G :=
  TopologicalSpace.secondCountableTopology_induced _ _ (Units.embedProduct M)

/-- `GL(2, ℚ₂)` is locally compact (closed in `M₂(ℚ₂) × M₂(ℚ₂)ᵐᵒᵖ`). -/
instance : LocallyCompactSpace G := Units.isClosedEmbedding_embedProduct.locallyCompactSpace

/-- The Borel σ-algebra on `GL(2, ℚ₂)`. -/
instance : MeasurableSpace G := borel G

/-- The σ-algebra of `GL(2, ℚ₂)` is Borel. -/
instance : BorelSpace G := ⟨rfl⟩

/-- `haar ℚ_[2]` is a Haar measure (not the fallback `0`). -/
instance isHaarMeasure_haar : (haar ℚ_[2]).IsHaarMeasure := by
  have h := JacquetLanglandsAdmissibleSanity.exists_haar ℚ_[2]
  unfold haar
  rw [dif_pos h]
  exact h.choose_spec.1

/-- Elements of `H_{ℚ₂}` are integrable. -/
lemma integrable_of_mem {f : G → ℂ} (hf : f ∈ heckeAlgebra ℚ_[2]) : Integrable f (haar ℚ_[2]) :=
  hf.1.continuous.integrable_of_hasCompactSupport hf.2

/-- `∫ (f₁ * f₂) = ∫ f₁ · ∫ f₂` for `f₁, f₂ ∈ H_{ℚ₂}`. -/
lemma integral_convolution {f₁ f₂ : G → ℂ} (h₁ : f₁ ∈ heckeAlgebra ℚ_[2])
    (h₂ : f₂ ∈ heckeAlgebra ℚ_[2]) :
    ∫ h, convolution ℚ_[2] f₁ f₂ h ∂haar ℚ_[2] =
      (∫ g, f₁ g ∂haar ℚ_[2]) * ∫ g, f₂ g ∂haar ℚ_[2] := by
  have hc : Continuous (Function.uncurry fun (h g : G) => f₁ g * f₂ (g⁻¹ * h)) :=
    (h₁.1.continuous.comp continuous_snd).mul
      (h₂.1.continuous.comp ((continuous_snd.inv).mul continuous_fst))
  have hs : HasCompactSupport (Function.uncurry fun (h g : G) => f₁ g * f₂ (g⁻¹ * h)) := by
    refine HasCompactSupport.intro ((h₁.2.isCompact.mul h₂.2.isCompact).prod h₁.2.isCompact) ?_
    rintro ⟨h, g⟩ hx
    by_cases hg : g ∈ tsupport f₁
    · have : g⁻¹ * h ∉ tsupport f₂ := fun h' =>
        hx ⟨⟨g, hg, g⁻¹ * h, h', by group⟩, hg⟩
      simp [image_eq_zero_of_notMem_tsupport this]
    · simp [image_eq_zero_of_notMem_tsupport hg]
  simp_rw [JacquetLanglandsAdmissibleSanity.convolution_eq_integral]
  rw [integral_integral_swap (hc.integrable_of_hasCompactSupport hs)]
  simp_rw [integral_const_mul, integral_mul_left_eq_self (fun h => f₂ h), integral_mul_const]

/-- `f ↦ ∫ f dg` on `H_{ℚ₂}`. -/
def integralMap : heckeAlgebra ℚ_[2] →ₗ[ℂ] ℂ where
  toFun f := ∫ g, (f : G → ℂ) g ∂haar ℚ_[2]
  map_add' f₁ f₂ := integral_add (integrable_of_mem f₁.2) (integrable_of_mem f₂.2)
  map_smul' c f := integral_smul c (f : G → ℂ)

/-- The trivial representation of `GL(2, ℚ₂)` on `ℂ` integrated to `H_{ℚ₂}`:
`π(f) = ∫ f(g) · 1 dg`, Jacquet–Langlands §2 (p. 13), `π(f) = ∫ f(g) π(g) dg` for `π` trivial.
Nondegenerate: `V = ℂ ≠ 0` and `π(1_{GL(2, ℤ₂)}) = 1` (`trivialHeckeRep_isIrreducibleAdmissible`).
See more: jacquet-langlands-gl2, §2, unnumbered (p. 13).
Catalogue: nt-def-admissible-representation-8. -/
def trivialHeckeRep : HeckeRep ℚ_[2] ℂ where
  act := (Algebra.linearMap ℂ (Module.End ℂ ℂ)).comp integralMap
  map_conv f₁ f₂ h := by
    simp only [LinearMap.comp_apply, Algebra.linearMap_apply, ← map_mul]
    exact congrArg _ (integral_convolution f₁.2 f₂.2)

/-- `1_{GL(2, ℤ₂)} ∈ H_{ℚ₂}`. -/
lemma indK_mem : JacquetLanglandsAdmissibleSanity.indK ℚ_[2] ∈ heckeAlgebra ℚ_[2] := by
  rw [← JacquetLanglandsAdmissibleSanity.characterIdempotent_trivial]
  exact JacquetLanglandsAdmissibleSanity.characterIdempotent_mem_heckeAlgebra _ _
    (JacquetLanglandsAdmissibleSanity.trivial_isSmooth ℂ)

/-- `π(1_{GL(2, ℤ₂)}) = 1`: `vol(GL(2, ℤ₂)) = 1`. -/
lemma trivialHeckeRep_act_indK :
    trivialHeckeRep.act ⟨_, indK_mem⟩ = 1 := by
  have hm : MeasurableSet (integers ℚ_[2] : Set G) :=
    (JacquetLanglandsAdmissibleSanity.isOpen_integers ℚ_[2]).measurableSet
  have hI : ∫ g, JacquetLanglandsAdmissibleSanity.indK ℚ_[2] g ∂haar ℚ_[2] = 1 := by
    have e : ∫ g, JacquetLanglandsAdmissibleSanity.indK ℚ_[2] g ∂haar ℚ_[2] =
        (haar ℚ_[2]).real (integers ℚ_[2] : Set G) • (1 : ℂ) :=
      integral_indicator_const (1 : ℂ) hm
    simp [e, Measure.real, JacquetLanglandsAdmissibleSanity.haar_integers]
  show algebraMap ℂ (Module.End ℂ ℂ) (∫ g, JacquetLanglandsAdmissibleSanity.indK ℚ_[2] g
    ∂haar ℚ_[2]) = 1
  rw [hI, map_one]

/-- The integrated trivial representation of `H_{ℚ₂}` on `ℂ` is admissible and irreducible. -/
theorem trivialHeckeRep_isIrreducibleAdmissible :
    trivialHeckeRep.IsIrreducibleJLAdmissible :=
  ⟨⟨fun v => ⟨⟨_, indK_mem⟩, by rw [trivialHeckeRep_act_indK]; rfl⟩,
    fun _ _ => inferInstance⟩, ⟨inferInstance, fun W _ => Ideal.eq_bot_or_top W⟩⟩

end NT.Witnesses.NumberTheory.Automorphic.JacquetLanglands.Local.Admissible
