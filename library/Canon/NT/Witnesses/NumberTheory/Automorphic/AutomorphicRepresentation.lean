import Canon.NumberTheory.Automorphic.AutomorphicRepresentation
import Canon.NumberTheory.Automorphic.AutomorphicRepresentation.Sanity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing

open MeasureTheory TensorProduct AutomorphicRepresentation.Sanity
open scoped RestrictedProduct Pointwise
open scoped Manifold ContDiff

noncomputable section

attribute [local instance] LieRing.ofAssociativeRing

namespace NT.Witnesses.NumberTheory.Automorphic.AutomorphicRepresentation

/-- `N(ℝ) = ℝ`, the group `N` attached to `GL_2` at the real place, written
multiplicatively, with the Borel σ-algebra of `ℝ`. -/
instance : MeasurableSpace (Multiplicative ℝ) := inferInstanceAs (MeasurableSpace ℝ)

/-- The σ-algebra of `N(ℝ)` above is the Borel σ-algebra of its topology. -/
instance : BorelSpace (Multiplicative ℝ) := inferInstanceAs (BorelSpace ℝ)

/-- `N(ℤ) = ℤ ≤ N(ℝ) = ℝ`. -/
def gammaN : Subgroup (Multiplicative ℝ) := Subgroup.zpowers (Multiplicative.ofAdd 1)

/-- The projection `ℝ → N(ℤ) \ N(ℝ) = ℤ \ ℝ`. -/
def nCircleMk (x : ℝ) : Quotient (QuotientGroup.rightRel (gammaN.subgroupOf ⊤)) :=
  Quotient.mk'' ⟨Multiplicative.ofAdd x, Subgroup.mem_top _⟩

theorem measurable_nCircleMk : Measurable nCircleMk :=
  measurable_quotient_mk''.comp (Measurable.subtype_mk (f := Multiplicative.ofAdd) measurable_id)

theorem nCircleMk_add_zmultiples (g : AddSubgroup.zmultiples (1 : ℝ)) (x : ℝ) :
    nCircleMk ((g : ℝ) + x) = nCircleMk x := by
  obtain ⟨g, k, rfl⟩ := g
  refine Quotient.sound' ((QuotientGroup.rightRel_apply).2 (Subgroup.mem_subgroupOf.2 ?_))
  refine Subgroup.mem_zpowers_iff.2 ⟨-k, ?_⟩
  show Multiplicative.ofAdd (1 : ℝ) ^ (-k) =
    Multiplicative.ofAdd x * (Multiplicative.ofAdd ((k • (1 : ℝ)) + x))⁻¹
  rw [← ofAdd_zsmul, ← ofAdd_neg, ← ofAdd_add]
  congr 1
  simp

theorem quotientRightTranslate_nCircleMk (n : (⊤ : Subgroup (Multiplicative ℝ))) (x : ℝ) :
    AutomorphicForm.quotientRightTranslate gammaN ⊤ n (nCircleMk x) =
      nCircleMk (x + Multiplicative.toAdd (n : Multiplicative ℝ)) := rfl

instance : MeasurableMul (Multiplicative ℝ) :=
  ⟨fun c => measurable_const_add (Multiplicative.toAdd c),
    fun c => measurable_add_const (Multiplicative.toAdd c)⟩

theorem measurable_quotientRightTranslate (n : (⊤ : Subgroup (Multiplicative ℝ))) :
    Measurable (AutomorphicForm.quotientRightTranslate gammaN ⊤ n) :=
  measurable_from_quotient.2 (measurable_quotient_mk''.comp
    (Measurable.subtype_mk (measurable_subtype_coe.mul_const _)))

/-- Lebesgue measure on `ℤ \ ℝ`: the image of Lebesgue measure on the fundamental domain
`(0, 1]`. -/
def nCircleMeasure : Measure (Quotient (QuotientGroup.rightRel (gammaN.subgroupOf ⊤))) :=
  Measure.map nCircleMk (volume.restrict (Set.Ioc 0 1))

/-- The measure `dn` of the constant term of `GL_2` over `ℚ` at the real place:
Lebesgue measure on `N(ℤ) \ N(ℝ) = ℤ \ ℝ` (the circle, total mass `1`), right `N(ℝ)`-invariant.
The ambient group is `N(ℝ) = ℝ` itself, so `N` is written `⊤`; the measure is not degenerate.
Getz–Hahn, Definition 6.13, p. 31; Stein, §A.2.6, p. 211. -/
theorem isConstantTermMeasure_circle :
    AutomorphicForm.IsConstantTermMeasure gammaN ⊤ nCircleMeasure where
  isFiniteMeasure := by
    have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
      isFiniteMeasure_restrict.2 (by simp)
    unfold nCircleMeasure
    infer_instance
  ne_zero h := by
    have h1 := congrArg (fun μ : Measure _ => μ Set.univ) h
    simp only [nCircleMeasure, Measure.map_apply measurable_nCircleMk MeasurableSet.univ,
      Set.preimage_univ, Measure.restrict_apply_univ, Real.volume_Ioc, Measure.coe_zero,
      Pi.zero_apply] at h1
    norm_num at h1
  measure_preimage n s hs := by
    set c : ℝ := Multiplicative.toAdd (n : Multiplicative ℝ)
    have hS : MeasurableSet (nCircleMk ⁻¹' s) := measurable_nCircleMk hs
    have hpre : nCircleMk ⁻¹' (AutomorphicForm.quotientRightTranslate gammaN ⊤ n ⁻¹' s) =
        (fun x => x + c) ⁻¹' (nCircleMk ⁻¹' s) := rfl
    rw [nCircleMeasure, Measure.map_apply measurable_nCircleMk
      (measurable_quotientRightTranslate n hs), Measure.map_apply measurable_nCircleMk hs,
      Measure.restrict_apply (measurable_nCircleMk (measurable_quotientRightTranslate n hs)),
      Measure.restrict_apply hS, hpre]
    have hI : (fun x => x + c) ⁻¹' Set.Ioc c (c + 1) = Set.Ioc 0 1 := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Ioc]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    have key : volume ((fun x => x + c) ⁻¹' (nCircleMk ⁻¹' s) ∩ Set.Ioc 0 1) =
        volume (nCircleMk ⁻¹' s ∩ Set.Ioc c (c + 1)) := by
      rw [← hI, ← Set.preimage_inter, measure_preimage_add_right]
    rw [key]
    have h := (isAddFundamentalDomain_Ioc one_pos c).measure_set_eq
      (isAddFundamentalDomain_Ioc one_pos 0) hS fun g => by
        ext x
        simp only [Set.mem_preimage]
        rw [show g +ᵥ x = (g : ℝ) + x from rfl, nCircleMk_add_zmultiples]
    rwa [zero_add] at h

theorem translate_coeSmooth (x : ℝˣ) :
    smoothComplexFunctions.translate x coeSmooth = ((x : ℝ) : ℂ) • coeSmooth :=
  Subtype.ext (funext fun y => by
    show (((x * y : ℝˣ) : ℝ) : ℂ) = ((x : ℝ) : ℂ) * ((y : ℝ) : ℂ)
    push_cast
    rfl)

/-- The action `S ↦ S(x ↦ x) · id` of `H(GL_1(ℝ), O(1))` on `ℂ`. -/
def coordAct : archimedeanHeckeAlgebra 𝓘(ℝ, ℝ) ℝˣ signSubgroup →ₗ[ℂ] Module.End ℂ ℂ where
  toFun S := S.1 coeSmooth • 1
  map_add' _ _ := add_smul _ _ _
  map_smul' c S := mul_smul c (S.1 coeSmooth) (1 : Module.End ℂ ℂ)

/-- Witness, uncited — the one-dimensional representation `x ↦ x` (the quasi-character `sgn |·|`)
of `GL_1(ℝ) = ℝˣ`, as a module over the archimedean Hecke algebra `H(GL_1(ℝ), O(1))`:
a distribution `S` acts by the scalar `S(x ↦ x)`. Getz–Hahn, §3.4, p. 18. -/
def coordHeckeRep : ArchimedeanHeckeRepresentation 𝓘(ℝ, ℝ) ℝˣ signSubgroup ℂ where
  act := coordAct
  map_mul S T := by
    have h : (⟨_, T.2.2 coeSmooth⟩ : smoothComplexFunctions 𝓘(ℝ, ℝ) ℝˣ) =
        T.1 coeSmooth • coeSmooth :=
      Subtype.ext (funext fun x => by
        show T.1 (smoothComplexFunctions.translate x coeSmooth) = T.1 coeSmooth * ((x : ℝ) : ℂ)
        rw [translate_coeSmooth, map_smul, smul_eq_mul, mul_comm])
    show S.1 ⟨_, T.2.2 coeSmooth⟩ • (1 : Module.End ℂ ℂ) =
      (S.1 coeSmooth • 1) * (T.1 coeSmooth • 1)
    rw [h, map_smul, smul_mul_smul, mul_one, smul_eq_mul, mul_comm]

/-- The constant `1` in `C^∞(ℝˣ)`. -/
def oneSmooth : smoothComplexFunctions 𝓘(ℝ, ℝ) ℝˣ := ⟨fun _ => 1, contMDiff_const⟩

/-- The trivial `H(GL_1(ℝ), O(1))`-module `ℂ`: a distribution `S` acts by `S(1)`. -/
def trivialInf : ArchimedeanHeckeRepresentation 𝓘(ℝ, ℝ) ℝˣ signSubgroup ℂ where
  act :=
    { toFun := fun S => S.1 oneSmooth • (1 : Module.End ℂ ℂ)
      map_add' := fun _ _ => add_smul _ _ _
      map_smul' := fun c S => mul_smul c (S.1 oneSmooth) (1 : Module.End ℂ ℂ) }
  map_mul S T := by
    have h : (⟨_, T.2.2 oneSmooth⟩ : smoothComplexFunctions 𝓘(ℝ, ℝ) ℝˣ) =
        T.1 oneSmooth • oneSmooth :=
      Subtype.ext (funext fun _ => (mul_one _).symm)
    show S.1 ⟨_, T.2.2 oneSmooth⟩ • (1 : Module.End ℂ ℂ) =
      (S.1 oneSmooth • 1) * (T.1 oneSmooth • 1)
    rw [h, map_smul, smul_mul_smul, mul_one, smul_eq_mul, mul_comm]

/-- The Dirac distribution `f ↦ f(1)`, an element of `H(GL_1(ℝ), O(1))`. -/
def diracOne : archimedeanHeckeAlgebra 𝓘(ℝ, ℝ) ℝˣ signSubgroup :=
  ⟨{ toFun := fun f => f.1 1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl },
    fun _ ⟨_, hU, hf⟩ => hf 1 (subset_of_mem_nhdsSet hU (one_mem signSubgroup)),
    fun f => by simp [smoothComplexFunctions.translate]⟩

/-- `trivialInf` is not the zero module: `π(δ_1) = id`. -/
theorem trivialInf_act_diracOne : trivialInf.act diracOne = 1 :=
  one_smul ℂ (1 : Module.End ℂ ℂ)

section Trivial

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]

/-- `∫ (f * h) = ∫ f · ∫ h` for `f, h ∈ C_c^∞(G)` (Fubini for compact supports, without
σ-finiteness, and left invariance of `μ`). -/
theorem integral_heckeConvolution (f h : smoothCompactSupport G) :
    ∫ g, heckeConvolution μ f.1 h.1 g ∂μ = (∫ x, f.1 x ∂μ) * ∫ x, h.1 x ∂μ := by
  have hfc : Continuous f.1 := f.2.1.continuous
  have hhc : Continuous h.1 := h.2.1.continuous
  have hF : Continuous (Function.uncurry fun (g x : G) => f.1 x * h.1 (x⁻¹ * g)) :=
    (hfc.comp continuous_snd).mul (hhc.comp ((continuous_snd.inv).mul continuous_fst))
  have hK : IsCompact (tsupport h.1 ×ˢ tsupport f.1 ∪
      ((tsupport f.1 * tsupport h.1) ×ˢ tsupport f.1)) :=
    (h.2.2.isCompact.prod f.2.2.isCompact).union
      ((f.2.2.isCompact.mul h.2.2.isCompact).prod f.2.2.isCompact)
  have hS : HasCompactSupport (Function.uncurry fun (g x : G) => f.1 x * h.1 (x⁻¹ * g)) := by
    refine HasCompactSupport.intro hK fun p hp => ?_
    by_contra hne
    have h1 : f.1 p.2 ≠ 0 := left_ne_zero_of_mul hne
    have h2 : h.1 (p.2⁻¹ * p.1) ≠ 0 := right_ne_zero_of_mul hne
    refine hp (Or.inr ⟨?_, subset_tsupport _ h1⟩)
    exact ⟨p.2, subset_tsupport _ h1, p.2⁻¹ * p.1, subset_tsupport _ h2, mul_inv_cancel_left _ _⟩
  have key : ∫ g, heckeConvolution μ f.1 h.1 g ∂μ =
      ∫ g, ∫ x, f.1 x * h.1 (x⁻¹ * g) ∂μ ∂μ := rfl
  rw [key, integral_integral_swap_of_hasCompactSupport hF hS, ← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only
  rw [integral_const_mul, integral_mul_left_eq_self (fun y => h.1 y) x⁻¹]

/-- The trivial representation of `G` as a `C_c^∞(G)`-module `ℂ`: `π(f) = ∫ f dμ`. -/
def trivialHeckeAct : smoothCompactSupport G →ₗ[ℂ] Module.End ℂ ℂ where
  toFun f := (∫ x, f.1 x ∂μ) • 1
  map_add' f h := by
    rw [← add_smul, ← integral_add (f.2.1.continuous.integrable_of_hasCompactSupport f.2.2)
      (h.2.1.continuous.integrable_of_hasCompactSupport h.2.2)]
    rfl
  map_smul' c f := by
    rw [RingHom.id_apply, smul_smul, ← integral_const_mul]
    rfl

/-- The trivial `C_c^∞(G)`-module `ℂ`, `π(f) = ∫ f dμ`. -/
def trivialHecke : HeckeRepresentation μ ℂ where
  act := trivialHeckeAct μ
  map_conv f h _ := by
    show (∫ x, heckeConvolution μ f.1 h.1 x ∂μ) • (1 : Module.End ℂ ℂ) =
      ((∫ x, f.1 x ∂μ) • 1) * ((∫ x, h.1 x ∂μ) • 1)
    rw [integral_heckeConvolution, smul_mul_smul, mul_one]

end Trivial

open IsDedekindDomain

/-- `p` is prime for the prime `p` of a height-one prime `v` of `ℤ`. -/
instance primesEquiv_fact (v : HeightOneSpectrum ℤ) :
    Fact (Rat.HeightOneSpectrum.primesEquiv v).1.Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩

/-- `ℚ_v` is locally compact, through the continuous isomorphism `ℚ_v ≃ ℚ_[p]`. -/
instance ratAdicCompletion_locallyCompactSpace (v : HeightOneSpectrum ℤ) :
    LocallyCompactSpace (v.adicCompletion ℚ) :=
  (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).toHomeomorph
    |>.isClosedEmbedding.locallyCompactSpace

/-- `z ∈ ℤ_v` iff its image in `ℚ_[p]` under `ℚ_v ≃ ℚ_[p]` has norm at most `1`. -/
theorem mem_ratAdicCompletionIntegers_iff (v : HeightOneSpectrum ℤ) (z : v.adicCompletion ℚ) :
    z ∈ v.adicCompletionIntegers ℚ ↔ ‖Rat.HeightOneSpectrum.adicCompletion.padicEquiv v z‖ ≤ 1 := by
  have hb := Rat.HeightOneSpectrum.adicCompletion.padicEquiv_bijOn v
  refine ⟨fun hz => hb.mapsTo hz, fun hz => ?_⟩
  obtain ⟨y, hy, hzy⟩ := hb.surjOn (show _ ∈ PadicInt.subring _ from hz)
  rwa [← (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).injective hzy]

/-- `ℤ_v` is compact: the preimage of the closed unit ball of `ℚ_[p]` under `ℚ_v ≃ ℚ_[p]`. -/
instance ratAdicCompletionIntegers_compactSpace (v : HeightOneSpectrum ℤ) :
    CompactSpace (v.adicCompletionIntegers ℚ) := by
  let e := Rat.HeightOneSpectrum.adicCompletion.padicEquiv v
  have hs : (v.adicCompletionIntegers ℚ : Set (v.adicCompletion ℚ)) =
      e.toHomeomorph ⁻¹' Metric.closedBall 0 1 := by
    ext x
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
    exact mem_ratAdicCompletionIntegers_iff v x
  have hc : IsCompact (v.adicCompletionIntegers ℚ : Set (v.adicCompletion ℚ)) := by
    rw [hs]
    exact e.toHomeomorph.isCompact_preimage.2 (isCompact_closedBall 0 1)
  exact isCompact_iff_compactSpace.mp hc

/-- The finite adèles `𝔸ᶠ_ℚ` are locally compact. -/
instance ratFiniteAdeleRing_locallyCompactSpace :
    LocallyCompactSpace (FiniteAdeleRing ℤ ℚ) :=
  haveI : Fact (∀ v : HeightOneSpectrum ℤ,
      IsOpen (v.adicCompletionIntegers ℚ : Set (v.adicCompletion ℚ))) :=
    ⟨fun _ ↦ Valued.isOpen_valuationSubring _⟩
  haveI : WeaklyLocallyCompactSpace (FiniteAdeleRing ℤ ℚ) :=
    inferInstanceAs (WeaklyLocallyCompactSpace
      (Πʳ v : HeightOneSpectrum ℤ, [v.adicCompletion ℚ, v.adicCompletionIntegers ℚ]))
  inferInstance

/-- The finite idèles `GL_1(𝔸_ℚ^∞) = (𝔸ᶠ_ℚ)ˣ`, a locally compact Hausdorff group, with the Borel
σ-algebra and a Haar measure. -/
def FinIdele : Type := (FiniteAdeleRing ℤ ℚ)ˣ

instance : CommGroup FinIdele := inferInstanceAs (CommGroup (FiniteAdeleRing ℤ ℚ)ˣ)
instance : TopologicalSpace FinIdele := inferInstanceAs (TopologicalSpace (FiniteAdeleRing ℤ ℚ)ˣ)
instance : IsTopologicalGroup FinIdele :=
  inferInstanceAs (IsTopologicalGroup (FiniteAdeleRing ℤ ℚ)ˣ)
instance : T2Space (FiniteAdeleRing ℤ ℚ) :=
  inferInstanceAs (T2Space
    (Πʳ v : HeightOneSpectrum ℤ, [v.adicCompletion ℚ, v.adicCompletionIntegers ℚ]))
instance : T2Space FinIdele := inferInstanceAs (T2Space (FiniteAdeleRing ℤ ℚ)ˣ)
instance : LocallyCompactSpace FinIdele :=
  inferInstanceAs (LocallyCompactSpace (FiniteAdeleRing ℤ ℚ)ˣ)
instance : MeasurableSpace FinIdele := borel FinIdele
instance : BorelSpace FinIdele := ⟨rfl⟩
instance : MeasureSpace FinIdele := ⟨Measure.haar⟩
instance : (volume : Measure FinIdele).IsHaarMeasure :=
  inferInstanceAs (Measure.haar : Measure FinIdele).IsHaarMeasure

/-- Witness, uncited — the trivial representation of `GL_1(𝔸_ℚ) = ℝˣ × 𝔸_ℚ^{∞×}` (the automorphic
representation of the trivial idèle class character) as a module over the global Hecke algebra
`H(GL_1(ℝ), O(1)) ⊗ C_c^∞(𝔸_ℚ^{∞×})`: `π_∞(S) = S(1)` on `ℂ`, `π^∞(f) = ∫ f` (Haar measure on the
finite idèles) on `ℂ`. Getz–Hahn, §3.4, p. 18. -/
def trivialGlobalHeckeRep :
    GlobalHeckeRepresentation 𝓘(ℝ, ℝ) ℝˣ FinIdele signSubgroup ℂ ℂ where
  inf := trivialInf
  fin := trivialHecke volume

end NT.Witnesses.NumberTheory.Automorphic.AutomorphicRepresentation
