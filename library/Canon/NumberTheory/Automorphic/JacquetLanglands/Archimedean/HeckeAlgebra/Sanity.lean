import Canon.NumberTheory.Automorphic.JacquetLanglands.Archimedean.HeckeAlgebra
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Topology.Order.Compact
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.ModularCharacter
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique

open MeasureTheory Real.GLTwo Pointwise

noncomputable section

namespace HeckeAlgebraRealSanity

/-- The rotation matrix `[[cos θ, sin θ], [-sin θ, cos θ]]`. -/
def rotMat (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos θ, Real.sin θ; -Real.sin θ, Real.cos θ]

lemma rotMat_mem (θ : ℝ) : rotMat θ ∈ unitary (Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [Unitary.mem_iff]
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [rotMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose] <;>
    nlinarith [Real.cos_sq_add_sin_sq θ]

/-- The rotation by `θ` as an element of `SO(2, ℝ)`. -/
def rot (θ : ℝ) : specialOrthogonal :=
  ⟨Unitary.toUnits ⟨rotMat θ, rotMat_mem θ⟩, Subgroup.mem_inf.2 ⟨⟨_, rfl⟩,
    MonoidHom.mem_ker.2 (Units.ext (show Matrix.det (rotMat θ) = 1 by
      rw [rotMat, Matrix.det_fin_two_of]; linear_combination Real.cos_sq_add_sin_sq θ))⟩⟩

/-- The generator `[[0, 1], [-1, 0]]` of `𝔰𝔬(2)` (derivative of `rot` at `0`). -/
def Jso : LieAlgebra.Orthogonal.so (Fin 2) ℝ :=
  ⟨!![0, 1; -1, 0], (LieAlgebra.Orthogonal.mem_so (Fin 2) ℝ _).2 (by
    ext i j; fin_cases i <;> fin_cases j <;> simp)⟩

/-- The Dirac distribution `f ↦ f(a)`. -/
def dirac (a : GL (Fin 2) ℝ) : CompactlySupportedDistribution where
  toLinearMap := (LinearMap.proj a).comp smoothFunctions.subtype
  exists_bound := ⟨{a}, 0, 1, isCompact_singleton, fun f ⟨F, _, hf, hb⟩ => by
    have h : ‖F (a : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ 1 :=
      (norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := F)).symm.le.trans (hb 0 le_rfl a rfl)
    show ‖f.1 a‖ ≤ 1
    rw [hf]; exact h⟩

/-- The Dirac distribution `f ↦ f(1)` at the identity of `G_R`: compactly supported (on `{1}`),
of order `0`; `ρ(δ₁)` and `λ(δ₁)` are the identity (`rightTranslate_dirac`).
See more: jacquet-langlands-gl2, §5, unnumbered (p. 82). -/
def diracOne : CompactlySupportedDistribution := dirac 1

/-- The standard representation of `O(2, ℝ)` on `ℂ²`. -/
def stdRep : Representation ℂ orthogonal (Fin 2 → ℂ) where
  toFun u := Matrix.toLin' (((u : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofRealHom)
  map_one' := by simp; rfl
  map_mul' u v := by simp [Matrix.map_mul, Matrix.toLin'_mul, Module.End.mul_eq_comp]

/-- The zero space. -/
abbrev Z : Type := Fin 0 → ℂ

/-- `κ_n` sends the rotation by `θ` to `e^{inθ}`. -/
theorem circleCharacter_rot (n : ℤ) (θ : ℝ) :
    circleCharacter n (rot θ) = Complex.exp (n * (θ * Complex.I)) := by
  change ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) ^ n = _
  rw [Complex.exp_int_mul, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

/-- The Lie algebra character `κ_n` sends `[[0, 1], [-1, 0]] = d/dθ rot θ |₀` to `in`. -/
theorem circleLieCharacter_Jso (n : ℤ) : circleLieCharacter n Jso = n * Complex.I := by
  change (n : ℂ) * Complex.I * ((1 : ℝ) : ℂ) = _
  simp

/-- `ρ(δ_a)f(g) = f(ga)`. -/
theorem rightTranslate_dirac (a g : GL (Fin 2) ℝ) (f : smoothFunctions) :
    (dirac a).rightTranslate f g = f.1 (g * a) := rfl

/-- `λ(δ_a)f(g) = f(a⁻¹g)`. -/
theorem leftTranslate_dirac (a g : GL (Fin 2) ℝ) (f : smoothFunctions) :
    (dirac a).leftTranslate f g = f.1 (a⁻¹ * g) := rfl

/-- Smooth functions on `G_R` are continuous. -/
theorem smoothFunctions_continuous (f : smoothFunctions) : Continuous f.1 := by
  obtain ⟨F, hF, hf⟩ := f.2
  have hc : Continuous fun g : GL (Fin 2) ℝ =>
      ((g : Matrix (Fin 2) (Fin 2) ℝ) : Fin 2 → Fin 2 → ℝ) := Units.continuous_val
  rw [show f.1 = F ∘ fun g : GL (Fin 2) ℝ => ((g : Matrix (Fin 2) (Fin 2) ℝ) : Fin 2 → Fin 2 → ℝ)
    from funext hf]
  exact hF.continuousOn.comp_continuous hc fun g => (Matrix.GeneralLinearGroup.det g).ne_zero

/-- The constant `1` is not in `H₁` (`GL(2, ℝ)` is not compact). -/
theorem one_not_mem_hOne : (1 : GL (Fin 2) ℝ → ℂ) ∉ hOne := by
  intro h
  have hc : HasCompactSupport (1 : GL (Fin 2) ℝ → ℂ) :=
    (Submodule.mem_inf.1 (Submodule.mem_inf.1 h).1).2
  have hK : IsCompact (Set.univ : Set (GL (Fin 2) ℝ)) := by
    have h' := hc
    rwa [HasCompactSupport, tsupport, Function.support_one, closure_univ] at h'
  obtain ⟨M, hM⟩ := (hK.image (Units.continuous_val.matrix_elem 0 0)).bddAbove
  have ht : (max M 0 + 1 : ℝ) ≠ 0 := by positivity
  have h1 := hM ⟨Units.map (Matrix.scalar (Fin 2) : ℝ →+* Matrix (Fin 2) (Fin 2) ℝ).toMonoidHom
    (Units.mk0 _ ht), Set.mem_univ _, rfl⟩
  simp at h1
  linarith [le_max_left M 0]

/-- Elements of `H₁` are continuous. -/
theorem hOne_continuous (f : hOne) : Continuous f.1 :=
  smoothFunctions_continuous ⟨f.1, (Submodule.mem_inf.1 (Submodule.mem_inf.1 f.2).1).1⟩

/-- Elements of `H₂` are continuous functions on `O(2, ℝ)`. -/
theorem hTwo_continuous (ξ : hTwo) : Continuous ξ.1 := by
  obtain ⟨ξ, hξ⟩ := ξ
  induction hξ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨W, _, _, σ, w, φ, -, -, hc, rfl⟩ := hx
    exact hc w φ
  | zero => exact continuous_const
  | add x y _ _ hx hy => exact hx.add hy
  | smul c x _ hx => exact hx.const_smul c

/-- The trivial representation of `O(2, ℝ)` on `ℂ` is irreducible. -/
lemma trivial_isIrreducible : (Representation.trivial ℂ orthogonal ℂ).IsIrreducible where
  exists_pair_ne := ⟨⊥, ⊤, fun h => by
    have h1 := congrArg (fun W : Subrepresentation (Representation.trivial ℂ orthogonal ℂ) =>
      (1 : ℂ) ∈ W.toSubmodule) h
    exact one_ne_zero ((Submodule.mem_bot ℂ).1 (h1.mpr Submodule.mem_top))⟩
  eq_bot_or_eq_top W := by
    rcases eq_bot_or_eq_top W.toSubmodule with h | h
    · exact Or.inl (Subrepresentation.toSubmodule_injective h)
    · exact Or.inr (Subrepresentation.toSubmodule_injective h)

/-- `1 ∈ H₂`: the matrix element of the trivial representation of `O(2, ℝ)`. -/
theorem one_mem_hTwo : (1 : orthogonal → ℂ) ∈ hTwo :=
  Submodule.subset_span ⟨ℂ, _, _, Representation.trivial ℂ orthogonal ℂ, 1, LinearMap.id,
    inferInstance, trivial_isIrreducible, fun w φ => by simpa using continuous_const,
    funext fun u => by simp⟩

/-- `M₂(ℝ) = ℝ⁴` is locally compact. -/
instance : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) ℝ) :=
  inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → ℝ))

/-- `M₂(ℝ)` is second countable. -/
instance : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℝ) :=
  inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℝ))

/-- `M₂(ℝ)ᵐᵒᵖ` is locally compact. -/
instance : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) ℝ)ᵐᵒᵖ :=
  MulOpposite.opHomeomorph.symm.isClosedEmbedding.locallyCompactSpace

/-- `M₂(ℝ)ᵐᵒᵖ` is second countable. -/
instance : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℝ)ᵐᵒᵖ :=
  TopologicalSpace.secondCountableTopology_induced _ _ MulOpposite.unop

/-- `GL(2, ℝ) ⊆ M₂(ℝ) × M₂(ℝ)ᵐᵒᵖ` is second countable. -/
instance : SecondCountableTopology (GL (Fin 2) ℝ) :=
  TopologicalSpace.secondCountableTopology_induced _ _
    (Units.embedProduct (Matrix (Fin 2) (Fin 2) ℝ))

/-- `GL(2, ℝ)` is locally compact (closed in `M₂(ℝ) × M₂(ℝ)ᵐᵒᵖ`). -/
instance : LocallyCompactSpace (GL (Fin 2) ℝ) :=
  Units.isClosedEmbedding_embedProduct.locallyCompactSpace

/-- The box `[-1, 1]⁴ ⊆ M₂(ℝ)`. -/
def box : Set (Matrix (Fin 2) (Fin 2) ℝ) := {A | ∀ i j, A i j ∈ Set.Icc (-1 : ℝ) 1}

/-- The box `[-1, 1]⁴` is compact. -/
lemma isCompact_box : IsCompact box := by
  have h := isCompact_univ_pi fun _ : Fin 2 =>
    isCompact_univ_pi fun _ : Fin 2 => (isCompact_Icc : IsCompact (Set.Icc (-1 : ℝ) 1))
  have e : box =
      Set.univ.pi fun _ : Fin 2 => Set.univ.pi fun _ : Fin 2 => Set.Icc (-1 : ℝ) 1 := by
    ext A; exact ⟨fun h i _ j _ => h i j, fun h i j => h i trivial j trivial⟩
  rw [e]; exact h

/-- The orthogonal `2 × 2` real matrices have entries in `[-1, 1]`. -/
lemma unitary_subset_box :
    (unitary (Matrix (Fin 2) (Fin 2) ℝ) : Set (Matrix (Fin 2) (Fin 2) ℝ)) ⊆ box := by
  intro A hA i j
  have h : (star A * A) j j = (1 : Matrix (Fin 2) (Fin 2) ℝ) j j := by
    rw [Unitary.star_mul_self_of_mem hA]
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.one_apply_eq] at h
  have hsq : A i j ^ 2 ≤ 1 := by
    fin_cases i
    · show A 0 j ^ 2 ≤ 1; nlinarith [sq_nonneg (A 0 j), sq_nonneg (A 1 j)]
    · show A 1 j ^ 2 ≤ 1; nlinarith [sq_nonneg (A 0 j), sq_nonneg (A 1 j)]
  constructor <;> nlinarith

/-- The orthogonal `2 × 2` real matrices form a compact set. -/
lemma isCompact_unitary :
    IsCompact (unitary (Matrix (Fin 2) (Fin 2) ℝ) : Set (Matrix (Fin 2) (Fin 2) ℝ)) := by
  refine isCompact_box.of_isClosed_subset ?_ unitary_subset_box
  have h : (unitary (Matrix (Fin 2) (Fin 2) ℝ) : Set (Matrix (Fin 2) (Fin 2) ℝ)) =
      {A | star A * A = 1} ∩ {A | A * star A = 1} := by
    ext A; exact Unitary.mem_iff
  rw [h]
  exact (isClosed_eq (continuous_star.mul continuous_id) continuous_const).inter
    (isClosed_eq (continuous_id.mul continuous_star) continuous_const)

/-- `O(2, ℝ)` is a compact subset of `GL(2, ℝ)`. -/
lemma isCompact_orthogonal : IsCompact (orthogonal : Set (GL (Fin 2) ℝ)) := by
  have : CompactSpace (unitary (Matrix (Fin 2) (Fin 2) ℝ)) :=
    isCompact_iff_compactSpace.1 isCompact_unitary
  rw [orthogonal, MonoidHom.coe_range]
  exact isCompact_range (Units.continuous_iff.2
    ⟨continuous_subtype_val, continuous_star.comp continuous_subtype_val⟩)

/-- `O(2, ℝ)` is compact. -/
instance : CompactSpace orthogonal := isCompact_iff_compactSpace.1 isCompact_orthogonal

section Haar

variable [MeasurableSpace (GL (Fin 2) ℝ)] [BorelSpace (GL (Fin 2) ℝ)]

/-- Under the Borel σ-algebra, `du` is normalised: `vol(O(2, ℝ)) = 1`. -/
theorem orthogonalHaar_univ : (orthogonalHaar : Measure orthogonal) Set.univ = 1 := by
  have h : ∃ ν : Measure orthogonal, ν.IsHaarMeasure ∧ ν Set.univ = 1 :=
    ⟨Measure.haarMeasure ⊤, inferInstance, Measure.haarMeasure_self⟩
  unfold orthogonalHaar
  rw [dif_pos h]
  exact h.choose_spec.2

/-- `du` is a Haar measure. -/
instance : (orthogonalHaar : Measure orthogonal).IsHaarMeasure := by
  have h : ∃ ν : Measure orthogonal, ν.IsHaarMeasure ∧ ν Set.univ = 1 :=
    ⟨Measure.haarMeasure ⊤, inferInstance, Measure.haarMeasure_self⟩
  unfold orthogonalHaar
  rw [dif_pos h]
  exact h.choose_spec.1

/-- `du` is finite. -/
instance : IsFiniteMeasure (orthogonalHaar : Measure orthogonal) :=
  ⟨by rw [orthogonalHaar_univ]; exact ENNReal.one_lt_top⟩

variable (μ : Measure (GL (Fin 2) ℝ)) [μ.IsHaarMeasure]

/-- The zero representation of `H_R` on `V`. -/
def zeroRep (V : Type*) [AddCommGroup V] [Module ℂ V] : HeckeRep μ V :=
  ⟨0, fun _ _ _ => by simp⟩

/-- A Haar measure on `GL(2, ℝ)` is right invariant under `O(2, ℝ)` (the modular character is
trivial on the compact subgroup). -/
lemma map_mul_right_orthogonal (k : orthogonal) :
    Measure.map (· * (k : GL (Fin 2) ℝ)) μ = μ := by
  obtain ⟨K, hK, hK1⟩ := exists_compact_mem_nhds (1 : GL (Fin 2) ℝ)
  set S : Set (GL (Fin 2) ℝ) := K * (orthogonal : Set (GL (Fin 2) ℝ))
  have hS : IsCompact S := hK.mul isCompact_orthogonal
  have hpre : (· * (k : GL (Fin 2) ℝ)) ⁻¹' S = S := by
    ext g
    simp only [Set.mem_preimage, S, Set.mem_mul, SetLike.mem_coe]
    constructor
    · rintro ⟨a, ha, o, ho, h⟩
      exact ⟨a, ha, o * (k : GL (Fin 2) ℝ)⁻¹, mul_mem ho (inv_mem k.2),
        by rw [← mul_assoc, h]; group⟩
    · rintro ⟨a, ha, o, ho, h⟩
      exact ⟨a, ha, o * k, mul_mem ho k.2, by rw [← mul_assoc, h]⟩
  have hpos : μ S ≠ 0 := by
    refine ne_of_gt (lt_of_lt_of_le (μ.measure_pos_of_mem_nhds hK1) (measure_mono ?_))
    intro g hg
    exact ⟨g, hg, 1, one_mem _, mul_one g⟩
  have hfin : μ S ≠ ⊤ := hS.measure_lt_top.ne
  have he := Measure.map_right_mul_eq_modularCharacterFun_smul μ (k : GL (Fin 2) ℝ)
  have hc : (Measure.modularCharacterFun (k : GL (Fin 2) ℝ) : ENNReal) = 1 := by
    have h1 := congrArg (fun ν : Measure (GL (Fin 2) ℝ) => ν S) he
    simp only [Measure.smul_apply] at h1
    rw [Measure.map_apply (measurable_mul_const _) hS.measurableSet, hpre] at h1
    exact ((ENNReal.mul_eq_right hpos hfin).1 h1.symm)
  rw [he, ENNReal.coe_eq_one.1 hc, one_smul]

/-- `∫ f(gk) dg = ∫ f(g) dg` for `k ∈ O(2, ℝ)`. -/
lemma integral_mul_right_orthogonal {f : GL (Fin 2) ℝ → ℂ} (hf : Continuous f) (k : orthogonal) :
    ∫ g, f (g * (k : GL (Fin 2) ℝ)) ∂μ = ∫ g, f g ∂μ := by
  conv_rhs => rw [← map_mul_right_orthogonal μ k]
  rw [integral_map (measurable_mul_const _).aemeasurable hf.aestronglyMeasurable]

omit [MeasurableSpace (GL (Fin 2) ℝ)] [BorelSpace (GL (Fin 2) ℝ)] in
/-- Elements of `H₁` have compact support. -/
lemma hasCompactSupport_of_mem {f : GL (Fin 2) ℝ → ℂ} (hf : f ∈ hOne) : HasCompactSupport f :=
  (Submodule.mem_inf.1 (Submodule.mem_inf.1 hf).1).2

/-- Elements of `H₁` are `μ`-integrable. -/
lemma integrable_of_mem {f : GL (Fin 2) ℝ → ℂ} (hf : f ∈ hOne) : Integrable f μ :=
  (hOne_continuous ⟨f, hf⟩).integrable_of_hasCompactSupport (hasCompactSupport_of_mem hf)

omit [μ.IsHaarMeasure] in
/-- Elements of `H₂` are `du`-integrable. -/
lemma integrable_of_mem_hTwo {ξ : orthogonal → ℂ} (hξ : ξ ∈ hTwo) :
    Integrable ξ orthogonalHaar :=
  (hTwo_continuous ⟨ξ, hξ⟩).integrable_of_hasCompactSupport
    (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (Set.subset_univ _))

/-- `∫ (f₁ ∗ f₂) = ∫ f₁ · ∫ f₂`, and `f₁ ∗ f₂` is integrable. -/
lemma integral_conv {f₁ f₂ : GL (Fin 2) ℝ → ℂ} (h₁ : f₁ ∈ hOne) (h₂ : f₂ ∈ hOne) :
    Integrable (heckeConvolution μ f₁ f₂) μ ∧
    ∫ h, heckeConvolution μ f₁ f₂ h ∂μ = (∫ g, f₁ g ∂μ) * ∫ g, f₂ g ∂μ := by
  have hc : Continuous (Function.uncurry fun (h g : GL (Fin 2) ℝ) => f₁ g * f₂ (g⁻¹ * h)) :=
    ((hOne_continuous ⟨f₁, h₁⟩).comp continuous_snd).mul
      ((hOne_continuous ⟨f₂, h₂⟩).comp ((continuous_snd.inv).mul continuous_fst))
  have hs : HasCompactSupport
      (Function.uncurry fun (h g : GL (Fin 2) ℝ) => f₁ g * f₂ (g⁻¹ * h)) := by
    refine HasCompactSupport.intro (((hasCompactSupport_of_mem h₁).isCompact.mul
      (hasCompactSupport_of_mem h₂).isCompact).prod (hasCompactSupport_of_mem h₁).isCompact) ?_
    rintro ⟨h, g⟩ hx
    by_cases hg : g ∈ tsupport f₁
    · have : g⁻¹ * h ∉ tsupport f₂ := fun h' =>
        hx ⟨⟨g, hg, g⁻¹ * h, h', by group⟩, hg⟩
      simp only [Function.uncurry_apply_pair, image_eq_zero_of_notMem_tsupport this, mul_zero]
    · simp only [Function.uncurry_apply_pair, image_eq_zero_of_notMem_tsupport hg, zero_mul]
  refine ⟨(hc.integrable_of_hasCompactSupport (μ := μ.prod μ) hs).integral_prod_left, ?_⟩
  change ∫ h, (∫ g, f₁ g * f₂ (g⁻¹ * h) ∂μ) ∂μ = _
  rw [integral_integral_swap_of_hasCompactSupport hc hs]
  simp_rw [integral_const_mul, integral_mul_left_eq_self (fun h => f₂ h), integral_mul_const]

/-- `∫ (ξ ∗ f) dg = ∫ ξ du · ∫ f dg`, and `ξ ∗ f` is integrable. -/
lemma integral_convLeft {ξ : orthogonal → ℂ} {f : GL (Fin 2) ℝ → ℂ} (hξ : ξ ∈ hTwo)
    (hf : f ∈ hOne) : Integrable (orthogonalConvLeft ξ f) μ ∧
    ∫ g, orthogonalConvLeft ξ f g ∂μ = (∫ u, ξ u ∂orthogonalHaar) * ∫ g, f g ∂μ := by
  have hc : Continuous (Function.uncurry fun (g : GL (Fin 2) ℝ) (u : orthogonal) =>
      ξ u * f ((u : GL (Fin 2) ℝ)⁻¹ * g)) :=
    ((hTwo_continuous ⟨ξ, hξ⟩).comp continuous_snd).mul ((hOne_continuous ⟨f, hf⟩).comp
      ((continuous_subtype_val.comp continuous_snd).inv.mul continuous_fst))
  have hs : HasCompactSupport (Function.uncurry fun (g : GL (Fin 2) ℝ) (u : orthogonal) =>
      ξ u * f ((u : GL (Fin 2) ℝ)⁻¹ * g)) := by
    refine HasCompactSupport.intro ((isCompact_orthogonal.mul
      (hasCompactSupport_of_mem hf).isCompact).prod isCompact_univ) ?_
    rintro ⟨g, u⟩ hx
    have : (u : GL (Fin 2) ℝ)⁻¹ * g ∉ tsupport f := fun h' =>
      hx ⟨⟨u, u.2, _, h', by group⟩, Set.mem_univ _⟩
    simp only [Function.uncurry_apply_pair, image_eq_zero_of_notMem_tsupport this, mul_zero]
  refine ⟨(hc.integrable_of_hasCompactSupport
    (μ := μ.prod orthogonalHaar) hs).integral_prod_left, ?_⟩
  change ∫ g, (∫ u, ξ u * f ((u : GL (Fin 2) ℝ)⁻¹ * g) ∂orthogonalHaar) ∂μ = _
  rw [integral_integral_swap_of_hasCompactSupport hc hs]
  simp_rw [integral_const_mul, integral_mul_left_eq_self (fun h => f h), integral_mul_const]

/-- `∫ (f ∗ ξ) dg = ∫ f dg · ∫ ξ du` (right `O(2, ℝ)`-invariance of `dg`), and `f ∗ ξ` is
integrable. -/
lemma integral_convRight {f : GL (Fin 2) ℝ → ℂ} {ξ : orthogonal → ℂ} (hf : f ∈ hOne)
    (hξ : ξ ∈ hTwo) : Integrable (orthogonalConvRight f ξ) μ ∧
    ∫ g, orthogonalConvRight f ξ g ∂μ = (∫ g, f g ∂μ) * ∫ u, ξ u ∂orthogonalHaar := by
  have hc : Continuous (Function.uncurry fun (g : GL (Fin 2) ℝ) (u : orthogonal) =>
      f (g * (u : GL (Fin 2) ℝ)⁻¹) * ξ u) :=
    ((hOne_continuous ⟨f, hf⟩).comp (continuous_fst.mul
      (continuous_subtype_val.comp continuous_snd).inv)).mul
      ((hTwo_continuous ⟨ξ, hξ⟩).comp continuous_snd)
  have hs : HasCompactSupport (Function.uncurry fun (g : GL (Fin 2) ℝ) (u : orthogonal) =>
      f (g * (u : GL (Fin 2) ℝ)⁻¹) * ξ u) := by
    refine HasCompactSupport.intro (((hasCompactSupport_of_mem hf).isCompact.mul
      isCompact_orthogonal).prod isCompact_univ) ?_
    rintro ⟨g, u⟩ hx
    have : g * (u : GL (Fin 2) ℝ)⁻¹ ∉ tsupport f := fun h' =>
      hx ⟨⟨_, h', u, u.2, by group⟩, Set.mem_univ _⟩
    simp only [Function.uncurry_apply_pair, image_eq_zero_of_notMem_tsupport this, zero_mul]
  refine ⟨(hc.integrable_of_hasCompactSupport
    (μ := μ.prod orthogonalHaar) hs).integral_prod_left, ?_⟩
  change ∫ g, (∫ u, f (g * (u : GL (Fin 2) ℝ)⁻¹) * ξ u ∂orthogonalHaar) ∂μ = _
  rw [integral_integral_swap_of_hasCompactSupport hc hs]
  have hr : ∀ u : orthogonal, ∫ g, f (g * (u : GL (Fin 2) ℝ)⁻¹) ∂μ = ∫ g, f g ∂μ := fun u =>
    integral_mul_right_orthogonal μ (hOne_continuous ⟨f, hf⟩) u⁻¹
  simp_rw [integral_mul_const, hr, integral_const_mul]

omit [μ.IsHaarMeasure] in
/-- `∫ (ξ₁ ∗ ξ₂) du = ∫ ξ₁ du · ∫ ξ₂ du`. -/
lemma integral_convOrth {ξ₁ ξ₂ : orthogonal → ℂ} (h₁ : ξ₁ ∈ hTwo) (h₂ : ξ₂ ∈ hTwo) :
    ∫ u, heckeConvolution orthogonalHaar ξ₁ ξ₂ u ∂orthogonalHaar =
      (∫ u, ξ₁ u ∂orthogonalHaar) * ∫ u, ξ₂ u ∂orthogonalHaar := by
  have hc : Continuous (Function.uncurry fun (u v : orthogonal) => ξ₁ v * ξ₂ (v⁻¹ * u)) :=
    ((hTwo_continuous ⟨ξ₁, h₁⟩).comp continuous_snd).mul
      ((hTwo_continuous ⟨ξ₂, h₂⟩).comp ((continuous_snd.inv).mul continuous_fst))
  have hs : HasCompactSupport
      (Function.uncurry fun (u v : orthogonal) => ξ₁ v * ξ₂ (v⁻¹ * u)) :=
    isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (Set.subset_univ _)
  change ∫ u, (∫ v, ξ₁ v * ξ₂ (v⁻¹ * u) ∂orthogonalHaar) ∂orthogonalHaar = _
  rw [integral_integral_swap_of_hasCompactSupport hc hs]
  simp_rw [integral_const_mul, integral_mul_left_eq_self (fun u => ξ₂ u), integral_mul_const]

omit [μ.IsHaarMeasure] in
/-- `(0, ξ) ∗ (f, 0) = (ξ ∗ f, 0)`: the `H₂ × H₁` product is JL's `ξ ∗ f`. -/
theorem heckeMul_hTwo_hOne (ξ : orthogonal → ℂ) (f : GL (Fin 2) ℝ → ℂ) :
    heckeMul μ (0, ξ) (f, 0) = (orthogonalConvLeft ξ f, 0) :=
  Prod.ext (funext fun g => by simp [heckeMul, orthogonalConvRight])
    (funext fun u => by simp [heckeMul])

omit [μ.IsHaarMeasure] in
/-- `(f₁, 0) ∗ (f₂, 0) = (f₁ ∗ f₂, 0)`: on `H₁` the product is convolution on `G_R`. -/
theorem heckeMul_hOne_hOne (f₁ f₂ : GL (Fin 2) ℝ → ℂ) :
    heckeMul μ (f₁, 0) (f₂, 0) = (heckeConvolution μ f₁ f₂, 0) :=
  Prod.ext (funext fun g => by simp [heckeMul, orthogonalConvLeft, orthogonalConvRight])
    (funext fun u => by simp [heckeMul])

omit [MeasurableSpace (GL (Fin 2) ℝ)] [BorelSpace (GL (Fin 2) ℝ)] in
/-- `(0, 1) ∈ H_R`: the normalised Haar measure `du` of `O(2, ℝ)`. -/
theorem zero_one_mem_heckeAlgebra : ((0 : GL (Fin 2) ℝ → ℂ), (1 : orthogonal → ℂ)) ∈ heckeAlgebra :=
  Submodule.mem_prod.2 ⟨zero_mem _, one_mem_hTwo⟩

omit [MeasurableSpace (GL (Fin 2) ℝ)] [BorelSpace (GL (Fin 2) ℝ)] in
/-- `(1, 0) ∉ H_R`: the measure `dg` itself is not in `H_R` (`1` is not compactly supported). -/
theorem one_zero_not_mem_heckeAlgebra :
    ((1 : GL (Fin 2) ℝ → ℂ), (0 : orthogonal → ℂ)) ∉ heckeAlgebra :=
  fun h => one_not_mem_hOne (Submodule.mem_prod.1 h).1

/-- `(f, ξ) ↦ ∫ f dμ + ∫ ξ du` on `H_R`. -/
def integralMap : heckeAlgebra →ₗ[ℂ] ℂ where
  toFun a := (∫ g, a.1.1 g ∂μ) + ∫ u, a.1.2 u ∂orthogonalHaar
  map_add' a b := by
    have ha := Submodule.mem_prod.1 a.2
    have hb := Submodule.mem_prod.1 b.2
    simp only [Submodule.coe_add, Prod.fst_add, Prod.snd_add]
    rw [integral_add' (integrable_of_mem μ ha.1) (integrable_of_mem μ hb.1),
      integral_add' (integrable_of_mem_hTwo ha.2) (integrable_of_mem_hTwo hb.2)]
    ring
  map_smul' c a := by
    simp only [SetLike.val_smul, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
      integral_const_mul, RingHom.id_apply]
    ring

/-- For `μ` Haar, integration `(f, ξ) ↦ ∫ f dμ + ∫ ξ du` is multiplicative on `H_R`:
`∫ (a ∗ b) = ∫ a · ∫ b` (Fubini, left invariance of `dg` and `du`, right invariance of `dg` under
`O(2, ℝ)`). -/
theorem integralMap_mul (a b : heckeAlgebra) (hab : heckeMul μ a b ∈ heckeAlgebra) :
    integralMap μ ⟨_, hab⟩ = integralMap μ a * integralMap μ b := by
  obtain ⟨⟨f₁, ξ₁⟩, ha⟩ := a
  obtain ⟨⟨f₂, ξ₂⟩, hb⟩ := b
  obtain ⟨hf₁, hξ₁⟩ := Submodule.mem_prod.1 ha
  obtain ⟨hf₂, hξ₂⟩ := Submodule.mem_prod.1 hb
  obtain ⟨i₁, e₁⟩ := integral_conv μ hf₁ hf₂
  obtain ⟨i₂, e₂⟩ := integral_convLeft μ hξ₁ hf₂
  obtain ⟨i₃, e₃⟩ := integral_convRight μ hf₁ hξ₂
  change (∫ g, (heckeConvolution μ f₁ f₂ + orthogonalConvLeft ξ₁ f₂ +
      orthogonalConvRight f₁ ξ₂) g ∂μ) +
    ∫ u, heckeConvolution orthogonalHaar ξ₁ ξ₂ u ∂orthogonalHaar =
    ((∫ g, f₁ g ∂μ) + ∫ u, ξ₁ u ∂orthogonalHaar) * ((∫ g, f₂ g ∂μ) + ∫ u, ξ₂ u ∂orthogonalHaar)
  rw [integral_add' (i₁.add i₂) i₃, integral_add' i₁ i₂, e₁, e₂, e₃,
    integral_convOrth hξ₁ hξ₂]
  ring

/-- The trivial representation of `G_R` on `ℂ` integrated to `H_R` against the Haar measure `μ`:
`π(f, ξ) = ∫ f(g) dg + ∫ ξ(u) du` (Jacquet–Langlands §5, p. 77: `π(f) = ∫ f(g) π(g) dg`).
See more: jacquet-langlands-gl2, conditions (5.1)-(5.3) (p. 77). -/
def trivialHeckeRep : HeckeRep μ ℂ where
  act := (Algebra.linearMap ℂ (Module.End ℂ ℂ)).comp (integralMap μ)
  map_mul a b hab := by
    simp only [LinearMap.comp_apply, Algebra.linearMap_apply, ← map_mul]
    exact congrArg _ (integralMap_mul μ a b hab)

/-- `π(0, 1) = vol(O(2, ℝ)) = 1`: the integrated trivial representation is not zero. -/
theorem trivialHeckeRep_act_zero_one :
    (trivialHeckeRep μ).act ⟨_, zero_one_mem_heckeAlgebra⟩ = 1 := by
  change algebraMap ℂ (Module.End ℂ ℂ) ((∫ g, (0 : GL (Fin 2) ℝ → ℂ) g ∂μ) +
    ∫ u, (1 : orthogonal → ℂ) u ∂orthogonalHaar) = 1
  simp [Measure.real, orthogonalHaar_univ]

omit [MeasurableSpace (GL (Fin 2) ℝ)] [BorelSpace (GL (Fin 2) ℝ)] in
/-- `ξ_σ(1) = dim(σ)² = 4` for the standard representation of `O(2, ℝ)` on `ℂ²`. -/
theorem characterIdempotent_stdRep_one : characterIdempotent stdRep 1 = 4 := by
  simp only [characterIdempotent, inv_one, map_one, LinearMap.trace_one, Module.finrank_fin_fun]
  norm_num

omit [MeasurableSpace (GL (Fin 2) ℝ)] [BorelSpace (GL (Fin 2) ℝ)] in
/-- The empty family gives the elementary idempotent `0`. -/
theorem isElementaryIdempotent_zero : IsElementaryIdempotent 0 :=
  ⟨0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    by intro i; exact i.elim0, by simp⟩

/-- The zero representation of `H_R` on the zero space is admissible. -/
theorem zeroRep_isAdmissible : (zeroRep μ Z).IsAdmissible := by
  refine ⟨eq_top_iff.2 fun x _ => ?_, fun _ _ => inferInstance,
    fun _ _ _ _ ℓ => ⟨0, fun _ _ _ _ _ _ => ?_⟩⟩
  · rw [Subsingleton.elim x 0]
    exact zero_mem _
  · simp [zeroRep]
    exact (congrArg ℓ (Subsingleton.elim _ 0)).trans (map_zero ℓ)

/-- The zero action on `ℂ` is not admissible: (5.1) fails. -/
theorem zeroRep_not_isAdmissible : ¬ (zeroRep μ ℂ).IsAdmissible := by
  rintro ⟨h, -⟩
  unfold Module.IsNondegenerate at h
  rw [eq_top_iff] at h
  have h1 := h (AddSubmonoid.mem_top (1 : ℂ))
  have h2 : (1 : ℂ) = 0 := by
    generalize (1 : ℂ) = x at h1 ⊢
    induction h1 using AddSubmonoid.closure_induction with
    | mem x hx => obtain ⟨p, rfl⟩ := hx; simp [zeroRep]
    | zero => rfl
    | add x y _ _ hx hy => rw [hx, hy, add_zero]
  exact one_ne_zero h2

/-- The zero representation on the zero space is its own contragredient (for `B = 0`). -/
theorem zeroRep_isContragredient : (zeroRep μ Z).IsContragredient (zeroRep μ Z) 0 :=
  ⟨zeroRep_isAdmissible μ, zeroRep_isAdmissible μ, fun _ _ => Subsingleton.elim _ _,
    fun _ _ => Subsingleton.elim _ _, fun _ _ _ _ => by simp⟩

omit [MeasurableSpace (GL (Fin 2) ℝ)] [BorelSpace (GL (Fin 2) ℝ)] in
/-- `ǎ̌ = a`: the inversion `a ↦ ǎ` is an involution. -/
theorem heckeCheck_heckeCheck (a : (GL (Fin 2) ℝ → ℂ) × (orthogonal → ℂ)) :
    heckeCheck (heckeCheck a) = a := by
  simp only [heckeCheck, inv_inv]

/-- The zero action on `ℂ` is not contragredient to itself for multiplication as the pairing:
it is not admissible. -/
theorem zeroRep_complex_not_isContragredient :
    ¬ (zeroRep μ ℂ).IsContragredient (zeroRep μ ℂ) (LinearMap.mul ℂ ℂ) :=
  fun h => zeroRep_not_isAdmissible μ h.1

/-- On the zero space the zero function is a matrix coefficient. -/
theorem isMatrixCoefficient_zero (v v' : Z) : (zeroRep μ Z).IsMatrixCoefficient 0 v v' 0 :=
  ⟨continuous_const, fun f => by simp⟩

/-- The matrix coefficient is a continuous function. -/
theorem matrixCoefficient_continuous {V V' : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup V'] [Module ℂ V'] (ρ : HeckeRep μ V) (B : V →ₗ[ℂ] V' →ₗ[ℂ] ℂ) (v : V)
    (v' : V') : Continuous (ρ.matrixCoefficient B v v') := by
  unfold HeckeRep.matrixCoefficient
  split_ifs with h
  · exact h.choose_spec.1
  · exact continuous_const

/-- The constant `1` is a matrix coefficient of the integrated trivial representation, for the
pairing `B(z, w) = zw` and `v = v' = 1`: `π(f)1 = ∫ f dg`. -/
theorem trivialHeckeRep_isMatrixCoefficient_one :
    (trivialHeckeRep μ).IsMatrixCoefficient (LinearMap.mul ℂ ℂ) 1 1 1 := by
  refine ⟨continuous_const, fun f => ?_⟩
  change (algebraMap ℂ (Module.End ℂ ℂ) ((∫ g, f.1 g ∂μ) +
    ∫ u, (0 : orthogonal → ℂ) u ∂orthogonalHaar)) 1 * 1 = _
  simp only [Pi.zero_apply, integral_zero, add_zero, Module.algebraMap_end_apply, smul_eq_mul,
    mul_one, Pi.one_apply]

end Haar

end HeckeAlgebraRealSanity
