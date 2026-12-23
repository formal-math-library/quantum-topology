import Canon.NumberTheory.Automorphic.JacquetLanglands.Archimedean.HeckeAlgebra
import Canon.NumberTheory.Automorphic.JacquetLanglands.Archimedean.HeckeAlgebra.Sanity
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.ModularCharacter
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique

noncomputable section

open MeasureTheory Real.GLTwo Pointwise

namespace NT.Witnesses.NumberTheory.Automorphic.JacquetLanglands.Archimedean.HeckeAlgebra

/-- `GL(2, ℝ)`. -/
abbrev G : Type := GL (Fin 2) ℝ

/-- `M₂(ℝ)`. -/
abbrev M : Type := Matrix (Fin 2) (Fin 2) ℝ

/-- `M₂(ℝ) = ℝ⁴` is locally compact. -/
instance : LocallyCompactSpace M := inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → ℝ))

/-- `M₂(ℝ)` is second countable. -/
instance : SecondCountableTopology M :=
  inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℝ))

/-- `M₂(ℝ)ᵐᵒᵖ` is locally compact. -/
instance : LocallyCompactSpace Mᵐᵒᵖ :=
  MulOpposite.opHomeomorph.symm.isClosedEmbedding.locallyCompactSpace

/-- `M₂(ℝ)ᵐᵒᵖ` is second countable. -/
instance : SecondCountableTopology Mᵐᵒᵖ :=
  TopologicalSpace.secondCountableTopology_induced _ _ MulOpposite.unop

/-- `GL(2, ℝ) ⊆ M₂(ℝ) × M₂(ℝ)ᵐᵒᵖ` is second countable. -/
instance : SecondCountableTopology G :=
  TopologicalSpace.secondCountableTopology_induced _ _ (Units.embedProduct M)

/-- `GL(2, ℝ)` is locally compact (closed in `M₂(ℝ) × M₂(ℝ)ᵐᵒᵖ`). -/
instance : LocallyCompactSpace G := Units.isClosedEmbedding_embedProduct.locallyCompactSpace

/-- The Borel σ-algebra on `GL(2, ℝ)`. -/
instance : MeasurableSpace G := borel G

/-- The σ-algebra of `GL(2, ℝ)` is Borel. -/
instance : BorelSpace G := ⟨rfl⟩

/-- The Haar measure `dg` on `GL(2, ℝ)`. -/
abbrev dg : Measure G := Measure.haar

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
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose] at h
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

/-- `O(2, ℝ) → GL(2, ℝ)` is continuous. -/
lemma continuous_toUnits : Continuous (Unitary.toUnits (R := Matrix (Fin 2) (Fin 2) ℝ)) :=
  Units.continuous_iff.2 ⟨continuous_subtype_val, continuous_star.comp continuous_subtype_val⟩

/-- `O(2, ℝ)` is a compact subset of `GL(2, ℝ)`. -/
lemma isCompact_orthogonal : IsCompact (orthogonal : Set G) := by
  have : CompactSpace (unitary (Matrix (Fin 2) (Fin 2) ℝ)) :=
    isCompact_iff_compactSpace.1 isCompact_unitary
  rw [orthogonal, MonoidHom.coe_range]
  exact isCompact_range continuous_toUnits

/-- `O(2, ℝ)` is compact. -/
instance : CompactSpace orthogonal := isCompact_iff_compactSpace.1 isCompact_orthogonal

/-- `dg` is right invariant under `O(2, ℝ)`: the modular character is trivial on it. -/
lemma map_mul_right_orthogonal (k : orthogonal) : Measure.map (· * (k : G)) dg = dg := by
  obtain ⟨K, hK, hK1⟩ := exists_compact_mem_nhds (1 : G)
  set S : Set G := K * (orthogonal : Set G)
  have hS : IsCompact S := hK.mul isCompact_orthogonal
  have hpre : (· * (k : G)) ⁻¹' S = S := by
    ext g
    simp only [Set.mem_preimage, S, Set.mem_mul, SetLike.mem_coe]
    constructor
    · rintro ⟨a, ha, o, ho, h⟩
      exact ⟨a, ha, o * (k : G)⁻¹, mul_mem ho (inv_mem k.2), by rw [← mul_assoc, h]; group⟩
    · rintro ⟨a, ha, o, ho, h⟩
      exact ⟨a, ha, o * k, mul_mem ho k.2, by rw [← mul_assoc, h]⟩
  have hpos : dg S ≠ 0 := by
    refine ne_of_gt (lt_of_lt_of_le (dg.measure_pos_of_mem_nhds hK1) (measure_mono ?_))
    intro g hg
    exact ⟨g, hg, 1, one_mem _, mul_one g⟩
  have hfin : dg S ≠ ⊤ := hS.measure_lt_top.ne
  have he := Measure.map_right_mul_eq_modularCharacterFun_smul dg (k : G)
  have hc : (Measure.modularCharacterFun (k : G) : ENNReal) = 1 := by
    have h1 := congrArg (fun ν : Measure G => ν S) he
    simp only [Measure.smul_apply] at h1
    rw [Measure.map_apply (measurable_mul_const _) hS.measurableSet, hpre] at h1
    exact ((ENNReal.mul_eq_right hpos hfin).1 h1.symm)
  rw [he, ENNReal.coe_eq_one.1 hc, one_smul]

/-- `∫ f(gk) dg = ∫ f(g) dg` for `k ∈ O(2, ℝ)`. -/
lemma integral_mul_right_orthogonal {f : G → ℂ} (hf : Continuous f) (k : orthogonal) :
    ∫ g, f (g * (k : G)) ∂dg = ∫ g, f g ∂dg := by
  conv_rhs => rw [← map_mul_right_orthogonal k]
  rw [integral_map (measurable_mul_const _).aemeasurable hf.aestronglyMeasurable]

/-- `du` is finite and left invariant (in both cases of its definition). -/
lemma orthogonalHaar_facts : IsFiniteMeasure (orthogonalHaar : Measure orthogonal) ∧
    (orthogonalHaar : Measure orthogonal).IsMulLeftInvariant := by
  unfold orthogonalHaar
  split_ifs with h
  · obtain ⟨h1, h2⟩ := h.choose_spec
    exact ⟨⟨by rw [h2]; exact ENNReal.one_lt_top⟩, h1.toIsMulLeftInvariant⟩
  · exact ⟨inferInstance, ⟨fun _ => by simp⟩⟩

/-- `du` is finite. -/
instance : IsFiniteMeasure (orthogonalHaar : Measure orthogonal) := orthogonalHaar_facts.1

/-- `du` is left invariant. -/
instance : (orthogonalHaar : Measure orthogonal).IsMulLeftInvariant := orthogonalHaar_facts.2

/-- Elements of `H₁` have compact support. -/
lemma hasCompactSupport_of_mem {f : G → ℂ} (hf : f ∈ hOne) : HasCompactSupport f :=
  (Submodule.mem_inf.1 (Submodule.mem_inf.1 hf).1).2

/-- Elements of `H₁` are continuous. -/
lemma continuous_of_mem {f : G → ℂ} (hf : f ∈ hOne) : Continuous f :=
  HeckeAlgebraRealSanity.hOne_continuous ⟨f, hf⟩

/-- Elements of `H₂` are continuous. -/
lemma continuous_of_mem_hTwo {ξ : orthogonal → ℂ} (hξ : ξ ∈ hTwo) : Continuous ξ :=
  HeckeAlgebraRealSanity.hTwo_continuous ⟨ξ, hξ⟩

/-- Elements of `H₁` are `dg`-integrable. -/
lemma integrable_of_mem {f : G → ℂ} (hf : f ∈ hOne) : Integrable f dg :=
  (continuous_of_mem hf).integrable_of_hasCompactSupport (hasCompactSupport_of_mem hf)

/-- Elements of `H₂` are `du`-integrable. -/
lemma integrable_of_mem_hTwo {ξ : orthogonal → ℂ} (hξ : ξ ∈ hTwo) :
    Integrable ξ orthogonalHaar :=
  (continuous_of_mem_hTwo hξ).integrable_of_hasCompactSupport
    (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (Set.subset_univ _))

/-- `∫ (f₁ ∗ f₂) = ∫ f₁ · ∫ f₂`, and `f₁ ∗ f₂` is integrable. -/
lemma integral_conv {f₁ f₂ : G → ℂ} (h₁ : f₁ ∈ hOne) (h₂ : f₂ ∈ hOne) :
    Integrable (heckeConvolution dg f₁ f₂) dg ∧
    ∫ h, heckeConvolution dg f₁ f₂ h ∂dg = (∫ g, f₁ g ∂dg) * ∫ g, f₂ g ∂dg := by
  have hc : Continuous (Function.uncurry fun (h g : G) => f₁ g * f₂ (g⁻¹ * h)) :=
    ((continuous_of_mem h₁).comp continuous_snd).mul
      ((continuous_of_mem h₂).comp ((continuous_snd.inv).mul continuous_fst))
  have hs : HasCompactSupport (Function.uncurry fun (h g : G) => f₁ g * f₂ (g⁻¹ * h)) := by
    refine HasCompactSupport.intro (((hasCompactSupport_of_mem h₁).isCompact.mul
      (hasCompactSupport_of_mem h₂).isCompact).prod (hasCompactSupport_of_mem h₁).isCompact) ?_
    rintro ⟨h, g⟩ hx
    by_cases hg : g ∈ tsupport f₁
    · have : g⁻¹ * h ∉ tsupport f₂ := fun h' =>
        hx ⟨⟨g, hg, g⁻¹ * h, h', by group⟩, hg⟩
      simp [image_eq_zero_of_notMem_tsupport this]
    · simp [image_eq_zero_of_notMem_tsupport hg]
  refine ⟨(hc.integrable_of_hasCompactSupport (μ := dg.prod dg) hs).integral_prod_left, ?_⟩
  change ∫ h, (∫ g, f₁ g * f₂ (g⁻¹ * h) ∂dg) ∂dg = _
  rw [integral_integral_swap_of_hasCompactSupport hc hs]
  simp_rw [integral_const_mul, integral_mul_left_eq_self (fun h => f₂ h), integral_mul_const]

/-- `∫ (ξ ∗ f) dg = ∫ ξ du · ∫ f dg`, and `ξ ∗ f` is integrable. -/
lemma integral_convLeft {ξ : orthogonal → ℂ} {f : G → ℂ} (hξ : ξ ∈ hTwo) (hf : f ∈ hOne) :
    Integrable (orthogonalConvLeft ξ f) dg ∧
    ∫ g, orthogonalConvLeft ξ f g ∂dg = (∫ u, ξ u ∂orthogonalHaar) * ∫ g, f g ∂dg := by
  have hc : Continuous (Function.uncurry fun (g : G) (u : orthogonal) =>
      ξ u * f ((u : G)⁻¹ * g)) :=
    ((continuous_of_mem_hTwo hξ).comp continuous_snd).mul ((continuous_of_mem hf).comp
      ((continuous_subtype_val.comp continuous_snd).inv.mul continuous_fst))
  have hs : HasCompactSupport (Function.uncurry fun (g : G) (u : orthogonal) =>
      ξ u * f ((u : G)⁻¹ * g)) := by
    refine HasCompactSupport.intro ((isCompact_orthogonal.mul
      (hasCompactSupport_of_mem hf).isCompact).prod isCompact_univ) ?_
    rintro ⟨g, u⟩ hx
    have : (u : G)⁻¹ * g ∉ tsupport f := fun h' =>
      hx ⟨⟨u, u.2, _, h', by group⟩, Set.mem_univ _⟩
    simp [image_eq_zero_of_notMem_tsupport this]
  refine ⟨(hc.integrable_of_hasCompactSupport (μ := dg.prod orthogonalHaar) hs).integral_prod_left,
    ?_⟩
  change ∫ g, (∫ u, ξ u * f ((u : G)⁻¹ * g) ∂orthogonalHaar) ∂dg = _
  rw [integral_integral_swap_of_hasCompactSupport hc hs]
  simp_rw [integral_const_mul, integral_mul_left_eq_self (fun h => f h), integral_mul_const]

/-- `∫ (f ∗ ξ) dg = ∫ f dg · ∫ ξ du`, and `f ∗ ξ` is integrable. -/
lemma integral_convRight {f : G → ℂ} {ξ : orthogonal → ℂ} (hf : f ∈ hOne) (hξ : ξ ∈ hTwo) :
    Integrable (orthogonalConvRight f ξ) dg ∧
    ∫ g, orthogonalConvRight f ξ g ∂dg = (∫ g, f g ∂dg) * ∫ u, ξ u ∂orthogonalHaar := by
  have hc : Continuous (Function.uncurry fun (g : G) (u : orthogonal) =>
      f (g * (u : G)⁻¹) * ξ u) :=
    ((continuous_of_mem hf).comp (continuous_fst.mul
      (continuous_subtype_val.comp continuous_snd).inv)).mul
      ((continuous_of_mem_hTwo hξ).comp continuous_snd)
  have hs : HasCompactSupport (Function.uncurry fun (g : G) (u : orthogonal) =>
      f (g * (u : G)⁻¹) * ξ u) := by
    refine HasCompactSupport.intro (((hasCompactSupport_of_mem hf).isCompact.mul
      isCompact_orthogonal).prod isCompact_univ) ?_
    rintro ⟨g, u⟩ hx
    have : g * (u : G)⁻¹ ∉ tsupport f := fun h' =>
      hx ⟨⟨_, h', u, u.2, by group⟩, Set.mem_univ _⟩
    simp [image_eq_zero_of_notMem_tsupport this]
  refine ⟨(hc.integrable_of_hasCompactSupport (μ := dg.prod orthogonalHaar) hs).integral_prod_left,
    ?_⟩
  change ∫ g, (∫ u, f (g * (u : G)⁻¹) * ξ u ∂orthogonalHaar) ∂dg = _
  rw [integral_integral_swap_of_hasCompactSupport hc hs]
  have hr : ∀ u : orthogonal, ∫ g, f (g * (u : G)⁻¹) ∂dg = ∫ g, f g ∂dg := fun u =>
    integral_mul_right_orthogonal (continuous_of_mem hf) u⁻¹
  simp_rw [integral_mul_const, hr, integral_const_mul]

/-- `∫ (ξ₁ ∗ ξ₂) du = ∫ ξ₁ du · ∫ ξ₂ du`. -/
lemma integral_convOrth {ξ₁ ξ₂ : orthogonal → ℂ} (h₁ : ξ₁ ∈ hTwo) (h₂ : ξ₂ ∈ hTwo) :
    ∫ u, heckeConvolution orthogonalHaar ξ₁ ξ₂ u ∂orthogonalHaar =
      (∫ u, ξ₁ u ∂orthogonalHaar) * ∫ u, ξ₂ u ∂orthogonalHaar := by
  have hc : Continuous (Function.uncurry fun (u v : orthogonal) => ξ₁ v * ξ₂ (v⁻¹ * u)) :=
    ((continuous_of_mem_hTwo h₁).comp continuous_snd).mul
      ((continuous_of_mem_hTwo h₂).comp ((continuous_snd.inv).mul continuous_fst))
  have hs : HasCompactSupport (Function.uncurry fun (u v : orthogonal) => ξ₁ v * ξ₂ (v⁻¹ * u)) :=
    isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (Set.subset_univ _)
  change ∫ u, (∫ v, ξ₁ v * ξ₂ (v⁻¹ * u) ∂orthogonalHaar) ∂orthogonalHaar = _
  rw [integral_integral_swap_of_hasCompactSupport hc hs]
  simp_rw [integral_const_mul, integral_mul_left_eq_self (fun u => ξ₂ u), integral_mul_const]

/-- `(f, ξ) ↦ ∫ f dg + ∫ ξ du` on `H_R`. -/
def integralMap : heckeAlgebra →ₗ[ℂ] ℂ where
  toFun a := (∫ g, a.1.1 g ∂dg) + ∫ u, a.1.2 u ∂orthogonalHaar
  map_add' a b := by
    have ha := Submodule.mem_prod.1 a.2
    have hb := Submodule.mem_prod.1 b.2
    simp only [Submodule.coe_add, Prod.fst_add, Prod.snd_add]
    rw [integral_add' (integrable_of_mem ha.1) (integrable_of_mem hb.1),
      integral_add' (integrable_of_mem_hTwo ha.2) (integrable_of_mem_hTwo hb.2)]
    ring
  map_smul' c a := by
    simp only [SetLike.val_smul, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
      integral_const_mul, RingHom.id_apply]
    ring

/-- `∫` is multiplicative on `H_R`: `∫ (a ∗ b) = ∫ a · ∫ b`. -/
lemma integralMap_mul (a b : heckeAlgebra) (hab : heckeMul dg a b ∈ heckeAlgebra) :
    integralMap ⟨_, hab⟩ = integralMap a * integralMap b := by
  obtain ⟨⟨f₁, ξ₁⟩, ha⟩ := a
  obtain ⟨⟨f₂, ξ₂⟩, hb⟩ := b
  obtain ⟨hf₁, hξ₁⟩ := Submodule.mem_prod.1 ha
  obtain ⟨hf₂, hξ₂⟩ := Submodule.mem_prod.1 hb
  obtain ⟨i₁, e₁⟩ := integral_conv hf₁ hf₂
  obtain ⟨i₂, e₂⟩ := integral_convLeft hξ₁ hf₂
  obtain ⟨i₃, e₃⟩ := integral_convRight hf₁ hξ₂
  change (∫ g, (heckeConvolution dg f₁ f₂ + orthogonalConvLeft ξ₁ f₂ +
      orthogonalConvRight f₁ ξ₂) g ∂dg) +
    ∫ u, heckeConvolution orthogonalHaar ξ₁ ξ₂ u ∂orthogonalHaar =
    ((∫ g, f₁ g ∂dg) + ∫ u, ξ₁ u ∂orthogonalHaar) * ((∫ g, f₂ g ∂dg) + ∫ u, ξ₂ u ∂orthogonalHaar)
  rw [integral_add' (i₁.add i₂) i₃, integral_add' i₁ i₂, e₁, e₂, e₃,
    integral_convOrth hξ₁ hξ₂]
  ring

/-- The trivial representation of `GL(2, ℝ)` on `ℂ` integrated to `H_R` against the Haar measure:
`π(f, ξ) = ∫ f(g) · 1 dg + ∫ ξ(u) · 1 du`, Jacquet–Langlands §5 (p. 77), `π(f) = ∫ f(g) π(g) dg`
for `π` the trivial (one-dimensional, admissible) representation of `G_R`.
See more: jacquet-langlands-gl2, conditions (5.1)-(5.3) (p. 77).
Catalogue: nt-def-admissible-representation-9. -/
def trivialHeckeRep : HeckeRep dg ℂ where
  act := (Algebra.linearMap ℂ (Module.End ℂ ℂ)).comp integralMap
  map_mul a b hab := by
    simp only [LinearMap.comp_apply, Algebra.linearMap_apply, ← map_mul]
    exact congrArg _ (integralMap_mul a b hab)

/-- The trivial representation of `O(2, ℝ)` on `ℂ` is irreducible. -/
instance : (Representation.trivial ℂ orthogonal ℂ).IsIrreducible where
  exists_pair_ne := ⟨⊥, ⊤, fun h => by
    have h1 := congrArg (fun W : Subrepresentation (Representation.trivial ℂ orthogonal ℂ) =>
      (1 : ℂ) ∈ W.toSubmodule) h
    exact one_ne_zero ((Submodule.mem_bot ℂ).1 (h1.mpr Submodule.mem_top))⟩
  eq_bot_or_eq_top W := by
    rcases eq_bot_or_eq_top W.toSubmodule with h | h
    · exact Or.inl (Subrepresentation.toSubmodule_injective h)
    · exact Or.inr (Subrepresentation.toSubmodule_injective h)

/-- `1 ∈ H₂`: the matrix element of the trivial representation of `O(2, ℝ)`. -/
lemma one_mem_hTwo : (1 : orthogonal → ℂ) ∈ hTwo :=
  Submodule.subset_span ⟨ℂ, _, _, Representation.trivial ℂ orthogonal ℂ, 1, LinearMap.id,
    inferInstance, inferInstance, fun w φ => by simpa using continuous_const,
    funext fun u => by simp⟩

/-- `du` is a probability measure: `O(2, ℝ)` is compact, so it has a normalised Haar measure. -/
lemma orthogonalHaar_univ : (orthogonalHaar : Measure orthogonal) Set.univ = 1 := by
  have h : ∃ ν : Measure orthogonal, ν.IsHaarMeasure ∧ ν Set.univ = 1 :=
    ⟨Measure.haarMeasure ⊤, inferInstance, Measure.haarMeasure_self⟩
  unfold orthogonalHaar
  rw [dif_pos h]
  exact h.choose_spec.2

/-- `(0, 1) ∈ H_R`. -/
lemma zero_one_mem : ((0 : G → ℂ), (1 : orthogonal → ℂ)) ∈ heckeAlgebra :=
  Submodule.mem_prod.2 ⟨zero_mem _, one_mem_hTwo⟩

/-- `π(0, 1) = 1`: `∫ 1 du = 1`. -/
theorem trivialHeckeRep_act_zero_one : trivialHeckeRep.act ⟨_, zero_one_mem⟩ = 1 := by
  show algebraMap ℂ (Module.End ℂ ℂ) ((∫ g, (0 : G → ℂ) g ∂dg) +
    ∫ u, (1 : orthogonal → ℂ) u ∂orthogonalHaar) = 1
  simp [Measure.real, orthogonalHaar_univ]

/-- The integrated trivial representation is not the zero representation. -/
theorem trivialHeckeRep_act_ne_zero : trivialHeckeRep.act ≠ 0 := fun h => by
  have h1 := trivialHeckeRep_act_zero_one
  rw [h, LinearMap.zero_apply] at h1
  exact zero_ne_one h1

end NT.Witnesses.NumberTheory.Automorphic.JacquetLanglands.Archimedean.HeckeAlgebra
