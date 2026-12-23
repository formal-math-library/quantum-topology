import Canon.NumberTheory.ComplexMultiplication.CMType
import Mathlib.NumberTheory.NumberField.CMField

open scoped TensorProduct ComplexConjugate

namespace NumberField.CMType.Sanity

open NumberField NumberField.CMType

variable {E : Type*} [Field E]

theorem conjugate_conjugate (φ : E →+* ℂ) :
    ComplexEmbedding.conjugate (ComplexEmbedding.conjugate φ) = φ :=
  RingHom.ext fun x => by simp

/-- `ℚ` has no CM type: its unique complex embedding is real, so it is its own conjugate. -/
theorem isEmpty_cmType_rat : IsEmpty (CMType ℚ) := by
  refine ⟨fun Φ => ?_⟩
  have h := Φ.conjugate_mem_iff (Rat.castHom ℂ)
  rw [show ComplexEmbedding.conjugate (Rat.castHom ℂ) = Rat.castHom ℂ from
    Subsingleton.elim _ _] at h
  exact iff_not_self h

/-- A CM type contains exactly half of the complex embeddings. -/
theorem two_mul_card_carrier [Fintype (E →+* ℂ)] (Φ : CMType E) :
    2 * Φ.carrier.card = Fintype.card (E →+* ℂ) := by
  classical
  have himage : Φ.carrier.image ComplexEmbedding.conjugate = Finset.univ \ Φ.carrier := by
    ext φ
    simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨ψ, hψ, rfl⟩
      exact fun h => (Φ.conjugate_mem_iff ψ).1 h hψ
    · exact fun hφ => ⟨_, (Φ.conjugate_mem_iff φ).2 hφ, conjugate_conjugate φ⟩
  have h1 := Finset.card_image_of_injective Φ.carrier
    (Function.Involutive.injective (f := ComplexEmbedding.conjugate) conjugate_conjugate)
  rw [himage, Finset.card_univ_sdiff] at h1
  have h2 := Finset.card_le_univ Φ.carrier
  omega

/-- For a field with exactly two complex embeddings (an imaginary quadratic field), a CM
type is the choice of a single embedding. -/
theorem exists_carrier_eq_singleton [Fintype (E →+* ℂ)] (h : Fintype.card (E →+* ℂ) = 2)
    (Φ : CMType E) : ∃ φ, Φ.carrier = {φ} :=
  Finset.card_eq_one.1 (by have := two_mul_card_carrier Φ; omega)

/-- An imaginary quadratic field (totally complex, two complex embeddings) has exactly two
CM types, one for each embedding. -/
theorem card_cmType_of_card_eq_two [NumberField E] [IsTotallyComplex E]
    (h : Fintype.card (E →+* ℂ) = 2) : Nat.card (CMType E) = 2 := by
  classical
  have hne : ∀ φ : E →+* ℂ, ComplexEmbedding.conjugate φ ≠ φ := fun φ hφ =>
    IsTotallyComplex.complexEmbedding_not_isReal φ (ComplexEmbedding.isReal_iff.2 hφ)
  have hpair : ∀ φ ψ : E →+* ℂ, ψ = φ ∨ ψ = ComplexEmbedding.conjugate φ := by
    intro φ ψ
    by_contra hc
    push Not at hc
    have h3 : ({φ, ComplexEmbedding.conjugate φ, ψ} : Finset (E →+* ℂ)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hc.2.symm]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨(hne φ).symm, hc.1.symm⟩
    have := Finset.card_le_univ ({φ, ComplexEmbedding.conjugate φ, ψ} : Finset (E →+* ℂ))
    omega
  let f : (E →+* ℂ) → CMType E := fun φ => ⟨{φ}, fun ψ => by
    rw [Finset.mem_singleton, Finset.mem_singleton]
    rcases hpair φ ψ with rfl | rfl
    · exact ⟨fun h => absurd h (hne ψ), fun h => absurd rfl h⟩
    · exact ⟨fun _ => hne φ, fun _ => conjugate_conjugate φ⟩⟩
  have hf : Function.Bijective f := by
    refine ⟨fun φ ψ hφψ => by simpa [f] using congrArg CMType.carrier hφψ, fun Φ => ?_⟩
    obtain ⟨φ, hφ⟩ := exists_carrier_eq_singleton h Φ
    exact ⟨φ, CMType.ext hφ.symm⟩
  rw [← Nat.card_eq_of_bijective f hf, Nat.card_eq_fintype_card, h]

/-- `0` is not totally imaginary. -/
theorem not_isTotallyImaginary_zero : ¬ IsTotallyImaginary (0 : E) := fun h => h.1 rfl

/-- No element of `ℚ` is totally imaginary. -/
theorem not_isTotallyImaginary_rat (q : ℚ) : ¬ IsTotallyImaginary q := by
  rintro ⟨h0, h⟩
  exact h0 (by simpa using h (Rat.castHom ℂ))

/-- In a CM field, `α` is totally imaginary iff `α ≠ 0` and `ᾱ = -α`. -/
theorem isTotallyImaginary_iff [NumberField E] [IsCMField E] (α : E) :
    IsTotallyImaginary α ↔ α ≠ 0 ∧ IsCMField.complexConj E α = -α := by
  have key : ∀ φ : E →+* ℂ, (φ α).re = 0 ↔ φ (IsCMField.complexConj E α) = φ (-α) := by
    intro φ
    rw [IsCMField.complexEmbedding_complexConj, map_neg, Complex.ext_iff]
    simp only [Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im]
    constructor
    · intro h
      exact ⟨by linarith, trivial⟩
    · rintro ⟨h, -⟩
      linarith
  constructor
  · rintro ⟨h0, h⟩
    obtain ⟨φ⟩ := (inferInstance : Nonempty (E →+* ℂ))
    exact ⟨h0, φ.injective ((key φ).1 (h φ))⟩
  · rintro ⟨h0, h⟩
    exact ⟨h0, fun φ => (key φ).2 (by rw [h])⟩

/-- If `Φ = {φ}` (`E` imaginary quadratic), the reflex field is `φ(E)`. -/
theorem reflexField_eq_fieldRange (Φ : CMType E) (φ : E →+* ℂ) (h : Φ.carrier = {φ}) :
    Φ.reflexField = φ.fieldRange := by
  simp only [reflexField, h, Finset.sum_singleton]
  apply le_antisymm
  · rw [Subfield.closure_le]
    rintro _ ⟨a, rfl⟩
    exact RingHom.mem_fieldRange.2 ⟨a, rfl⟩
  · intro x hx
    obtain ⟨a, rfl⟩ := RingHom.mem_fieldRange.1 hx
    exact Subfield.subset_closure ⟨a, rfl⟩

/-- Condition (a): an automorphism `σ` of `ℂ` with `σΦ = Φ` fixes the reflex field. -/
theorem apply_eq_of_mem_reflexField (Φ : CMType E) (σ : ℂ →+* ℂ)
    (hσ : ∀ φ, σ.comp φ ∈ Φ.carrier ↔ φ ∈ Φ.carrier) {x : ℂ} (hx : x ∈ Φ.reflexField) :
    σ x = x := by
  classical
  have hinj : ∀ φ ∈ Φ.carrier, ∀ ψ ∈ Φ.carrier, σ.comp φ = σ.comp ψ → φ = ψ :=
    fun φ _ ψ _ h => RingHom.ext fun a => σ.injective (RingHom.congr_fun h a)
  have himage : Φ.carrier.image (σ.comp ·) = Φ.carrier := by
    apply Finset.eq_of_subset_of_card_le
    · intro ψ hψ
      obtain ⟨φ, hφ, rfl⟩ := Finset.mem_image.1 hψ
      exact (hσ φ).2 hφ
    · rw [Finset.card_image_of_injOn hinj]
  have hsum : ∀ a : E, σ (∑ φ ∈ Φ.carrier, φ a) = ∑ φ ∈ Φ.carrier, φ a := by
    intro a
    rw [map_sum]
    conv_rhs => rw [← himage]
    rw [Finset.sum_image hinj]
    rfl
  have hle : Φ.reflexField ≤ σ.eqLocusField (RingHom.id ℂ) :=
    Subfield.closure_le.2 (by rintro _ ⟨a, rfl⟩; exact hsum a)
  exact hle hx

universe u in
/-- Reflex spaces exist: if `Φ = {φ}`, then `V = E`, with `E* = φ(E) ≅ E` acting by
multiplication, is a reflex space of `Φ`. -/
theorem exists_isReflexSpace_of_carrier_eq_singleton {K : Type u} [Field K] (Φ : CMType K)
    (φ : K →+* ℂ) (hφ : Φ.carrier = {φ}) :
    ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module Φ.reflexField V) (_ : Module K V)
      (_ : SMulCommClass K Φ.reflexField V) (_ : FiniteDimensional K V), Φ.IsReflexSpace V := by
  let e : Φ.reflexField ≃+* K := (RingEquiv.subfieldCongr
    (reflexField_eq_fieldRange Φ φ hφ)).trans φ.rangeRestrictFieldEquiv.symm
  let _ : Algebra Φ.reflexField K := e.toRingHom.toAlgebra
  have hcomm : SMulCommClass K Φ.reflexField K := SMulCommClass.symm _ _ _
  refine ⟨K, inferInstance, inferInstance, inferInstance, hcomm, inferInstance, fun a => ?_⟩
  have hbij : Function.Bijective (algebraMap Φ.reflexField K) := e.bijective
  let f := AlgEquiv.ofBijective (Algebra.ofId Φ.reflexField K) hbij
  have hrank : Module.finrank Φ.reflexField K = 1 := by
    rw [← f.toLinearEquiv.finrank_eq, Module.finrank_self]
  have ha : a = algebraMap Φ.reflexField K (e.symm a) := (e.apply_symm_apply a).symm
  have hmul : DistribSMul.toLinearMap Φ.reflexField K a = Algebra.lmul Φ.reflexField K a := by
    ext v; rfl
  rw [hmul, ← Algebra.trace_apply, ha, Algebra.trace_algebraMap, hrank, one_smul, hφ,
    Finset.sum_singleton]
  rw [← ha]
  change ((e.symm a : Φ.reflexField) : ℂ) = φ a
  rfl

section ReflexNorm

variable [CharZero E] (Φ : CMType E) (V : Type*) [AddCommGroup V] [Module Φ.reflexField V]
  [Module E V] [SMulCommClass E Φ.reflexField V] [SMulCommClass Φ.reflexField E V]

omit [CharZero E] [SMulCommClass Φ.reflexField E V] in
/-- Condition (c) at `a = 1`: a reflex space has dimension `|Φ|` over `E*`. -/
theorem finrank_of_isReflexSpace [FiniteDimensional Φ.reflexField V] (hV : Φ.IsReflexSpace V) :
    Module.finrank Φ.reflexField V = Φ.carrier.card := by
  have h1 := hV 1
  rw [show DistribSMul.toLinearMap Φ.reflexField V (1 : E) = 1 from
    LinearMap.ext fun v => one_smul E v, LinearMap.trace_one] at h1
  simp only [map_one, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
  exact_mod_cast h1

variable [FiniteDimensional E V] (hV : Φ.IsReflexSpace V) (R : Type*) [CommRing R] [Algebra ℚ R]

omit [FiniteDimensional E V] in
theorem det_map_includeLeft (M : Matrix (Fin (Module.finrank E V)) (Fin (Module.finrank E V)) E) :
    (M.map (Algebra.TensorProduct.includeLeft : E →ₐ[ℚ] E ⊗[ℚ] R)).det = M.det ⊗ₜ 1 :=
  ((Algebra.TensorProduct.includeLeft : E →ₐ[ℚ] E ⊗[ℚ] R).map_det M).symm

omit [CharZero E] in
theorem det_toMatrixAlgEquiv (f : V →ₗ[E] V) :
    (LinearMap.toMatrixAlgEquiv (Module.finBasis E V) f).det = LinearMap.det f :=
  LinearMap.det_toMatrix _ f

/-- On `a ∈ E*`, the reflex norm is `det_E(a | V)`. -/
theorem reflexNorm_tmul_one (a : Φ.reflexField) :
    Φ.reflexNorm V hV R (a ⊗ₜ 1) =
      LinearMap.det (Module.toModuleEnd E (S := Φ.reflexField) V a) ⊗ₜ 1 := by
  simp [reflexNorm, det_map_includeLeft, det_toMatrixAlgEquiv]

/-- On the scalars `R`, the reflex norm is the `dim_E V`-th power. -/
theorem reflexNorm_one_tmul (r : R) :
    Φ.reflexNorm V hV R (1 ⊗ₜ r) = 1 ⊗ₜ (r ^ Module.finrank E V) := by
  have hone : DistribSMul.toLinearMap E V (1 : Φ.reflexField) = 1 :=
    LinearMap.ext fun v => one_smul _ v
  simp [reflexNorm, det_map_includeLeft, hone, Matrix.scalar_apply, Matrix.det_diagonal,
    Algebra.TensorProduct.tmul_pow]

end ReflexNorm

section Deligne

variable [CharZero E] {Φ : CMType E}

theorem realBaseChange_conjugate (φ : E →+* ℂ) (x : ℝ ⊗[ℚ] E) :
    ComplexEmbedding.realBaseChange (ComplexEmbedding.conjugate φ) x =
      conj (ComplexEmbedding.realBaseChange φ x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul r a => simp [ComplexEmbedding.realBaseChange, ComplexEmbedding.conjugate_coe_eq]
  | add x y hx hy => simp [map_add, hx, hy]

/-- The conjugate embeddings `φ̄`, `φ ∈ Φ`, send `h_Φ(z)` to `z̄`. -/
theorem realBaseChange_conjugate_deligneHom (h : Φ.DeligneHom) {φ : E →+* ℂ}
    (hφ : φ ∈ Φ.carrier) (z : ℂ) :
    ComplexEmbedding.realBaseChange (ComplexEmbedding.conjugate φ) (h.toAlgHom z) = conj z := by
  rw [realBaseChange_conjugate, ← AlgHom.comp_apply, h.realBaseChange_comp φ hφ, AlgHom.id_apply]

/-- The `φ`-coordinate `T(ℂ) = ((ℝ ⊗_ℚ E) ⊗_ℝ ℂ)ˣ → ℂˣ`. -/
noncomputable def evalComplex (φ : E →+* ℂ) : (ℝ ⊗[ℚ] E) ⊗[ℝ] ℂ →ₐ[ℝ] ℂ :=
  Algebra.TensorProduct.lift (ComplexEmbedding.realBaseChange φ) (AlgHom.id ℝ ℂ)
    fun _ _ => Commute.all _ _

theorem evalComplex_cocharacter (h : Φ.DeligneHom) (φ : E →+* ℂ) (w : ℂˣ) :
    evalComplex φ (h.cocharacter ℂ w : (ℝ ⊗[ℚ] E) ⊗[ℝ] ℂ) =
      2⁻¹ * (1 - ComplexEmbedding.realBaseChange φ (h.toAlgHom Complex.I) * Complex.I) * w +
        (1 - 2⁻¹ * (1 - ComplexEmbedding.realBaseChange φ (h.toAlgHom Complex.I) * Complex.I)) := by
  have hc : ComplexEmbedding.realBaseChange φ (h.toAlgHom 2⁻¹) = 2⁻¹ := by
    rw [show (2⁻¹ : ℂ) = algebraMap ℝ ℂ 2⁻¹ by simp, AlgHom.commutes, AlgHom.commutes]
  simp [DeligneHom.cocharacter, DeligneHom.unitsMap, deligneTorusCocharacter, evalComplex, hc]

/-- `μ_Φ(w)` has coordinate `w` at every `φ ∈ Φ`. -/
theorem evalComplex_cocharacter_of_mem (h : Φ.DeligneHom) {φ : E →+* ℂ} (hφ : φ ∈ Φ.carrier)
    (w : ℂˣ) : evalComplex φ (h.cocharacter ℂ w : (ℝ ⊗[ℚ] E) ⊗[ℝ] ℂ) = w := by
  have hI : ComplexEmbedding.realBaseChange φ (h.toAlgHom Complex.I) = Complex.I := by
    rw [← AlgHom.comp_apply, h.realBaseChange_comp φ hφ, AlgHom.id_apply]
  rw [evalComplex_cocharacter, hI, Complex.I_mul_I]
  ring

/-- `μ_Φ(w)` has coordinate `1` at every `φ ∉ Φ`. -/
theorem evalComplex_cocharacter_of_not_mem (h : Φ.DeligneHom) {φ : E →+* ℂ}
    (hφ : φ ∉ Φ.carrier) (w : ℂˣ) :
    evalComplex φ (h.cocharacter ℂ w : (ℝ ⊗[ℚ] E) ⊗[ℝ] ℂ) = 1 := by
  have hI : ComplexEmbedding.realBaseChange φ (h.toAlgHom Complex.I) = -Complex.I := by
    have := realBaseChange_conjugate_deligneHom h ((Φ.conjugate_mem_iff φ).2 hφ) Complex.I
    rwa [conjugate_conjugate, Complex.conj_I] at this
  rw [evalComplex_cocharacter, hI, neg_mul, Complex.I_mul_I]
  ring

end Deligne

section DeligneQuadratic

variable [NumberField E]

/-- For an imaginary quadratic `E` and `Φ = {φ}`, `φ_ℝ : ℝ ⊗_ℚ E → ℂ` is bijective. -/
theorem bijective_realBaseChange (h : Fintype.card (E →+* ℂ) = 2) (Φ : CMType E) {φ : E →+* ℂ}
    (hφ : Φ.carrier = {φ}) : Function.Bijective (ComplexEmbedding.realBaseChange φ) := by
  have hne : ComplexEmbedding.conjugate φ ≠ φ := fun h' => by
    have := Φ.conjugate_mem_iff φ
    rw [h', hφ, Finset.mem_singleton] at this
    exact iff_not_self this |>.elim
  obtain ⟨a, ha⟩ : ∃ a, (φ a).im ≠ 0 := by
    by_contra! H
    exact hne (RingHom.ext fun a => Complex.ext (by simp) (by simp [H a]))
  have hval : ∀ (r : ℝ) (b : E), ComplexEmbedding.realBaseChange φ (r ⊗ₜ b) = r * φ b := by
    intro r b
    simp [ComplexEmbedding.realBaseChange, Algebra.ofId_apply]
  have hsurj : Function.Surjective (ComplexEmbedding.realBaseChange φ) := by
    intro z
    refine ⟨(z.re - z.im / (φ a).im * (φ a).re) ⊗ₜ 1 + (z.im / (φ a).im) ⊗ₜ a, ?_⟩
    rw [map_add, hval, hval, map_one]
    apply Complex.ext
    · simp
    · simp
      field_simp
  have hrank : Module.finrank ℝ (ℝ ⊗[ℚ] E) = Module.finrank ℝ ℂ := by
    rw [Module.finrank_baseChange, ← Embeddings.card (K := E) (A := ℂ), h,
      Complex.finrank_real_complex]
  refine ⟨?_, hsurj⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank
    (f := (ComplexEmbedding.realBaseChange φ).toLinearMap)).2 hsurj

/-- Test (existence of `h_Φ`): for an imaginary quadratic `E`, every CM type `Φ` has a Deligne
homomorphism, the inverse of `φ_ℝ : ℝ ⊗_ℚ E ≅ ℂ` for `Φ = {φ}`. -/
theorem nonempty_deligneHom_of_card_eq_two (h : Fintype.card (E →+* ℂ) = 2) (Φ : CMType E) :
    Nonempty Φ.DeligneHom := by
  obtain ⟨φ, hφ⟩ := exists_carrier_eq_singleton h Φ
  let e := AlgEquiv.ofBijective _ (bijective_realBaseChange h Φ hφ)
  refine ⟨⟨e.symm.toAlgHom, fun ψ hψ => ?_⟩⟩
  rw [hφ, Finset.mem_singleton] at hψ
  subst hψ
  exact AlgHom.ext fun z => e.apply_symm_apply z

/-- Test (uniqueness of `h_Φ`): for an imaginary quadratic `E`, a CM type has at most one Deligne
homomorphism. -/
theorem subsingleton_deligneHom_of_card_eq_two (h : Fintype.card (E →+* ℂ) = 2)
    (Φ : CMType E) : Subsingleton Φ.DeligneHom := by
  obtain ⟨φ, hφ⟩ := exists_carrier_eq_singleton h Φ
  have hmem : φ ∈ Φ.carrier := hφ ▸ Finset.mem_singleton_self φ
  refine ⟨fun ⟨f, hf⟩ ⟨g, hg⟩ => ?_⟩
  have : f = g := AlgHom.ext fun z => (bijective_realBaseChange h Φ hφ).1 <| by
    rw [← AlgHom.comp_apply, hf φ hmem, ← AlgHom.comp_apply, hg φ hmem]
  subst this
  rfl

end DeligneQuadratic

noncomputable section GaussianPrep

open Complex IntermediateField

namespace GaussianPrep

/-- The Gaussian field `ℚ(i) ⊆ ℂ`. -/
abbrev gaussianField : IntermediateField ℚ ℂ := ℚ⟮I⟯

/-- `i` as an element of `ℚ(i)`. -/
def gaussianI : gaussianField := ⟨I, mem_adjoin_simple_self ℚ I⟩

/-- The inclusion `ι : ℚ(i) → ℂ`. -/
def gaussianEmbedding : gaussianField →+* ℂ := algebraMap gaussianField ℂ

theorem gaussianEmbedding_gaussianI : gaussianEmbedding gaussianI = I := rfl

/-- A complex embedding of `ℚ(i)` is determined by its value at `i`. -/
theorem ringHom_ext {ψ₁ ψ₂ : gaussianField →+* ℂ} (h : ψ₁ gaussianI = ψ₂ gaussianI) :
    ψ₁ = ψ₂ := by
  have key : ψ₁.toRatAlgHom = ψ₂.toRatAlgHom := by
    refine adjoin_algHom_ext ℚ fun x hx => ?_
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact h
  exact RingHom.ext fun x => AlgHom.congr_fun key x

/-- A complex embedding of `ℚ(i)` sends `i` to `±i`. -/
theorem apply_gaussianI (ψ : gaussianField →+* ℂ) : ψ gaussianI = I ∨ ψ gaussianI = -I := by
  have hsq : gaussianI * gaussianI = -1 := Subtype.ext (by simp [gaussianI])
  have h : (ψ gaussianI - I) * (ψ gaussianI + I) = 0 := by
    have := congrArg ψ hsq
    rw [map_mul, map_neg, map_one] at this
    linear_combination this - I_mul_I
  rcases mul_eq_zero.1 h with h | h
  · exact Or.inl (sub_eq_zero.1 h)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h)

theorem conjugate_apply_gaussianI (ψ : gaussianField →+* ℂ) :
    ComplexEmbedding.conjugate ψ gaussianI = (starRingEnd ℂ) (ψ gaussianI) :=
  ComplexEmbedding.conjugate_coe_eq ψ gaussianI

theorem tmul_gaussianI_mul_self :
    ((1 : ℝ) ⊗ₜ[ℚ] gaussianI) * ((1 : ℝ) ⊗ₜ[ℚ] gaussianI) = -1 := by
  have hsq : gaussianI * gaussianI = -1 := Subtype.ext (by simp [gaussianI])
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, hsq, TensorProduct.tmul_neg,
    Algebra.TensorProduct.one_def]

end GaussianPrep

end GaussianPrep

noncomputable section GaussianWitness

open Complex GaussianPrep

/-- The CM type `Φ = {ι}` of the Gaussian field `ℚ(i)`, `ι` the inclusion into `ℂ`: a genuine
CM type of the imaginary quadratic field `ℚ(i)`.
Catalogue: nt-def-cm-type. -/
def gaussianCMType_prepWitness : CMType gaussianField where
  carrier := {gaussianEmbedding}
  conjugate_mem_iff ψ := by
    rw [Finset.mem_singleton, Finset.mem_singleton]
    have hI : (-I : ℂ) ≠ I := fun h => I_ne_zero (by linear_combination -h / 2)
    rcases apply_gaussianI ψ with h | h
    · have hψ : ψ = gaussianEmbedding := ringHom_ext (h.trans gaussianEmbedding_gaussianI.symm)
      refine ⟨fun hc => absurd ?_ hI, fun hn => absurd hψ hn⟩
      have := congrArg (· gaussianI) hc
      simp only [conjugate_apply_gaussianI, h, conj_I, gaussianEmbedding_gaussianI] at this
      exact this
    · refine ⟨fun _ hψ => hI (by rw [← h, hψ, gaussianEmbedding_gaussianI]), fun _ => ?_⟩
      exact ringHom_ext (by rw [conjugate_apply_gaussianI, h, map_neg, conj_I, neg_neg,
        gaussianEmbedding_gaussianI])

/-- The Deligne homomorphism `h_Φ` of `Φ = {ι}` on `ℚ(i)`: the `ℝ`-algebra map
`ℂ → ℝ ⊗_ℚ ℚ(i)`, `i ↦ 1 ⊗ i`, a section of `ι_ℝ`.
Catalogue: nt-con-the-homomorphism-h-and-cocharacter-attached-to-a-cm-type. -/
def gaussianDeligneHom_prepWitness : DeligneHom gaussianCMType_prepWitness where
  toAlgHom := Complex.liftAux ((1 : ℝ) ⊗ₜ[ℚ] gaussianI) tmul_gaussianI_mul_self
  realBaseChange_comp φ hφ := by
    rw [show gaussianCMType_prepWitness.carrier = {gaussianEmbedding} from rfl,
      Finset.mem_singleton] at hφ
    subst hφ
    refine Complex.algHom_ext ?_
    rw [AlgHom.comp_apply, Complex.liftAux_apply_I, AlgHom.id_apply]
    simp [ComplexEmbedding.realBaseChange, gaussianEmbedding_gaussianI]

end GaussianWitness

end NumberField.CMType.Sanity

