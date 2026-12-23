import Canon.NumberTheory.ClassFieldTheory.WeilGroup
import Canon.NumberTheory.ClassFieldTheory.WeilGroup.Sanity
import Mathlib.Analysis.Quaternion

noncomputable section

open Quaternion

attribute [local instance] commutatorElement

namespace NT.Witnesses.NumberTheory.ClassFieldTheory.WeilGroup

/-- `Gal(ℂ/ℝ) = {1, conj}`. -/
theorem galC_cases (σ : ℂ ≃ₐ[ℝ] ℂ) : σ = 1 ∨ σ = Complex.conjAe := by
  rcases Complex.real_algHom_eq_id_or_conj σ.toAlgHom with h | h
  · exact Or.inl (AlgEquiv.ext fun x => by simpa using DFunLike.congr_fun h x)
  · exact Or.inr (AlgEquiv.ext fun x => by simpa using DFunLike.congr_fun h x)

theorem conjAe_ne_one : (Complex.conjAe : ℂ ≃ₐ[ℝ] ℂ) ≠ 1 := fun h => by
  have := DFunLike.congr_fun h Complex.I
  norm_num [Complex.ext_iff] at this

theorem conjAe_mul_self : (Complex.conjAe : ℂ ≃ₐ[ℝ] ℂ) * Complex.conjAe = 1 :=
  AlgEquiv.ext fun x => by simp

/-- `Gal(ℝ/ℝ)` is trivial. -/
theorem galR_eq_one (σ : ℝ ≃ₐ[ℝ] ℝ) : σ = 1 :=
  AlgEquiv.ext fun x => by simpa using σ.commutes x

/-- The `ℂ^×`-part of `W_ℝ`. -/
def IsC (q : ℍ[ℝ]) : Prop := q.imJ = 0 ∧ q.imK = 0

/-- The `ℂ^× j`-part of `W_ℝ`. -/
def IsJ (q : ℍ[ℝ]) : Prop := q.re = 0 ∧ q.imI = 0

/-- The underlying quaternion of an element of `W_ℝ`. -/
abbrev qt (w : Real.weilGroup) : ℍ[ℝ] := ((w : ℍ[ℝ]ˣ) : ℍ[ℝ])

theorem isC_or_isJ (w : Real.weilGroup) : IsC (qt w) ∨ IsJ (qt w) := w.2

theorem not_isC_and_isJ (w : Real.weilGroup) : ¬ (IsC (qt w) ∧ IsJ (qt w)) := by
  rintro ⟨⟨h1, h2⟩, h3, h4⟩
  refine (w : ℍ[ℝ]ˣ).ne_zero ?_
  ext <;> simp [h1, h2, h3, h4]

theorem isC_mul {a b : ℍ[ℝ]} (ha : IsC a) (hb : IsC b) : IsC (a * b) := by
  obtain ⟨h1, h2⟩ := ha; obtain ⟨h3, h4⟩ := hb
  constructor <;> simp [h1, h2, h3, h4]

theorem isJ_mul_of_isC_isJ {a b : ℍ[ℝ]} (ha : IsC a) (hb : IsJ b) : IsJ (a * b) := by
  obtain ⟨h1, h2⟩ := ha; obtain ⟨h3, h4⟩ := hb
  constructor <;> simp [h1, h2, h3, h4]

theorem isJ_mul_of_isJ_isC {a b : ℍ[ℝ]} (ha : IsJ a) (hb : IsC b) : IsJ (a * b) := by
  obtain ⟨h1, h2⟩ := ha; obtain ⟨h3, h4⟩ := hb
  constructor <;> simp [h1, h2, h3, h4]

theorem isC_mul_of_isJ_isJ {a b : ℍ[ℝ]} (ha : IsJ a) (hb : IsJ b) : IsC (a * b) := by
  obtain ⟨h1, h2⟩ := ha; obtain ⟨h3, h4⟩ := hb
  constructor <;> simp [h1, h2, h3, h4]

/-- `A = ℂ^×` with the Galois action. -/
abbrev repC : Rep ℤ (ℂ ≃ₐ[ℝ] ℂ) := Rep.ofAlgebraAutOnUnits ℝ ℂ

/-- An element of `repC` as a unit of `ℂ`. -/
def toU (a : repC) : ℂˣ := Additive.toMul a

/-- A unit of `ℂ` as an element of `repC`. -/
def ofU (z : ℂˣ) : repC := Additive.ofMul z

@[simp] theorem toU_ofU (z : ℂˣ) : toU (ofU z) = z := rfl

theorem rho_ofU (g : ℂ ≃ₐ[ℝ] ℂ) (z : ℂˣ) : repC.ρ g (ofU z) = ofU (g • z) := rfl

theorem exists_ofU (a : repC) : ∃ z : ℂˣ, a = ofU z := ⟨toU a, rfl⟩

theorem ofU_add (y z : ℂˣ) : ofU y + ofU z = ofU (y * z) := rfl

/-- `ℂ^× ↪ W_ℝ`. -/
def inlC : Multiplicative repC →* Real.weilGroup where
  toFun a := ⟨Units.map (Quaternion.ofComplex : ℂ →ₐ[ℝ] ℍ[ℝ]).toMonoidHom
    (Additive.toMul (Multiplicative.toAdd a)), Or.inl ⟨rfl, rfl⟩⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul (Units.map _) _ _)

@[simp] theorem qt_inlC (a : Multiplicative repC) :
    qt (inlC a) = ((Additive.toMul (Multiplicative.toAdd a) : ℂˣ) : ℂ) := rfl

open Classical in
/-- `W_ℝ → Gal(ℂ/ℝ)`: `ℂ^×` maps to `1`, `ℂ^× j` to complex conjugation. -/
def rightHomC : Real.weilGroup →* (ℂ ≃ₐ[ℝ] ℂ) where
  toFun w := if IsC (qt w) then 1 else Complex.conjAe
  map_one' := if_pos ⟨rfl, rfl⟩
  map_mul' a b := by
    have hab : ∀ c : Real.weilGroup, IsJ (qt c) → ¬ IsC (qt c) :=
      fun c hJ hC => not_isC_and_isJ c ⟨hC, hJ⟩
    rcases isC_or_isJ a with ha | ha <;> rcases isC_or_isJ b with hb | hb
    · have h : IsC (qt (a * b)) := isC_mul ha hb
      rw [if_pos ha, if_pos hb, if_pos h, one_mul]
    · rw [if_pos ha, if_neg (hab b hb),
        if_neg (hab (a * b) (isJ_mul_of_isC_isJ ha hb : IsJ (qt (a * b)))), one_mul]
    · rw [if_pos hb, if_neg (hab a ha),
        if_neg (hab (a * b) (isJ_mul_of_isJ_isC ha hb : IsJ (qt (a * b)))), mul_one]
    · have h : IsC (qt (a * b)) := isC_mul_of_isJ_isJ ha hb
      rw [if_neg (hab a ha), if_neg (hab b hb), if_pos h, conjAe_mul_self]

theorem rightHomC_of_isC {w : Real.weilGroup} (h : IsC (qt w)) : rightHomC w = 1 :=
  if_pos h

theorem rightHomC_of_isJ {w : Real.weilGroup} (h : IsJ (qt w)) :
    rightHomC w = Complex.conjAe :=
  if_neg fun hC => not_isC_and_isJ w ⟨hC, h⟩

/-- `j ∈ W_ℝ`. -/
def jW : Real.weilGroup := ⟨Real.unitJ, Real.unitJ_mem_weilGroup⟩

theorem qt_jW_mul_self : qt jW * qt jW = -1 := by
  have h1 : (qt jW).re = 0 := rfl
  have h2 : (qt jW).imI = 0 := rfl
  have h3 : (qt jW).imJ = 1 := rfl
  have h4 : (qt jW).imK = 0 := rfl
  ext <;> simp [h1, h2, h3, h4]

theorem rightHomC_jW : rightHomC jW = Complex.conjAe := rightHomC_of_isJ ⟨rfl, rfl⟩

/-- The extension `1 → ℂ^× → W_ℝ → Gal(ℂ/ℝ) → 1`. -/
def extC : GroupExtension (Multiplicative repC) Real.weilGroup (ℂ ≃ₐ[ℝ] ℂ) where
  inl := inlC
  rightHom := rightHomC
  inl_injective a b h := by
    have h' : ((Additive.toMul (Multiplicative.toAdd a) : ℂˣ) : ℂ) =
        ((Additive.toMul (Multiplicative.toAdd b) : ℂˣ) : ℂ) := by
      have e := congrArg qt h
      simp only [qt_inlC] at e
      apply Complex.ext
      · simpa using congrArg QuaternionAlgebra.re e
      · simpa using congrArg QuaternionAlgebra.imI e
    exact Units.ext h'
  range_inl_eq_ker_rightHom := by
    ext w
    constructor
    · rintro ⟨a, rfl⟩
      exact rightHomC_of_isC ⟨rfl, rfl⟩
    · intro hw
      have hC : IsC (qt w) := by
        by_contra hC
        have := rightHomC_of_isJ ((isC_or_isJ w).resolve_left hC)
        exact conjAe_ne_one (this.symm.trans hw)
      have hz : (⟨(qt w).re, (qt w).imI⟩ : ℂ) ≠ 0 := fun h0 => by
        refine (w : ℍ[ℝ]ˣ).ne_zero ?_
        have h1 := congrArg Complex.re h0
        have h2 := congrArg Complex.im h0
        simp only [Complex.zero_re, Complex.zero_im] at h1 h2
        ext <;> simp [h1, h2, hC.1, hC.2]
      refine ⟨Multiplicative.ofAdd (Additive.ofMul (Units.mk0 _ hz)), Subtype.ext (Units.ext ?_)⟩
      show ((⟨(qt w).re, (qt w).imI⟩ : ℂ) : ℍ[ℝ]) = qt w
      ext <;> simp [hC.1, hC.2]
  rightHom_surjective σ := by
    rcases galC_cases σ with rfl | rfl
    · exact ⟨1, map_one _⟩
    · exact ⟨jW, rightHomC_jW⟩

/-- Conjugation in `W_ℝ` induces the Galois action on `ℂ^×`: `z' z = z z'`, `j z = z̄ j`. -/
theorem qt_inlC_ofU (z : ℂˣ) : qt (inlC (.ofAdd (ofU z))) = ((z : ℂ) : ℍ[ℝ]) := rfl

theorem mul_inlC (w : Real.weilGroup) (a : repC) :
    w * inlC (.ofAdd a) = inlC (.ofAdd (repC.ρ (rightHomC w) a)) * w := by
  obtain ⟨z, hz⟩ := exists_ofU a
  rw [hz]
  rcases isC_or_isJ w with h | h
  · rw [rightHomC_of_isC h, map_one, Module.End.one_apply]
    refine Subtype.ext (Units.ext ?_)
    change qt w * qt (inlC (.ofAdd (ofU z))) = qt (inlC (.ofAdd (ofU z))) * qt w
    rw [qt_inlC_ofU]
    obtain ⟨h1, h2⟩ := h
    ext <;> simp [h1, h2] <;> ring
  · rw [rightHomC_of_isJ h, rho_ofU]
    refine Subtype.ext (Units.ext ?_)
    change qt w * qt (inlC (.ofAdd (ofU z))) =
      qt (inlC (.ofAdd (ofU (Complex.conjAe • z)))) * qt w
    rw [qt_inlC_ofU, qt_inlC_ofU]
    change qt w * ((z : ℂ) : ℍ[ℝ]) = ((Complex.conjAe (z : ℂ) : ℂ) : ℍ[ℝ]) * qt w
    rw [Complex.conjAe_coe]
    obtain ⟨h1, h2⟩ := h
    ext <;> simp [h1, h2] <;> ring

/-- The factor set of the section `1 ↦ 1`, `conj ↦ j`: `(conj, conj) ↦ j² = -1`, else `1`. -/
def fC (p : (ℂ ≃ₐ[ℝ] ℂ) × (ℂ ≃ₐ[ℝ] ℂ)) : repC :=
  open Classical in
  if p.1 = Complex.conjAe ∧ p.2 = Complex.conjAe then ofU (-1) else 0

theorem rho_fC (g : ℂ ≃ₐ[ℝ] ℂ) (p) : repC.ρ g (fC p) = fC p := by
  by_cases hp : p.1 = Complex.conjAe ∧ p.2 = Complex.conjAe
  · rw [fC, if_pos hp]
    rw [rho_ofU]
    congr 1
    exact Units.ext (by simp)
  · rw [fC, if_neg hp]
    exact map_zero _

theorem fC_mem_cocycles₂ : fC ∈ groupCohomology.cocycles₂ repC := by
  rw [groupCohomology.mem_cocycles₂_iff]
  intro g h j
  rw [rho_fC]
  rcases galC_cases g with rfl | rfl <;> rcases galC_cases h with rfl | rfl <;>
    rcases galC_cases j with rfl | rfl <;>
    simp [fC, conjAe_ne_one.symm, conjAe_mul_self]

/-- The factor set as a 2-cocycle. -/
def fCocC : groupCohomology.cocycles₂ repC := ⟨fC, fC_mem_cocycles₂⟩

/-- The fundamental class `u_{ℂ/ℝ} ∈ H²(Gal(ℂ/ℝ), ℂ^×)`: the class of `W_ℝ`. -/
def uC : groupCohomology.H2 repC := groupCohomology.H2π repC fCocC

open Classical in
/-- The section `1 ↦ 1`, `conj ↦ j`. -/
def sC (σ : ℂ ≃ₐ[ℝ] ℂ) : Real.weilGroup := if σ = 1 then 1 else jW

theorem isWeilExtension_extC : extC.IsWeilExtension uC := by
  refine ⟨fun w a => (mul_inv_eq_iff_eq_mul).2 (mul_inlC w a), sC, fCocC, fun σ => ?_,
    fun σ τ => ?_, rfl⟩
  · rcases galC_cases σ with rfl | rfl
    · simp [sC, extC]
    · simp [sC, extC, conjAe_ne_one, rightHomC_jW]
  · rcases galC_cases σ with rfl | rfl <;> rcases galC_cases τ with rfl | rfl
    · simp [sC, fCocC, fC, conjAe_ne_one.symm, extC]
    · simp [sC, fCocC, fC, conjAe_ne_one, conjAe_ne_one.symm, extC]
    · simp [sC, fCocC, fC, conjAe_ne_one, conjAe_ne_one.symm, extC]
    · have e1 : sC 1 = 1 := if_pos rfl
      have e2 : sC Complex.conjAe = jW := if_neg conjAe_ne_one
      have e3 : fCocC (Complex.conjAe, Complex.conjAe) = ofU (-1) := if_pos ⟨rfl, rfl⟩
      rw [conjAe_mul_self, e1, e2, inv_one, mul_one]
      refine Subtype.ext (Units.ext ?_)
      change qt (inlC (.ofAdd (fCocC (Complex.conjAe, Complex.conjAe)))) = qt jW * qt jW
      rw [e3, qt_inlC_ofU, qt_jW_mul_self]
      ext <;> simp

/-- `A = ℝ^×` over `Gal(ℝ/ℝ) = 1`. -/
abbrev repR : Rep ℤ (ℝ ≃ₐ[ℝ] ℝ) := Rep.ofAlgebraAutOnUnits ℝ ℝ

/-- `ℝ^× = A → W_{ℝ/ℝ} = ℝ^×`, the identity. -/
def inlR : Multiplicative repR →* ℝˣ where
  toFun a := Additive.toMul (Multiplicative.toAdd a)
  map_one' := rfl
  map_mul' _ _ := rfl

theorem inlR_surjective : Function.Surjective inlR :=
  fun x => ⟨Multiplicative.ofAdd (Additive.ofMul x), rfl⟩

/-- The trivial extension `1 → ℝ^× → ℝ^× → 1 → 1`. -/
def extR : GroupExtension (Multiplicative repR) ℝˣ (ℝ ≃ₐ[ℝ] ℝ) where
  inl := inlR
  rightHom := 1
  inl_injective _ _ h := h
  range_inl_eq_ker_rightHom := by
    ext x
    simp only [MonoidHom.mem_range, MonoidHom.mem_ker, MonoidHom.one_apply, iff_true]
    exact inlR_surjective x
  rightHom_surjective σ := ⟨1, (galR_eq_one σ).symm⟩

/-- The class `u_{ℝ/ℝ} = 0 ∈ H²(1, ℝ^×)`. -/
def uR : groupCohomology.H2 repR := groupCohomology.H2π repR 0

theorem isWeilExtension_extR : extR.IsWeilExtension uR := by
  refine ⟨fun w a => ?_, fun _ => 1, 0, fun σ => (galR_eq_one σ).symm, fun σ τ => ?_, rfl⟩
  · change w * inlR (.ofAdd a) * w⁻¹ = inlR (.ofAdd (repR.ρ 1 a))
    rw [map_one, Module.End.one_apply, mul_comm, inv_mul_cancel_left]
  · change inlR (.ofAdd 0) = 1 * 1 * 1⁻¹
    rw [ofAdd_zero, map_one, inv_one, mul_one, mul_one]

/-- `q ↦ re² + i² - j² - k²`: `|z|²` on `ℂ^×`, `-|z|²` on `ℂ^× j`. -/
def normW (q : ℍ[ℝ]) : ℝ := q.re ^ 2 + q.imI ^ 2 - q.imJ ^ 2 - q.imK ^ 2

theorem normW_ne_zero (w : Real.weilGroup) : normW (qt w) ≠ 0 := by
  have h0 : normSq (qt w) ≠ 0 := fun h => (w : ℍ[ℝ]ˣ).ne_zero (normSq_eq_zero.1 h)
  rw [normSq_def'] at h0
  rcases isC_or_isJ w with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simpa [normW, h1, h2] using h0
  · intro h
    apply h0
    simp only [normW, h1, h2] at h ⊢
    linarith

theorem normW_mul (a b : Real.weilGroup) : normW (qt (a * b)) = normW (qt a) * normW (qt b) := by
  change normW (qt a * qt b) = _
  rcases isC_or_isJ a with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases isC_or_isJ b with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    simp [normW, h1, h2, h3, h4] <;> ring

/-- The transition map `W_{ℂ/ℝ} → W_{ℝ/ℝ} = ℝ^×`. -/
def trN : Real.weilGroup →* ℝˣ where
  toFun w := Units.mk0 _ (normW_ne_zero w)
  map_one' := Units.ext (show normW (1 : ℍ[ℝ]) = 1 by simp [normW])
  map_mul' a b := Units.ext (normW_mul a b)

theorem continuous_qt : Continuous qt :=
  Units.continuous_val.comp continuous_subtype_val

theorem continuous_normW : Continuous normW := by
  unfold normW
  exact (((Quaternion.continuous_re.pow 2).add (Quaternion.continuous_imI.pow 2)).sub
    (Quaternion.continuous_imJ.pow 2)).sub (Quaternion.continuous_imK.pow 2)

theorem continuous_trN : Continuous trN := by
  have hc : Continuous fun w : Real.weilGroup => normW (qt w) :=
    continuous_normW.comp continuous_qt
  refine Units.continuous_iff.2 ⟨hc, ?_⟩
  have e : (fun w : Real.weilGroup => ((trN w)⁻¹ : ℝˣ).val) =
      fun w => (normW (qt w))⁻¹ := funext fun w => rfl
  rw [e]
  exact hc.inv₀ normW_ne_zero

/-- `ℂ^×` is open in `W_ℝ`: it is the complement of the closed coset `ℂ^× j`. -/
theorem isOpen_range_inlC : IsOpen (Set.range extC.inl) := by
  have e : Set.range extC.inl = (qt ⁻¹' {q | IsJ q})ᶜ := by
    ext w
    change w ∈ (extC.inl.range : Set Real.weilGroup) ↔ _
    rw [extC.range_inl_eq_ker_rightHom, SetLike.mem_coe, MonoidHom.mem_ker]
    change rightHomC w = 1 ↔ ¬ IsJ (qt w)
    rcases isC_or_isJ w with h | h
    · exact ⟨fun _ hJ => not_isC_and_isJ w ⟨h, hJ⟩, fun _ => rightHomC_of_isC h⟩
    · rw [rightHomC_of_isJ h]
      exact ⟨fun h' => absurd h' conjAe_ne_one, fun h' => absurd h h'⟩
  rw [e]
  refine (IsClosed.preimage continuous_qt ?_).isOpen_compl
  exact (isClosed_eq Quaternion.continuous_re continuous_const).inter
    (isClosed_eq Quaternion.continuous_imI continuous_const)

/-- The Galois groups: `Gal(ℝ/ℝ)` at `false`, `Gal(ℂ/ℝ)` at `true`. -/
def Γb : Bool → Type
  | false => ℝ ≃ₐ[ℝ] ℝ
  | true => ℂ ≃ₐ[ℝ] ℂ

instance groupΓb : ∀ b, Group (Γb b)
  | false => inferInstanceAs (Group (ℝ ≃ₐ[ℝ] ℝ))
  | true => inferInstanceAs (Group (ℂ ≃ₐ[ℝ] ℂ))

instance finiteΓb : ∀ b, Finite (Γb b)
  | false => inferInstanceAs (Finite (ℝ ≃ₐ[ℝ] ℝ))
  | true => inferInstanceAs (Finite (ℂ ≃ₐ[ℝ] ℂ))

/-- The modules: `ℝ^×` and `ℂ^×`. -/
def Ab : ∀ b, Rep ℤ (Γb b)
  | false => repR
  | true => repC

/-- The classes. -/
def uB : ∀ b, groupCohomology.H2 (Ab b)
  | false => uR
  | true => uC

/-- The relative Weil groups: `ℝ^×` and `W_ℝ`. -/
def Wb : Bool → Type
  | false => ℝˣ
  | true => Real.weilGroup

instance groupWb : ∀ b, Group (Wb b)
  | false => inferInstanceAs (Group ℝˣ)
  | true => inferInstanceAs (Group Real.weilGroup)

/-- The topologies: `ℝ^×` and `W_ℝ ⊆ ℍ^×`. -/
instance topWb : ∀ b, TopologicalSpace (Wb b)
  | false => inferInstanceAs (TopologicalSpace ℝˣ)
  | true => inferInstanceAs (TopologicalSpace Real.weilGroup)

instance isTopologicalGroupWb : ∀ b, IsTopologicalGroup (Wb b)
  | false => inferInstanceAs (IsTopologicalGroup ℝˣ)
  | true => inferInstanceAs (IsTopologicalGroup Real.weilGroup)

/-- The extensions. -/
def extB : ∀ b, GroupExtension (Multiplicative (Ab b)) (Wb b) (Γb b)
  | false => extR
  | true => extC

theorem isWeilExtension_extB : ∀ b, (extB b).IsWeilExtension (uB b)
  | false => isWeilExtension_extR
  | true => isWeilExtension_extC

theorem isOpen_range_extB : ∀ b, IsOpen (Set.range (extB b).inl)
  | false => by
    change IsOpen (Set.range inlR)
    rw [inlR_surjective.range_eq]
    exact isOpen_univ
  | true => isOpen_range_inlC

/-- Restriction `Gal(ℂ/ℝ) → Gal(ℝ/ℝ)`. -/
def resB : ∀ {i j : Bool}, i ≤ j → Γb j →* Γb i
  | false, false, _ => MonoidHom.id _
  | true, true, _ => MonoidHom.id _
  | false, true, _ => 1
  | true, false, h => absurd h (by decide)

/-- The transition maps. -/
def trB : ∀ {i j : Bool}, i ≤ j → Wb j →* Wb i
  | false, false, _ => MonoidHom.id _
  | true, true, _ => MonoidHom.id _
  | false, true, _ => trN
  | true, false, h => absurd h (by decide)

theorem continuous_trB : ∀ {i j : Bool} (h : i ≤ j), Continuous (trB h)
  | false, false, _ => continuous_id
  | true, true, _ => continuous_id
  | false, true, _ => continuous_trN
  | true, false, h => absurd h (by decide)

theorem isQuotientMap_trB : ∀ {i j : Bool} (h : i ≤ j), Topology.IsQuotientMap (trB h)
  | false, false, _ => .id
  | true, true, _ => .id
  | false, true, _ => ComplementaryLemmas.WeilSystemReal.isQuotientMap_trN
  | true, false, h => absurd h (by decide)

/-- The inclusions of the modules. -/
def inclB : ∀ {i j : Bool}, i ≤ j → Ab i →+ Ab j
  | false, false, _ => AddMonoidHom.id _
  | true, true, _ => AddMonoidHom.id _
  | false, true, _ => ComplementaryLemmas.WeilSystemReal.inclN
  | true, false, h => absurd h (by decide)

theorem injective_inclB : ∀ {i j : Bool} (h : i ≤ j), Function.Injective (inclB h)
  | false, false, _ => Function.injective_id
  | true, true, _ => Function.injective_id
  | false, true, _ => ComplementaryLemmas.WeilSystemReal.injective_inclN
  | true, false, h => absurd h (by decide)

theorem inclB_inclB : ∀ {i j l : Bool} (hij : i ≤ j) (hjl : j ≤ l) (a : Ab i),
    inclB hjl (inclB hij a) = inclB (hij.trans hjl) a := by
  intro i j l hij hjl a
  cases i <;> cases j <;> cases l <;> first | rfl | exact absurd hij (by decide) |
    exact absurd hjl (by decide)

theorem ρ_inclB : ∀ {i j : Bool} (h : i ≤ j) (σ : Γb j) (a : Ab i),
    (Ab j).ρ σ (inclB h a) = inclB h ((Ab i).ρ (resB h σ) a)
  | false, false, _, _, _ => rfl
  | true, true, _, _, _ => rfl
  | false, true, _, σ, a => ComplementaryLemmas.WeilSystemReal.ρ_inclN σ a
  | true, false, h, _, _ => absurd h (by decide)

theorem exists_inclB_eq : ∀ {i j : Bool} (h : i ≤ j) (a : Ab j),
    (∀ σ, resB h σ = 1 → (Ab j).ρ σ a = a) → ∃ b, inclB h b = a
  | false, false, _, a, _ => ⟨a, rfl⟩
  | true, true, _, a, _ => ⟨a, rfl⟩
  | false, true, _, a, ha =>
    ComplementaryLemmas.WeilSystemReal.exists_inclN_eq a (ha Complex.conjAe rfl)
  | true, false, h, _, _ => absurd h (by decide)

/-- The transfer over the trivial subgroup is the identity of `A`. -/
theorem inl_extensionTransfer_of_trivial {A W Γ : Type*} [CommGroup A] [Group W] [Group Γ]
    [Finite Γ] (E : GroupExtension A W Γ) (H : Subgroup Γ) (hH : ∀ σ ∈ H, σ = 1)
    (w : H.comap E.rightHom) : E.inl (ComplementaryLemmas.extensionTransfer E H w) = w := by
  have hw : (w : W) ∈ E.inl.range := by
    rw [E.range_inl_eq_ker_rightHom, MonoidHom.mem_ker]
    exact hH _ w.2
  obtain ⟨a, ha⟩ := hw
  let _ : Unique H := ⟨⟨1⟩, fun σ => Subtype.ext (hH σ σ.2)⟩
  rw [ComplementaryLemmas.extensionTransfer_eq_finprod E H w (fun _ => 1)
    (fun σ => (map_one _).trans (hH σ σ.2).symm) (fun _ => a)
    (fun _ => (mul_one _).trans (ha.symm.trans (one_mul _).symm))]
  exact (congrArg E.inl (finprod_unique _)).trans ha

/-- A product over `Gal(ℂ/ℝ)`. -/
theorem finprod_galC {M : Type*} [CommMonoid M] (H : Subgroup (ℂ ≃ₐ[ℝ] ℂ)) (hH : ∀ σ, σ ∈ H)
    (f : H → M) : ∏ᶠ σ, f σ = f ⟨Complex.conjAe, hH _⟩ * f ⟨1, hH _⟩ := by
  let e : Bool → H := fun b => ⟨cond b Complex.conjAe 1, hH _⟩
  have he : Function.Bijective e := by
    constructor
    · intro a b h
      have h' := congrArg Subtype.val h
      cases a <;> cases b
      · rfl
      · exact absurd h'.symm conjAe_ne_one
      · exact absurd h' conjAe_ne_one
      · rfl
    · rintro ⟨σ, hσ⟩
      rcases galC_cases σ with rfl | rfl
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
  exact (finprod_eq_of_bijective (f := fun b => f (e b)) (g := f) e he fun _ => rfl).symm.trans
    ((finprod_eq_prod_of_fintype _).trans (Fintype.prod_bool _))

theorem rightHom_sC (σ : ℂ ≃ₐ[ℝ] ℂ) : extC.rightHom (sC σ) = σ := by
  rcases galC_cases σ with rfl | rfl
  · have e : sC 1 = 1 := if_pos rfl
    exact (congrArg rightHomC e).trans (map_one _)
  · have e : sC Complex.conjAe = jW := if_neg conjAe_ne_one
    exact (congrArg rightHomC e).trans rightHomC_jW

theorem mul_eq_normW {q j : ℍ[ℝ]} {y z : ℂ}
    (hj : j.re = 0 ∧ j.imI = 0 ∧ j.imJ = 1 ∧ j.imK = 0)
    (h : (IsC q ∧ q = (y : ℍ[ℝ]) ∧ q * j = j * (z : ℍ[ℝ])) ∨
      (IsJ q ∧ q = j * (y : ℍ[ℝ]) ∧ q * j = (z : ℍ[ℝ]))) :
    z * y = ((normW q : ℝ) : ℂ) := by
  obtain ⟨j1, j2, j3, j4⟩ := hj
  rcases h with ⟨⟨h1, h2⟩, h3, h4⟩ | ⟨⟨h1, h2⟩, h3, h4⟩
  · have a1 := congrArg QuaternionAlgebra.re h3
    have a2 := congrArg QuaternionAlgebra.imI h3
    have b1 := congrArg QuaternionAlgebra.imJ h4
    have b2 := congrArg QuaternionAlgebra.imK h4
    simp [j1, j2, j3, j4, h1, h2] at a1 a2 b1 b2
    have y1 : y.re = q.re := by linarith
    have y2 : y.im = q.imI := by linarith
    have z1 : z.re = q.re := by linarith
    have z2 : z.im = -q.imI := by linarith
    apply Complex.ext
    · rw [Complex.mul_re, Complex.ofReal_re, normW, y1, y2, z1, z2, h1, h2]
      ring
    · rw [Complex.mul_im, Complex.ofReal_im, y1, y2, z1, z2]
      ring
  · have a1 := congrArg QuaternionAlgebra.imJ h3
    have a2 := congrArg QuaternionAlgebra.imK h3
    have b1 := congrArg QuaternionAlgebra.re h4
    have b2 := congrArg QuaternionAlgebra.imI h4
    simp [j1, j2, j3, j4, h1, h2] at a1 a2 b1 b2
    have y1 : y.re = q.imJ := by linarith
    have y2 : y.im = -q.imK := by linarith
    have z1 : z.re = -q.imJ := by linarith
    have z2 : z.im = -q.imK := by linarith
    apply Complex.ext
    · rw [Complex.mul_re, Complex.ofReal_re, normW, y1, y2, z1, z2, h1, h2]
      ring
    · rw [Complex.mul_im, Complex.ofReal_im, y1, y2, z1, z2]
      ring

/-- The transfer `W_ℝ → ℂ^×` is the transition map `W_ℝ → ℝ^×`. -/
theorem extensionTransfer_extC (H : Subgroup (ℂ ≃ₐ[ℝ] ℂ)) (hH : ∀ σ, σ ∈ H)
    (w : H.comap extC.rightHom) :
    ComplementaryLemmas.extensionTransfer extC H w =
      .ofAdd (ComplementaryLemmas.WeilSystemReal.inclN (Additive.ofMul (trN w))) := by
  have hc : ∀ σ : H, ∃ c, (w : Real.weilGroup) * sC σ =
      sC (extC.rightHom w * σ) * extC.inl c := fun σ => by
    have h : (sC (extC.rightHom w * σ))⁻¹ * ((w : Real.weilGroup) * sC σ) ∈ extC.inl.range := by
      rw [extC.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul, map_inv, map_mul,
        rightHom_sC, rightHom_sC, inv_mul_cancel]
    obtain ⟨c, hc⟩ := h
    exact ⟨c, by rw [hc, mul_inv_cancel_left]⟩
  choose c hc using hc
  rw [ComplementaryLemmas.extensionTransfer_eq_finprod extC H w (fun σ => sC σ)
    (fun σ => rightHom_sC σ) c hc, finprod_galC H hH]
  have e1 : (w : Real.weilGroup) * sC 1 =
      sC (rightHomC (w : Real.weilGroup) * 1) * inlC (c ⟨1, hH _⟩) := hc ⟨1, hH _⟩
  have e2 : (w : Real.weilGroup) * sC Complex.conjAe =
      sC (rightHomC (w : Real.weilGroup) * Complex.conjAe) * inlC (c ⟨Complex.conjAe, hH _⟩) :=
    hc ⟨Complex.conjAe, hH _⟩
  have s1 : sC 1 = 1 := if_pos rfl
  have sj : sC Complex.conjAe = jW := if_neg conjAe_ne_one
  have key : ((toU (Multiplicative.toAdd (c ⟨Complex.conjAe, hH _⟩)) : ℂˣ) : ℂ) *
      ((toU (Multiplicative.toAdd (c ⟨1, hH _⟩)) : ℂˣ) : ℂ) =
      ((normW (qt (w : Real.weilGroup)) : ℝ) : ℂ) := by
    refine mul_eq_normW (j := qt jW) ⟨rfl, rfl, rfl, rfl⟩ ?_
    rcases isC_or_isJ (w : Real.weilGroup) with h | h
    · rw [rightHomC_of_isC h, one_mul, s1, one_mul, mul_one] at e1
      rw [rightHomC_of_isC h, one_mul, sj] at e2
      exact Or.inl ⟨h, (congrArg qt e1 :), (congrArg qt e2 :)⟩
    · rw [rightHomC_of_isJ h, mul_one, s1, sj, mul_one] at e1
      rw [rightHomC_of_isJ h, conjAe_mul_self, s1, sj, one_mul] at e2
      exact Or.inr ⟨h, (congrArg qt e1 :), (congrArg qt e2 :)⟩
  exact Units.ext key

/-- The transition maps are given by the transfer. -/
theorem exists_extensionTransfer_extB : ∀ {i j : Bool} (h : i ≤ j)
    (w : (resB h).ker.comap (extB j).rightHom), ∃ a : Ab i,
      (extB i).inl (.ofAdd a) = trB h w ∧
        ComplementaryLemmas.extensionTransfer (extB j) (resB h).ker w = .ofAdd (inclB h a)
  | false, false, h, w =>
    ⟨Multiplicative.toAdd (ComplementaryLemmas.extensionTransfer (extB false) (resB h).ker w),
      inl_extensionTransfer_of_trivial (extB false) (resB h).ker
        (fun _ hσ => (MonoidHom.mem_ker.1 hσ :)) w, rfl⟩
  | true, true, h, w =>
    ⟨Multiplicative.toAdd (ComplementaryLemmas.extensionTransfer (extB true) (resB h).ker w),
      inl_extensionTransfer_of_trivial (extB true) (resB h).ker
        (fun _ hσ => (MonoidHom.mem_ker.1 hσ :)) w, rfl⟩
  | false, true, h, w =>
    ⟨Additive.ofMul (trN w.1), rfl,
      extensionTransfer_extC (resB h).ker (fun _ => MonoidHom.mem_ker.2 rfl) w⟩
  | true, false, h, _ => absurd h (by decide)

theorem extensionTransfer_extB_iff {i j : Bool} (h : i ≤ j)
    (w : (resB h).ker.comap (extB j).rightHom) (a : Ab i) :
    ComplementaryLemmas.extensionTransfer (extB j) (resB h).ker w = .ofAdd (inclB h a) ↔
      trB h w = (extB i).inl (.ofAdd a) := by
  obtain ⟨b, hb, hb'⟩ := exists_extensionTransfer_extB h w
  rw [hb', ← hb]
  constructor
  · intro e
    rw [injective_inclB h (Multiplicative.ofAdd.injective e)]
  · intro e
    rw [Multiplicative.ofAdd.injective ((extB i).inl_injective e)]

theorem commutator_mem_weilCommutator {W Γ : Type} [Group W] [TopologicalSpace W]
    [IsTopologicalGroup W] [Group Γ] (f : W →* Γ) (H : Subgroup Γ) {a b : W}
    (ha : f a ∈ H) (hb : f b ∈ H) : ⁅a, b⁆ ∈ f.weilCommutator H := by
  have ha' : a ∈ H.comap f := ha
  have hb' : b ∈ H.comap f := hb
  have h := Subgroup.commutator_mem_commutator ha' hb'
  unfold MonoidHom.weilCommutator
  first
    | exact Subgroup.le_topologicalClosure _ h
    | exact h
    | exact Subgroup.mem_map.2 ⟨⁅(⟨a, ha'⟩ : H.comap f), (⟨b, hb'⟩ : H.comap f)⁆,
        Subgroup.le_topologicalClosure _
        (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)), rfl⟩

theorem weilCommutator_le {W Γ : Type} [Group W] [TopologicalSpace W]
    [IsTopologicalGroup W] [Group Γ] (f : W →* Γ) (H : Subgroup Γ) (K : Subgroup W)
    (hK : IsClosed (K : Set W)) (h : ∀ a b, f a ∈ H → f b ∈ H → ⁅a, b⁆ ∈ K) :
    f.weilCommutator H ≤ K := by
  have h' : ⁅H.comap f, H.comap f⁆ ≤ K :=
    Subgroup.commutator_le.2 fun a ha b hb => h a b ha hb
  unfold MonoidHom.weilCommutator
  first
    | exact Subgroup.topologicalClosure_minimal _ h' hK
    | exact h'
    | exact Subgroup.map_le_iff_le_comap.2 (Subgroup.topologicalClosure_minimal _
        (Subgroup.map_le_iff_le_comap.1 ((Subgroup.map_subtype_commutator _).trans_le h'))
        (hK.preimage continuous_subtype_val))

/-- The commutator subgroup over the trivial subgroup is trivial, as `A` is abelian. -/
theorem weilCommutator_eq_bot {A W Γ : Type} [CommGroup A] [Group W] [TopologicalSpace W]
    [IsTopologicalGroup W] [T2Space W] [Group Γ] (E : GroupExtension A W Γ) (H : Subgroup Γ)
    (hH : ∀ σ ∈ H, σ = 1) : E.rightHom.weilCommutator H = ⊥ := by
  refine le_bot_iff.1 (weilCommutator_le _ _ _ ?_ fun a b ha hb => ?_)
  · rw [Subgroup.coe_bot]
    exact isClosed_singleton
  · have ha' : a ∈ E.inl.range := by
      rw [E.range_inl_eq_ker_rightHom, MonoidHom.mem_ker]
      exact hH _ ha
    have hb' : b ∈ E.inl.range := by
      rw [E.range_inl_eq_ker_rightHom, MonoidHom.mem_ker]
      exact hH _ hb
    obtain ⟨x, hx⟩ := ha'
    obtain ⟨y, hy⟩ := hb'
    rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm, ← hx, ← hy]
    exact (map_mul E.inl x y).symm.trans
      ((congrArg E.inl (mul_comm x y)).trans (map_mul E.inl y x))

/-- Hilbert 90 for `ℂ/ℝ`. -/
theorem exists_conj_eq_mul {z : ℂ} (hz : z * starRingEnd ℂ z = 1) :
    ∃ y : ℂ, y ≠ 0 ∧ starRingEnd ℂ y = z * y := by
  by_cases h : z = -1
  · refine ⟨Complex.I, Complex.I_ne_zero, ?_⟩
    rw [h, Complex.conj_I]
    ring
  · refine ⟨1 + starRingEnd ℂ z, fun h0 => h ?_, ?_⟩
    · have h1 := congrArg (starRingEnd ℂ) h0
      rw [map_add, map_one, Complex.conj_conj, map_zero] at h1
      linear_combination h1
    · rw [map_add, map_one, Complex.conj_conj]
      linear_combination (-1 : ℂ) * hz

/-- The kernel of `W_ℝ → ℝ^×` is the commutator subgroup of `W_ℝ`. -/
theorem ker_trN (H : Subgroup (ℂ ≃ₐ[ℝ] ℂ)) (hH : ∀ σ, σ ∈ H) :
    trN.ker = extC.rightHom.weilCommutator H := by
  refine le_antisymm (fun w hw => ?_) (weilCommutator_le _ _ _ ?_ fun a b _ _ => ?_)
  · have hn : normW (qt w) = 1 := congrArg Units.val (MonoidHom.mem_ker.1 hw)
    have hC : IsC (qt w) := by
      rcases isC_or_isJ w with h | h
      · exact h
      · exfalso
        obtain ⟨h1, h2⟩ := h
        rw [normW, h1, h2] at hn
        nlinarith [sq_nonneg (qt w).imJ, sq_nonneg (qt w).imK]
    have hr : w ∈ extC.inl.range := by
      rw [extC.range_inl_eq_ker_rightHom, MonoidHom.mem_ker]
      exact rightHomC_of_isC hC
    obtain ⟨a, rfl⟩ := hr
    obtain ⟨z, hza⟩ : ∃ z : ℂˣ, a = Multiplicative.ofAdd (ofU z) :=
      ⟨toU (Multiplicative.toAdd a), rfl⟩
    rw [hza] at hn ⊢
    have hn' : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 - (0 : ℝ) ^ 2 - (0 : ℝ) ^ 2 = 1 := hn
    have hs : Complex.normSq (z : ℂ) = 1 := by
      rw [Complex.normSq_apply]
      linear_combination hn'
    have hz : (z : ℂ) * starRingEnd ℂ (z : ℂ) = 1 := by
      rw [Complex.mul_conj, hs, Complex.ofReal_one]
    obtain ⟨y, hy0, hy⟩ := exists_conj_eq_mul hz
    have hu : z * Units.mk0 y hy0 = Complex.conjAe • Units.mk0 y hy0 := Units.ext (by
      rw [Units.val_mul, Units.val_mk0]
      exact hy.symm)
    have e : inlC (Multiplicative.ofAdd (ofU z)) =
        ⁅jW, inlC (Multiplicative.ofAdd (ofU (Units.mk0 y hy0)))⁆ := by
      rw [commutatorElement_def, mul_inlC jW, rightHomC_jW, rho_ofU, mul_inv_cancel_right,
        eq_mul_inv_iff_mul_eq, ← map_mul]
      have h3 := congrArg (fun u : ℂˣ => inlC (Multiplicative.ofAdd (ofU u))) hu
      exact h3
    have h4 := commutator_mem_weilCommutator extC.rightHom H (a := jW)
      (b := inlC (Multiplicative.ofAdd (ofU (Units.mk0 y hy0)))) (hH _) (hH _)
    rw [← e] at h4
    exact h4
  · have e : (trN.ker : Set Real.weilGroup) = {w | normW (qt w) = 1} := by
      ext w
      rw [SetLike.mem_coe, MonoidHom.mem_ker]
      exact ⟨fun h => (congrArg Units.val h :), fun h => Units.ext h⟩
    rw [e]
    exact isClosed_eq (continuous_normW.comp continuous_qt) continuous_const
  · rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact mul_comm _ _

instance t2SpaceWb : ∀ b, T2Space (Wb b)
  | false => (T2Space.of_injective_continuous (f := fun x : ℝˣ => (x : ℝ))
      (fun _ _ h => Units.ext h) Units.continuous_val : T2Space ℝˣ)
  | true => (T2Space.of_injective_continuous (f := qt)
      (fun _ _ h => Subtype.ext (Units.ext h)) continuous_qt : T2Space Real.weilGroup)

/-- The kernels of the transition maps are the commutator subgroups. -/
theorem ker_trB : ∀ {i j : Bool} (h : i ≤ j),
    (trB h).ker = (extB j).rightHom.weilCommutator (resB h).ker
  | false, false, h => ((MonoidHom.ker_eq_bot_iff (trB h)).2 fun _ _ e => e).trans
      (weilCommutator_eq_bot (extB false) (resB h).ker
        (fun _ hσ => (MonoidHom.mem_ker.1 hσ :))).symm
  | true, true, h => ((MonoidHom.ker_eq_bot_iff (trB h)).2 fun _ _ e => e).trans
      (weilCommutator_eq_bot (extB true) (resB h).ker
        (fun _ hσ => (MonoidHom.mem_ker.1 hσ :))).symm
  | false, true, h => ker_trN (resB h).ker (fun _ => MonoidHom.mem_ker.2 rfl)
  | true, false, h => absurd h (by decide)

/-- The Weil system of the class formation `(Gal(ℂ/ℝ), ℂ^×)` over the layers `ℝ ⊆ ℂ`
(Milne, *Arithmetic duality theorems*, §8, Example 8.1(b) and case (d)): `W_{ℝ/ℝ} = ℝ^×`,
`W_{ℂ/ℝ} = W_ℝ ⊆ ℍ^×` with class `u_{ℂ/ℝ} ≠ 0`, usual topologies; its limit is `W_ℝ`. -/
def wsReal : WeilSystem Bool := by
  refine' {
    Γ := Γb
    group := groupΓb
    A := Ab
    u := uB
    W := Wb
    groupW := groupWb
    topW := topWb
    isTopologicalGroupW := isTopologicalGroupWb
    ext := extB
    isWeilExtension := isWeilExtension_extB
    isOpen_range_inl := isOpen_range_extB
    res := resB
    tr := trB
    rightHom_tr := by
      intro i j h w
      cases i <;> cases j
      · exact (galR_eq_one _).trans (galR_eq_one _).symm
      · exact (galR_eq_one _).trans (galR_eq_one _).symm
      · exact absurd h (by decide)
      · rfl
    tr_refl := fun i w => by cases i <;> rfl
    tr_tr := by
      intro i j l hij hjl w
      cases i <;> cases j <;> cases l <;> first | rfl | exact absurd hij (by decide) |
        exact absurd hjl (by decide)
    .. }
  all_goals try first
    | exact inclB
    | exact isQuotientMap_trB
    | exact injective_inclB
    | exact inclB_inclB
    | exact ker_trB
    | exact ρ_inclB
    | exact fun h σ a => (ρ_inclB h σ a).symm
    | exact exists_inclB_eq
    | exact finiteΓb
    | exact exists_extensionTransfer_extB
    | exact fun h w => (exists_extensionTransfer_extB h w).imp fun _ p => ⟨p.1.symm, p.2⟩
    | exact fun h w => (exists_extensionTransfer_extB h w).imp fun _ p => ⟨p.2, p.1⟩
    | exact fun h w => (exists_extensionTransfer_extB h w).imp fun _ p => ⟨p.2, p.1.symm⟩
    | exact extensionTransfer_extB_iff
    | exact fun h w a => (extensionTransfer_extB_iff h w a).symm
    | exact fun h w a e => (extensionTransfer_extB_iff h w a).1 e
    | exact fun h w a e => (extensionTransfer_extB_iff h w a).1 e.symm
    | exact fun h w a e => ((extensionTransfer_extB_iff h w a).1 e).symm
    | exact fun h w a e => ((extensionTransfer_extB_iff h w a).1 e.symm).symm
    | exact fun h w a e => (extensionTransfer_extB_iff h w a).2 e
    | exact fun h w a e => (extensionTransfer_extB_iff h w a).2 e.symm
    | exact fun h w a e => ((extensionTransfer_extB_iff h w a).2 e).symm
    | exact fun h w a e => ((extensionTransfer_extB_iff h w a).2 e.symm).symm

/-- The class `u_{ℂ/ℝ}` is nonzero: the factor set `j² = -1` is not a coboundary, since
`-1` is not a norm `z̄ z` from `ℂ^×`. -/
theorem uC_ne_zero : uC ≠ 0 := by
  intro h
  rw [uC, groupCohomology.H2π_eq_zero_iff] at h
  obtain ⟨g, hg⟩ := h
  have h11 := congrFun hg (1, 1)
  have hcc := congrFun hg (Complex.conjAe, Complex.conjAe)
  simp only [groupCohomology.d₁₂_hom_apply] at h11 hcc
  have f11 : fCocC (1, 1) = 0 := if_neg fun h => conjAe_ne_one h.1.symm
  have fcc : fCocC (Complex.conjAe, Complex.conjAe) = ofU (-1) := if_pos ⟨rfl, rfl⟩
  change _ = fCocC (1, 1) at h11
  change _ = fCocC (Complex.conjAe, Complex.conjAe) at hcc
  rw [f11, map_one, Module.End.one_apply, mul_one, sub_self, zero_add] at h11
  rw [fcc, conjAe_mul_self, h11, sub_zero] at hcc
  obtain ⟨z, hz⟩ := exists_ofU (g Complex.conjAe)
  rw [hz, rho_ofU, ofU_add] at hcc
  have hzz : Complex.conjAe (z : ℂ) * z = -1 :=
    congrArg (fun a : repC => ((toU a : ℂˣ) : ℂ)) hcc
  rw [Complex.conjAe_coe, mul_comm, Complex.mul_conj] at hzz
  have hre := congrArg Complex.re hzz
  simp only [Complex.ofReal_re, Complex.neg_re, Complex.one_re] at hre
  linarith [Complex.normSq_nonneg (z : ℂ)]

/-- `W_ℝ` is not `ℂ^×`: `j` maps to complex conjugation. -/
theorem rightHomC_jW_ne_one : extC.rightHom jW ≠ 1 := by
  change rightHomC jW ≠ 1
  rw [rightHomC_jW]
  exact conjAe_ne_one

/-- The transition `W_ℝ → ℝ^×` sends `j ↦ -1`. -/
theorem normW_jW : normW (qt jW) = -1 := by
  have h1 : (qt jW).re = 0 := rfl
  have h2 : (qt jW).imI = 0 := rfl
  have h3 : (qt jW).imJ = 1 := rfl
  have h4 : (qt jW).imK = 0 := rfl
  simp [normW, h1, h2, h3, h4]

/-- The limit of the system is `W_ℝ` (its top layer). -/
theorem bijective_eval_wsReal :
    Function.Bijective (fun w : wsReal.weilGroup => (w : ∀ i, wsReal.W i) ⊤) :=
  wsReal.bijective_eval_top

end NT.Witnesses.NumberTheory.ClassFieldTheory.WeilGroup
