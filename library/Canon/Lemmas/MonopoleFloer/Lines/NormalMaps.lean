/-
Official equivalences with the complex orientations.
-/
import Canon.Lemmas.MonopoleFloer.Lines.ComplexPairs
import Canon.Lemmas.MonopoleFloer.Lines.OfficialMaps

/-!
# Normal equivalences

The continuation map of a step depends on an orientation of the monopole equations, and so it is
known up to a sign.  The complex orientation at complex linear limits makes it unique.

## Main definitions

* `FurtherProofs.MonopoleKnot.DataPath.IsNormalStep`: the map of a short step with this sign.
* `FurtherProofs.MonopoleKnot.DataPath.IsNormal`: official equivalences with these signs.
* `FurtherProofs.MonopoleKnot.DataPath.IsNormalBetween`: those along a segment of one-forms.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.IsOfficial.of_form_eq`: other primitives.
* `FurtherProofs.MonopoleKnot.DataPath.IsNormal.isEquiv`
* `FurtherProofs.MonopoleKnot.DataPath.IsOfficial.exists_isNormal`
-/

open Finsupp Manifold MonopoleFloer Set
open scoped ContDiff Manifold

noncomputable section

/-- An equivalence of complexes with another sign. -/
theorem MonopoleFloer.IsActionEquiv.units_smul {Λ G G' : Type*} {A : Λ → ℝ} {a : ℝ} {lab : G → Λ}
    {deg : G → ℤ} {lab' : G' → Λ} {deg' : G' → ℤ} {δ U : Module.End ℤ (G →₀ ℤ)}
    {δ' U' : Module.End ℤ (G' →₀ ℤ)} {F : (G →₀ ℤ) →ₗ[ℤ] (G' →₀ ℤ)}
    (h : IsActionEquiv A a lab deg lab' deg' δ U δ' U' F) (η : ℤˣ) :
    IsActionEquiv A a lab deg lab' deg' δ U δ' U' (η • F) := by
  obtain ⟨⟨F', hF⟩, Z, hZ, h1⟩ := h
  have h2 (x : G →₀ ℤ) : (η : ℤ) • (η : ℤ) • x = x := by
    rw [smul_smul, Int.units_coe_mul_self, one_smul]
  have h3 (x : G' →₀ ℤ) : (η : ℤ) • (η : ℤ) • x = x := by
    rw [smul_smul, Int.units_coe_mul_self, one_smul]
  refine ⟨⟨η • F', fun g hg g' h0 => hF.isClusterMap g hg g' fun h1 => h0 ?_,
    fun g hg g' h0 => hF.isClusterMap_inverse g hg g' fun h1 => h0 ?_, fun g hg => ?_,
    fun g hg => ?_, ?_, ?_⟩, η • Z, fun g hg g' h0 => hZ g hg g' fun h1 => h0 ?_, fun g hg => ?_⟩
  · rw [Units.smul_def, LinearMap.smul_apply, Finsupp.smul_apply, h1, smul_zero]
  · rw [Units.smul_def, LinearMap.smul_apply, Finsupp.smul_apply, h1, smul_zero]
  · simp only [Units.smul_def, LinearMap.smul_apply, map_smul, hF.comp_differential g hg]
  · simp only [Units.smul_def, LinearMap.smul_apply, map_smul, hF.inverse_comp_differential g hg]
  · simpa only [Units.smul_def, LinearMap.smul_apply, map_smul, h2] using hF.exists_homotopy
  · simpa only [Units.smul_def, LinearMap.smul_apply, map_smul, h3] using hF.exists_homotopy_inverse
  · rw [Units.smul_def, LinearMap.smul_apply, Finsupp.smul_apply, h1, smul_zero]
  · simp only [Units.smul_def, LinearMap.smul_apply, map_smul, ← smul_sub, h1 g hg, smul_add]

namespace FurtherProofs.MonopoleKnot.DataPath

open SpincBundle.Continuation (IsMapOf)

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] (P : DataPath Y)

variable (s : ℝ) {ξ ξ' : Y → Fin 3 → ℝ}
  (hξ : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ ξ) (hξ' : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ ξ')
  {Λ : Type*} {A : Λ → ℝ} {lab : GradedLabel A → Set (MonopoleFloer.Field Y)} {a : ℝ}

/-- The map `F` is the continuation map of a step, as in `IsStepMap`, with the complex orientation
at complex linear limits. -/
def IsNormalStep (t ρ : ℝ) (X X' : (P.datum s).LabelledDatum lab a)
    (F : (X.toChange.datum.CriticalClass →₀ ℤ) →ₗ[ℤ] (X'.toChange.datum.CriticalClass →₀ ℤ)) :
    Prop :=
  letI : MeasurableSpace Y := borel Y
  haveI : BorelSpace Y := ⟨rfl⟩
  ∃ u u', |u - t| ≤ ρ ∧ |u' - t| ≤ ρ ∧
    (P.exactLine s hξ hξ').IsNearChange ρ (P.onLine hξ hξ' u X.toChange) ∧
    (P.exactLine s hξ hξ').IsNearChange ρ (P.onLine hξ hξ' u' X'.toChange) ∧
    let V := ((P.exactLine s hξ hξ').toLine (.step u u')).change (P.onLine hξ hξ' u X.toChange)
      (P.onLine hξ hξ' u' X'.toChange)
    ∃ η : ℤˣ, SpincBundle.Continuation.IsComplexSign (N := X.counted) (N' := X'.counted) V.ends η ∧
      IsMapOf (N := X.counted) (N' := X'.counted) V.ends (V.equation 1)
        {ζ | V.bundle.IsForm ζ ∧ tsupport ζ ⊆ V.core ∧ ∀ x, ‖ζ x‖ ≤ ρ} (η • F)

open Classical in
/-- **Normal equivalences** are official equivalences whose steps have the complex orientations. -/
inductive IsNormal (ρ : ℝ → ℝ) : ∀ X X' : (P.datum s).LabelledDatum lab a,
    ((X.toChange.datum.CriticalClass →₀ ℤ) →ₗ[ℤ] (X'.toChange.datum.CriticalClass →₀ ℤ)) → Prop
  | step {X X' F} (h : X.IsEquiv X' F) {t : ℝ} (ht : t ∈ Icc 0 1)
    (hF : P.IsNormalStep s hξ hξ' t (ρ t) X X' F) : IsNormal ρ X X' F
  | restrict {X X' F} (h : X.IsEquiv X' F) (hX : X.IsVariant X')
    (hF : ∀ g g', F (single g 1) g' =
      if ∃ x, g.IsRepresentedBy x ∧ g'.IsRepresentedBy x then 1 else 0) : IsNormal ρ X X' F
  | comp {X X' X'' F F'} (hF : IsNormal ρ X X' F) (hF' : IsNormal ρ X' X'' F') :
    IsNormal ρ X X'' (F' ∘ₗ F)

/-- Normal equivalences along the segment from the one-form `v` to `v'`. -/
def IsNormalBetween (v v' : Y → Fin 3 → ℝ) (ρ : ℝ → ℝ) (X X' : (P.datum s).LabelledDatum lab a)
    (F : (X.toChange.datum.CriticalClass →₀ ℤ) →ₗ[ℤ] (X'.toChange.datum.CriticalClass →₀ ℤ)) :
    Prop :=
  ∃ (ξ ξ' : Y → Fin 3 → ℝ) (hξ : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ ξ)
    (hξ' : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ ξ'),
    (∀ t, (P.exactLine s hξ hξ').form t = v + t • (v' - v)) ∧ P.IsNormal s hξ hξ' ρ X X' F

variable {P s hξ hξ'} {ρ : ℝ → ℝ} {X X' : (P.datum s).LabelledDatum lab a} {F}

section Primitives

variable {θ θ' : Y → Fin 3 → ℝ} {hθ : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ θ}
  {hθ' : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ θ'}
  (h : ∀ t, (P.exactLine s hξ hξ').form t = (P.exactLine s hθ hθ').form t)
include h

/-- **Steps depend on the one-forms** only, not on their primitives. -/
theorem IsStepMap.of_form_eq {t ρ : ℝ} (hF : P.IsStepMap s hξ hξ' t ρ X X' F) :
    P.IsStepMap s hθ hθ' t ρ X X' F := by
  let R (φ : ℝ → Y → Fin 3 → ℝ) (h1) (h2) : DataPath Y :=
    { P.exactLine s hξ hξ' with form := φ, contMDiff_form := h1, isTame := h2 }
  let c (φ h1 h2) (u : ℝ) (c : (P.datum s).Change) : ((R φ h1 h2).datum u).Change :=
    ⟨c.perturbation, c.isTame, c.allowed, c.gaugeField_mem⟩
  let Φ (φ h1 h2) : Prop :=
    letI : MeasurableSpace Y := borel Y
    haveI : BorelSpace Y := ⟨rfl⟩
    ∃ u u', |u - t| ≤ ρ ∧ |u' - t| ≤ ρ ∧ (R φ h1 h2).IsNearChange ρ (c φ h1 h2 u X.toChange) ∧
      (R φ h1 h2).IsNearChange ρ (c φ h1 h2 u' X'.toChange) ∧
      let V := ((R φ h1 h2).toLine (.step u u')).change (c φ h1 h2 u X.toChange)
        (c φ h1 h2 u' X'.toChange)
      IsMapOf (N := X.counted) (N' := X'.counted) V.ends (V.equation 1)
        {ζ | V.bundle.IsForm ζ ∧ tsupport ζ ⊆ V.core ∧ ∀ x, ‖ζ x‖ ≤ ρ} F
  have key {φ ψ h1 h2 h3 h4} (h : φ = ψ) (h' : Φ φ h1 h2) : Φ ψ h3 h4 := by
    subst h
    exact h'
  exact key (funext h) (h1 := (P.exactLine s hξ hξ').contMDiff_form)
    (h2 := (P.exactLine s hξ hξ').isTame) (h3 := (P.exactLine s hθ hθ').contMDiff_form)
    (h4 := (P.exactLine s hθ hθ').isTame) hF

/-- **Official equivalences depend on the one-forms** only, not on their primitives. -/
theorem IsOfficial.of_form_eq (hF : P.IsOfficial s hξ hξ' ρ X X' F) :
    P.IsOfficial s hθ hθ' ρ X X' F := by
  induction hF with
  | step h1 ht hF => exact .step h1 ht (IsStepMap.of_form_eq h hF)
  | restrict h1 hX hF => exact .restrict h1 hX hF
  | comp _ _ h1 h2 => exact .comp h1 h2

end Primitives

theorem IsNormal.isEquiv (h : P.IsNormal s hξ hξ' ρ X X' F) : X.IsEquiv X' F := by
  induction h with
  | step h => exact h
  | restrict h => exact h
  | comp _ _ h h' => exact h'.comp h

/-- Longer steps. -/
theorem IsNormal.mono {ρ' : ℝ → ℝ} (h : P.IsNormal s hξ hξ' ρ X X' F)
    (hρ : ∀ t ∈ Icc (0 : ℝ) 1, ρ t ≤ ρ' t) : P.IsNormal s hξ hξ' ρ' X X' F := by
  induction h with
  | step h ht hF =>
    obtain ⟨u, u', h1, h2, h3, h4, η, hη, R, h5, h6, ⟨ζ, hζ, h7⟩, h8⟩ := hF
    exact .step h ht ⟨u, u', h1.trans (hρ _ ht), h2.trans (hρ _ ht), h3.mono (hρ _ ht),
      h4.mono (hρ _ ht), η, hη, R, h5, h6, ⟨ζ, ⟨hζ.1, hζ.2.1, fun x => (hζ.2.2 x).trans (hρ _ ht)⟩,
        h7⟩, h8⟩
  | restrict h hX hF => exact .restrict h hX hF
  | comp _ _ h h' => exact h.comp h'

theorem IsNormalBetween.isEquiv {v v'} (h : P.IsNormalBetween s v v' ρ X X' F) :
    X.IsEquiv X' F := by
  obtain ⟨_, _, _, _, -, h⟩ := h
  exact h.isEquiv

/-- Longer steps. -/
theorem IsNormalBetween.mono {v v'} {ρ' : ℝ → ℝ} (h : P.IsNormalBetween s v v' ρ X X' F)
    (hρ : ∀ t ∈ Icc (0 : ℝ) 1, ρ t ≤ ρ' t) : P.IsNormalBetween s v v' ρ' X X' F := by
  obtain ⟨ξ, ξ', hξ, hξ', h1, h⟩ := h
  exact ⟨ξ, ξ', hξ, hξ', h1, h.mono hρ⟩

/-- **Official equivalences are normal** up to a sign. -/
theorem IsOfficial.exists_isNormal (h : P.IsOfficial s hξ hξ' ρ X X' F) :
    ∃ η : ℤˣ, P.IsNormal s hξ hξ' ρ X X' (η • F) := by
  induction h with
  | step h ht hF =>
    let : MeasurableSpace Y := borel Y
    have : BorelSpace Y := ⟨rfl⟩
    obtain ⟨u, u', h1, h2, h3, h4, h5⟩ := hF
    obtain ⟨η, hη⟩ := SpincBundle.Continuation.exists_isComplexSign (W := _)
      fun _ => (P.exactLine s hξ hξ').isSmooth_pairI (L := .step u u')
    refine ⟨η, .step (h.units_smul η) ht ⟨u, u', h1, h2, h3, h4, η, hη, ?_⟩⟩
    rwa [smul_smul, Int.units_mul_self, one_smul]
  | restrict h hX hF => exact ⟨1, by simpa only [one_smul] using IsNormal.restrict h hX hF⟩
  | comp _ _ h h' =>
    obtain ⟨η, h⟩ := h
    obtain ⟨η', h'⟩ := h'
    refine ⟨η' * η, ?_⟩
    convert h.comp h' using 1
    ext
    simp [Units.smul_def, mul_smul]

end FurtherProofs.MonopoleKnot.DataPath
