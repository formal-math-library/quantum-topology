/-
Entries of resting parts of a way, seen from references for other one-forms.
-/
import Canon.Lemmas.MonopoleFloer.Levels.ReferencePaths
import Canon.Lemmas.MonopoleFloer.Lines.SignedLegs
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# References for the frames alone

The entry of normal maps along a resting part of a way is seen from limits of operators, the
references.  These only depend on the frames of the data.  So they may belong to a second family
with the same frames and any one-forms.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.HasLegEntry.exists_hasEntry_of_frame_eq`
-/

open Manifold MonopoleFloer UniformSpace
open scoped ContDiff

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.DataPath

open InstantonKnot SliceDatum

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y]

/-- Data with the same frames differ in their one-forms only. -/
private theorem exists_eq_of_frame_eq {P P' : DataPath Y} (hf : P'.frame = P.frame)
    (hd : P'.direction = P.direction) : ∃ (α : ℝ → Y → Fin 3 → ℝ) (hα : _) (ht : _),
      P' = { P with form := α, contMDiff_form := hα, isTame := ht } := by
  obtain ⟨e, he, he', m, hm, hm0, α, hα, ht⟩ := P
  obtain ⟨e₁, he₁, he₁', m₁, hm₁, hm0₁, α₁, hα₁, ht₁⟩ := P'
  obtain rfl : e₁ = e := hf
  obtain rfl : m₁ = m := hd
  exact ⟨α₁, hα₁, ht₁, rfl⟩

variable [ConnectedSpace Y]

/-- The numbers of all paths of limits at `z`, for the frames of `P` and the one-forms `w`, have
the property `E`. -/
private def HasNumbers (P : DataPath Y) (O : OfficialLines) (w : ℝ → Y → Fin 3 → ℝ)
    (z : ℝ → MonopoleFloer.Field Y) (E : ℤ → Prop) : Prop :=
  ∀ {x r : ∀ v : unitInterval, (P.datum v).Limit}
    {u : ∀ v : unitInterval, (P.datum v).LimitSigns → ℤ} {m n : ℕ}
    {T : ∀ v : unitInterval, SquarePaths (Completion (SmoothSection (P.datum v).pairs)) ×
      (Fin m → ℝ) →L[ℝ] SquarePaths (Completion (SmoothSection (P.datum v).pairs)) ×
        (Fin n → ℝ)} {σ₀ : (P.datum (0 : unitInterval)).PathSigns}
    {σ₁ : (P.datum (1 : unitInterval)).PathSigns},
    (∀ v : unitInterval, (P.datum v).IsLimitAt (w v) (z v) (x v)) →
    P.IsMovingLimit (fun v : unitInterval => (v : ℝ)) r →
    P.IsReferenceSign (fun v : unitInterval => (v : ℝ)) r u →
    P.IsMovingOperator (fun v : unitInterval => (v : ℝ)) r x T →
    IsPathLine (r 0).term (O.line (P.datum (0 : unitInterval))) σ₀ →
    IsPathLine (r 1).term (O.line (P.datum (1 : unitInterval))) σ₁ →
      E ((σ₀ (r 0) (x 0) (T 0) * u 0 (O.line _) * O.path _ (.const (x 0))) *
        (σ₁ (r 1) (x 1) (T 1) * u 1 (O.line _) * O.path _ (.const (x 1))))

/-! ### Other one-forms -/

section WithForm

variable {P : DataPath Y} {α : ℝ → Y → Fin 3 → ℝ} {hα} {ht}

private theorem isLimitLine_of_withForm {t : ℝ} {ρ : (P.datum t).LimitSigns}
    (h : (({ P with form := α, contMDiff_form := hα, isTame := ht } : DataPath Y).datum
      t).IsLimitLine ρ) : (P.datum t).IsLimitLine ρ := h

private theorem isPathLine_of_withForm {t : ℝ} {β : (P.datum t).ZeroTerm}
    {ρ : (P.datum t).LimitSigns} {σ : (P.datum t).PathSigns}
    (h : IsPathLine (D := ({ P with form := α, contMDiff_form := hα, isTame := ht } :
      DataPath Y).datum t) β ρ σ) : IsPathLine β ρ σ := ⟨h.isGreenLine, h.apply_eq⟩

private theorem isPathLine_withForm {O : OfficialLines} {t : ℝ} {β : (P.datum t).ZeroTerm}
    {σ : (P.datum t).PathSigns} (h : IsPathLine β (O.line (P.datum t)) σ) : IsPathLine
      (D := ({ P with form := α, contMDiff_form := hα, isTame := ht } : DataPath Y).datum t) β
        (O.line _) σ :=
  ⟨h.isGreenLine, fun hS hi hS' => (h.apply_eq hS hi hS').imp_right fun h => h.trans
    (congrArg (fun ρ : (P.datum t).LimitSigns => ρ _ _ _)
      (O.line_perturb (P.datum t) (ht t))).symm⟩

variable {W : Type*} [TopologicalSpace W] {s : W → ℝ} {r x : ∀ w, (P.datum (s w)).Limit} {m n : ℕ}
  {T : ∀ w, SquarePaths (Completion (SmoothSection (P.datum (s w)).pairs)) × (Fin m → ℝ) →L[ℝ]
    SquarePaths (Completion (SmoothSection (P.datum (s w)).pairs)) × (Fin n → ℝ)}

private theorem IsMovingOperator.withForm (h : P.IsMovingOperator s r x T) :
    ({ P with form := α, contMDiff_form := hα, isTame := ht } : DataPath Y).IsMovingOperator
      s r x T :=
  ⟨h.continuous, h.corner_mem, h.isInvertible⟩

private theorem isMovingOperator_of_withForm
    (h : ({ P with form := α, contMDiff_form := hα, isTame := ht } : DataPath Y).IsMovingOperator
      s r x T) : P.IsMovingOperator s r x T :=
  ⟨h.continuous, h.corner_mem, h.isInvertible⟩

/-- The signs of a reference do not depend on the one-forms. -/
private theorem IsReferenceSign.withForm {u} (h : P.IsReferenceSign s r u) :
    ({ P with form := α, contMDiff_form := hα, isTame := ht } : DataPath Y).IsReferenceSign s r u :=
  ⟨fun hρ => h.mul_self (isLimitLine_of_withForm hρ), fun hℓ _ hy _ _ _ hT _ _ hρ hρ' _ _ hσ hσ' =>
    h.mul_eq_mul hℓ hy (isMovingOperator_of_withForm hT) (isLimitLine_of_withForm hρ)
      (isLimitLine_of_withForm hρ') (isPathLine_of_withForm hσ) (isPathLine_of_withForm hσ')⟩

/-- The numbers do not depend on the one-forms. -/
private theorem HasNumbers.of_withForm {O : OfficialLines} {w : ℝ → Y → Fin 3 → ℝ}
    {z : ℝ → MonopoleFloer.Field Y} {E : ℤ → Prop} (h : HasNumbers
      { P with form := α, contMDiff_form := hα, isTame := ht } O w z E) : P.HasNumbers O w z E := by
  intro x r u k n T σ₀ σ₁ hx hr hu hT hσ₀ hσ₁
  have h1 (v : unitInterval) := O.line_perturb (P.datum v) (ht v)
  have h2 (v : unitInterval) := O.path_perturb (P.datum v) (ht v)
  refine (congrArg E (congrArg₂ (· * ·)
    (congrArg₂ (fun (ρ : (P.datum (0 : unitInterval)).LimitSigns) κ =>
      σ₀ (r 0) (x 0) (T 0) * u 0 ρ * κ (.const (x 0))) (h1 0) (h2 0))
    (congrArg₂ (fun (ρ : (P.datum (1 : unitInterval)).LimitSigns) κ =>
      σ₁ (r 1) (x 1) (T 1) * u 1 ρ * κ (.const (x 1))) (h1 1) (h2 1)))).mp ?_
  exact h (x := x) (r := r) hx hr hu.withForm hT.withForm (isPathLine_withForm (P := P) hσ₀)
    (isPathLine_withForm (P := P) hσ₁)

end WithForm

/-- The numbers only depend on the frames. -/
private theorem HasNumbers.of_frame_eq {P P' : DataPath Y} (hf : P'.frame = P.frame)
    (hd : P'.direction = P.direction) {O : OfficialLines} {w : ℝ → Y → Fin 3 → ℝ}
    {z : ℝ → MonopoleFloer.Field Y} {E : ℤ → Prop} (h : P'.HasNumbers O w z E) :
    P.HasNumbers O w z E := by
  obtain ⟨α, hα, ht, rfl⟩ := exists_eq_of_frame_eq hf hd
  exact h.of_withForm

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {Λ : Type*} {A : Λ → ℝ} {lab : GradedLabel A → Set (MonopoleFloer.Field Y)}
  {a : ℝ}

/-- **The entry of a resting part of a way**, if its references belong to data with the same frames
and any one-forms. -/
theorem HasLegEntry.exists_hasEntry_of_frame_eq {X : DataPath Y V} {Q : DataPath Y W} {C : Set V}
    {h : ℝ} {l : Λ} {O : OfficialLines} {τ : ℝ → V} (hX : X.HasLegEntry C h lab a l O τ)
    (hτ : ContDiff ℝ ∞ τ) {γ : ℝ → W} (hγ : ContDiff ℝ ∞ γ)
    (hf : ∀ t, X.frame (τ t) = Q.frame (γ t)) (hd : X.direction = Q.direction)
    {s : unitInterval → W} (hs : ∀ v, s v = γ v) {z : ℝ → MonopoleFloer.Field Y}
    {x r : ∀ v, (Q.datum (s v)).Limit} {u : ∀ v, (Q.datum (s v)).LimitSigns → ℤ} {m n : ℕ}
    {T : ∀ v, SquarePaths (Completion (SmoothSection (Q.datum (s v)).pairs)) × (Fin m → ℝ) →L[ℝ]
      SquarePaths (Completion (SmoothSection (Q.datum (s v)).pairs)) × (Fin n → ℝ)}
    {σ₀ : (Q.datum (s 0)).PathSigns} {σ₁ : (Q.datum (s 1)).PathSigns}
    (hz : X.IsMonopolePath τ (⋃ d, lab ⟨l, d⟩) z)
    (hx : ∀ v, (Q.datum (s v)).IsLimitAt (X.form (τ v)) (z v) (x v)) (hr : Q.IsMovingLimit s r)
    (hu : Q.IsReferenceSign s r u) (hT : Q.IsMovingOperator s r x T)
    (hσ₀ : IsPathLine (r 0).term (O.line (Q.datum (s 0))) σ₀)
    (hσ₁ : IsPathLine (r 1).term (O.line (Q.datum (s 1))) σ₁) :
    ∃ r₁ > 0, X.HasEntry C h lab l (O.signs r₁ A a) (τ 0) (τ 1)
      ((σ₀ (r 0) (x 0) (T 0) * u 0 (O.line _) * O.path _ (.const (x 0))) *
        (σ₁ (r 1) (x 1) (T 1) * u 1 (O.line _) * O.path _ (.const (x 1)))) := by
  obtain rfl : s = fun v : unitInterval => γ v := funext hs
  have h1 : (X.comp hτ).HasNumbers O (fun t => X.form (τ t)) z fun c =>
      ∃ r₁ > 0, X.HasEntry C h lab l (O.signs r₁ A a) (τ 0) (τ 1) c := by
    intro x r u m n T σ₀ σ₁ hx hr hu hT hσ₀ hσ₁
    exact hX hz hx ((isMovingLimit_comp hτ).1 hr) ⟨hu.mul_self, fun hℓ _ hy _ _ _ hT =>
      hu.mul_eq_mul hℓ ((isMovingLimit_comp hτ).2 hy) ((isMovingOperator_comp hτ).2 hT)⟩
        ((isMovingOperator_comp hτ).1 hT) hσ₀ hσ₁
  exact h1.of_frame_eq (P := Q.comp hγ) (funext hf) hd hx ((isMovingLimit_comp hγ).2 hr)
    (hu.of_comp hγ) ((isMovingOperator_comp hγ).2 hT) hσ₀ hσ₁

end FurtherProofs.MonopoleKnot.DataPath
