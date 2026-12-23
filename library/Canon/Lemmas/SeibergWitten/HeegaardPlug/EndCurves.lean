/-
Static curves in a plug with monopoles near them.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlugLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RestPotential
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StillCurves
import Canon.Lemmas.SeibergWitten.VortexSurface.NearExplicit

/-!
# The reference curves of static ends

A generator of a Heegaard diagram and a number of short orbits belong to static monopoles in the
plug. These lie near a curve that does not move, and all lines with such an end lie near the same
curve. We choose one curve for each end.

## Main definitions

* `SeibergWitten.HeegaardPlug.EndCurve`: a static curve, and monopoles near it.
* `SeibergWitten.HeegaardPlug.StopEnd`: static ends.
* `SeibergWitten.HeegaardPlug.AlignedField.liftEnd`: the end of a lift of a generator.
* `SeibergWitten.HeegaardPlug.AlignedField.IsEndCurve`: the curves of a static end.
* `SeibergWitten.HeegaardPlug.AlignedField.endCurve`: **the reference curve** of a static end.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.IsEndCurve.isEndCurve_endCurve`: the reference curve has
  all bounds that some curve has.
-/

open Filter HeegaardFloer Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot
open SeibergWitten.VortexSurface SymmetricProductSpace
open scoped ContDiff Manifold

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten

namespace VortexSurface

/-- The profile of a vortex. -/
def vortexProfile : ℂ → ℝ := (VortexLine.exists_isProfile (κ := 1 / 2) (by norm_num)).choose

/-- The bounds `b` are at least `k`. -/
def StripBounds.IsAtLeast (k : ℕ) (b : StripBounds) : Prop :=
  k ≤ b.K ∧ k ≤ b.κ ∧ k ≤ b.A ∧ k ≤ b.inner ∧ k ≤ b.ends ∧ k ≤ b.exchange

end VortexSurface

namespace HeegaardPlug

/-- A static curve, and monopoles near it for the multiples of a one-form. -/
structure EndCurve (Y : Type*) (g : ℕ) where
  /-- The curve. -/
  curve : WideCurve Y g
  /-- The monopoles. -/
  monopole : ℝ → MonopoleFloer.Field Y
  /-- The one-form. -/
  form : Y → Fin 3 → ℝ

instance {Y : Type*} {g : ℕ} : Nonempty (EndCurve Y g) :=
  ⟨⟨⟨0, ∅, 0, 0, 0, 0, id, 0, 0, 0, ∅, 0, 0, 0, 0, 0, 0, 0, 0⟩, fun _ => 0, 0⟩⟩

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {E : AnalyticDiagram o} {or : E.Orientations}
  {c : OpenPartialHomeomorph E.Surface ℂ} {thin : Set (E.Surface × ℝ)} {T L w d : ℝ}
  {F : PlugField (-o) E.inclusion E.upper E.lower c thin T L} {A : Set Y} {H : Handle w d}
  {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ δ₀ μ B : ℝ}

/-- The labels of generators: places on the collars, and a number of short orbits. -/
abbrev EndLabel (g : ℕ) : Type := (Fin g ⊕ Fin g → ℝ) × ℕ

/-- The label `u` belongs to the generator `x`, and it is bounded by `n₀`. -/
def IsEndLabel (P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface) (n₀ : ℕ)
    (x : E.Generator) (u : EndLabel (E.genus + 1 - 1)) : Prop :=
  (∀ j, P j (u.1 j) ∈ points x.1 ∧ |u.1 j| ≤ n₀) ∧ u.2 ≤ n₀

/-- **A static end**: an exact field in any frame, and a generator with a number of short
orbits. -/
abbrev StopEnd (E : AnalyticDiagram o) : Type _ := ExactField (-o) × E.Generator × ℕ

variable (N : AlignedField F A H P ν ε δ μ B) (Ω : StripSigns E or P ν δ₀) (s : FineScale w d)

/-- The static field of the plug for the places `u` on the collars. -/
def AlignedField.stillField (η : ℝ) (u : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ) :
    ExactField (-o) :=
  haveI : Nonempty (ExactField (-o)) := ⟨N.toExactField⟩
  Classical.epsilon (N.IsStill η u)

/-- The static end of the generator `x` with the label `u`. -/
def AlignedField.liftEnd (η : ℝ) (x : E.Generator) (u : EndLabel (E.genus + 1 - 1)) : StopEnd E :=
  (N.stillField η u.1, x, u.2)

/-- **A curve for the static end `e`**: monopoles with the label of `e`, and a static curve which is
near them over every wide strip of `N` whose bounds are at least `k`. -/
structure AlignedField.IsEndCurve (k : ℕ) (m : Y → Fin 3 → ℝ) (e : StopEnd E)
    (X : EndCurve Y (E.genus + 1 - 1)) : Prop where
  form_eq : X.form = e.1.field
  isStationary : ∀ᶠ r in atTop, IsStationary e.1.isFrame (fun y => e.1.vector (m y) y)
    (fun _ => (r • e.1.field, 0)) (X.monopole r)
  isNondegenerate : ∀ᶠ r in atTop, MonopoleFloer.IsNondegenerate e.1.isFrame
    (fun y => e.1.vector (m y) y) (fun _ => (r • e.1.field, 0)) (blowUp e.1.frame (X.monopole r))
  hasLabel {ε₁ : ℝ} (hε : F.IsFine ε₁) : ∀ᶠ r in atTop,
    F.HasLabel m ε₁ e.2.1.1 e.2.2 ((X.monopole r).1, (√r)⁻¹ • (X.monopole r).2)
  exists_integral_le : ∃ K, ∀ᶠ r in atTop, ∫ y, ‖starCurvature e.1.isFrame
    (fun y => e.1.vector (m y) y) (X.monopole r).1 y‖ ∂frameVolume e.1.frame ≤ K
  isStatic : X.curve.IsStatic (1 - 2 * ε)
  potential_eq (q : ℝ × ℝ) (hq : q ∈ HeegaardFloer.strip) :
    X.curve.S q = Ω.restPotential (ε * δ) ε μ e.2.1 q.1
  exists_line {Z : StripSize (E.genus + 1 - 1)} (hZ : N.IsStripSize s Z)
    (hk : Z.toStripBounds.IsAtLeast k) :
    ∃ Λ : N.PlugLine s Z vortexProfile e.1.isFrame fun y => e.1.vector (m y) y, Λ.IsStill ∧
      (Λ.surface.field 0).field = e.1.field ∧ Λ.curve = X.curve ∧
      (∀ r t, Λ.monopole r t = X.monopole r) ∧ IsNearExplicit e.1.isFrame
        (fun y => e.1.vector (m y) y) X.form (Λ.start.A · 0) (Λ.start.φ · 0)
          fun ρ => X.monopole (ρ ^ 2)
  exists_isStillCurve : ∃ ξ h, N.IsStillCurve s e.1 e.2.1.1 (Ω.restFrame (ε * δ) e.2.1) ξ h X.curve

/-- The static end `e` has a curve whose bound is below that of the scale. -/
def AlignedField.HasEndCurve (m : Y → Fin 3 → ℝ) (e : StopEnd E) : Prop :=
  ∃ k : ℕ, k ≤ s.bound ∧ ∃ X, N.IsEndCurve Ω s k m e X

/-- **The reference curve** for the static end `e`, with the best bounds. -/
def AlignedField.endCurve (m : Y → Fin 3 → ℝ) (e : StopEnd E) : EndCurve Y (E.genus + 1 - 1) :=
  Classical.epsilon fun X => ∀ k, (∃ X', N.IsEndCurve Ω s k m e X') → N.IsEndCurve Ω s k m e X

variable {N Ω s} {k k' : ℕ} {m : Y → Fin 3 → ℝ} {e : StopEnd E} {X : EndCurve Y (E.genus + 1 - 1)}

/-- The bounds may be larger. -/
theorem AlignedField.IsEndCurve.mono (h : N.IsEndCurve Ω s k m e X) (hk : k ≤ k') :
    N.IsEndCurve Ω s k' m e X where
  __ := h
  exists_line hZ hk' := by
    have h1 : (k : ℝ) ≤ k' := by exact_mod_cast hk
    obtain ⟨h2, h3, h4, h5, h6, h7⟩ := hk'
    exact h.exists_line hZ
      ⟨h1.trans h2, h1.trans h3, h1.trans h4, h1.trans h5, h1.trans h6, h1.trans h7⟩

/-- **The reference curve has all bounds** that some curve has. -/
theorem AlignedField.IsEndCurve.isEndCurve_endCurve (h : N.IsEndCurve Ω s k m e X) :
    N.IsEndCurve Ω s k m e (N.endCurve Ω s m e) := by
  classical
  have h1 : ∃ k X', N.IsEndCurve Ω s k m e X' := ⟨k, X, h⟩
  obtain ⟨X', h2⟩ := Nat.find_spec h1
  exact Classical.epsilon_spec (p := fun X => ∀ k, (∃ X', N.IsEndCurve Ω s k m e X') →
    N.IsEndCurve Ω s k m e X) ⟨X', fun k h3 => h2.mono (Nat.find_min' h1 h3)⟩ k ⟨X, h⟩

end HeegaardPlug

end SeibergWitten
