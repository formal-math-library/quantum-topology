/-
Trajectories of monopole Floer theory that follow given curves.
-/
import Canon.Lemmas.MonopoleFloer.Lines.Basic
import Canon.Lemmas.MonopoleFloer.Lines.GradedLabels
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.FlowLines

/-!
# Trajectories that follow curves

Let two labels be one degree apart. We compare the trajectories between pairs with these labels
with given curves. Some functions of the slices, such as integrals of the curvature over surfaces,
say which curve a trajectory follows at all times.

## Main definitions

* `FurtherProofs.MonopoleKnot.SliceDatum.FollowsCurves`: trajectories follow curves.
* `FurtherProofs.MonopoleKnot.SliceDatum.HasShifts D lab`: pairs with the same label differ by
  gauge transformations.
-/

open Filter MeasureTheory MonopoleFloer Set

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable (D : SliceDatum) {Λ κ Q : Type*} [Preorder Λ]

/-- The labels do not rise along the trajectories for the perturbations `p` which have energy at
most `E`, a value `B ≤ 0` and an early label at most `l 0`. If both labels are among `l 0` and
`l 1`, then `B` is negative, and the functions `T` of the trajectory stay near their values `x i`,
or, after a translation, they follow one of the curves `c q` from `x 0` to `x 1`. Here near means
up to `V`. -/
structure FollowsCurves (lab : Λ → Set (MonopoleFloer.Field D.Slice)) (l : Fin 2 → Λ)
    (T : (ℝ → MonopoleFloer.Field D.Slice) → κ → ℝ) (x : Fin 2 → κ → ℝ) (c : Q → ℝ → κ → ℝ)
    (V : Set ((κ → ℝ) × (κ → ℝ))) (B : (ℝ → MonopoleFloer.Field D.Slice) → ℝ) (E : ℝ)
    (p : ℝ → MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice) : Prop where
  exists_le {z : ℝ → MonopoleFloer.Field D.Slice} {m : Λ} :
    IsFlowOn D.isLocalFrameOn D.field p univ z →
    (∀ a b, a ≤ b → ∫ t in a..b, fieldNorm D.frame 0 (timeDeriv 1 z t) ^ 2 ≤ E) → B z ≤ 0 →
      m ≤ l 0 → (∀ᶠ t in atBot, z t ∈ lab m) → ∃ m' ≤ m, ∀ᶠ t in atTop, z t ∈ lab m'
  follows {z : ℝ → MonopoleFloer.Field D.Slice} {i j : Fin 2} :
    IsFlowOn D.isLocalFrameOn D.field p univ z →
    (∀ a b, a ≤ b → ∫ t in a..b, fieldNorm D.frame 0 (timeDeriv 1 z t) ^ 2 ≤ E) → B z ≤ 0 →
      (∀ᶠ t in atBot, z t ∈ lab (l i)) → (∀ᶠ t in atTop, z t ∈ lab (l j)) →
        B z < 0 ∧ (i = j ∧ (∀ τ, (x i, T fun t => z (t + τ)) ∈ V) ∨
          i = 0 ∧ j = 1 ∧ ∃ q σ, ∀ τ, (c q τ, T fun t => z (t + (σ + τ))) ∈ V)

theorem FollowsCurves.mono {D : SliceDatum} {lab : Λ → Set (MonopoleFloer.Field D.Slice)}
    {l : Fin 2 → Λ} {T : (ℝ → MonopoleFloer.Field D.Slice) → κ → ℝ} {x : Fin 2 → κ → ℝ}
    {c : Q → ℝ → κ → ℝ} {V V' : Set ((κ → ℝ) × (κ → ℝ))}
    {B : (ℝ → MonopoleFloer.Field D.Slice) → ℝ} {E : ℝ}
    {p : ℝ → MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
    (h : D.FollowsCurves lab l T x c V B E p) (hV : V ⊆ V') :
    D.FollowsCurves lab l T x c V' B E p where
  exists_le := h.exists_le
  follows hz hE hB hi hj := (h.follows hz hE hB hi hj).imp_right <| Or.imp
    (And.imp_right fun h τ => hV (h τ)) fun ⟨hi, hj, q, σ, h⟩ => ⟨hi, hj, q, σ, fun τ => hV (h τ)⟩

/-- If smooth pairs belong to two sets with the same label, then a gauge transformation leads from
one set to the other one, and it changes all degrees as it changes those of the labels. -/
def HasShifts {A : Λ → ℝ} (lab : GradedLabel A → Set (MonopoleFloer.Field D.Slice)) : Prop :=
  ∀ {m m' x x'}, x ∈ lab m → x' ∈ lab m' → IsSmoothField x → IsSmoothField x' →
    m.label = m'.label → ∃ g ∈ gaugeGroup D.Slice, ∀ x, IsSmoothField x →
      (x ∈ lab m → gaugeField D.isLocalFrameOn D.field g x ∈ lab m') ∧
      ∀ k, D.HasDegree x k → D.HasDegree (gaugeField D.isLocalFrameOn D.field g x)
        (k + m'.degree - m.degree)

end FurtherProofs.MonopoleKnot.SliceDatum
