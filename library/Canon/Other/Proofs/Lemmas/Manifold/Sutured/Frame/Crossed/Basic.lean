import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Body
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Leading
import Canon.Other.Proofs.Manifold.EulerCharacteristic

/-!
# Least frames whose cores a sheet crosses

A sheet crosses a frame if it meets the cores in cross-sections, the discs are upright on the cores
up to the last one, and the sheet is in general position to the discs. A crossed frame is least if
no frame is lower and, among the swaps of the sheet and the frames of the same measure, none has
fewer cross-sections or as many and fewer points of the rim.

A two sided set sees the sheet from both sides where it meets it outside a given set of arcs, the
screen, on whose other side a core is reached; none of its parts off the
sheet sees the edge with one sign and the sheet from one side only. A piece that holds such a
part is not negative.

## Main definitions

* `Canon.Sutured.Piece.IsSwapOf`, `Canon.Sutured.Piece.IsTwoSided`,
  `Canon.Sutured.Piece.IsSeenAgainst`
* `Canon.Sutured.Frame.sectionCount`, `Canon.Sutured.Frame.rimCount`
* `Canon.Sutured.Frame.IsCrossed`, `Canon.Sutured.Frame.IsLeast`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
variable {O : Set N} {P : Piece N}

/-- `φ₁` is `φ` or a swap of it: the same on the edge, of the same class and no smaller Euler
characteristic, free of spheres. -/
structure Piece.IsSwapOf (P : Piece N) (φ φ₁ : N → ℂ) : Prop where
  isSheet : P.IsSheet φ₁
  meetsEdge : P.MeetsEdge φ₁
  eqOn_edge : EqOn φ₁ φ P.edge
  exists_lift : ∃ θ : N → ℝ, ContinuousOn θ P.side ∧
    ∀ x ∈ P.side, Complex.exp (θ x * Complex.I) * φ x = φ₁ x
  sphereFree : φ₁ = φ ∨ ∀ x ∈ P.sheet φ₁, IsEmpty (connectedComponentIn (P.sheet φ₁) x ≃ₜ
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  chi_le : eulerCharacteristic ↥(P.sheet φ) ≤ eulerCharacteristic ↥(P.sheet φ₁)

/-- A set that sees the sheet from both sides where it meets it outside `T`, and none of whose parts
off the sheet is one sided within it. -/
structure Piece.IsTwoSided (P : Piece N) (φ : N → ℂ) (T V : Set N) : Prop where
  isCompact : IsCompact V
  isPreconnected : IsPreconnected V
  sides : ∀ z ∈ V, φ z = 1 → 0 < P.height z ∧
    (z ∈ T ∨ ∀ s : ℝ, s ≠ 0 → ∃ᶠ w in 𝓝 z, w ∈ V ∧ 0 < s * (φ w).im)
  seen : ∀ w ∈ V, φ w ≠ 1 → ∀ τ : ℝ, τ ≠ 0 →
    (∃ u ∈ connectedComponentIn (V \ φ ⁻¹' {1}) w, P.height u = 0 ∧ τ * P.sign u ≤ 0) ∨
    ∃ z ∈ V, φ z = 1 ∧
      ∃ᶠ u in 𝓝 z, u ∈ connectedComponentIn (V \ φ ⁻¹' {1}) w ∧ 0 ≤ τ * (φ u).im

/-- `Y` sees a suture, the edge with the sign against `τ`, or the sheet off the edge from the side
on which `τ * Im φ` is not negative. -/
def Piece.IsSeenAgainst (P : Piece N) (φ : N → ℂ) (Y : Set N) (τ : ℝ) : Prop :=
  (∃ u ∈ Y, P.height u = 0 ∧ τ * P.sign u ≤ 0) ∨
    ∃ z ∈ closure Y, φ z = 1 ∧ 0 < P.height z ∧ ∃ᶠ u in 𝓝 z, u ∈ Y ∧ 0 ≤ τ * (φ u).im

/-- What is two sided stays so with more arcs on whose far side a core is reached. -/
theorem Piece.IsTwoSided.mono {φ : N → ℂ} {T T' V : Set N} (h : P.IsTwoSided φ T V)
    (hT : T ⊆ T') : P.IsTwoSided φ T' V :=
  { h with sides := fun z hz h1 => (h.sides z hz h1).imp_right (Or.imp_left fun hz' => hT hz') }

/-- The number of cross-sections of the sheet on the cores. -/
def Frame.sectionCount (F : Frame O P) (φ : N → ℂ) : ℕ :=
  ∑ i, (P.height '' {x | 0 ≤ P.height x ∧ 0 ≤ F.core i x ∧ φ x = 1}).ncard

/-- The number of points at which the discs meet the rim of the sheet. -/
def Frame.rimCount (F : Frame O P) (φ : N → ℂ) : ℕ :=
  (discSet P F.core F.disc ∩ P.edge ∩ φ ⁻¹' {1}).ncard

/-- The sheet meets the cores in cross-sections, up to which the discs are upright on the cores,
and is in general position to the discs. -/
structure Frame.IsCrossed (F : Frame O P) (φ : N → ℂ) : Prop where
  sectioned : ∀ i, F.IsSectioned φ i
  upright : ∀ i, ∃ η : ℝ, 0 < η ∧
    (∀ x ∈ discSet P F.core F.disc, P.height x ∈ Icc 0 η → F.core i x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (fun y => (P.height y, F.core i y, (F.disc y).im)) x)) ∧
    ∀ x, 0 ≤ P.height x → 0 ≤ F.core i x → φ x = 1 → P.height x < η
  transverse : ∀ x ∈ discSet P F.core F.disc, φ x = 1 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
    (fun y => ((φ y).im, (F.disc y).im)) x)
  transverse_edge : ∀ x ∈ discSet P F.core F.disc, P.height x = 0 → φ x = 1 →
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
      (fun y => (P.height y, (φ y).im, (F.disc y).im)) x)
  off_sutures : ∀ x ∈ discSet P F.core F.disc, x ∈ P.sutures → φ x ≠ 1

/-- No frame is lower, none of the measure crossed by a swap of the sheet has fewer cross-sections,
or as many and fewer points of the rim, and every component of the sheet on the discs is an arc
from the edge or a core. -/
structure Frame.IsLeast (F : Frame O P) (φ : N → ℂ) : Prop extends F.IsCrossed φ where
  not_lower : ∀ F' : Frame O P, ¬ Frame.LeadingLT O F'.leading F.leading
  least : ∀ (φ₁ : N → ℂ) (F' : Frame O P), P.IsSwapOf φ φ₁ → F'.measure = F.measure →
    F'.IsCrossed φ₁ → ¬ Prod.Lex (· < ·) (· < ·) (F'.sectionCount φ₁, F'.rimCount φ₁)
      (F.sectionCount φ, F.rimCount φ)
  arcs : ∀ x ∈ discSet P F.core F.disc, φ x = 1 →
    (connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) x ∩
      {y | P.height y = 0 ∨ ∃ i, F.core i y = 0}).Nonempty

end Canon.Sutured

end
