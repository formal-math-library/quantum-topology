/-
The entry of a resting leg in a family of data.
-/
import Canon.Lemmas.MonopoleFloer.Levels.ReferencePaths
import Canon.Lemmas.MonopoleFloer.Lines.LegEntries

/-!
# Resting legs in families of data

Along a path of parameters let the only monopole with a given label move continuously.  The entry of
normal maps between the data at the ends of the path is a product of two signs, one for each end:
that of an operator which leads from a reference to the monopole.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.HasClusters.exists_hasEntry_of_leg`
-/

open Filter Manifold MeasureTheory MonopoleFloer Set UniformSpace
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot.DataPath

open InstantonKnot SliceDatum

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {P : DataPath Y V} {Λ : Type*} {A : Λ → ℝ}
  {lab : GradedLabel A → Set (MonopoleFloer.Field Y)} {a : ℝ}

/-- **The entry of a resting leg** in a family of data.  The only monopole with the label `l` moves
along the path `s` of parameters.  The factors at the ends are the signs of operators from a
reference to the monopole. -/
theorem HasClusters.exists_hasEntry_of_leg {C : Set V} {κ γ η E i : ℝ} {b : V → ℝ}
    (h : P.HasClusters C lab a κ b γ η E i) {l : Λ} (hl : A l ≤ a) {s : ℝ → V}
    (hs : ContDiff ℝ ∞ s) (hC : MapsTo s (Icc 0 1) C) {z : ℝ → MonopoleFloer.Field Y}
    (hz : ∀ p ∈ Icc (0 : ℝ) 1, (P.datum (s p)).IsNondegenerate (z p) ∧
      (∃ m, z p ∈ lab m ∧ m.label = l) ∧ ∀ y, IsStationary (P.isLocalFrameOn (s p))
        (P.datum (s p)).field (P.datum (s p)).perturbation y → ∀ m, y ∈ lab m → m.label = l →
          ∃ g ∈ gaugeGroup Y, gaugeField (P.isLocalFrameOn (s p)) (P.datum (s p)).field g (z p) = y)
    (hzt : ∀ t ∈ Icc (0 : ℝ) 1, ∀ k,
      Tendsto (fun p => fieldNorm (P.datum (s 0)).frame k (z p - z t)) (𝓝[Icc 0 1] t) (𝓝 0))
    {x r : ∀ v : unitInterval, (P.datum (s v)).Limit}
    (hx : ∀ v : unitInterval, (P.datum (s v)).IsLimitAt (P.form (s v)) (z v) (x v))
    (hr : P.IsMovingLimit (fun v : unitInterval => s v) r)
    {u : ∀ v : unitInterval, (P.datum (s v)).LimitSigns → ℤ}
    (hu : P.IsReferenceSign (fun v : unitInterval => s v) r u) {m n : ℕ}
    {T : ∀ v : unitInterval, SquarePaths (Completion (SmoothSection (P.datum (s v)).pairs)) ×
      (Fin m → ℝ) →L[ℝ]
        SquarePaths (Completion (SmoothSection (P.datum (s v)).pairs)) × (Fin n → ℝ)}
    (hT : P.IsMovingOperator (fun v : unitInterval => s v) r x T)
    {ρ₀ : (P.datum (s 0)).LimitSigns} {κ₀ : (P.datum (s 0)).LimitPath → ℤ}
    {τ₀ : (P.datum (s 0)).PathSigns} (hρ₀ : (P.datum (s 0)).IsLimitLine ρ₀)
    (hκ₀ : IsPathSign ρ₀ κ₀) (hτ₀ : IsPathLine (r 0).term ρ₀ τ₀)
    {ρ₁ : (P.datum (s 1)).LimitSigns} {κ₁ : (P.datum (s 1)).LimitPath → ℤ}
    {τ₁ : (P.datum (s 1)).PathSigns} (hρ₁ : (P.datum (s 1)).IsLimitLine ρ₁)
    (hκ₁ : IsPathSign ρ₁ κ₁) (hτ₁ : IsPathLine (r 1).term ρ₁ τ₁) :
    ∃ r₁ > 0, ∀ σ : SignSystem A a,
      (∀ {X g μ}, σ (P.datum (s 0)) lab X g μ → X.HasSign ρ₀ κ₀ r₁ (P.form (s 0)) g μ) →
      (∀ {X g μ}, σ (P.datum (s 1)) lab X g μ → X.HasSign ρ₁ κ₁ r₁ (P.form (s 1)) g μ) →
      P.HasEntry C i lab l σ (s 0) (s 1) ((τ₀ (r 0) (x 0) (T 0) * u 0 ρ₀ * κ₀ (.const (x 0))) *
        (τ₁ (r 1) (x 1) (T 1) * u 1 ρ₁ * κ₁ (.const (x 1)))) := by
  obtain ⟨r₁, hr₁, h1⟩ := (h.comp hs hC).exists_hasEntry (P := P.comp hs) hl hz hzt hx
    ((isMovingLimit_comp hs).2 hr) (hu.of_comp hs) ((isMovingOperator_comp hs).2 hT) hρ₀ hκ₀ hτ₀ hρ₁
    hκ₁ hτ₁
  exact ⟨r₁, hr₁, fun σ h2 h3 => (h1 σ h2 h3).of_comp hs isCompact_Icc hC⟩

end FurtherProofs.MonopoleKnot.DataPath
