/-
Properties of the monopoles near the generators, for fine fields.
-/
import Canon.Lemmas.MonopoleFloer.Levels.Period
import Canon.Lemmas.MonopoleFloer.Lines.ClusteredData
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FineFields
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LabelDegrees
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SmallNumbers
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ZeroEnergy

/-!
# Labels for fine fields

The monopoles of a fine field lie near the generators of a Heegaard diagram and have labels. A
property of these labels may ask for small distances from the generators, small errors of the
levels, and large energies.

## Main definition

* `SeibergWitten.HeegaardPlug.HoldsForLabels F w A P ν ε δ a x' m Φ`: the property `Φ` holds for
  the labels.

## Main results

* `SeibergWitten.HeegaardPlug.HoldsForLabels.and`: two properties.
-/

open ContinuousLog Filter FloerAnalysis Manifold Metric MonopoleFloer FurtherProofs.MonopoleKnot
open Set Topology
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
  {E : HeegaardFloer.AnalyticDiagram o} {c : OpenPartialHomeomorph E.Surface ℂ} {T L : ℝ}
  {thin : ℕ → Set (E.Surface × ℝ)}

/-- The property `Φ` holds for the labels `lab` of the monopoles near the generators, for large
multiples `r` of fine fields.  The radius `ε₁` of the labels is small, and the numbers `η` and `C`
may depend on it and on the set `K` where the phases of the monopoles are compared.  The levels of
the monopoles are the actions up to `η`, and the labels do not rise along trajectories of energy at
most `C * r`. -/
def HoldsForLabels (F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L) (w : ℝ)
    (A : ℕ → Set Y) (P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface)
    (ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ) (ε δ : ℕ → ℝ) (a : ℝ)
    (x' : E.spinGenerators s → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ)
    (m : Y → Fin 3 → ℝ)
    (Φ : (n : ℕ) → DataPath Y → ℝ → ExactField (-o) → (E.spinGenerators s → ExactField (-o)) →
      {N : ℕ} → (E.spinGenerators s × ℕ → ZMod N) →
      ((GradedLabel fun l : E.spinGenerators s × ℕ => (F n).action l.1.1.1 + l.2) →
        Set (MonopoleFloer.Field Y)) → Prop) : Prop :=
  ∃ ε₀ > 0, ∀ ε₁ < ε₀, (F 0).IsFine ε₁ → ∀ K : Set E.Surface, IsClosed K →
    Disjoint K (c.symm '' closedBall 0 1) →
    (∀ p ∈ Manifold3.circleSet E.upper ∩ Manifold3.circleSet E.lower, Disjoint K (chartDisc p ε₁)) →
    (∀ f : E.Surface → ℂ, Continuous f → (∀ p, f p ≠ 0) → HasLogOn f K → HasLogOn f univ) →
    ∃ η₀ > 0, ∃ C : ℝ, HoldsForFineFields F w A P ν ε δ fun {n _ _ _ _} η N =>
      ∀ G G₀ Q, N.IsStar η x' G G₀ Q → Q.direction = m → G₀.HasMildZeros →
        (Q.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞) → ∀ b, G₀.IsZeroEnergy m b →
          ∀ N₀, (Q.datum 0).HasDegreePeriod N₀ → ∀ (d : E.spinGenerators s × ℕ → ZMod N₀)
            (b' : E.spinGenerators s → ℝ → ℝ), (∀ x k, d (x, k + 1) = d (x, k) + 2) →
            (∀ x, b' x 0 = b) → ∀ᶠ r in atTop, ∀ D,
            (F n).HasLabelDegrees Q (fun x : E.spinGenerators s => x.1.1) (fun x => (G x).field) ε₁
              r K D →
            let lab := (F n).gradedSet m ε₁ r a D fun x : E.spinGenerators s => x.1.1
            (∀ l, ∀ z ∈ lab l, IsSmoothField z → (l.degree : ZMod N₀) = d l.label) →
            (∀ x, (Q.opposite.datum r).IsClusterLabelling lab
              (fun t => r • (G₀.field + t • ((G x).field - G₀.field))) (Real.pi * r)⁻¹ (b' x) a η₀
              (C * r)) → Φ n Q r G₀ G d lab

variable {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} {w : ℝ}
  {A : ℕ → Set Y} {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {a : ℝ}
  {x' : E.spinGenerators s → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}
  {m : Y → Fin 3 → ℝ}
  {Φ Φ' : (n : ℕ) → DataPath Y → ℝ → ExactField (-o) → (E.spinGenerators s → ExactField (-o)) →
    {N : ℕ} → (E.spinGenerators s × ℕ → ZMod N) →
    ((GradedLabel fun l : E.spinGenerators s × ℕ => (F n).action l.1.1.1 + l.2) →
      Set (MonopoleFloer.Field Y)) → Prop}

/-- Properties that follow from others and from the levels of the labels. -/
theorem HoldsForLabels.of_isClusterLabelling (h : HoldsForLabels F w A P ν ε δ a x' m Φ) {η₁ : ℝ}
    (hη₁ : 0 < η₁) (C₁ : ℝ)
    (hΦ : ∀ {n Q r G₀ G N} {d : E.spinGenerators s × ℕ → ZMod N} {lab}, 1 ≤ r →
      (∀ x, ∃ b, (Q.opposite.datum r).IsClusterLabelling lab
        (fun t => r • (G₀.field + t • ((G x).field - G₀.field))) (Real.pi * r)⁻¹ b a η₁ (C₁ * r)) →
      Φ n Q r G₀ G d lab → Φ' n Q r G₀ G d lab) : HoldsForLabels F w A P ν ε δ a x' m Φ' := by
  obtain ⟨ε₀, hε₀, h⟩ := h
  refine ⟨ε₀, hε₀, fun ε₁ hε₁ hf K hK hK1 hK2 hK3 => ?_⟩
  obtain ⟨η₀, hη₀, C, h⟩ := h ε₁ hε₁ hf K hK hK1 hK2 hK3
  refine ⟨min η₀ η₁, lt_min hη₀ hη₁, max C C₁, h.mono fun {n _ _ _ _} η N _ h => ?_⟩
  intro G G₀ Q hG hm hG₀ hs b hb N₀ hN₀ d b' hd hb'
  filter_upwards [h G G₀ Q hG hm hG₀ hs b hb N₀ hN₀ d b' hd hb', eventually_ge_atTop 1]
    with r h hr D hD _ hdeg hlab
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  exact hΦ hr (fun x => ⟨b' x, (hlab x).mono le_rfl (min_le_right _ _)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hr0)⟩)
    (h D hD hdeg fun x => (hlab x).mono le_rfl (min_le_left _ _)
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hr0))

/-- Weaker properties. -/
theorem HoldsForLabels.mono (h : HoldsForLabels F w A P ν ε δ a x' m Φ)
    (hΦ : ∀ {n Q r G₀ G N} {d : E.spinGenerators s × ℕ → ZMod N} {lab}, Φ n Q r G₀ G d lab →
      Φ' n Q r G₀ G d lab) : HoldsForLabels F w A P ν ε δ a x' m Φ' :=
  h.of_isClusterLabelling one_pos 0 fun _ _ => hΦ

/-- **Two properties of the labels** hold at once. -/
theorem HoldsForLabels.and (h : HoldsForLabels F w A P ν ε δ a x' m Φ)
    (h' : HoldsForLabels F w A P ν ε δ a x' m Φ') :
    HoldsForLabels F w A P ν ε δ a x' m fun n Q r G₀ G _ d lab =>
      Φ n Q r G₀ G d lab ∧ Φ' n Q r G₀ G d lab := by
  obtain ⟨ε₀, hε₀, h⟩ := h
  obtain ⟨ε₀', hε₀', h'⟩ := h'
  refine ⟨min ε₀ ε₀', lt_min hε₀ hε₀', fun ε₁ hε₁ hf K hK hK1 hK2 hK3 => ?_⟩
  obtain ⟨η₀, hη₀, C, h⟩ := h ε₁ (hε₁.trans_le (min_le_left _ _)) hf K hK hK1 hK2 hK3
  obtain ⟨η₀', hη₀', C', h'⟩ := h' ε₁ (hε₁.trans_le (min_le_right _ _)) hf K hK hK1 hK2 hK3
  refine ⟨min η₀ η₀', lt_min hη₀ hη₀', max C C', (h.and h').mono fun {n _ _ _ _} η N _ h => ?_⟩
  intro G G₀ Q hG hm hG₀ hs b hb N₀ hN₀ d b' hd hb'
  filter_upwards [h.1 G G₀ Q hG hm hG₀ hs b hb N₀ hN₀ d b' hd hb',
    h.2 G G₀ Q hG hm hG₀ hs b hb N₀ hN₀ d b' hd hb', eventually_ge_atTop 0]
    with r h h' hr D hD _ hdeg hlab
  exact ⟨h D hD hdeg fun x => (hlab x).mono le_rfl (min_le_left _ _)
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hr),
    h' D hD hdeg fun x => (hlab x).mono le_rfl (min_le_right _ _)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hr)⟩

end SeibergWitten.HeegaardPlug
