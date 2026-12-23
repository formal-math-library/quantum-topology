/-
The labels of the monopoles for the still fields at the ends of rigid surfaces.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ActionGap
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.FineClusters
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.KeptFineLabels
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.PageLabels

/-!
# Labels for still fields

The monopoles for large multiples of a fine field have labels.  Those for the still fields of all
generators have the same labels, and trajectories do not raise them.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.IsClusterLabelling.const`: one member of a path.
* `SeibergWitten.HeegaardPlug.exists_holds_isClusterLabelling_of_isStill`: the labels.
* `SeibergWitten.HeegaardPlug.exists_forall_holds_still`: the labels and the monopoles near one
  generator.
-/

open ContinuousLog Filter FloerAnalysis HeegaardFloer Manifold Metric MonopoleFloer Set Topology
open FurtherProofs.MonopoleKnot
open scoped ContDiff Manifold Matrix

noncomputable section

/-- **One member of a path** of one-forms has the same labels. -/
theorem FurtherProofs.MonopoleKnot.SliceDatum.IsClusterLabelling.const {D : SliceDatum}
    {Λ : Type*} {A : Λ → ℝ} {lab : GradedLabel A → Set (MonopoleFloer.Field D.Slice)}
    {w : ℝ → D.Slice → Fin 3 → ℝ} {κ a η E t : ℝ} {b : ℝ → ℝ}
    (h : D.IsClusterLabelling lab w κ b a η E) (ht : t ∈ Icc 0 1) :
    D.IsClusterLabelling lab (fun _ => w t) κ (fun _ => b t) a η E where
  isLabelling := h.isLabelling
  gaugeField_mem := h.gaugeField_mem
  isTame _ := h.isTame t
  keepsLabels _ := h.keepsLabels ht
  continuousOn := continuousOn_const
  neg_one_le _ _ _ _ hx hT hTx hk := h.neg_one_le ht hx hT hTx hk
  exists_mem _ _ _ _ hx hT hTx hk hl := h.exists_mem ht hx hT hTx hk hl
  abs_level_sub_le _ _ _ _ hx hT hTx hk _ hm := h.abs_level_sub_le ht hx hT hTx hk hm

namespace SeibergWitten.HeegaardPlug

section Labels

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
  {E : AnalyticDiagram o} {c : OpenPartialHomeomorph E.Surface ℂ} {T L : ℝ}
  (hE : IsGenericDiagram E) (hD : IsPlugDiagram E.upper E.lower c T)
  (hz : c.symm 0 = E.basepoint) {thin : ℕ → Set (E.Surface × ℝ)}
  {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} (hF : IsThinning F)
  (hcl : ∀ n, (F n).HasClasses E.upperBody E.lowerBody) (ht : (F 0).HasTime)
  (hshort : ∀ t, (F 0).density ((F 0).short (t, 0)) = 1)
  (hv : ∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField L 0)
  (hwind : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2)
  {a : ℝ} (ha : ∀ x : E.spinGenerators s, (F 0).action x.1.1 ≤ a) (haL : a < L) (hLT : L ≤ T)
  {m : Y → Fin 3 → ℝ} (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1)
  {w : ℝ} (hw : 0 < w)
  {A : ℕ → Set Y} {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}
  (hA : IsAligning F w A P ν ε δ δ₀)
  {x' : E.spinGenerators s → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}
  (hx' : ∀ x j, P j (x' x j) ∈ SymmetricProductSpace.points x.1.1)
include hE hD hz hF hcl ht hshort hv hwind ha haL hLT hm hm1 hw hA hx'

/-- **The labels for still fields**: the monopoles for large multiples of a still field have the
labels of the generators, and trajectories do not raise them. -/
theorem exists_holds_isClusterLabelling_of_isStill : ∃ ε₀ > 0, ∀ ρ < ε₀, (F 0).IsFine ρ →
      ∀ K : Set E.Surface, IsClosed K → Disjoint K (c.symm '' closedBall 0 1) →
      (∀ p ∈ Manifold3.circleSet E.upper ∩ Manifold3.circleSet E.lower,
        Disjoint K (chartDisc p ρ)) →
      (∀ f : E.Surface → ℂ, Continuous f → (∀ p, f p ≠ 0) → HasLogOn f K → HasLogOn f univ) →
      (∀ (x : E.spinGenerators s) (k : ℕ), (F 0).action x.1.1 + k ≤ a → k < T) → ∀ η > 0, ∀ C : ℝ,
      ∀ (y : E.spinGenerators s) (y' : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ),
      (∀ j, P j (y' j) ∈ SymmetricProductSpace.points y.1.1) →
      HoldsForFineFields F w A P ν ε δ fun {n _ _ _ _} η' N => ∀ G G₀ Q, N.IsStar η' x' G G₀ Q →
        Q.direction = m → G₀.HasMildZeros → (Q.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞) →
        ∀ G₂, N.IsStill η' y' G₂ → ∃ b, ∀ᶠ r in atTop, ∀ D,
          (F n).HasLabelDegrees Q (fun x : E.spinGenerators s => x.1.1) (fun x => (G x).field) ρ r K
            D →
          (Q.opposite.datum r).IsClusterLabelling
            ((F n).gradedSet m ρ r a D fun x : E.spinGenerators s => x.1.1)
            (fun _ => r • G₂.field) (Real.pi * r)⁻¹ (fun _ => b) a η (C * r) := by
  have := AnalyticBridge.finite_generator E
  obtain ⟨ε₁, hε₁, hclus⟩ := hA.exists_holds_isClusterLabelling (s := s) hF hD hz (hcl 0) ht hv hw
    hm hm1 hLT
  obtain ⟨ε₂, hε₂, hkeep⟩ := exists_holds_keepsLabels hE hD hz hF hcl ht hshort hv hwind
    (fun x => (ha x).trans_lt haL) hLT hm hm1 hw hA hx'
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ρ hρ hfine K hK hK1 hK2 hK3 hc η hη C y y' hy' => ?_⟩
  obtain ⟨h1, h2⟩ := lt_min_iff.1 hρ
  obtain ⟨η₁, hη₁, hηη, hη1, haη, hgap⟩ :=
    exists_gap_above (fun x : E.spinGenerators s => (F 0).action x.1.1) haL hη
  refine ((hclus ρ h1 hfine K hK hK1 hK2 η₁ hη₁ hη1 a haη hgap y.1.1 ⟨y.1.2.2, y.1.2.1⟩ y' hy').and
    (hkeep ρ h2 hfine K hK hK1 hK2 hK3 a C hc y y' hy')).mono ?_
  rintro n _ H μ B η' N - ⟨hclus, hkeep⟩ G G₀ Q hG rfl - hs G₂ hG₂
  obtain ⟨-, β, -, -, -, -, h⟩ :=
    hclus G₂ G₀ Q hG₂ hG.frame_eq hG.form_eq hG.isFieldPath rfl hs
  refine ⟨β 1, ?_⟩
  filter_upwards [h C, hkeep G G₀ Q hG rfl hs G₂ hG₂] with r h1 h2 D hD
  simpa only [one_smul, add_sub_cancel] using
    ((h1 hD (h2 D hD)).const (right_mem_Icc.2 zero_le_one)).mono le_rfl hηη le_rfl

end Labels

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
  {E : AnalyticDiagram o} {c : OpenPartialHomeomorph E.Surface ℂ} {T L : ℝ}

/-- **The monopoles for still fields**: a still field does not move. The monopoles for large
multiples of it have the labels of the generators, trajectories do not raise them, and up to gauge
transforms one monopole, which is nondegenerate, is near the generator of the field for each number
of turns about the short orbit. -/
theorem exists_forall_holds_still (hE : IsGenericDiagram E) (hD : IsPlugDiagram E.upper E.lower c T)
    (hz : c.symm 0 = E.basepoint) {thin : ℕ → Set (E.Surface × ℝ)}
    {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} (hF : IsThinning F)
    (ht : (F 0).HasTime) (hcl : ∀ n, (F n).HasClasses E.upperBody E.lowerBody)
    (hshort : ∀ t, (F 0).density ((F 0).short (t, 0)) = 1)
    (hv : ∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField L 0)
    (hwind : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2) {w : ℝ}
    (hw : 0 < w) {A : ℕ → Set Y}
    {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
    {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}
    (hA : IsAligning F w A P ν ε δ δ₀)
    {x' : E.spinGenerators s → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}
    (hx' : ∀ x j, P j (x' x j) ∈ SymmetricProductSpace.points x.1.1) (hLT : L ≤ T) {a : ℝ}
    (haL : a < L) (hx : ∀ x : E.spinGenerators s, (F 0).action x.1.1 ≤ a) {m : Y → Fin 3 → ℝ}
    (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1) :
    ∃ ε₀ > 0, ∀ ρ < ε₀, (F 0).IsFine ρ → ∀ K : Set E.Surface, IsClosed K →
      Disjoint K (c.symm '' closedBall 0 1) →
      (∀ p ∈ Manifold3.circleSet E.upper ∩ Manifold3.circleSet E.lower,
        Disjoint K (chartDisc p ρ)) →
      (∀ f : E.Surface → ℂ, Continuous f → (∀ p, f p ≠ 0) → HasLogOn f K → HasLogOn f univ) →
      ∀ η > 0, ∀ (C : ℝ) (y : E.spinGenerators s)
      (y' : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ),
      (∀ j, P j (y' j) ∈ SymmetricProductSpace.points y.1.1) →
      HoldsForFineFields F w A P ν ε δ fun {n _ _ _ _} η' N => ∀ G G₀ Q, N.IsStar η' x' G G₀ Q →
        Q.direction = m → G₀.HasMildZeros → (Q.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞) →
        ∀ G₂, N.IsStill η' y' G₂ → (∃ κ, (F n).IsMotion (A n) (-N.frame) κ fun _ => G₂.field) ∧
          ∀ᶠ r in atTop, ∀ D, (F n).HasLabelDegrees Q (fun x : E.spinGenerators s => x.1.1)
            (fun x => (G x).field) ρ r K D →
            let B := Q.opposite.datum r
            (∃ b, B.IsClusterLabelling
              ((F n).gradedSet m ρ r a D fun x : E.spinGenerators s => x.1.1)
              (fun _ => r • G₂.field) (Real.pi * r)⁻¹ (fun _ => b) a η (C * r)) ∧
            ∀ k : ℕ, k < T → ∃ z ∈ (F n).labelSet m ρ r y.1.1 k,
              (∃ h, (B.perturb (q := fun _ => (r • G₂.field, 0)) h).IsNondegenerate z) ∧
              ∀ z' ∈ (F n).labelSet m ρ r y.1.1 k,
                IsStationary B.isLocalFrameOn B.field (fun _ => (r • G₂.field, 0)) z' →
                  ∃ γ ∈ gaugeGroup Y, gaugeField B.isLocalFrameOn B.field γ z = z' := by
  have : CompactSpace E.Surface := FloerAnalysis.INV.compactSpace_surface E.isDiagram
  obtain ⟨ε₁, hε₁, h1⟩ := exists_holds_isClusterLabelling_of_isStill hE hD hz hF hcl ht hshort hv
    hwind hx haL hLT hm hm1 hw hA hx'
  obtain ⟨ε₂, hε₂, h2⟩ := exists_holds_exists_monopole_of_isStill (s := s) hE hD hz hF hcl ht hv
    hwind hm hm1 hw hA
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ρ hρ hf K hK hK1 hK2 hK3 η hη C y y' hy' => ?_⟩
  have hkT (x : E.spinGenerators s) (k : ℕ) (h : (F 0).action x.1.1 + k ≤ a) : (k : ℝ) < T := by
    linarith [hF.action_nonneg hD hv x.1 0]
  obtain ⟨hρ1, hρ2⟩ := lt_min_iff.1 hρ
  refine (((h1 ρ hρ1 hf K hK hK1 hK2 hK3 hkT η hη C y y' hy').and (h2 ρ hρ2 hf y y' hy')).and
    (hA.holds_exists_isMotion hF hD ht hv hw (x := y.1.1) ⟨y.1.2.2, y.1.2.1⟩ hy')).mono ?_
  rintro n _ _ _ _ η' N - ⟨⟨h1, h2⟩, h3⟩ G G₀ Q hG hQ hG₀ hs G₂ hG₂
  obtain ⟨b, h1⟩ := h1 G G₀ Q hG hQ hG₀ hs G₂ hG₂
  refine ⟨h3 G₂ G₀ hG₂ hG.frame_eq hG.form_eq, ?_⟩
  filter_upwards [h1, h2 G₂ G₀ Q hG₂ hG.frame_eq hG.form_eq hG.isFieldPath hG.isFitting hQ hs]
    with r h1 h2 D hD
  exact ⟨⟨b, h1 D hD⟩, h2⟩

end SeibergWitten.HeegaardPlug
