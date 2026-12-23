/-
Properties of labels hold for fine fields.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FineLabels
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PhaseSet
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.ClusterLabels

/-!
# Labels for fine fields

The monopoles for large multiples of a fine field form clusters, whose labels are the generators of
the Heegaard diagram.  So properties of labels hold for fine fields.

## Main result

* `SeibergWitten.HeegaardPlug.HoldsForLabels.exists_holds`
-/

open ContinuousLog Filter FloerAnalysis HeegaardFloer Manifold Metric MonopoleFloer Set Topology
open FurtherProofs.MonopoleKnot
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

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
  {m : Y → Fin 3 → ℝ} (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1)
  {w : ℝ} (hw : 0 < w)
  {A : ℕ → Set Y} {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}
  (hA : IsAligning F w A P ν ε δ δ₀)
  {x' : E.spinGenerators s → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}
  (hx' : ∀ x j, P j (x' x j) ∈ SymmetricProductSpace.points x.1.1) {a : ℝ}
  (ha : ∀ x : E.spinGenerators s, (F 0).action x.1.1 ≤ a) (haL : a < L) (hLT : L ≤ T)
  {Φ : (n : ℕ) → DataPath Y → ℝ → ExactField (-o) → (E.spinGenerators s → ExactField (-o)) →
    {N : ℕ} → (E.spinGenerators s × ℕ → ZMod N) →
    ((GradedLabel fun l : E.spinGenerators s × ℕ => (F n).action l.1.1.1 + l.2) →
      Set (MonopoleFloer.Field Y)) → Prop}
include hE hD hz hF hcl ht hshort hv hwind hm hm1 hw hA hx' ha haL hLT

/-- **Properties of labels hold for fine fields**: the monopoles near the generators have labels,
with degrees that grow by two with the number of zeros near the short orbit.  The numbers `a` and
`η₂` are the bound for the actions and the error of the levels. -/
theorem HoldsForLabels.exists_holds (h : HoldsForLabels F w A P ν ε δ a x' m Φ) {η₁ : ℝ}
    (hη₁ : 0 < η₁) :
    ∃ η₂ > 0, η₂ ≤ η₁ ∧ (∀ (x : E.spinGenerators s) (k : ℕ),
        (F 0).action x.1.1 + k ≤ a ∨ a + 4 * η₂ < (F 0).action x.1.1 + k) ∧
      HoldsForFineFields F w A P ν ε δ fun {n _ _ _ _} η N =>
        ∀ G G₀ Q, N.IsStar η x' G G₀ Q → Q.direction = m → G₀.HasMildZeros →
          (Q.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞) → ∀ b, G₀.IsZeroEnergy m b →
          ∀ N₀, (Q.datum 0).HasDegreePeriod N₀ → ∃ d : E.spinGenerators s × ℕ → ZMod N₀,
            (∀ x k, d (x, k + 1) = d (x, k) + 2) ∧ ∀ᶠ r in atTop,
              let D := Q.opposite.datum r
              ∃ lab : (GradedLabel fun l : E.spinGenerators s × ℕ => (F n).action l.1.1.1 + l.2) →
                  Set (MonopoleFloer.Field Y),
                (∀ l, ∀ z ∈ lab l, IsSmoothField z → (l.degree : ZMod N₀) = d l.label) ∧
                (∀ x, ∃ (β : ℝ → ℝ) (C : ℝ), β 0 = b ∧ D.IsClusterLabelling lab
                  (fun t => r • (G₀.field + t • ((G x).field - G₀.field))) (Real.pi * r)⁻¹ β
                    (a + 4 * η₂) η₂ C) ∧
                (∀ x q (hq : ∀ i, IsTame D.isLocalFrameOn D.field (q i)),
                  D.TendsToForm q (r • (G x).field) → ∀ᶠ i in atTop, ∀ l deg,
                    ((D.perturb (hq i)).upTo ⌊r⌋).HasClusters lab a l deg →
                    ∃ y : ℕ → ((D.perturb (hq i)).upTo ⌊r⌋).CriticalClass, ∀ k : ℕ,
                      (F n).action x.1.1 + k ≤ a →
                        l (y k) = (x, k) ∧ deg (y k) = 0 ∧ ∀ z, l z = (x, k) → z = y k) ∧
                Φ n Q r G₀ G d lab := by
  have := AnalyticBridge.finite_generator E
  have : CompactSpace E.Surface := INV.compactSpace_surface E.isDiagram
  -- a gap above the levels
  obtain ⟨η, hη, -, -, haη, hgap⟩ :=
    exists_gap_above (fun x : E.spinGenerators s => (F 0).action x.1.1) haL one_pos
  -- the radius of the labels
  obtain ⟨ε₁, hε₁, h⟩ := h
  obtain ⟨ε₂, hε₂, hclus⟩ := exists_holds_isClusterLabelling hE hD hz hF ht hcl hshort hwind hv hw
    hA hx' hLT (a := a + η / 2) (by linarith) (fun x => (ha x).trans (by linarith)) hm hm1
  obtain ⟨ε₃, hε₃, hfine⟩ := exists_forall_isFine (F 0) hD.isCurveFamily_lower
    hD.isCurveFamily_upper hD.crosses hD.disjoint_lower hD.closedBall_subset
  obtain ⟨ρ, hρ, hρ'⟩ := exists_between (lt_min hε₁ (lt_min hε₂ hε₃))
  obtain ⟨h1, h2, h3⟩ := (lt_min_iff.trans (and_congr_right' lt_min_iff)).1 hρ'
  replace hfine := hfine ρ hρ h3
  obtain ⟨K, hK, hK1, hK2, hK3⟩ := hfine.exists_forall_hasLogOn hD
  obtain ⟨η₀, hη₀, C, h⟩ := h ρ h1 hfine K hK hK1 hK2 hK3
  -- the error of the levels
  obtain ⟨η₂, hη₂, h4⟩ := exists_between (lt_min hη₀ (lt_min hη₁ (by positivity : 0 < η / 8)))
  obtain ⟨hη₂0, hη₂1, hη₂η⟩ := (lt_min_iff.trans (and_congr_right' lt_min_iff)).1 h4
  refine ⟨η₂, hη₂, hη₂1.le, fun x k => (hgap x k).imp_right fun h => by linarith, ?_⟩
  refine (h.and (hclus ρ h2 hfine K hK hK1 hK2 hK3 η₂ hη₂ C)).mono ?_
  rintro n _ H μ B η' N - ⟨h, hclus⟩ G G₀ Q hG hQm hG₀ hs b hb N₀ hN₀
  obtain ⟨d, b', hd, hb', hclus⟩ := hclus G G₀ Q hG hQm hG₀ hs b hb N₀ hN₀
  have hgap' (l : E.spinGenerators s × ℕ) (hl : (F n).action l.1.1.1 + l.2 ≤ a + η / 2) :
      (F n).action l.1.1.1 + l.2 ≤ a := by
    rw [hF.action_eq n] at hl ⊢
    exact (hgap l.1 l.2).resolve_right (by linarith)
  have hgs (r : ℝ) (D) : ((F n).gradedSet m ρ r (a + η / 2) D fun x : E.spinGenerators s => x.1.1) =
      (F n).gradedSet m ρ r a D fun x : E.spinGenerators s => x.1.1 :=
    funext fun l => Set.ext fun z => and_congr_left' ⟨hgap' l.label, fun h => by linarith⟩
  refine ⟨d, hd, ?_⟩
  filter_upwards [h G G₀ Q hG hQm hG₀ hs b hb N₀ hN₀ d b' hd hb', hclus] with r h ⟨⟨D, hD⟩, hclus⟩
  obtain ⟨hdeg, -, hclus⟩ := hclus D hD
  rw [hgs] at hdeg hclus
  refine ⟨_, hdeg, fun x => ⟨b' x, C * r, hb' x, (hclus x).1.mono (by linarith) le_rfl le_rfl⟩,
    fun x q hq hqr => ?_, h D hD hdeg fun x => (hclus x).1.mono (by linarith) hη₂0.le le_rfl⟩
  filter_upwards [(hclus x).2 q hq hqr] with i h1 l deg hl
  obtain ⟨y, hy⟩ := h1 l deg (hl.of_forall hgap')
  exact ⟨y, fun k hk => hy k (by rw [← hF.action_eq n]; linarith)⟩

end SeibergWitten.HeegaardPlug
