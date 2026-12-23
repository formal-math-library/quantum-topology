/-
Static fields of a plug are ends of lines.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.MovingCurveLine
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.FineSegment
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.LevelEnds

/-!
# Static fields are ends of lines

Lines from one generator of a Heegaard diagram to another lead from a static field near the first
one to a static field near the second one. For large multiples of a static field, the monopoles have
labels and small values, but those of reducible monopoles are large.

## Main result

* `SeibergWitten.HeegaardPlug.exists_holds_exists_isLevelEnd`
-/

open ContinuousLog Filter FloerAnalysis HeegaardFloer Manifold Metric MonopoleFloer Set Topology
open FurtherProofs.MonopoleKnot SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
  {E : HeegaardFloer.AnalyticDiagram o} {c : OpenPartialHomeomorph E.Surface ℂ} {T L : ℝ}
  (hE : IsGenericDiagram E) (hD : IsPlugDiagram E.upper E.lower c T)
  (hz : c.symm 0 = E.basepoint) {thin : ℕ → Set (E.Surface × ℝ)}
  {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} (hF : IsThinning F)
  (ht : (F 0).HasTime) (hcl : ∀ n, (F n).HasClasses E.upperBody E.lowerBody)
  (hshort : ∀ t, (F 0).density ((F 0).short (t, 0)) = 1)
  (hwind : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2)
  (hv : ∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField L 0) {w : ℝ} (hw : 0 < w)
  {A : ℕ → Set Y} {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}
  (hA : IsAligning F w A P ν ε δ δ₀)
  {x' : E.spinGenerators s → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}
  (hx' : ∀ x j, P j (x' x j) ∈ SymmetricProductSpace.points x.1.1)
include hE hD hz hF ht hcl hshort hwind hv hw hA hx'

/-- **Static fields are ends of lines**: their monopoles have labels, small values if they are not
reducible, and large values if they are. -/
theorem exists_holds_exists_isLevelEnd (hLT : L ≤ T) {a : ℝ} (haL : a < L)
    (hx : ∀ x : E.spinGenerators s, (F 0).action x.1.1 ≤ a) {m : Y → Fin 3 → ℝ}
    (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1) :
    ∃ ε₀ > 0, ∀ ε₁ < ε₀, (F 0).IsFine ε₁ →
    ∀ K : Set E.Surface, IsClosed K → Disjoint K (c.symm '' closedBall 0 1) →
    (∀ p ∈ Manifold3.circleSet E.upper ∩ Manifold3.circleSet E.lower, Disjoint K (chartDisc p ε₁)) →
    (∀ f : E.Surface → ℂ, Continuous f → (∀ p, f p ≠ 0) → HasLogOn f K → HasLogOn f univ) →
    ∀ (C : ℝ) (y : E.spinGenerators s) y', (∀ j, P j (y' j) ∈ SymmetricProductSpace.points y.1.1) →
      HoldsForFineFields F w A P ν ε δ fun {n _ _ _ _} η N => ∀ G G₀ Q, N.IsStar η x' G G₀ Q →
        Q.direction = m → G₀.HasMildZeros → (Q.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞) →
        ∀ G', N.IsStill η y' G' → ∀ β > 0, ∀ᶠ r in atTop, ∀ D,
          (F n).HasLabelDegrees Q (fun x : E.spinGenerators s => x.1.1) (fun x => (G x).field) ε₁ r
            K D → ∃ b, (Q.opposite.datum r).IsLevelEnd
              ((F n).gradedSet m ε₁ r a D fun x : E.spinGenerators s => x.1.1) (Real.pi * r)⁻¹ b a
              (1 / 2) (C * r) (β * r ^ 2) ((F n).reducibleValue (A n) * r ^ 2)
              (r • formField (Q.opposite.frame r) G'.form) := by
  obtain ⟨μ, hμ, ε₀, hε₀, h⟩ := exists_holds_forall_isLevelEnd (s := s) hE hD hz hF ht hcl hshort
    hwind hv hw hA hx' hLT haL hx hm hm1
  have : CompactSpace E.Surface := INV.compactSpace_surface E.isDiagram
  refine ⟨ε₀, hε₀, fun ε₁ hε₁ hfine K hK hK1 hK2 hKlog C y y' hy' =>
    ((h ε₁ hε₁ hfine K hK hK1 hK2 hKlog C).and (hA.holds_exists_isMildSegment hF hD ht hv hw
      ⟨y.1.2.2, y.1.2.1⟩ hy' hμ)).mono fun {n _ _ _ _} η N _ h G G₀ Q hG hQm hmild hs G' hG' β hβ =>
        ?_⟩
  obtain ⟨Z, hZ, hZf, hvar, -⟩ := h.2 G' G₀ hG' hG.frame_eq hG.form_eq
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hZ1 : (Z 1).field = G'.field := by rw [(hZf 1).2, one_smul, add_sub_cancel]
  obtain ⟨b, hb, hb0⟩ := hZ.exists_isZeroEnergy hm hm1
  have hfr (r : ℝ) (k y) : Q.opposite.frame r k y = -G'.frame k y := by
    rw [hG'.frame_eq, ← hG.frame_eq, ← hG.isFieldPath.frame_eq r]
    rfl
  filter_upwards [h.1 G G₀ Q hG hQm hmild hs Z hZ.toIsMildPath hvar β hβ] with r h D hD
  refine ⟨b 1, h D hD 1 h1 _ (hb0 1 h1) Q.opposite r (funext₂ fun k y => ?_) hQm _ ?_⟩
  · rw [hfr, (hZf 1).1, hG'.frame_eq]
  · rw [hZ1]
    exact G'.exactForm_smul (Q.opposite.isLocalFrameOn r) (hfr r) r

end SeibergWitten.HeegaardPlug
