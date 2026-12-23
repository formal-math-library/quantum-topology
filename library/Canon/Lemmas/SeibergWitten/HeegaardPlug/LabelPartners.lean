/-
Static ends of a plug which are partners.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LabelPaths
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PartnerPaths
import Canon.Lemmas.SeibergWitten.VortexSurface.UnturnedCurves

/-!
# Labels of partners

Two static ends without turns have paths of limits over the same data. If the frame of the data is
opposite to that of the plug, both paths are partners in two copies of the plug.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.StripLabel.eventually_exists_arePartnerPaths`
-/

open Filter FloerAnalysis FloerAnalysis.Orientation HeegaardFloer Manifold MeasureTheory Metric
open MonopoleFloer FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot
open SeibergWitten.VortexSurface Set
open scoped ContDiff Manifold Matrix

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.HeegaardPlug.AlignedField.StripLabel

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {E : AnalyticDiagram o} {or : E.Orientations}
  {c : OpenPartialHomeomorph E.Surface ℂ} {thin : Set (E.Surface × ℝ)} {T L w d : ℝ}
  {F : PlugField (-o) E.inclusion E.upper E.lower c thin T L} {A : Set Y} {H : Handle w d}
  {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ δ₀ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {Ω : StripSigns E or P ν δ₀} {s : FineScale w d} {n₀ : ℕ}
  {m : Y → Fin 3 → ℝ} {Z : StripSize (E.genus + 1 - 1)}

/-- **Static ends without turns are partners** over all data whose frame is opposite to that of `N`.
Both have paths of limits. The exchange may mix two handles if the entry of the matrix `m₀` is not
zero, and then the direction `m` is the same on both. -/
theorem eventually_exists_arePartnerPaths (hP : Z.HasPartnerPaths.{0} vortexProfile Z.cutoff)
    (hN : N.IsExchangeScale s Z) (hs : s.handle.IsRaised H s.left s.right)
    (hA : Disjoint A (F.short.image F.short.radius)) {k : ℕ} (hk : Z.toStripBounds.IsAtLeast k)
    (hσ : ∃ σ, N.AreStripSigns Ω s n₀ m Z σ) (hB : 1 / 10 < B) (hH : H.core < B) (hμ : μ ≤ 1)
    (hη : ∃ η, IsEdgeCutoff Z.p₁ Z.q η) (hm : ∀ y, m y ⬝ᵥ m y = 1) {l l' : N.StripLabel Ω s n₀ m}
    (hl : N.IsEndCurve Ω s k m l.1.1 l.curve) (hl' : N.IsEndCurve Ω s k m l'.1.1 l'.curve)
    (h0 : l.1.2 = 0) (h0' : l'.1.2 = 0) (hf : l.1.1.1.frame = N.frame)
    (hf' : l'.1.1.1.frame = N.frame)
    {m₀ : Matrix (Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1))
      (Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1)) ℝ}
    (hm₀ : ∀ i j, m₀ i j ≠ 0 → i.isLeft = j.isLeft)
    (hd : ∀ i j, m₀ i j ≠ 0 → ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) (s.right + s.room),
      m (N.handle j p) = m (N.handle i p)) :
    ∀ᶠ r in atTop, ∀ {Q : DataPath Y} {v : ℝ}, Q.direction = m →
      (Q.frame v = fun k y => -N.frame k y) → ∃ t t' a a',
        l.IsPath Q v Z r (Q.datum v).massTerm t a ∧ l'.IsPath Q v Z r (Q.datum v).massTerm t' a' ∧
          ∀ C₀ J C, (∀ i j, C₀ i j ≠ 0 → m₀ i j ≠ 0) → N.IsExchange s Z N.toExactField
            N.toExactField C₀ (Q.datum v).massTerm (Q.datum v).massTerm J C →
              ArePartnerPaths ((Q.datum v).besideStrip Z (Q.datum v).massTerm)
                ((Q.datum v).besideStrip Z (Q.datum v).massTerm) J C (a.path (Z.M / Z.r))
                  (a'.path (Z.M / Z.r)) := by
  have h1 (l : N.StripLabel Ω s n₀ m) (h0 : l.1.2 = 0) :
      (greenOperator Z.green (.const ℝ (l.curve.curve.stripTerm Z 0))).IsInvertible := by
    obtain ⟨σ, hσ⟩ := hσ
    have h2 := hσ.isGreenLine.isInvertible l
    have h3 : N.wholeTurn 0 = 1 := funext fun _ => congrFun middleTurn_zero _
    rwa [term, h0, h3, WideCurve.turned_one] at h2
  have hε : ε ∈ Icc (0 : ℝ) (1 / 4) := ⟨hN.ε_mem.1.le, hN.ε_mem.2⟩
  filter_upwards [exists_isPath hl hB hH hε hμ hN.isStripSize hk hη hm,
    exists_isPath hl' hB hH hε hμ hN.isStripSize hk hη hm,
    eventually_arePartnerPaths hP hN hH hs hA hk hl hl' (h1 l h0) (h1 l' h0') hm₀ hd]
    with r h2 h3 h4 Q v hQ hv
  have hi := Q.isInvertible_massTerm v
  have hv' := Q.isSymmetric_massTerm v
  have h5 := h2 hQ (by rw [hv, hf]) hi
  have h6 := h3 hQ (by rw [hv, hf']) hi
  obtain ⟨t, a, ha, hT⟩ := h5
  obtain ⟨t', a', ha', hT'⟩ := h6
  refine ⟨t, t', a, a', ha, ha', fun C₀ J C hC hJ => ?_⟩
  refine h4 hQ hQ hv' hv' hi hi h0 h0' ha ha' hT hT' hC ?_
  rwa [ExactField.inFrame_eq_self hf, ExactField.inFrame_eq_self hf']

end SeibergWitten.HeegaardPlug.AlignedField.StripLabel
