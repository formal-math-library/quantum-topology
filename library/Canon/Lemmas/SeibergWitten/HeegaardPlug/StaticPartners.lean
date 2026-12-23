/-
Static ends of lines are partners.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.HandleSizes
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LabelEnds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LabelPartners
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PartnerStrips
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RotatedSigns
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StopSigns

/-!
# Static ends are partners

Two copies of the plug are exchanged, and cores of one kind may be mixed. If the direction of the
one-form is the same near all cores, then any two static ends without turns in the frame of the
plug are partners for these exchanges.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.IsExchangeScale.eventually_arePartners`: two static ends
  over one fine field.
* `SeibergWitten.HeegaardPlug.exists_holdsWithScale_arePartners`: **static ends are partners** over
  all fine fields.
-/

open Filter FloerAnalysis HeegaardFloer Manifold Metric FurtherProofs.MonopoleKnot
open SeibergWitten.VortexSurface Set
open scoped ContDiff Manifold Matrix

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {E : AnalyticDiagram o} {or : E.Orientations}
  {c : OpenPartialHomeomorph E.Surface ℂ} {T L w : ℝ}
  {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {δ₀ : ℝ}

/-- **Two static ends without turns are partners**, in the frame of `N`, and they have paths of
limits. -/
theorem AlignedField.IsExchangeScale.eventually_arePartners {thin : Set (E.Surface × ℝ)} {d : ℝ}
    {F : PlugField (-o) E.inclusion E.upper E.lower c thin T L} {A : Set Y} {H : Handle w d}
    {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B} {Ω : StripSigns E or P ν δ₀}
    {s : FineScale w d} {n₀ : ℕ} {Z : StripSize (E.genus + 1 - 1)} (hN : N.IsExchangeScale s Z)
    (hP : Z.HasPartnerPaths.{0} vortexProfile Z.cutoff) (hs : s.handle.IsRaised H s.left s.right)
    (hA : Disjoint A (F.short.image F.short.radius)) {k : ℕ} (hk : Z.toStripBounds.IsAtLeast k)
    (hB : 1 / 10 < B) (hH : H.core < B) (hμ : μ ≤ 1) (hη : ∃ η, IsEdgeCutoff Z.p₁ Z.q η)
    {Q : DataPath Y} (hσ : ∃ σ, N.AreStripSigns Ω s n₀ Q.direction Z σ)
    (hm : ∀ y, Q.direction y ⬝ᵥ Q.direction y = 1)
    (hd : ∀ i, ∀ y ∈ (N.handle i).target, Q.direction y = ![-1, 0, 0])
    (hQ : ∀ t, Q.frame t = fun k y => -N.frame k y) {l l' : N.StripLabel Ω s n₀ Q.direction}
    (hl : N.IsEndCurve Ω s k Q.direction l.1.1 l.curve)
    (hl' : N.IsEndCurve Ω s k Q.direction l'.1.1 l'.curve) (h0 : l.1.2 = 0) (h0' : l'.1.2 = 0)
    (hf : l.1.1.1.frame = N.frame) (hf' : l'.1.1.1.frame = N.frame) : ∀ᶠ r in atTop,
      (∃ t a, l.IsPath Q r Z r (Q.datum r).massTerm t a) ∧ l.ArePartners Q r Z l' := by
  have h1 (i) : ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) (s.right + s.room),
      Q.direction (N.handle i p) = ![-1, 0, 0] := by
    refine fun p hp => hd i _ <| (N.handle i).map_source ?_
    rw [(N.isScaled i).source_eq]
    exact ball_subset_ball hN.right_add_le hp
  have h2 := AlignedField.StripLabel.eventually_exists_arePartnerPaths hP hN hs hA hk hσ hB hH hμ hη
    hm hl hl' h0 h0' hf hf' (m₀ := fun i j => if i.isLeft = j.isLeft then 1 else 0)
    (fun i j hij => by_contra fun h => hij (if_neg h)) fun i j _ p hp =>
      (h1 j p hp).trans (h1 i p hp).symm
  filter_upwards [h2] with r h2
  have h3 := h2 rfl (hQ r)
  obtain ⟨t, t', a, a', ha, ha', hp⟩ := h3
  refine ⟨⟨t, a, ha⟩, fun u u' b b' hb hb' C₀ _ hC J C hJ => ?_⟩
  have hi := Q.isInvertible_massTerm r
  have h4 := (ha.eq (b := Z.toStripBounds) (b' := Z.toStripBounds) hb hN.isStripSize hη hi).2
  have h5 := (ha'.eq (b := Z.toStripBounds) (b' := Z.toStripBounds) hb' hN.isStripSize hη hi).2
  subst h4 h5
  exact hp C₀ J C (fun i j hij => by rw [if_pos (hC i j hij)]; exact one_ne_zero) hJ

/-- **Static ends are partners** over all fine fields, if the bounds of their reference curves are
below those of the strip, and they have paths of limits. -/
theorem exists_holdsWithScale_arePartners {thin : ℕ → Set (E.Surface × ℝ)}
    {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} (hF : IsThinning F)
    (hwind : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2)
    {m : Y → Fin 3 → ℝ} (hm : ∀ y, m y ⬝ᵥ m y = 1) (hw : 0 < w) {A : ℕ → Set Y} {ε δ : ℕ → ℝ}
    (hA : IsAligning F w A P ν ε δ δ₀) (Ω : StripSigns E or P ν δ₀) (n₀ : ℕ)
    (k : ℕ → ∀ {d : ℝ}, FineScale w d → ℕ)
    (hk : ∀ (n : ℕ) {d : ℝ} (s : FineScale w d) (K : ℝ), k n { s with bound := K } = k n s) :
    HoldsWithScale F w A P ν ε δ fun {n _ _ _ _} σ _ N =>
      (∀ i, ∀ y ∈ (N.handle i).target, m y = ![-1, 0, 0]) → ∃ Z, N.IsStripSize σ Z ∧
        ∀ Q : DataPath Y, (∀ t, Q.frame t = fun k y => -N.frame k y) → Q.direction = m →
          ∀ l l' : N.StripLabel Ω σ n₀ Q.direction, l.1.2 = 0 → l'.1.2 = 0 →
            l.1.1.1.frame = N.frame → l'.1.1.1.frame = N.frame →
            N.IsEndCurve Ω σ (k n σ) Q.direction l.1.1 l.curve →
            N.IsEndCurve Ω σ (k n σ) Q.direction l'.1.1 l'.curve → ∀ᶠ r in atTop,
              (∃ t a, l.IsPath Q r Z r (Q.datum r).massTerm t a) ∧ l.ArePartners Q r Z l' := by
  have h1 := hA.holds_exists_isStripSize hw
    (Q := fun Z η _ _ => Z.HasPartnerPaths.{0} vortexProfile η)
    (fun B => exists_hasPartnerPaths B
      (VortexLine.exists_isProfile (κ := 1 / 2) (by norm_num)).choose_spec) k hk
  have h2 := holdsWithScale_exists_areStripSigns hA Ω n₀
  have h3 := holdsWithScale_exists_isEdgeCutoff hA hw
  have h4 := hA.holdsWithScale_isRaised hF hwind
  have h5 : HoldsWithScale F w A P ν ε δ fun {_ _ _ _ B} _ _ _ => 1 / 10 < B := by
    refine .of_isFlat ⟨0, 0, 1, one_pos, fun _ _ _ _ _ _ _ _ _ _ _ => .of_forall fun _ =>
      .of_forall fun _ => .of_forall fun _ _ _ _ => ?_⟩
    filter_upwards [eventually_gt_atTop (1 / 10)] with B hB
    exact .of_forall fun _ => .of_forall fun _ _ _ => hB
  refine ((h1.and h2).and (h3.and (h4.and h5))).mono ?_
  intro n d H μ B σ η N h hd
  obtain ⟨⟨⟨Z, hZ, hN, hkZ, hP⟩, h2⟩, h3, ⟨hs, hH, -, hμ, hAF⟩, hB⟩ := h
  refine ⟨Z, hZ, fun Q hf hQ l l' h0 h0' hl hl' hc hc' => ?_⟩
  subst hQ
  exact hN.eventually_arePartners hP hs hAF hkZ hB hH hμ.2 (h3 hZ) (h2 hZ) hm hd hf hc hc' h0 h0' hl
    hl'

end SeibergWitten.HeegaardPlug
