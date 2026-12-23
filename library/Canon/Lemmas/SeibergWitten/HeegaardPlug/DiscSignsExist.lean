/-
The signs of static ends over the disc of two turns.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.PointedOfAnalytic
import Canon.Lemmas.MonopoleFloer.Levels.DiscRatios
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LabelEnds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LegExchange
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LegSigns
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StopNumbers
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StripCutoffs
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TurnStars
import Canon.Lemmas.SeibergWitten.VortexSurface.PartnerExchange

/-!
# Signs over the disc of two turns exist

Two turns in a plug lead through a disc of frames. The signs over this disc give signs of pairs of
static ends at three of its points, and these are the signs which belong to the data there.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.exists_areDiscSigns`: the signs over one disc.
* `SeibergWitten.HeegaardPlug.holdsForTurns_exists_areDiscSigns`: **the signs for two turns.**
-/

open ContinuousLinearMap FloerAnalysis HeegaardFloer Manifold MeasureTheory MonopoleFloer Set
open FloerAnalysis.Orientation FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot
open Filter Metric SeibergWitten.VortexSurface Topology UniformSpace
open scoped BoundedContinuousFunction ContDiff Manifold
open private StripSize.isStatic_green from Canon.Lemmas.SeibergWitten.VortexSurface.PartnerExchange

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.HeegaardPlug

private theorem mul_self_signs {a b c d : ℤ} (ha : a * a = 1) (hb : b * b = 1) (hc : c * c = 1)
    (hd : d * d = 1) : a * b * (c * d) * (a * b * (c * d)) = 1 := by
  linear_combination (b * b * (c * c) * (d * d)) * ha + (c * c * (d * d)) * hb + d * d * hc + hd

section Disc

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {E : AnalyticDiagram o} {or : E.Orientations}
  {c : OpenPartialHomeomorph E.Surface ℂ} {thin : Set (E.Surface × ℝ)} {T L w d : ℝ}
  {F : PlugField (-o) E.inclusion E.upper E.lower c thin T L} {A : Set Y} {H : Handle w d}
  {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ δ₀ μ B : ℝ}
  (N : AlignedField F A H P ν ε δ μ B) {Ω : StripSigns E or P ν δ₀} {n₀ : ℕ} {s : FineScale w d}
  {m : Y → Fin 3 → ℝ} {r : ℝ}

/-- **The signs of static ends over a disc** exist, and they are those of its points. -/
theorem AlignedField.exists_areDiscSigns {Q Q' : DataPath Y ℂ} {p : Fin 3 → closedBall (0 : ℂ) 1}
    {j : Fin 2 → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1)} {Z : StripSize (E.genus + 1 - 1)}
    (hQ : Q.direction = m) (hZ : N.IsStripSize s Z) (hη : ∃ η, IsEdgeCutoff Z.p₁ Z.q η)
    (hS : ∀ Z, N.IsStripSize s Z → ∃ σ, N.AreStripSigns Ω s n₀ m Z σ)
    (h : ∃ t t' u u' J K f, Q.AreSignsOver Q' (closedBall 0 1) Z.green t t' u u' J K f ∧
      ∀ z : closedBall (0 : ℂ) 1, ∃ G G' : ExactField (-o), G.form = N.form ∧ G'.form = N.form ∧
        (Q.frame z = fun k y => -G.frame k y) ∧ (Q'.frame z = fun k y => -G'.frame k y) ∧
          N.IsExchange s Z G G' (swapMatrix (j 0) (j 1)) (t z).term (t' z).term (J z) (K z))
    (O : OfficialLines) : ∃ S, N.AreDiscSigns Ω n₀ s m r O Z j Q Q' p S ∧ ∀ k,
      N.AreStopSigns Ω n₀ s r Q Q' (p k) (O.line _) (O.line _) (swapMatrix (j 0) (j 1)) (S k) := by
  obtain ⟨t, t', u, u', J, K, f, h1, h2⟩ := h
  have hσ : N.AreStripSigns Ω s n₀ m Z (N.stripSigns Ω s n₀ m Z) := Classical.epsilon_spec (hS Z hZ)
  obtain ⟨υ, h3, h4⟩ := hσ.isGreenLine.exists_option
  have he (z : closedBall (0 : ℂ) 1) : (u z (O.line _) * O.path _ (.const (t z)) *
      (u' z (O.line _) * O.path _ (.const (t' z)))) * (u z (O.line _) * O.path _ (.const (t z)) *
        (u' z (O.line _) * O.path _ (.const (t' z)))) = 1 := by
    have ha := h1.isReferenceSign.mul_self (w := z) (O.isLimitLine _)
    have hb := (O.isPathSign (Q.datum z)).mul_self (.const (t z))
    have hc := h1.isReferenceSign'.mul_self (w := z) (O.isLimitLine _)
    have hd := (O.isPathSign (Q'.datum z)).mul_self (.const (t' z))
    exact mul_self_signs ha hb hc hd
  have h5 (k : Fin 3) : ∃ S, N.AreDiscNumbers Ω n₀ s m r O Z υ (t (p k)) (t' (p k))
      (u (p k) (O.line _) * O.path _ (.const (t (p k))) *
        (u' (p k) (O.line _) * O.path _ (.const (t' (p k))))) (J (p k)) (K (p k)) (f (p k)) S ∧
      N.AreStopSigns Ω n₀ s r Q Q' (p k) (O.line _) (O.line _) (swapMatrix (j 0) (j 1)) S := by
    have h5 := h2 (p k)
    obtain ⟨G, G', hG, hG', hGQ, hGQ', hJ⟩ := h5
    have h5 := h1.exists_areOfficialRatios (one_div_pos.2 Z.c_pos).ne'
      (StripSize.isStatic_green Z hJ.1.lt) O h3 (p k) (he (p k))
    obtain ⟨τ₀, τ₀', τ, E', h7, h8, h9, h10⟩ := h5
    subst hQ
    have h6 : (fun l l' => υ (some l) (some l')) = N.stripSigns Ω s n₀ Q.direction Z := funext₂ h4
    rw [h6] at h7 h8
    have h11 := AlignedField.exists_areStopSigns_of_arePairSigns (r := r) (O.isLimitLine _)
      (O.isLimitLine _) hS hZ hη hG hG' hGQ hGQ' hJ h7 h8 h9
    obtain ⟨S, h11, h12⟩ := h11
    exact ⟨S, ⟨τ₀, τ₀', τ, E', h7, h8, h9, h10, h11⟩, h12⟩
  choose S h6 h7 using h5
  exact ⟨S, ⟨t, t', u, u', J, K, f, υ, h1, h3, h4, h2, h6⟩, h7⟩

end Disc

section Turns

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
  {E : AnalyticDiagram o} {or : E.Orientations} {c : OpenPartialHomeomorph E.Surface ℂ} {T L : ℝ}
  {thin : ℕ → Set (E.Surface × ℝ)}
  {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} {w : ℝ} {A : ℕ → Set Y}
  {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}
  (hA : IsAligning F w A P ν ε δ δ₀) (hw : 0 < w)

include hA hw

omit [CompactSpace Y] [ConnectedSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- There are wide strips over fine fields. -/
theorem holdsWithScale_exists_isStripSize : HoldsWithScale F w A P ν ε δ fun {_ _ _ _ _} s _ N =>
    ∃ Z, N.IsStripSize s Z := by
  refine .of_isFlat ⟨156, 3, 1, one_pos, fun l d H a₀ a₁ b₁ hl hd hH _ _ => ?_⟩
  filter_upwards [hA.tendsto.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)] with n hε
  filter_upwards [eventually_gt_atTop 0] with M hM
  refine .of_forall fun α H' _ _ => .of_forall fun B => .of_forall fun η => ?_
  filter_upwards [self_mem_nhdsWithin] with μ hμ N _
  have h1 : 0 < ε n * δ n / 40 := by
    have := hA.pos_left n
    have := hA.pos_right n
    positivity
  exact (N.exists_isStripSize ⟨H, l, a₀, a₁, b₁, hH, M⟩ hl hM hw (by linarith) hε hμ
    ⟨1, 1, 0, _, 0, 0, 0, one_pos, one_pos, le_rfl, h1, le_rfl, le_rfl⟩ rfl).imp fun _ h => h.2

/-- **The signs of static ends over a disc** for two turns, and at its points. -/
theorem holdsForTurns_exists_areDiscSigns (Ω : StripSigns E or P ν δ₀) (n₀ : ℕ) {a : ℝ}
    {x' : E.spinGenerators s → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}
    {m : Y → Fin 3 → ℝ} (y : Fin 2 → E.spinGenerators s)
    (x : Fin 2 → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ)
    {j : Fin 2 → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1)} (hj : (j 0).isLeft = (j 1).isLeft) :
    HoldsForTurns F w A P ν ε δ a x' m y x j fun {_ _ _ _ _} σ _ N _ r _ _ _ K _ _ _ _ =>
      (∀ i, ∀ y ∈ (N.handle i).target, m y = ![-1, 0, 0]) → ∀ Q p, N.IsLegDisc m j K Q p →
        ∀ O : OfficialLines, ∃ S, (∃ Z, N.IsStripSize σ Z ∧
          N.AreDiscSigns Ω n₀ σ m r O Z j (Q 0) (Q 1) p S) ∧
          ∀ k, N.AreStopSigns Ω n₀ σ r (Q 0) (Q 1) (p k) (O.line _) (O.line _)
            (swapMatrix (j 0) (j 1)) (S k) := by
  have h1 := ((holdsWithScale_exists_isStripSize hA hw).and
    (holdsWithScale_exists_isEdgeCutoff hA hw)).and
      ((holdsWithScale_exists_areStripSigns hA Ω n₀).and (hA.holds_exists_areSignsOver hw))
  refine (h1.holdsForStars.holdsForTurns y).mono ?_
  intro n d H μ B σ η N G r G₀ Z₀ Z₁ K K' X X' lab h
  obtain ⟨⟨⟨Z, hZ⟩, h2⟩, h3, h4⟩ := h
  intro hm Q p hQ O
  have h5 := N.exists_areDiscSigns (r := r) (p := p) (hQ.direction_eq 0) hZ (h2 hZ)
    (fun _ hZ => h3 hZ) (h4 hZ hQ hm hj) O
  obtain ⟨S, h6, h7⟩ := h5
  exact ⟨S, ⟨Z, hZ, h6⟩, h7⟩

end Turns

end SeibergWitten.HeegaardPlug
