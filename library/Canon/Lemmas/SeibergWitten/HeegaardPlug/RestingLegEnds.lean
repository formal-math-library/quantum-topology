/-
Monopoles along legs at rest in two copies, with their ends.
-/
import Canon.Lemmas.MonopoleFloer.Levels.ContinuousMonopoles
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LegMonopoles
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TurnedPartEnds

/-!
# The ends of two copies along legs at rest

Two static ends of a plug are given, with legs of fields which rest near them, and the exchange of
both copies. The monopoles of both ends move along the legs. The linearised equations at them are
coupled to the strips, always in the same way. So the coupled operators of both copies stay partners
along the legs, and where the legs begin they are the paths of the static ends.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.StripLabel.exists_areCarriedEnds`
-/

open Filter FloerAnalysis HeegaardFloer MonopoleFloer FurtherProofs.InstantonKnot
open FurtherProofs.MonopoleKnot SeibergWitten.VortexSurface Set UniformSpace
open scoped ContDiff Manifold

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {H : Type} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H]

/-- The first operator and the couplings of a moved end. -/
private theorem moved_eq {S K : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] (e : CoupledEnd H S) (Z : S →L[ℝ] K)
    {γ₀ γ₁ : K →L[ℝ] K} (γ : Path γ₀ γ₁) :
    (e.moved Z γ).β₁ = e.β₁ ∧ (e.moved Z γ).n = Z ∘L e.n ∧ (e.moved Z γ).n' = Z ∘L e.n' :=
  ⟨rfl, rfl, rfl⟩

/-- The first operator and the couplings of carried ends. -/
theorem carriedEnd_eq (P : DataPath Y V) {s : unitInterval → V} (t : ∀ v, (P.datum (s v)).Limit)
    {T₀ T₁ : unitInterval → C(Y, SpinorPair →L[ℝ] SpinorPair)} (T : ∀ v, Path (T₀ v) (T₁ v))
    {v₀ : unitInterval} {e : CoupledEnd H (Completion (SmoothSection (P.datum (s v₀)).pairs))}
    {β : H →L[ℝ] H} (he : e.β₁ = β) (v : unitInterval) :
    (P.carriedEnd t T e v).β₁ = β ∧
      (P.carriedEnd t T e v).n =
        (P.sliceChange (s v₀) (s v)).toContinuousLinearMap ∘L (P.carriedEnd t T e v₀).n ∧
      (P.carriedEnd t T e v).n' =
        (P.sliceChange (s v₀) (s v)).toContinuousLinearMap ∘L (P.carriedEnd t T e v₀).n' := by
  have h (n : H →L[ℝ] Completion (SmoothSection (P.datum (s v₀)).pairs)) :
      (P.sliceChange (s v₀) (s v)).toContinuousLinearMap ∘L n =
        (P.sliceChange (s v₀) (s v)).toContinuousLinearMap ∘L
          (P.sliceChange (s v₀) (s v₀)).toContinuousLinearMap ∘L n :=
    ContinuousLinearMap.ext fun f =>
      (P.sliceChange_sliceChange (s v₀) (s v₀) (s v) (n f)).symm
  have h1 (v) := moved_eq e (P.sliceChange (s v₀) (s v)).toContinuousLinearMap
    (P.partPath (t v).term (T v))
  refine ⟨(h1 v).1.trans he, ?_, ?_⟩
  · exact (h1 v).2.1.trans ((h e.n).trans (congrArg _ (h1 v₀).2.1.symm))
  · exact (h1 v).2.2.trans ((h e.n').trans (congrArg _ (h1 v₀).2.2.symm))

end FurtherProofs.MonopoleKnot.DataPath

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {E : AnalyticDiagram o} {or : E.Orientations}
  {c : OpenPartialHomeomorph E.Surface ℂ} {thin : Set (E.Surface × ℝ)} {T L w d : ℝ}
  {F : PlugField (-o) E.inclusion E.upper E.lower c thin T L} {A : Set Y} {H : Handle w d}
  {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ δ₀ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {Ω : StripSigns E or P ν δ₀} {n₀ : ℕ}
  {s : FineScale w d} {m : Y → Fin 3 → ℝ}

/-- **The monopoles along two legs at rest and their ends.** The couplings of the ends are the same
all the way, the ends of both copies stay partners, and where the legs begin they are the paths of
the static ends. -/
theorem AlignedField.StripLabel.exists_areCarriedEnds (hm1 : ∀ y, m y ⬝ᵥ m y = 1)
    (hmN : ∀ i, ∀ y ∈ (N.handle i).target, m y = ![-1, 0, 0]) (hB : 1 / 10 < B) (hH : H.core < B)
    (hε : ε ∈ Icc (0 : ℝ) (1 / 4)) (hμ : μ ≤ 1) (hs : s.handle.IsRaised H s.left s.right)
    (hA : Disjoint A (F.short.image F.short.radius))
    -- the strip
    {Z : StripSize (E.genus + 1 - 1)} (hZ : N.IsStripSize s Z) (hN : N.IsExchangeScale s Z) {k : ℕ}
    (hk : Z.toStripBounds.IsAtLeast k) (hη : ∃ η, IsEdgeCutoff Z.p₁ Z.q η)
    (hP : Z.HasRestingBounds vortexProfile Z.cutoff)
    {M : Matrix (Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1))
      (Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1)) ℝ}
    (hM : ∀ i j, M i j ≠ 0 → i.isLeft = j.isLeft)
    -- the labels, their lines and the legs
    {l : Fin 2 → N.StripLabel Ω s n₀ m} (hl : ∀ i, N.IsEndCurve Ω s k m (l i).1.1 (l i).curve)
    {Λ : ∀ i, N.PlugLine s Z vortexProfile (l i).1.1.1.isFrame fun y => (l i).1.1.1.vector (m y) y}
    (hΛ : ∀ i, (l i).IsLine (Λ i))
    (hS : ∀ i, (greenOperator Z.green (.const ℝ ((l i).curve.curve.stripTerm Z 0))).IsInvertible)
    {ε₁ : ℝ} (hε₁ : F.IsFine ε₁) {K : Fin 2 → ℝ → ExactField (-o)} {B₀ B' : Fin 2 → Set Y}
    (hK : ∀ i, (l i).IsRestingLeg ε₁ (K i) (B₀ i) (B' i))
    -- data over the legs without one-forms
    {P₀ : Fin 2 → DataPath Y ℝ} (hP₀ : ∀ i, (P₀ i).direction = m) (hP₀f : ∀ i t, (P₀ i).form t = 0)
    (hP₀K : ∀ i t, (P₀ i).frame t = fun k y => -(K i t).frame k y) :
    ∃ D τ₀ : Fin 2 → ℝ, (∀ i, 0 < τ₀ i ∧ τ₀ i ≤ 1 / 64) ∧ ∀ᶠ r in atTop,
      ∃ w n : Fin 2 → Y → Fin 3 → ℝ,
      -- the starts of the lines
      (∀ i, IsMovingStart (l i).1.1.1.isFrame (fun y => (l i).1.1.1.vector (m y) y)
        (fun _ => r • (l i).1.1.1.field) (fun _ => w i) (fun _ => n i) (D i) (τ₀ i) √r
          (fun _ _ => 1) ![] (fun _ => (Λ i).start.A √r 0) (fun _ => (Λ i).start.φ √r 0)) ∧
      -- the data with the one-forms `r • K i t`
      ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (X : Fin 2 → DataPath Y W) (τ : ℝ → W),
      (∀ i, (X i).direction = m) → ContDiff ℝ ∞ τ →
      (∀ i t, (X i).frame (τ t) = fun k y => -(K i t).frame k y) →
      (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (X i).form (τ t) = r • (K i t).field) →
      -- the data with the references; the way `γ` begins with the leg at the time `v₀`
      ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (Q : Fin 2 → DataPath Y V) {S : Set V}
        (γ : ℝ → S) (ψ : ℝ → ℝ) (v₀ : unitInterval), (∀ i, (Q i).direction = m) →
      (∀ i z, (Q i).form z = 0) → ContDiff ℝ ∞ (fun v => (γ v : V)) → ContDiff ℝ ∞ ψ →
      (∀ v, ψ v ∈ Icc 0 1) → ψ v₀ = 0 →
      (∀ i v, (Q i).frame (γ v) = fun k y => -(K i (ψ v)).frame k y) →
      ∀ {t t' u u' J C' f}, (Q 0).AreSignsOver (Q 1) S Z.green t t' u u' J C' f →
      (∀ z : S, ∃ G G' : ExactField (-o), G.form = N.form ∧ G'.form = N.form ∧
        ((Q 0).frame z = fun k y => -G.frame k y) ∧ ((Q 1).frame z = fun k y => -G'.frame k y) ∧
        N.IsExchange s Z G G' M (t z).term (t' z).term (J z) (C' z)) →
      ∃ (z : Fin 2 → ℝ → MonopoleFloer.Field Y) (x : ∀ v : unitInterval, ((Q 0).datum (γ v)).Limit)
        (x' : ∀ v : unitInterval, ((Q 1).datum (γ v)).Limit)
        (a : ∀ v : unitInterval, MovedEnd (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β)
          (Completion (SmoothSection ((Q 0).datum (γ v)).pairs)))
        (a' : ∀ v : unitInterval, MovedEnd (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β)
          (Completion (SmoothSection ((Q 1).datum (γ v)).pairs))),
        -- the monopoles
        (∀ i, (X i).IsMonopolePath (fun v => τ (ψ v))
          (F.labelSet m ε₁ r (l i).1.1.2.1.1 (l i).1.1.2.2) (z i)) ∧
        (∀ i, z i v₀ = reverseField (fun _ => (l i).curve.monopole r) 0) ∧
        (∀ i, ∀ v ∈ Icc (0 : ℝ) 1, ∃ U, IsNearbyOver (l i).1.1.1.isFrame
          (fun y => (l i).1.1.1.vector (m y) y) (w i) (n i) (1 / 128) √r ((Λ i).start.A √r 0)
            ((Λ i).start.φ √r 0) (B' i) U (oppositeField (z i v))) ∧
        -- their ends
        (∀ v : unitInterval,
          N.IsOwnEnd m r (K 0 (ψ v)) (t (γ v)).term (oppositeField (z 0 v)) (x v) (a v)) ∧
        (∀ v : unitInterval,
          N.IsOwnEnd m r (K 1 (ψ v)) (t' (γ v)).term (oppositeField (z 1 v)) (x' v) (a' v)) ∧
        (∀ v : unitInterval, (a v).β₁ = (l 0).term Z ∧
          (a v).n = ((Q 0).sliceChange (γ v₀) (γ v)).toContinuousLinearMap ∘L (a v₀).n ∧
          (a v).n' = ((Q 0).sliceChange (γ v₀) (γ v)).toContinuousLinearMap ∘L (a v₀).n') ∧
        (∀ v : unitInterval, (a' v).β₁ = (l 1).term Z ∧
          (a' v).n = ((Q 1).sliceChange (γ v₀) (γ v)).toContinuousLinearMap ∘L (a' v₀).n ∧
          (a' v).n' = ((Q 1).sliceChange (γ v₀) (γ v)).toContinuousLinearMap ∘L (a' v₀).n') ∧
        (l 0).IsPath (Q 0) (γ v₀) Z r (t (γ v₀)).term (x v₀) (a v₀) ∧
        (l 1).IsPath (Q 1) (γ v₀) Z r (t' (γ v₀)).term (x' v₀) (a' v₀) ∧
        DataPath.AreCarriedEnds (Q := Q 0) (Q' := Q 1) Z.green t t' J C' (fun v => γ v)
          ((l 0).term Z) ((l 1).term Z) x x' (fun v => (a v).path (Z.M / Z.r))
            fun v => (a' v).path (Z.M / Z.r) := by
  have h0 (i) := (hK i).exists_isMonopolePath hε₁ (hl i) (hΛ i)
  choose c C D τ₀ hc hτ₀ hτ₁ h1 using h0
  refine ⟨D, τ₀, fun i => ⟨hτ₀ i, hτ₁ i⟩, ?_⟩
  filter_upwards [eventually_all.2 h1, exists_isTurnedPart hm1 hmN hH hs hA hN hk hη hP hM hl hΛ hS
    hK hP₀ hP₀f hP₀K c C D τ₀ hc hτ₁,
    eventually_all.2 fun i => exists_isPath (hl i) hB hH hε hμ hZ hk hη hm1] with r h1 h2 h3
  choose w n hw hw0 h1 using h1
  refine ⟨w, n, hw, ?_⟩
  intro W _ _ X τ hX hτ hXK hXr V _ _ Q S γ ψ v₀ hQ hQf hγ hψ hψI hψ0 hQK t t' u u' J C' f hS hex
  have h4 (i) := h1 i (X i) τ (hX i) hτ (hXK i) (hXr i) (Q i) (fun v => γ v) ψ v₀ (hQ i) hγ hψ hψI
    hψ0 (hQK i)
  choose z U x hz hz0 hx hxm hU hn using h4
  -- the ends of the labels
  have hf (i) : (Q i).frame (γ v₀) = fun k y => -(l i).1.1.1.frame k y := by
    rw [hQK, hψ0, (hK i).frame_eq]
  have h6 (i : Fin 2) {β : ((Q i).datum (γ v₀)).ZeroTerm}
      (hβ : (((Q i).datum (γ v₀)).line (.const ℝ β)).IsInvertible) :
      ∃ a, (l i).IsPath (Q i) (γ v₀) Z r β (x i v₀) a := by
    obtain ⟨t₁, a, h6, -⟩ := h3 i (hQ i) (hf i) hβ
    have h7 := h6.2.isLimitAt
    have h8 := hx i v₀
    rw [hψ0, hz0, ← (hK i).field_eq, ← (hl i).form_eq] at h8
    exact ⟨a, h7.eq h8 ▸ h6⟩
  choose a₀ ha₀ using h6 0 (t (γ v₀)).isInvertible_line
  choose a₀' ha₀' using h6 1 (t' (γ v₀)).isInvertible_line
  choose T₀ T₁ T₀' T₁' T T' hT hT' hc using h2 w n hw hw0 Q γ ψ v₀ hQ hQf hγ hψ hψI hψ0 hQK hS
    hex z U (x 0) (x 1) (fun i => (hz i).continuousOn) (hx 0) (hx 1) (fun i v hv => (hn i v hv).1)
    (fun i v hv y hy => by
      simpa only [VortexSurface.spinorDeriv, DataPath.direction_datum, hX, hQ, hXK, hQK] using
        (hn i v hv).2 y hy) a₀ a₀' ha₀ ha₀'
  have hO (i) (v : unitInterval) {β : ((Q i).datum (γ v)).ZeroTerm}
      (hβ : (((Q i).datum (γ v)).line (.const ℝ β)).IsInvertible)
      {T₀ T₁ : C(Y, SpinorPair →L[ℝ] SpinorPair)} {T : Path T₀ T₁}
      (hT : N.IsTurnedPart (K i (ψ v)) (x i v) T)
      (a : CoupledEnd (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β)
        (Completion (SmoothSection ((Q i).datum (γ v₀)).pairs))) :
      N.IsOwnEnd m r (K i (ψ v)) β (oppositeField (z i v)) (x i v)
        (a.moved ((Q i).sliceChange (γ v₀) (γ v)).toContinuousLinearMap ((Q i).partPath β T)) := by
    obtain ⟨κ, hκ, h5⟩ := (hK i).exists_le
    refine hT.isOwnEnd hB hH (fun y => (hK i).eq_zero (hψI v)) hκ (h5 _ (hψI v)) (hQ i) (hQK i v) hβ
      ?_ a
    have h7 := hx i v
    rw [← oppositeField_oppositeField (z i v)] at h7
    exact h7
  have h8 (i) {β : ((Q i).datum (γ v₀)).ZeroTerm}
      (hβ : (((Q i).datum (γ v₀)).line (.const ℝ β)).IsInvertible) {a}
      (ha : (l i).IsPath (Q i) (γ v₀) Z r β (x i v₀) a) {T₀ T₁ : C(Y, SpinorPair →L[ℝ] SpinorPair)}
      {T : Path T₀ T₁} (hT : N.IsTurnedPart (K i (ψ v₀)) (x i v₀) T) :
      (l i).IsPath (Q i) (γ v₀) Z r β (x i v₀) (a.toCoupledEnd.moved
        ((Q i).sliceChange (γ v₀) (γ v₀)).toContinuousLinearMap ((Q i).partPath β T)) := by
    have h9 := hO i v₀ hβ hT a.toCoupledEnd
    have h10 : oppositeField (z i v₀) = (l i).curve.monopole r := by
      rw [hz0, reverseField, oppositeField_oppositeField]
    rw [h10] at h9
    exact ha.moved (hψ0 ▸ (hK i).frame_eq) (hψ0 ▸ (hl i).form_eq.trans (hK i).field_eq) h9
  exact ⟨z, x 0, x 1, (Q 0).carriedEnd (fun v => t (γ v)) T a₀.toCoupledEnd,
    (Q 1).carriedEnd (fun v => t' (γ v)) T' a₀'.toCoupledEnd,
    hz, hz0, fun i v hv => ⟨U i v, (hn i v hv).1⟩,
    fun v => hO 0 v (t (γ v)).isInvertible_line (hT v) _,
    fun v => hO 1 v (t' (γ v)).isInvertible_line (hT' v) _,
    (Q 0).carriedEnd_eq (fun v => t (γ v)) T (ha₀.2.isStaticEnd.stripTerm_eq 0).symm,
    (Q 1).carriedEnd_eq (fun v => t' (γ v)) T' (ha₀'.2.isStaticEnd.stripTerm_eq 0).symm,
    h8 0 (t (γ v₀)).isInvertible_line ha₀ (hT v₀),
    h8 1 (t' (γ v₀)).isInvertible_line ha₀' (hT' v₀), hc⟩

end SeibergWitten.HeegaardPlug
