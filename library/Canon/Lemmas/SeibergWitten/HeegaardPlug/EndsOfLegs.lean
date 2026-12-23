/-
The ends along resting legs.
-/
import Canon.Lemmas.MonopoleFloer.Lines.FrameChanges
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ArrivedLegs
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ArrivedNumbers
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExchangeBounds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.HandleSizes
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LegEnds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LegStops
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RefootedStillCurves
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RestingLegEnds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StripNumbers

/-!
# The ends along resting legs

Fields of a leg rest near the zeros and where handles are exchanged. The leg begins at one static
end and ends at another one. The monopoles of two copies and their ends are carried along such legs.
We show that at both stops these ends have the numbers of the reference ends.

## Main result

* `SeibergWitten.HeegaardPlug.holdsWithScale_hasLegEnds`: **the ends of two copies along resting
  legs.**
-/

open ContinuousLinearMap Filter FloerAnalysis HeegaardFloer Manifold Metric MonopoleFloer Set
open FloerAnalysis.Orientation FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot
open SeibergWitten.VortexSurface SymmetricProductSpace Topology UniformSpace
open scoped BoundedContinuousFunction ContDiff Manifold Matrix Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.HeegaardPlug

section Field

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {E : AnalyticDiagram o} {or : E.Orientations}
  {c : OpenPartialHomeomorph E.Surface ℂ} {thin : Set (E.Surface × ℝ)} {T L w d : ℝ}
  {F : PlugField (-o) E.inclusion E.upper E.lower c thin T L} {A : Set Y} {H : Handle w d}
  {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ δ₀ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {Ω : StripSigns E or P ν δ₀} {n₀ k : ℕ} {s : FineScale w d}
  {m : Y → Fin 3 → ℝ} {Z : StripSize (E.genus + 1 - 1)}

/-- Monopoles near the line `Λ` over `B₀` **arrive at the end `e` with the curve `X`** if their
couplings are those of the end `l`, carried along a leg. -/
private def ArriveWith (r C₀ C δ₁ : ℝ) {l : N.StripLabel Ω s n₀ m}
    (Λ : N.PlugLine s Z vortexProfile l.1.1.1.isFrame fun y => l.1.1.1.vector (m y) y) (B₀ : Set Y)
    (e : N.StripLabel Ω s n₀ m) (X : WideCurve Y (E.genus + 1 - 1)) : Prop :=
  ∀ {Q : DataPath Y ℂ} {v₀ v : ℂ} {β₀ : (Q.datum v₀).ZeroTerm} {β : (Q.datum v).ZeroTerm}
    {y : MonopoleFloer.Field Y} {x : (Q.datum v).Limit}
    {a₀ : MovedEnd (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β)
      (Completion (SmoothSection (Q.datum v₀).pairs))}
    {a : MovedEnd (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β)
      (Completion (SmoothSection (Q.datum v).pairs))}
    {n n' : Y → Fin 3 → ℝ} {U : Y → SpinorPair}, Q.direction = m →
    (Q.frame v₀ = fun k y => -l.1.1.1.frame k y) → ((Q.datum v).line (.const ℝ β)).IsInvertible →
    ‖(Q.sliceChange v₀ v).toContinuousLinearMap‖ ≤ C₀ →
    l.curve.curve.IsStaticEnd l.1.1.1.isFrame (fun y => l.1.1.1.vector (m y) y) Z vortexProfile
      Z.cutoff √r (fun y => imQ ((l.curve.monopole r).1 y)) (l.curve.monopole r).2
      (fun V => (Q.datum v₀).oppositePath 1 (turnBack (fun _ => N.exchangeUnit l.1.1.1.field)
        (N.exchangeUnit (N.inFrame l.1.1.1).field) 1 V)) (oppositeOperator ((Q.datum v₀).green β₀))
      a₀.toCoupledEnd →
    N.IsOwnEnd m r e.1.1.1 β y x a → a.β₁ = a₀.β₁ →
    a.n = (Q.sliceChange v₀ v).toContinuousLinearMap ∘L a₀.n →
    a.n' = (Q.sliceChange v₀ v).toContinuousLinearMap ∘L a₀.n' →
    IsStationary e.1.1.1.isFrame (fun y => e.1.1.1.vector (m y) y)
      (fun _ => (r • e.1.1.1.field, 0)) y →
    IsNearbyOver l.1.1.1.isFrame (fun y => l.1.1.1.vector (m y) y) n n' (1 / 128) √r
      (Λ.start.A √r 0) (Λ.start.φ √r 0) B₀ U y →
    N.IsArrivedEnd s m r C δ₁ e.1.1.1 Z β X y x a

/-- Ends which arrive with the curves `X` **have the numbers of the static ends `e`**. -/
private def HaveNumbers (r C δ₁ : ℝ) (Z : StripSize (E.genus + 1 - 1))
    (e : Fin 2 → N.StripLabel Ω s n₀ m) (X : Fin 2 → WideCurve Y (E.genus + 1 - 1)) : Prop :=
  ∀ (Q Q' : DataPath Y ℂ) (v : ℂ), Q.direction = m → Q'.direction = m →
    ∀ (β : (Q.datum v).ZeroTerm) (β' : (Q'.datum v).ZeroTerm) (M J K) (G G' : ExactField (-o)),
    β.toLinearMap.IsSymmetric → β'.toLinearMap.IsSymmetric →
    ((Q.datum v).line (.const ℝ β)).IsInvertible → ((Q'.datum v).line (.const ℝ β')).IsInvertible →
    G.form = N.form → G'.form = N.form → (Q.frame v = fun k y => -G.frame k y) →
    (Q'.frame v = fun k y => -G'.frame k y) → M * M.transpose = 1 →
    (∀ i j, M i j ≠ 0 → i.isLeft = j.isLeft) → N.IsExchange s Z G G' M β β' J K →
  ∀ k k' : N.StripLabel Ω s n₀ m, k.turns = (e 0).turns → k'.turns = (e 1).turns →
    k.term Z = (e 0).term Z → k'.term Z = (e 1).term Z →
  ∀ (y y' : MonopoleFloer.Field Y) (x x') (a a' : MovedEnd _ _) (i : ℤ),
    N.IsArrivedEnd s m r C δ₁ (e 0).1.1.1 Z β (X 0) y x a → a.β₁ = k.term Z →
    N.IsArrivedEnd s m r C δ₁ (e 1).1.1.1 Z β' (X 1) y' x' a' → a'.β₁ = k'.term Z →
    (∃ g ∈ gaugeGroup Y, gaugeField (e 0).1.1.1.isFrame (fun y => (e 0).1.1.1.vector (m y) y) g
      ((e 0).curve.monopole r) = y) →
    (∃ g ∈ gaugeGroup Y, gaugeField (e 1).1.1.1.isFrame (fun y => (e 1).1.1.1.vector (m y) y) g
      ((e 1).curve.monopole r) = y') →
    (Q'.datum v).HasDegree (reverseField (fun _ => y') 0) i →
    ArePartnerPaths ((Q.datum v).besideStrip Z β) ((Q'.datum v).besideStrip Z β') J K
      (a.path (Z.M / Z.r)) (a'.path (Z.M / Z.r)) →
    N.RepresentEnds Ω n₀ s m r Z β β' J K (e 0).1.1 (e 1).1.1 i k k' x x' (a.path (Z.M / Z.r))
      (a'.path (Z.M / Z.r))

/-- **The curve with which monopoles arrive** with a resting leg at the static end `e`. -/
private theorem exists_arriveWith {l e : N.StripLabel Ω s n₀ m}
    (hl : N.IsEndCurve Ω s k m l.1.1 l.curve) (he : e.1.2 = 0) {ε₁ : ℝ} {K : ℝ → ExactField (-o)}
    {B₀ B' : Set Y} (hK : l.IsRestingLeg ε₁ K B₀ B') (hf : e.1.1.1.frame = (K 1).frame)
    (hF : e.1.1.1.field = (K 1).field) (hB : 1 / 10 < B) (hH : H.core < B)
    (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1)
    (hZ : N.IsExchangeScale s Z) (hk : Z.toStripBounds.IsAtLeast k)
    (hη : ∃ η, IsEdgeCutoff Z.p₁ Z.q η)
    {Λ : N.PlugLine s Z vortexProfile l.1.1.1.isFrame fun y => l.1.1.1.vector (m y) y}
    (hΛ : l.IsLine Λ)
    (hsame : ∀ {G : ExactField (-o)}, G.frame = e.1.1.1.frame → G.field = e.1.1.1.field →
      ∀ {V : Set (ℝ × Y)} {d' : ℝ} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
        {π : ℝ × Y → ℂ} {w' : ℝ → Y → ℝ},
        (∀ y, l.curve.curve.σ 0 y = 0 → l.curve.curve.IsOverStrip Z (0, y) →
          π (0, y) = l.curve.curve.π (0, y) ∧ G.field y = l.1.1.1.field y) →
        (∀ p j, π p ∈ stripPart Z.r ∅ Z.q' j → π p = l.curve.curve.π p) →
        let X₁ := { l.curve.curve with Ω := V, d := d', foot := foot, R := R, π := π, w := w' }
        X₁.IsWide G.isFrame (fun y => G.vector (m y) y) Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q
          Z.q' → X₁.IsStatic Z.c →
          X₁.HasSameEnd e.1.1.1.isFrame (fun y => e.1.1.1.vector (m y) y) Z e.curve.curve)
    (C₀ : ℝ) : l.term Z = e.term Z ∧ ∃ X : WideCurve Y (E.genus + 1 - 1),
      X.HasSameEnd e.1.1.1.isFrame (fun y => e.1.1.1.vector (m y) y) Z e.curve.curve ∧
      ∃ C : ℝ, ∀ δ₁ > 0, ∀ C' ≥ C, ∀ᶠ r in atTop, ArriveWith r C₀ C' δ₁ Λ B₀ e X := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hinF : N.inFrame e.1.1.1 = N.inFrame (K 1) := ExactField.eq_of_form_eq hf rfl
  obtain ⟨c₀, hc₀, h3⟩ := hK.exists_le
  have hG : ∀ᶠ y in 𝓝ˢ B₀, (∀ i, e.1.1.1.frame i y = l.1.1.1.frame i y) ∧
      e.1.1.1.field y = l.1.1.1.field y := by
    refine (hK.eventually_eq.filter_mono (nhdsSet_mono
      (hK.subset_interior.trans interior_subset))).mono fun y hy => ?_
    rw [hf, hF, hK.frame_eq, hK.field_eq]
    exact hy 1 h1
  have hG0 (y) (hy : e.1.1.1.field y = 0) : N.field y = 0 := hK.eq_zero h1 (by rwa [← hF])
  have hGN (y) : 0 < 1 + N.exchangeUnit (N.inFrame e.1.1.1).field y ⬝ᵥ
      N.exchangeUnit e.1.1.1.field y := by
    rw [hinF, hF]
    exact hc₀.trans_le (h3 1 h1 y)
  obtain ⟨V, d₁, foot, R, π, w₁, h4, h5, h6, h7, h8, C, hC⟩ := Λ.exists_isArrivedEnd hl hB
    hZ.right_add_le hH hZ.isStripSize hk hη hm hm1 hΛ.isStill hΛ.curve_eq hΛ.isNearExplicit hG0 hGN
    (hK.closure_zeros_subset hZ.isStripSize) hK.closure_exchangeRoom_subset hG C₀
  have h9 := hsame rfl rfl h7 h8 h4 h5
  have h10 : N.wholeTurn 0 = 1 := funext fun _ => congrFun middleTurn_zero _
  refine ⟨?_, _, h9, C, fun δ₁ hδ₁ C' hC' => (hC δ₁ hδ₁).mono fun r h => ?_⟩
  · rw [AlignedField.StripLabel.term, AlignedField.StripLabel.term, hK.turns_eq, he, h10,
      WideCurve.turned_one, WideCurve.turned_one]
    exact h9.stripTerm_eq
  · intro Q v₀ v β₀ β y x a₀ a n n' U e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11
    exact (h e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11).mono hC' le_rfl

private theorem isLimitAt_congr {D : SliceDatum} {f f' : D.Slice → Fin 3 → ℝ}
    {y y' : MonopoleFloer.Field D.Slice} {x : D.Limit} (h : D.IsLimitAt f y x) (hf : f = f')
    (hy : y = y') : D.IsLimitAt f' y' x := hf ▸ hy ▸ h

/-- The bounds of the strip do not matter. -/
private theorem hasLegEnds_of_bounds {r : ℝ} {b : StripBounds} {V Λ : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {act : Λ → ℝ} {lab : GradedLabel act → Set (MonopoleFloer.Field Y)}
    {g : Fin 2 → Λ} {X : Fin 2 → DataPath Y V} {τ : ℝ → V} {Q Q' : DataPath Y ℂ}
    {ℓ : unitInterval → closedBall (0 : ℂ) 1} {t : ∀ z : closedBall (0 : ℂ) 1, (Q.datum z).Limit}
    {t' : ∀ z : closedBall (0 : ℂ) 1, (Q'.datum z).Limit}
    {J C : ∀ z : closedBall (0 : ℂ) 1,
      DataPath.CopiesAt (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β) Q Q' z →L[ℝ]
        DataPath.CopiesAt (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β) Q Q' z}
    {e₀ e₁ : Fin 2 → StopEnd E} (h : N.HasLegEnds Ω n₀ s m r Z lab g X τ Q Q' ℓ t t' J C e₀ e₁) :
    N.HasLegEnds Ω n₀ s m r { Z with toStripBounds := b } lab g X τ Q Q' ℓ t t' J C e₀ e₁ := h

/-- **The ends along a resting leg** and their numbers at both stops. The data `X` have the
one-forms `r • K i t`, and the data `Q` have the references. The leg begins at the time `v₀` and
ends at `v₁`. -/
private theorem hasLegEnds_of_arriveWith {l e : Fin 2 → N.StripLabel Ω s n₀ m} {ε₁ r C₀ C δ₁ : ℝ}
    {Λ : ∀ i, N.PlugLine s Z vortexProfile (l i).1.1.1.isFrame fun y => (l i).1.1.1.vector (m y) y}
    {K : Fin 2 → ℝ → ExactField (-o)} {B₀ B' : Fin 2 → Set Y}
    {X₁ : Fin 2 → WideCurve Y (E.genus + 1 - 1)}
    (hl : ∀ i, N.IsEndCurve Ω s k m (l i).1.1 (l i).curve)
    (hK : ∀ i, (l i).IsRestingLeg ε₁ (K i) (B₀ i) (B' i))
    (he : ∀ i, (e i).1.2 = 0 ∧ (e i).1.1.2 = (l i).1.1.2 ∧ (l i).term Z = (e i).term Z ∧
      (e i).1.1.1.frame = (K i 1).frame ∧ (e i).1.1.1.field = (K i 1).field)
    (hxe : ∀ i, IsStationary (e i).1.1.1.isFrame (fun y => (e i).1.1.1.vector (m y) y)
      (fun _ => (r • (e i).1.1.1.field, 0)) ((e i).curve.monopole r) ∧
      oppositeField ((e i).curve.monopole r) ∈ F.labelSet m ε₁ r (e i).1.1.2.1.1 (e i).1.1.2.2)
    (hA : ∀ i, ArriveWith r C₀ C δ₁ (Λ i) (B₀ i) (e i) (X₁ i)) (hE : HaveNumbers r C δ₁ Z e X₁)
    {M : Matrix (Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1))
      (Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1)) ℝ}
    (hM : ∀ i j, M i j ≠ 0 → i.isLeft = j.isLeft) (hM1 : M * M.transpose = 1)
    -- the data
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {X : Fin 2 → DataPath Y V} {τ : ℝ → V}
    {Λ' : Type} {act : Λ' → ℝ} {lab : GradedLabel act → Set (MonopoleFloer.Field Y)}
    {g : Fin 2 → Λ'}
    (hg : ∀ i, F.labelSet m ε₁ r (l i).1.1.2.1.1 (l i).1.1.2.2 = ⋃ d, lab ⟨g i, d⟩)
    (hτ : ContDiff ℝ ∞ τ) (hX : ∀ i, (X i).direction = m)
    (hXK : ∀ i t, (X i).frame (τ t) = fun q y => -(K i t).frame q y)
    (hXr : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (X i).form (τ t) = r • (K i t).field)
    {Q : Fin 2 → DataPath Y ℂ} {γ : ℝ → closedBall (0 : ℂ) 1} {ψ : ℝ → ℝ}
    (hQ : ∀ i, (Q i).direction = m)
    (hQK : ∀ i v, (Q i).frame (γ v) = fun q y => -(K i (ψ v)).frame q y) (hψ : ContDiff ℝ ∞ ψ)
    (hψ1 : ∀ v, ψ v ∈ Icc 0 1) {v₀ v₁ : unitInterval} (h0 : ψ v₀ = 0) (h1 : ψ v₁ = 1)
    (hC₀ : ∀ i, ‖((Q i).sliceChange (γ v₀) (γ v₁)).toContinuousLinearMap‖ ≤ C₀) {t t' u u' J C' f}
    (hS : (Q 0).AreSignsOver (Q 1) (closedBall 0 1) Z.green t t' u u' J C' f)
    (hJ : ∃ G G' : ExactField (-o), G.form = N.form ∧ G'.form = N.form ∧
      ((Q 0).frame (γ v₁) = fun k y => -G.frame k y) ∧
      ((Q 1).frame (γ v₁) = fun k y => -G'.frame k y) ∧
        N.IsExchange s Z G G' M (t (γ v₁)).term (t' (γ v₁)).term (J (γ v₁)) (C' (γ v₁)))
    -- the monopoles and their ends along the leg
    {z : Fin 2 → ℝ → MonopoleFloer.Field Y} {x : ∀ v : unitInterval, ((Q 0).datum (γ v)).Limit}
    {x' : ∀ v : unitInterval, ((Q 1).datum (γ v)).Limit}
    {a : ∀ v : unitInterval, MovedEnd (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β)
      (Completion (SmoothSection ((Q 0).datum (γ v)).pairs))}
    {a' : ∀ v : unitInterval, MovedEnd (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β)
      (Completion (SmoothSection ((Q 1).datum (γ v)).pairs))}
    {n n' : Fin 2 → Y → Fin 3 → ℝ}
    (hz : ∀ i, (X i).IsMonopolePath (fun v => τ (ψ v))
      (F.labelSet m ε₁ r (l i).1.1.2.1.1 (l i).1.1.2.2) (z i))
    (hz₀ : ∀ i, z i v₀ = reverseField (fun _ => (l i).curve.monopole r) 0)
    (hzU : ∀ i, ∀ v ∈ Icc (0 : ℝ) 1, ∃ U, IsNearbyOver (l i).1.1.1.isFrame
      (fun y => (l i).1.1.1.vector (m y) y) (n i) (n' i) (1 / 128) √r ((Λ i).start.A √r 0)
        ((Λ i).start.φ √r 0) (B' i) U (oppositeField (z i v)))
    (ha : ∀ v : unitInterval,
      N.IsOwnEnd m r (K 0 (ψ v)) (t (γ v)).term (oppositeField (z 0 v)) (x v) (a v))
    (ha' : ∀ v : unitInterval,
      N.IsOwnEnd m r (K 1 (ψ v)) (t' (γ v)).term (oppositeField (z 1 v)) (x' v) (a' v))
    (hn : ∀ v : unitInterval, (a v).β₁ = (l 0).term Z ∧
      (a v).n = ((Q 0).sliceChange (γ v₀) (γ v)).toContinuousLinearMap ∘L (a v₀).n ∧
      (a v).n' = ((Q 0).sliceChange (γ v₀) (γ v)).toContinuousLinearMap ∘L (a v₀).n')
    (hn' : ∀ v : unitInterval, (a' v).β₁ = (l 1).term Z ∧
      (a' v).n = ((Q 1).sliceChange (γ v₀) (γ v)).toContinuousLinearMap ∘L (a' v₀).n ∧
      (a' v).n' = ((Q 1).sliceChange (γ v₀) (γ v)).toContinuousLinearMap ∘L (a' v₀).n')
    (hp : (l 0).IsPath (Q 0) (γ v₀) Z r (t (γ v₀)).term (x v₀) (a v₀))
    (hp' : (l 1).IsPath (Q 1) (γ v₀) Z r (t' (γ v₀)).term (x' v₀) (a' v₀))
    (hc : DataPath.AreCarriedEnds Z.green t t' J C' (fun v => γ v) ((l 0).term Z) ((l 1).term Z) x
      x' (fun v => (a v).path (Z.M / Z.r)) fun v => (a' v).path (Z.M / Z.r)) :
    (v₀ = 0 → v₁ = 1 → N.HasLegEnds Ω n₀ s m r Z lab g X (fun v => τ (ψ v)) (Q 0) (Q 1)
      (fun v => γ v) t t' J C' (fun i => (l i).1.1) fun i => (e i).1.1) ∧
    (v₀ = 1 → v₁ = 0 → N.HasLegEnds Ω n₀ s m r Z lab g X (fun v => τ (ψ v)) (Q 0) (Q 1)
      (fun v => γ v) t t' J C' (fun i => (e i).1.1) fun i => (l i).1.1) := by
  have hrev (i : Fin 2) (v : ℝ) : reverseField (fun _ => oppositeField (z i v)) 0 = z i v :=
    Prod.ext (neg_neg _) rfl
  obtain ⟨i, hi⟩ := (hz 1).exists_forall_hasDegree_of_frame_eq (hτ.comp hψ) (Q := Q 1)
    (γ := fun v : unitInterval => (γ v : ℂ)) (fun v => (hXK 1 (ψ v)).trans (hQK 1 v).symm)
    ((hX 1).trans (hQ 1).symm)
  have hpp (v : unitInterval) := SliceDatum.arePartnerPaths_besideStrip (hS.isSymmetric (γ v))
    (t (γ v)).isInvertible_line (hS.isSymmetric' (γ v)) (t' (γ v)).isInvertible_line
    (hc.arePartnerPaths v)
  have hR₀ := AlignedField.StripLabel.IsPath.representEnds (b := Z.toStripBounds) hp hp'
    (hK 0).turns_eq (hK 1).turns_eq (hz₀ 1 ▸ hi v₀) (hpp v₀)
  have hK1 (i : Fin 2) : (K i (ψ v₁)).frame = (e i).1.1.1.frame ∧
      (K i (ψ v₁)).field = (e i).1.1.1.field := by
    rw [h1]
    exact ⟨(he i).2.2.2.1.symm, (he i).2.2.2.2.symm⟩
  have hturn (i : Fin 2) : (l i).turns = (e i).turns := by
    change ((l i).1.1.2.1, (l i).1.2) = ((e i).1.1.2.1, (e i).1.2)
    rw [(he i).2.1, (hK i).turns_eq, (he i).1]
  have hgauge (i : Fin 2) := exists_gaugeField_eq_oppositeField (hz i) v₁.2 (G := (e i).1.1.1)
    (hX i) ((hXK i (ψ v₁)).trans (by rw [(hK1 i).1]))
    ((hXr i _ (hψ1 v₁)).trans (by rw [(hK1 i).2])) (hxe i).1 ((he i).2.1 ▸ (hxe i).2)
  have hs0 := hp.isStaticEnd (hK 0).turns_eq (hl 0).form_eq
  have hs1 := hp'.isStaticEnd (hK 1).turns_eq (hl 1).form_eq
  have hU (i) : ∃ U, IsNearbyOver (l i).1.1.1.isFrame (fun y => (l i).1.1.1.vector (m y) y) (n i)
      (n' i) (1 / 128) √r ((Λ i).start.A √r 0) ((Λ i).start.φ √r 0) (B₀ i) U
        (oppositeField (z i v₁)) := by
    have hB : B₀ i ⊆ B' i := (hK i).subset_interior.trans interior_subset
    exact (hzU i v₁ v₁.2).imp fun U hU => ⟨hU.contMDiff, hU.isSlowlySmall,
      fun y hy => hU.form_eq y (hB hy), fun y hy => hU.spinor_eq y (hB hy)⟩
  choose U hU using hU
  have hf (i) : (Q i).frame (γ v₀) = fun k y => -(l i).1.1.1.frame k y := by
    rw [hQK, h0, (hK i).frame_eq]
  have h5 := hA 0 (hQ 0) (hf 0) (t (γ v₁)).isInvertible_line (hC₀ 0) hs0
    ((ha v₁).congr (hK1 0).1 (hK1 0).2) ((hn v₁).1.trans (hn v₀).1.symm) (hn v₁).2.1 (hn v₁).2.2
    (hgauge 0).1 (hU 0)
  have h6 := hA 1 (hQ 1) (hf 1) (t' (γ v₁)).isInvertible_line (hC₀ 1) hs1
    ((ha' v₁).congr (hK1 1).1 (hK1 1).2) ((hn' v₁).1.trans (hn' v₀).1.symm) (hn' v₁).2.1
    (hn' v₁).2.2 (hgauge 1).1 (hU 1)
  obtain ⟨G, G', hG, hG', hf, hf', hN⟩ := hJ
  have hR₁ := hE (Q 0) (Q 1) (γ v₁) (hQ 0) (hQ 1) _ _ M _ _ G G' (hS.isSymmetric (γ v₁))
    (hS.isSymmetric' (γ v₁)) (t (γ v₁)).isInvertible_line (t' (γ v₁)).isInvertible_line hG hG' hf
    hf' hM1 hM hN (l 0) (l 1) (hturn 0) (hturn 1) (he 0).2.2.1 (he 1).2.2.1 _ _ _ _ _ _ i h5
    (hn v₁).1 h6 (hn' v₁).1 (hgauge 0).2 (hgauge 1).2 ((hrev 1 v₁).symm ▸ hi v₁) (hpp v₁)
  have hx (v : unitInterval) := isLimitAt_congr (ha v).isLimitAt (hXr 0 _ (hψ1 v)).symm (hrev 0 v)
  have hx' (v : unitInterval) := isLimitAt_congr (ha' v).isLimitAt (hXr 1 _ (hψ1 v)).symm
    (hrev 1 v)
  constructor
  · rintro rfl rfl
    exact ⟨z, x, x', _, _, l 0, l 1, i, fun i => hg i ▸ hz i, hx, hx', hc, hR₀, hR₁⟩
  · rintro rfl rfl
    exact ⟨z, x, x', _, _, l 0, l 1, i, fun i => hg i ▸ hz i, hx, hx', hc, hR₁, hR₀⟩

end Field

section Fields

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] {o : Manifold.Orientation (𝓡 3) Y}
  {E : AnalyticDiagram o} {or : E.Orientations} {c : OpenPartialHomeomorph E.Surface ℂ} {T L : ℝ}
  {thin : ℕ → Set (E.Surface × ℝ)}
  {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} {w : ℝ}
  {A : ℕ → Set Y} {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}

/-- **The curves with which monopoles arrive** with resting legs at the static ends `e`, and the
numbers of these ends. -/
private theorem holdsWithScale_exists_arriveWith (hF : IsThinning F)
    (hD : IsPlugDiagram E.upper E.lower c T)
    (hwind : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2)
    (hA : IsAligning F w A P ν ε δ δ₀) (hw : 0 < w) {y : E.Generator}
    {y' : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ} (hy : ∀ j, P j (y' j) ∈ points y.1)
    (Ω : StripSigns E or P ν δ₀) {m : Y → Fin 3 → ℝ} (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m)
    (hm1 : ∀ y, m y ⬝ᵥ m y = 1) (n₀ : ℕ) (k : ℕ → ∀ {d : ℝ}, FineScale w d → ℕ) :
    HoldsWithScale F w A P ν ε δ fun {n _ _ _ _} σ _ N =>
      (∀ i, ∀ y ∈ (N.handle i).target, m y = ![-1, 0, 0]) →
      ∀ Z, N.IsStripSize σ Z → N.IsExchangeScale σ Z → Z.toStripBounds.IsAtLeast (k n σ) →
        Z.HasPartnerPaths.{0} vortexProfile Z.cutoff → Z.HasRestingBounds vortexProfile Z.cutoff →
        (∃ η, IsEdgeCutoff Z.p₁ Z.q η) →
      ∀ l e : Fin 2 → N.StripLabel Ω σ n₀ m,
        (∀ i, N.IsEndCurve Ω σ (k n σ) m (l i).1.1 (l i).curve ∧
          N.IsEndCurve Ω σ (k n σ) m (e i).1.1 (e i).curve ∧ (e i).1.1.2 = (l i).1.1.2 ∧
          (e i).1.2 = 0 ∧ (e i).1.1.1.frame = N.frame) →
      ∀ {Λ : ∀ i, N.PlugLine σ Z vortexProfile (l i).1.1.1.isFrame
        fun y => (l i).1.1.1.vector (m y) y}, (∀ i, (l i).IsLine (Λ i)) →
      ∀ {ε₁ : ℝ} {K : Fin 2 → ℝ → ExactField (-o)} {B₀ B' : Fin 2 → Set Y},
        (∀ i, (l i).IsRestingLeg ε₁ (K i) (B₀ i) (B' i) ∧ (e i).1.1.1.frame = (K i 1).frame ∧
          (e i).1.1.1.field = (K i 1).field) →
      ∀ C₀ : ℝ, (∀ i, (l i).term Z = (e i).term Z) ∧
        ∃ (X : Fin 2 → WideCurve Y (E.genus + 1 - 1)) (C δ₁ : ℝ), ∀ᶠ r in atTop,
          (∀ i, ArriveWith r C₀ C δ₁ (Λ i) (B₀ i) (e i) (X i)) ∧ HaveNumbers r C δ₁ Z e X := by
  refine ((holdsWithScale_representEnds hF hwind hA Ω hm1 n₀ k).and
    ((hA.holdsWithScale_isRaised hF hwind).and
      (hA.holdsWithScale_hasSameEnd_places hF hD hw Ω hm1 hy))).mono ?_
  intro n d H μ B σ η N h
  obtain ⟨hE, ⟨-, hB, -⟩, hsame⟩ := h
  intro hmN Z hZ hN hk hP hR hη l e hle Λ hΛ ε₁ K B₀ B' hK C₀
  have hB' : 1 / 10 < B := by linarith [σ.nine_le_room, σ.right_pos, hN.right_add_le]
  have h1 (i) := exists_arriveWith (hle i).1 (hle i).2.2.2.1 (hK i).1 (hK i).2.1 (hK i).2.2 hB' hB
    hm hm1 hN hk hη (hΛ i) (hsame hZ hk (hle i).1 (hle i).2.1 (hle i).2.2.1.symm) C₀
  choose hl X hX C hC using h1
  refine ⟨hl, (hE hmN Z hZ hN hk hP hR hη (e 0) (e 1) (hle 0).2.2.2.1 (hle 1).2.2.2.1
    (hle 0).2.2.2.2 (hle 1).2.2.2.2 (hle 0).2.1 (hle 1).2.1 (X 0) (X 1) (hX 0) (hX 1)
    (max (C 0) (C 1))).elim fun δ₁ hδ₁ => ⟨X, max (C 0) (C 1), δ₁, ?_⟩⟩
  have h1 (i) : C i ≤ max (C 0) (C 1) := by
    revert i
    exact Fin.forall_fin_two.2 ⟨le_max_left _ _, le_max_right _ _⟩
  refine ((eventually_all.2 fun i => hC i δ₁ hδ₁.1 _ (h1 i)).and hδ₁.2).mono fun r h => ⟨h.1, ?_⟩
  intro Q Q' v hQ hQ' β β' M J K' G G' h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  exact h.2 Q Q' v hQ hQ' β β' M J K' G G' h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 _ _ rfl rfl rfl rfl

/-- **The ends of two copies along resting legs.** The legs begin at the static ends `l` and end at
`e`, and the way `ψ` runs through them in any direction. -/
theorem holdsWithScale_hasLegEnds (hF : IsThinning F) (hD : IsPlugDiagram E.upper E.lower c T)
    (hwind : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2)
    (hA : IsAligning F w A P ν ε δ δ₀) (hw : 0 < w) {y : E.Generator}
    {y' : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ} (hy : ∀ j, P j (y' j) ∈ points y.1)
    (Ω : StripSigns E or P ν δ₀) {m : Y → Fin 3 → ℝ} (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m)
    (hm1 : ∀ y, m y ⬝ᵥ m y = 1) (n₀ : ℕ) (k : ℕ → ∀ {d : ℝ}, FineScale w d → ℕ) :
    HoldsWithScale F w A P ν ε δ fun {n _ _ _ _} σ _ N =>
      (∀ i, ∀ y ∈ (N.handle i).target, m y = ![-1, 0, 0]) →
      ∀ Z, N.IsStripSize σ Z → N.IsExchangeScale σ Z → Z.toStripBounds.IsAtLeast (k n σ) →
        Z.HasPartnerPaths.{0} vortexProfile Z.cutoff → Z.HasRestingBounds vortexProfile Z.cutoff →
        (∃ η, IsEdgeCutoff Z.p₁ Z.q η) →
      -- the static ends `l` where the legs begin, and `e` where they end
      ∀ l e : Fin 2 → N.StripLabel Ω σ n₀ m,
        (∀ i, N.IsEndCurve Ω σ (k n σ) m (l i).1.1 (l i).curve ∧
          N.IsEndCurve Ω σ (k n σ) m (e i).1.1 (e i).curve ∧ (e i).1.1.2 = (l i).1.1.2 ∧
          (e i).1.2 = 0 ∧ (e i).1.1.1.frame = N.frame) →
      -- the legs
      ∀ {ε₁ : ℝ}, (F n).IsFine ε₁ → ∀ {K : Fin 2 → ℝ → ExactField (-o)} {B₀ B' : Fin 2 → Set Y},
        (∀ i, (l i).IsRestingLeg ε₁ (K i) (B₀ i) (B' i) ∧ (e i).1.1.1.frame = (K i 1).frame ∧
          (e i).1.1.1.field = (K i 1).field) →
      ∀ {P₀ : Fin 2 → DataPath Y ℝ}, (∀ i, (P₀ i).direction = m ∧
        ∀ t, (P₀ i).form t = 0 ∧ (P₀ i).frame t = fun q y => -(K i t).frame q y) →
      ∀ {M}, (∀ i j, M i j ≠ 0 → i.isLeft = j.isLeft) → M * M.transpose = 1 → ∀ᶠ r in atTop,
      -- the data with the one-forms `r • K i t`, and the labels of the monopoles
      ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (X : Fin 2 → DataPath Y V) (τ : ℝ → V)
        {Λ : Type} {act : Λ → ℝ} (lab : GradedLabel act → Set (MonopoleFloer.Field Y))
        (g : Fin 2 → Λ), ContDiff ℝ ∞ τ → (∀ i, (X i).direction = m ∧
          (F n).labelSet m ε₁ r (l i).1.1.2.1.1 (l i).1.1.2.2 = ⋃ d, lab ⟨g i, d⟩ ∧
          (∀ t, (X i).frame (τ t) = fun q y => -(K i t).frame q y) ∧
          ∀ t ∈ Icc (0 : ℝ) 1, (X i).form (τ t) = r • (K i t).field) →
      -- the data with the references, over the way `ℓ`
      ∀ (Q : Fin 2 → DataPath Y ℂ) (γ : ℝ → ℂ) (ψ : ℝ → ℝ)
        (ℓ : unitInterval → closedBall (0 : ℂ) 1),
        (∀ i, (Q i).direction = m ∧ (∀ z, (Q i).form z = 0) ∧
          ∀ v, (Q i).frame (γ v) = fun q y => -(K i (ψ v)).frame q y) → ContDiff ℝ ∞ γ →
        ContDiff ℝ ∞ ψ → (∀ v, ψ v ∈ Icc 0 1) → (∀ v, γ v ∈ closedBall (0 : ℂ) 1) →
        (∀ v, (ℓ v : ℂ) = γ v) →
      ∀ (Z : StripSize (E.genus + 1 - 1)), N.IsStripSize σ Z → ∀ {t t' u u' J C f},
        (Q 0).AreSignsOver (Q 1) (closedBall 0 1) Z.green t t' u u' J C f →
        (∀ z : closedBall (0 : ℂ) 1, ∃ G G' : ExactField (-o), G.form = N.form ∧ G'.form = N.form ∧
          ((Q 0).frame z = fun k y => -G.frame k y) ∧ ((Q 1).frame z = fun k y => -G'.frame k y) ∧
            N.IsExchange σ Z G G' M (t z).term (t' z).term (J z) (C z)) →
        (ψ 0 = 0 → ψ 1 = 1 → N.HasLegEnds Ω n₀ σ m r Z lab g X (fun v => τ (ψ v)) (Q 0) (Q 1) ℓ t
          t' J C (fun i => (l i).1.1) fun i => (e i).1.1) ∧
        (ψ 0 = 1 → ψ 1 = 0 → N.HasLegEnds Ω n₀ σ m r Z lab g X (fun v => τ (ψ v)) (Q 0) (Q 1) ℓ t
          t' J C (fun i => (e i).1.1) fun i => (l i).1.1) := by
  refine ((hA.holdsWithScale_isRaised hF hwind).and
    ((holdsWithScale_exists_areStripSigns hA Ω n₀).and
      (holdsWithScale_exists_arriveWith hF hD hwind hA hw hy Ω hm hm1 n₀ k))).mono ?_
  intro n d H μ B σ η N h1
  obtain ⟨⟨hs, hB, hε, hμ, hAs⟩, hsig, hcur⟩ := h1
  intro hmN Z hZ hN hkZ hP hR hη l e hle ε₁ hε₁ K B₀ B' hK P₀ hP₀ M hM hM1
  have hB' : 1 / 10 < B := by linarith [σ.nine_le_room, σ.right_pos, hN.right_add_le]
  -- the lines
  have h1 (i) : ∃ Λ : N.PlugLine σ Z vortexProfile (l i).1.1.1.isFrame
      fun y => (l i).1.1.1.vector (m y) y, (l i).IsLine Λ := by
    obtain ⟨Λ, h1, h2, h3, h4, h5⟩ := (hle i).1.exists_line hZ hkZ
    exact ⟨Λ, h1, h2, h3, h4, h5⟩
  choose Λ hΛ using h1
  have hinv (i) :
      (greenOperator Z.green (.const ℝ ((l i).curve.curve.stripTerm Z 0))).IsInvertible := by
    obtain ⟨σ₁, hσ₁⟩ := hsig (m := m) hZ
    have h3 := hσ₁.isGreenLine.isInvertible (l i)
    have h4 : N.wholeTurn 0 = 1 := funext fun _ => congrFun middleTurn_zero _
    rwa [AlignedField.StripLabel.term, (hK i).1.turns_eq, h4, WideCurve.turned_one] at h3
  -- the changes of frame, the curves with which the monopoles arrive, and the legs
  choose C₀ hC₀ using fun i => (P₀ i).exists_norm_sliceChange_le
  have h2 := hcur hmN Z hZ hN hkZ hP hR hη l e hle hΛ hK (max (C₀ 0) (C₀ 1))
  have hterm := h2.1
  refine h2.2.elim fun X₁ h3 => h3.elim fun C h3 => h3.elim fun δ₁ h3 => ?_
  refine (AlignedField.StripLabel.exists_areCarriedEnds hm1 hmN hB' hB hε hμ.2 hs hAs hZ hN hkZ hη
    hR hM (fun i => (hle i).1) hΛ hinv hε₁ (fun i => (hK i).1) (fun i => (hP₀ i).1)
      (fun i t => ((hP₀ i).2 t).1) fun i t => ((hP₀ i).2 t).2).elim fun D h4 =>
        h4.elim fun τ₀ h4 => ?_
  filter_upwards [h4.2, h3, eventually_all.2 fun i => (hle i).2.1.isStationary,
    eventually_all.2 fun i => (hle i).2.1.eventually_mem_labelSet hε₁] with r hT hA₀ hstat hlab
  intro V _ _ X τ Λ' act lab g hτ hX Q γ ψ ℓ hQ hγ hψ hψ1 hγ1 hℓ Z' hZ' t t' u u' J C' f hS hJ
  obtain ⟨b, rfl⟩ := hZ.exists_eq hZ'
  obtain rfl : ℓ = fun v : unitInterval => ⟨γ v, hγ1 v⟩ := funext fun v => Subtype.ext (hℓ v)
  have hJ (z : closedBall (0 : ℂ) 1) : ∃ G G' : ExactField (-o), G.form = N.form ∧
      G'.form = N.form ∧ ((Q 0).frame z = fun k y => -G.frame k y) ∧
      ((Q 1).frame z = fun k y => -G'.frame k y) ∧
        N.IsExchange σ Z G G' M (t z).term (t' z).term (J z) (C' z) := by
    obtain ⟨G, G', h1, h2, h3, h4, h5⟩ := hJ z
    exact ⟨G, G', h1, h2, h3, h4, h5.of_bounds⟩
  refine hT.elim fun w₁ hT => hT.elim fun n₁ hT => ?_
  have key {v₀ v₁ : unitInterval} (h0 : ψ v₀ = 0) (h1 : ψ v₁ = 1) :
      (v₀ = 0 → v₁ = 1 → N.HasLegEnds Ω n₀ σ m r Z lab g X (fun v => τ (ψ v)) (Q 0) (Q 1)
        (fun v => ⟨γ v, hγ1 v⟩) t t' J C' (fun i => (l i).1.1) fun i => (e i).1.1) ∧
      (v₀ = 1 → v₁ = 0 → N.HasLegEnds Ω n₀ σ m r Z lab g X (fun v => τ (ψ v)) (Q 0) (Q 1)
        (fun v => ⟨γ v, hγ1 v⟩) t t' J C' (fun i => (e i).1.1) fun i => (l i).1.1) := by
    have hC (i) : ‖((Q i).sliceChange (γ v₀) (γ v₁)).toContinuousLinearMap‖ ≤
        max (C₀ 0) (C₀ 1) := by
      refine (hC₀ i (Q i) hγ hψ (fun v => ((hQ i).2.2 v).trans ((hP₀ i).2 _).2.symm)
        ((hQ i).1.trans (hP₀ i).1.symm) (fun v => ((hQ i).2.1 _).trans ((hP₀ i).2 _).1.symm)
        (.inl h0) (.inr h1)).trans ?_
      revert i
      exact Fin.forall_fin_two.2 ⟨le_max_left _ _, le_max_right _ _⟩
    have h2 := hT.2 X τ (fun i => (hX i).1) hτ (fun i => (hX i).2.2.1) (fun i => (hX i).2.2.2) Q
      (fun v => ⟨γ v, hγ1 v⟩) ψ v₀ (fun i => (hQ i).1) (fun i => (hQ i).2.1) hγ hψ hψ1 h0
      (fun i => (hQ i).2.2) hS hJ
    refine h2.elim fun z h2 => h2.elim fun x h2 => h2.elim fun x' h2 => h2.elim fun a h2 =>
      h2.elim fun a' h2 => ?_
    exact hasLegEnds_of_arriveWith (γ := fun v => ⟨γ v, hγ1 v⟩) (fun i => (hle i).1)
      (fun i => (hK i).1) (fun i => ⟨(hle i).2.2.2.1, (hle i).2.2.1, hterm i, (hK i).2⟩)
      (fun i => ⟨hstat i, hlab i⟩) hA₀.1 hA₀.2 hM hM1 (fun i => (hX i).2.1) hτ (fun i => (hX i).1)
      (fun i => (hX i).2.2.1) (fun i => (hX i).2.2.2) (fun i => (hQ i).1) (fun i => (hQ i).2.2) hψ
      hψ1 h0 h1 hC hS (hJ _) h2.1 h2.2.1 h2.2.2.1 h2.2.2.2.1 h2.2.2.2.2.1 h2.2.2.2.2.2.1
      h2.2.2.2.2.2.2.1 h2.2.2.2.2.2.2.2.1 h2.2.2.2.2.2.2.2.2.1 h2.2.2.2.2.2.2.2.2.2
  exact ⟨fun h0 h1 => hasLegEnds_of_bounds ((key (v₀ := 0) (v₁ := 1) h0 h1).1 rfl rfl),
    fun h0 h1 => hasLegEnds_of_bounds ((key (v₀ := 1) (v₁ := 0) h1 h0).2 rfl rfl)⟩

end Fields

end SeibergWitten.HeegaardPlug
