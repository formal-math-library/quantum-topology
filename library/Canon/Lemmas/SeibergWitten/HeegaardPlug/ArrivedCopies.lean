/-
The curves with which the ends of two copies arrive, in the turns about handles.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ArrivedEnds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ArrivedLegs
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ArrivedNumbers
import Canon.Lemmas.SeibergWitten.HeegaardPlug.BentNecks
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CarriedArrivals
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CarriedSameEnds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.HandleSizes
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LegStops
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RefootedStillCurves
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RefootedWalls
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RepresentedEnds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RestingLeg
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TurnWay
import Canon.Lemmas.SeibergWitten.VortexSurface.NearbyOver
import Canon.Lemmas.SeibergWitten.VortexSurface.RestingPartners
import Canon.Lemmas.SeibergWitten.VortexSurface.StripRestingBounds
import Canon.Lemmas.SeibergWitten.VortexSurface.UnturnedCurves

/-!
# The curves with which the ends of two copies arrive

The leg `2` of a turn about a handle rests near the curve of its static end. On the leg `3` the
fields are copies, and an isometry carries this curve to one of the static end at the stop `4`. So
the ends of both copies which arrive at these stops are near static curves, with numbers which do
not depend on the field strength, and they represent the static ends at the stop `4`.

## Main result

* `SeibergWitten.HeegaardPlug.IsAligning.holdsWithScale_exists_arrivedCopies`: **the curves** of
  both copies.
-/

open Filter FloerAnalysis FloerAnalysis.Orientation HeegaardFloer Manifold MeasureTheory
open MonopoleFloer FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot
open SeibergWitten.VortexSurface Set SymmetricProductSpace UniformSpace
open scoped ContDiff

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {E : AnalyticDiagram o} {or : E.Orientations}
  {c : OpenPartialHomeomorph E.Surface ℂ} {T L w : ℝ} {thin : ℕ → Set (E.Surface × ℝ)}
  {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} {A : ℕ → Set Y}
  {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}

/-- The curves of one copy. -/
private theorem IsAligning.holdsWithScale_exists_arrivedCopy (hA : IsAligning F w A P ν ε δ δ₀)
    (hF : IsThinning F) (hD : IsPlugDiagram E.upper E.lower c T)
    (hwind : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2) (hw : 0 < w)
    (Ω : StripSigns E or P ν δ₀) {y₀ : E.Generator}
    {x₀ : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ} (hy : ∀ j, P j (x₀ j) ∈ points y₀.1)
    {m : Y → Fin 3 → ℝ} (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1)
    (n₀ : ℕ) :
    HoldsWithScale F w A P ν ε δ fun {_ _ _ _ _} s _ N =>
      ∀ {Z : StripSize (E.genus + 1 - 1)}, N.IsExchangeScale s Z → ∀ {k : ℕ},
        Z.toStripBounds.IsAtLeast k → (∃ η, IsEdgeCutoff Z.p₁ Z.q η) →
      -- the static ends where the leg begins, and where it leads
      ∀ {l e : N.StripLabel Ω s n₀ m}, N.IsEndCurve Ω s k m l.1.1 l.curve →
        N.IsEndCurve Ω s k m e.1.1 e.curve → e.1.1.2 = l.1.1.2 → e.1.2 = 0 →
      ∀ {Λ : N.PlugLine s Z vortexProfile l.1.1.1.isFrame fun y => l.1.1.1.vector (m y) y},
        l.IsLine Λ →
      -- the leg rests, and `R` carries its end `G` to `G'`
      ∀ {ε₁ : ℝ} {K : ℝ → ExactField (-o)} {B₀ B : Set Y}, l.IsRestingLeg ε₁ K B₀ B →
      ∀ {G G' : ExactField (-o)}, K 1 = G → e.1.1.1 = G' →
      ∀ {j : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1)} {Φ Θ : ℝ → Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y}
        {R : FrameTurn Y}, N.IsFullTurn j Φ Θ → G'.IsCopy G (Φ 1) → R.map = Φ 1 →
        R.Carries G.isFrame (fun y => G.vector (m y) y) G'.isFrame (fun y => G'.vector (m y) y) →
        (∀ y ∈ N.exchangeRoom s, R.map y = y ∧ R.matrix y = 1 ∧ R.unit y = 1) →
      ∀ C₀ : ℝ, ∃ X₁ X₂ : WideCurve Y (E.genus + 1 - 1),
        X₂.HasSameEnd e.1.1.1.isFrame (fun y => e.1.1.1.vector (m y) y) Z e.curve.curve ∧
        l.term Z = e.term Z ∧
        ∃ C₁, ∀ C ≥ C₁, ∃ C₂, ∀ C' ≥ C₂, ∀ δ₁ > 0, ∀ᶠ r in atTop, ∀ (Q : DataPath Y ℂ) (v₀ v : ℂ)
          (β₀ : (Q.datum v₀).ZeroTerm) (β : (Q.datum v).ZeroTerm), Q.direction = m →
          ((Q.datum v).line (.const ℝ β)).IsInvertible →
          -- the end of the leg
          (∀ (y : MonopoleFloer.Field Y) (x₀ : (Q.datum v₀).Limit) (x : (Q.datum v).Limit)
            (a₀ a : MovedEnd (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β) _)
            (w₁ n₁ : Y → Fin 3 → ℝ) (U : Y → SpinorPair),
            ‖(Q.sliceChange v₀ v).toContinuousLinearMap‖ ≤ C₀ → l.IsPath Q v₀ Z r β₀ x₀ a₀ →
            N.IsOwnEnd m r G β y x a → a.β₁ = a₀.β₁ →
            a.n = (Q.sliceChange v₀ v).toContinuousLinearMap ∘L a₀.n →
            a.n' = (Q.sliceChange v₀ v).toContinuousLinearMap ∘L a₀.n' →
            IsStationary G.isFrame (fun y => G.vector (m y) y) (fun _ => (r • G.field, 0)) y →
            IsNearbyOver l.1.1.1.isFrame (fun y => l.1.1.1.vector (m y) y) w₁ n₁ (1 / 128) √r
              (Λ.start.A √r 0) (Λ.start.φ √r 0) B U y →
            N.IsArrivedEnd s m r C δ₁ G Z β X₁ y x a) ∧
          -- the copy of such an end
          ∀ (y y' : MonopoleFloer.Field Y) (x : (Q.datum v₀).Limit) (x' : (Q.datum v).Limit)
            (a a' : MovedEnd (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β) _)
            (I : Completion (SmoothSection (Q.datum v₀).pairs) ≃ₗᵢ[ℝ]
              Completion (SmoothSection (Q.datum v).pairs)),
            N.IsArrivedEnd s m r C δ₁ G Z β₀ X₁ y x a → N.IsOwnEnd m r G' β y' x' a' →
            a'.β₁ = a.β₁ → (∀ q, imQ (y'.1 q) = R.form (fun _ q => imQ (y.1 q)) 0 q ∧
              y'.2 q = R.spinor (fun _ => y.2) 0 q) →
            (∀ V, IsTestField univ V →
              I.toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 volume
                ((Q.datum v₀).oppositePath 1 (turnBack (fun _ => N.exchangeUnit G.field)
                  (N.exchangeUnit (N.inFrame G).field) 1 V)) =
              (Q.datum v).oppositePath 1 (turnBack (fun _ => N.exchangeUnit G'.field)
                (N.exchangeUnit (N.inFrame G').field) 1 (R.pair V))) →
            a'.n = I.toContinuousLinearEquiv.toContinuousLinearMap ∘L a.n →
            a'.n' = I.toContinuousLinearEquiv.toContinuousLinearMap ∘L a.n' →
            N.IsArrivedEnd s m r C' δ₁ G' Z β X₂ y' x' a' := by
  have hsize : HoldsWithScale F w A P ν ε δ fun {_ _ _ _ B} _ _ _ => 1 / 10 < B := by
    refine .of_isFlat ⟨0, 0, 1, one_pos, fun l d H a₀ a₁ b₁ _ _ _ _ _ => ?_⟩
    refine .of_forall fun n => .of_forall fun K => .of_forall fun α H' _ _ => ?_
    filter_upwards [eventually_gt_atTop (1 / 10 : ℝ)] with B hB
    exact .of_forall fun η => .of_forall fun μ N _ => hB
  refine (((hA.holdsWithScale_isRaised hF hwind).and hsize).and
    ((hA.holdsWithScale_isStillCurve_places hF hD hw Ω m hy).and
      (hA.holdsWithScale_hasSameEnd_carried hF hD hw Ω m hy))).mono ?_
  rintro n d H μ B s η N ⟨⟨⟨-, hH, -, -, -⟩, hB⟩, hstill, hsame⟩ Z hZ k hk hη l e hl he hle he0 Λ hΛ
    ε₁ K B₀ B' hK G G' rfl rfl j Φ Θ R hΦ hG hRΦ hR hRU C₀
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  -- the fields `K 1` and `e.1.1.1` have no other zeros than the plug, and are not opposite to it
  have h2 (y) :
      0 < 1 + N.exchangeUnit (N.inFrame (K 1)).field y ⬝ᵥ N.exchangeUnit (K 1).field y := by
    obtain ⟨c₀, hc₀, h2⟩ := hK.exists_le
    exact hc₀.trans_le (h2 1 h1 y)
  have hdir (D : ExactField (-o)) (y) : direction D.isFrame (fun y => D.vector (m y) y) y = m y :=
    direction_sum_smul D.isFrame ((Finset.sum_congr rfl fun j _ => sq _).trans (hm1 y))
  have h3 : (∀ y, e.1.1.1.field y = 0 → N.field y = 0) ∧ ∀ y,
      0 < 1 + N.exchangeUnit (N.inFrame e.1.1.1).field y ⬝ᵥ N.exchangeUnit e.1.1.1.field y := by
    obtain ⟨Λ', -, hΛf, -⟩ := he.exists_line hZ.isStripSize hk
    refine ⟨fun y hy => Λ'.surface.eq_zero (fun y => by rw [hdir, hm1]) (t := 0)
      (by rw [hΛf, hy]), ?_⟩
    obtain ⟨c, hc, h3⟩ := Λ'.exists_le_dotProduct
    rw [← hΛf, ← ExactField.eq_of_form_eq (F := N.inFrame Λ'.G₁) (G := N.inFrame e.1.1.1)
      Λ'.surface.frame_first rfl]
    exact fun y => hc.trans_le (h3 0 y)
  refine by_contradiction fun hgoal => ?_
  -- the end of the leg
  have hsub : interior B₀ ⊆ interior B' := interior_subset.trans hK.subset_interior
  obtain ⟨Ω₁, d₁, foot, R₁, π, w₁, h4, h5, h6, h7, h8, C₁, h9⟩ :=
    AlignedField.PlugLine.exists_isArrivedEnd hl hB hZ.right_add_le hH hZ.isStripSize hk hη hm hm1
      hΛ.isStill hΛ.curve_eq hΛ.isNearExplicit (fun y hy => hK.eq_zero h1 hy) h2
      ((hK.closure_zeros_subset hZ.isStripSize).trans hsub)
      (hK.closure_exchangeRoom_subset.trans hsub)
      (hK.eventually_eq.mono fun y hy => by rw [hK.frame_eq, hK.field_eq]; exact hy 1 h1) C₀
  -- the copy
  obtain ⟨θ, b, -, h10, d₀, hd₀, h11⟩ := AlignedField.exists_isArrivedEnd_carried (N := N) hR
    hZ.right_add_le hB hH (fun y hy => hK.eq_zero h1 hy) h3.1 h2 h3.2 hm hm1 h4 h5 h6
    hZ.isStripSize hη hRU
  obtain ⟨h12, h13, -, h14⟩ := h11 d₀ ⟨hd₀, le_rfl⟩
  obtain ⟨ξ, h, hstill⟩ := hstill hZ.isStripSize hk hl
  have hstill := hstill (V := Ω₁) (d' := d₁) (foot := foot) (R := R₁) (π := π) (w' := w₁) h7
  have hwalls := (hΛ.curve_eq ▸ Λ.isRayCurve).hasPlainWalls.refooted
    (hΛ.curve_eq ▸ hΛ.isStill.region_eq)
    (fun y => (hdir (K 1) y).trans (hdir l.1.1.1 y).symm) h8 Ω₁ d₁ foot R₁ w₁
  have hpot := hl.potential_eq
  rw [← hle] at hstill
  simp only [← hle] at hpot
  have h15 := hsame hZ.isStripSize hk he hΦ hG rfl rfl (by exact hRΦ) h10 d₀ hstill hwalls h6 hpot
    h12 h13
  have hw0 : N.wholeTurn 0 = 1 := funext fun _ => congrFun middleTurn_zero _
  choose C₂ h16 using h14
  refine hgoal ?_
  clear hgoal
  refine ⟨{ l.curve.curve with Ω := Ω₁, d := d₁, foot := foot, R := R₁, π := π, w := w₁ }, _, h15,
    ?_, C₁, fun C hC => ?_⟩
  · rw [AlignedField.StripLabel.term, AlignedField.StripLabel.term, he0, hK.turns_eq, hw0,
      WideCurve.turned_one, WideCurve.turned_one]
    exact h15.stripTerm_eq
  refine ⟨C₂ C, fun C' hC' δ₁ hδ₁ => ?_⟩
  filter_upwards [h9 δ₁ hδ₁, h16 C δ₁ hδ₁] with r h17 h18 Q v₀ v β₀ β hQ hβ
  refine ⟨fun y x₀ x a₀ a w₁ n₁ U h19 h20 h21 h22 h23 h24 h25 h26 => ?_,
    fun y y' x x' a a' I h19 h20 h21 h22 h23 h24 h25 => ?_⟩
  · exact (h17 (β₀ := β₀) hQ h20.1 hβ h19 (h20.isStaticEnd hK.turns_eq hl.form_eq) h21 h22 h23 h24
      h25 h26).mono hC le_rfl
  · exact (h18 Q v₀ v β₀ β y y' x x' a a' I hQ hβ h19 h20 h21 h22 h23 h24 h25).mono hC' le_rfl

/-- **The curves with which the ends of both copies arrive** at the stops `3` and `4` of two turns.
The leg `2` begins at the static ends `l` and rests, and `R` carries its end to the static ends `e`.
The ends which arrive there represent them. -/
theorem IsAligning.holdsWithScale_exists_arrivedCopies (hA : IsAligning F w A P ν ε δ δ₀)
    (hF : IsThinning F) (hD : IsPlugDiagram E.upper E.lower c T)
    (hwind : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2) (hw : 0 < w)
    (Ω : StripSigns E or P ν δ₀) {y₀ : E.Generator}
    {x₀ : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ} (hy : ∀ j, P j (x₀ j) ∈ points y₀.1)
    {m : Y → Fin 3 → ℝ} (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1)
    (n₀ : ℕ) (k : ℕ → ∀ {d : ℝ}, FineScale w d → ℕ) :
    HoldsWithScale F w A P ν ε δ fun {n _ _ _ _} s _ N =>
      (∀ i, ∀ y ∈ (N.handle i).target, m y = ![-1, 0, 0]) →
      ∀ {Z : StripSize (E.genus + 1 - 1)}, N.IsExchangeScale s Z →
        Z.toStripBounds.IsAtLeast (k n s) →
        StripSize.HasPartnerPaths.{0} Z vortexProfile Z.cutoff →
        Z.HasRestingBounds vortexProfile Z.cutoff → (∃ η, IsEdgeCutoff Z.p₁ Z.q η) →
      ∀ {j : Fin 2 → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1)}
        {y : Fin 2 → SymmetricProductSpace E.Surface (E.genus + 1 - 1)}
        {x : Fin 2 → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ} {ζ : ℝ}
        {G₀ : ExactField (-o)} {Z₀ Z₁ : Fin 2 → ExactField (-o)}
        {Θ : Fin 2 → Fin 3 → ℝ → Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y}
        {K K' : Fin 2 → ℝ × ℝ → ExactField (-o)},
        (∀ i, N.HasBentNecks (Z₁ i) ∧
          N.IsTurnWay (y i) (x i) (j i) ζ G₀ (Z₀ i) (Z₁ i) (Θ i) (K i) (K' i)) →
      -- the static ends at the stops `2` and `4`
      ∀ {l e : Fin 2 → N.StripLabel Ω s n₀ m},
        (∀ i, N.IsEndCurve Ω s (k n s) m (l i).1.1 (l i).curve ∧
          N.IsEndCurve Ω s (k n s) m (e i).1.1 (e i).curve ∧ (e i).1.1.2 = (l i).1.1.2 ∧
          (l i).1.1.2.1.1 = y i ∧ (l i).1.2 = 0 ∧ (e i).1.2 = 0 ∧ (l i).1.1.1 = K i (2, 0) ∧
          (e i).1.1.1 = K i (4, 0)) →
      ∀ {ε₁ : ℝ} {B₀ B' : Fin 2 → Set Y},
        (∀ i, (l i).IsRestingLeg ε₁ (fun t => K i (2 + t, 0)) (B₀ i) (B' i)) →
      ∀ {Λ : ∀ i, N.PlugLine s Z vortexProfile (l i).1.1.1.isFrame
        fun y => (l i).1.1.1.vector (m y) y}, (∀ i, (l i).IsLine (Λ i)) →
      -- the copies of the leg `3`
      ∀ {R : Fin 2 → FrameTurn Y}, (∀ i, (R i).map = Θ i 0 1 ∧
        (R i).Carries (K i (3, 0)).isFrame (fun q => (K i (3, 0)).vector (m q) q)
          (K i (4, 0)).isFrame (fun q => (K i (4, 0)).vector (m q) q) ∧
        ∀ y ∈ N.exchangeRoom s, (R i).map y = y ∧ (R i).matrix y = 1 ∧ (R i).unit y = 1) →
      ∀ C₀ : ℝ, ∃ (X₁ X₂ : Fin 2 → WideCurve Y (E.genus + 1 - 1)) (C C' δ₁ : ℝ),
        (∀ i, (l i).term Z = (e i).term Z) ∧ ∀ᶠ r in atTop,
        -- the stop `3`
        (∀ w₁ n₁ : Fin 2 → Y → Fin 3 → ℝ, ∀ i (Q : DataPath Y ℂ) (v₀ v : ℂ)
          (β₀ : (Q.datum v₀).ZeroTerm) (β : (Q.datum v).ZeroTerm) (y : MonopoleFloer.Field Y)
          (x₀ : (Q.datum v₀).Limit)
          (x : (Q.datum v).Limit) (a₀ a : MovedEnd (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β) _)
          (U : Y → SpinorPair), Q.direction = m → ((Q.datum v₀).line (.const ℝ β₀)).IsInvertible →
          ((Q.datum v).line (.const ℝ β)).IsInvertible →
          ‖(Q.sliceChange v₀ v).toContinuousLinearMap‖ ≤ C₀ → (l i).IsPath Q v₀ Z r β₀ x₀ a₀ →
          N.IsOwnEnd m r (K i (3, 0)) β y x a → a.β₁ = a₀.β₁ →
          a.n = (Q.sliceChange v₀ v).toContinuousLinearMap ∘L a₀.n →
          a.n' = (Q.sliceChange v₀ v).toContinuousLinearMap ∘L a₀.n' →
          IsStationary (K i (3, 0)).isFrame (fun y => (K i (3, 0)).vector (m y) y)
            (fun _ => (r • (K i (3, 0)).field, 0)) y →
          IsNearbyOver (l i).1.1.1.isFrame (fun y => (l i).1.1.1.vector (m y) y) (w₁ i) (n₁ i)
            (1 / 128) √r ((Λ i).start.A √r 0) ((Λ i).start.φ √r 0) (B' i) U y →
          N.IsArrivedEnd s m r C δ₁ (K i (3, 0)) Z β (X₁ i) y x a) ∧
        -- the stop `4`
        (∀ i (Q : DataPath Y ℂ) (v₀ v : ℂ) (β₀ : (Q.datum v₀).ZeroTerm)
          (β : (Q.datum v).ZeroTerm) (y y' : MonopoleFloer.Field Y) (x : (Q.datum v₀).Limit)
          (x' : (Q.datum v).Limit) (a a' : MovedEnd (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β) _)
          (I : Completion (SmoothSection (Q.datum v₀).pairs) ≃ₗᵢ[ℝ]
            Completion (SmoothSection (Q.datum v).pairs)), Q.direction = m →
          ((Q.datum v₀).line (.const ℝ β₀)).IsInvertible →
          ((Q.datum v).line (.const ℝ β)).IsInvertible →
          N.IsArrivedEnd s m r C δ₁ (K i (3, 0)) Z β₀ (X₁ i) y x a →
          N.IsOwnEnd m r (K i (4, 0)) β y' x' a' → a'.β₁ = a.β₁ →
          (∀ q, imQ (y'.1 q) = (R i).form (fun _ q => imQ (y.1 q)) 0 q ∧
            y'.2 q = (R i).spinor (fun _ => y.2) 0 q) →
          (∀ V, IsTestField univ V →
            I.toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 volume
              ((Q.datum v₀).oppositePath 1 (turnBack (fun _ => N.exchangeUnit (K i (3, 0)).field)
                (N.exchangeUnit (N.inFrame (K i (3, 0))).field) 1 V)) =
            (Q.datum v).oppositePath 1 (turnBack (fun _ => N.exchangeUnit (K i (4, 0)).field)
              (N.exchangeUnit (N.inFrame (K i (4, 0))).field) 1 ((R i).pair V))) →
          a'.n = I.toContinuousLinearEquiv.toContinuousLinearMap ∘L a.n →
          a'.n' = I.toContinuousLinearEquiv.toContinuousLinearMap ∘L a.n' →
          N.IsArrivedEnd s m r C' δ₁ (K i (4, 0)) Z β (X₂ i) y' x' a') ∧
        -- the numbers of ends which arrive at the stop `4`
        (∀ (Q Q' : DataPath Y ℂ) (v : ℂ), Q.direction = m → Q'.direction = m →
          ∀ (β : (Q.datum v).ZeroTerm) (β' : (Q'.datum v).ZeroTerm) (M J C₁)
            (G G' : ExactField (-o)), β.toLinearMap.IsSymmetric → β'.toLinearMap.IsSymmetric →
          ((Q.datum v).line (.const ℝ β)).IsInvertible →
          ((Q'.datum v).line (.const ℝ β')).IsInvertible → G.form = N.form → G'.form = N.form →
          (Q.frame v = fun k y => -G.frame k y) → (Q'.frame v = fun k y => -G'.frame k y) →
          M * M.transpose = 1 → (∀ i j, M i j ≠ 0 → i.isLeft = j.isLeft) →
          N.IsExchange s Z G G' M β β' J C₁ →
          ∀ D D' : ExactField (-o), D.frame = (e 0).1.1.1.frame → D.field = (e 0).1.1.1.field →
            D'.frame = (e 1).1.1.1.frame → D'.field = (e 1).1.1.1.field →
          ∀ k k' : N.StripLabel Ω s n₀ m, k.turns = (e 0).turns → k'.turns = (e 1).turns →
            k.term Z = (e 0).term Z → k'.term Z = (e 1).term Z →
          ∀ (y y' : MonopoleFloer.Field Y) (x x')
            (a a' : MovedEnd (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β) _) (i : ℤ),
            N.IsArrivedEnd s m r C' δ₁ D Z β (X₂ 0) y x a → a.β₁ = k.term Z →
            N.IsArrivedEnd s m r C' δ₁ D' Z β' (X₂ 1) y' x' a' → a'.β₁ = k'.term Z →
            (∃ g ∈ gaugeGroup Y, gaugeField (e 0).1.1.1.isFrame
              (fun y => (e 0).1.1.1.vector (m y) y) g ((e 0).curve.monopole r) = y) →
            (∃ g ∈ gaugeGroup Y, gaugeField (e 1).1.1.1.isFrame
              (fun y => (e 1).1.1.1.vector (m y) y) g ((e 1).curve.monopole r) = y') →
            (Q'.datum v).HasDegree (reverseField (fun _ => y') 0) i →
            ArePartnerPaths ((Q.datum v).besideStrip Z β) ((Q'.datum v).besideStrip Z β') J C₁
              (a.path (Z.M / Z.r)) (a'.path (Z.M / Z.r)) →
            N.RepresentEnds Ω n₀ s m r Z β β' J C₁ (e 0).1.1 (e 1).1.1 i k k' x x'
              (a.path (Z.M / Z.r)) (a'.path (Z.M / Z.r))) := by
  refine ((hA.holdsWithScale_exists_arrivedCopy hF hD hwind hw Ω hy hm hm1 n₀).and
    (holdsWithScale_representEnds hF hwind hA Ω hm1 n₀ k)).mono ?_
  rintro n d H μ B s η N ⟨hcopy, hE⟩ hmN Z hZ hkZ hP hP' hη j y x ζ G₀ Z₀ Z₁ Θ K K' hK l e hle ε₁
    B₀ B' hleg Λ hΛ R hR C₀
  have hcop (i) : (K i (4, 0)).IsCopy (K i (3, 0)) (Θ i 0 1) := by
    have h1 := (hK i).2.isCopyWay.isCopy 3 (by norm_num)
    norm_num at h1
    exact h1
  have h1 (i) := hcopy hZ hkZ hη (hle i).1 (hle i).2.1 (hle i).2.2.1 (hle i).2.2.2.2.2.1 (hΛ i)
    (hleg i) (G := K i (3, 0)) (by norm_num) (hle i).2.2.2.2.2.2.2 (hK i).2.isFullTurn
    (hcop i) (hR i).1 (hR i).2.1 (hR i).2.2 C₀
  choose X₁ X₂ hend hterm C₁ hC₁ using h1
  have hmax (C : Fin 2 → ℝ) (i) : C i ≤ max (C 0) (C 1) := by
    fin_cases i
    exacts [le_max_left _ _, le_max_right _ _]
  have h2 (i) := hC₁ i _ (hmax C₁ i)
  choose C₂ hC₂ using h2
  have h3 (i) : (e i).1.1.1.frame = N.frame := by
    rw [(hle i).2.2.2.2.2.2.2, (hK i).2.isCopyWay.frame_slide' 4 le_rfl, (hK i).1.frame_eq]
  refine by_contradiction fun hgoal => ?_
  have hE := hE hmN Z hZ.isStripSize hZ hkZ hP hP' hη (e 0) (e 1)
    (hle 0).2.2.2.2.2.1 (hle 1).2.2.2.2.2.1 (h3 0) (h3 1) (hle 0).2.1 (hle 1).2.1 (X₂ 0) (X₂ 1)
    (hend 0) (hend 1) (max (C₂ 0) (C₂ 1))
  obtain ⟨δ₁, hδ₁, hE⟩ := hE
  refine hgoal ?_
  clear hgoal
  refine ⟨X₁, X₂, max (C₁ 0) (C₁ 1), max (C₂ 0) (C₂ 1), δ₁, hterm, ?_⟩
  filter_upwards [eventually_all.2 fun i => hC₂ i _ (hmax C₂ i) δ₁ hδ₁, hE] with r h4 h5
  exact ⟨fun w₁ n₁ i Q v₀ v β₀ β y x₀ x a₀ a U hQ _ hβ =>
      (h4 i Q v₀ v β₀ β hQ hβ).1 y x₀ x a₀ a (w₁ i) (n₁ i) U,
    fun i Q v₀ v β₀ β y y' x x' a a' I hQ _ hβ =>
      (h4 i Q v₀ v β₀ β hQ hβ).2 y y' x x' a a' I, h5⟩

end SeibergWitten.HeegaardPlug
