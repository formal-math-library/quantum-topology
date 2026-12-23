/-
The official signs of lines in a plug, from their curves.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FiniteLabels
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LabelledBounds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.OppositeData
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SecondStopRatios
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StopRatios
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StripCutoffs
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TrivialExchange
import Canon.Lemmas.SeibergWitten.VortexSurface.SharedLines

/-!
# The official signs of lines near curves

A line in a plug follows a curve, and its ends have labels. We couple the equations of the line
with the strip of the curve, and we compare the line with another copy of the plug, which is at
rest. So the line has the official sign of the curve on the strip, times the signs of the two ends
beside the static copy.

## Main results

* `SeibergWitten.HeegaardPlug.holdsWithScale_hasClockSign_stop`: **the official sign of a line**,
  beside a static end of another copy.
* `SeibergWitten.HeegaardPlug.holdsWithScale_hasClockSign_common`: the official sign of a line,
  from the common signs of the ends of a plug.
-/

open ContinuousLinearMap (adjoint)
open Filter FloerAnalysis HeegaardFloer Manifold MeasureTheory Metric MonopoleFloer Set Topology
open FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot SeibergWitten.VortexLine
open SeibergWitten.VortexSurface UniformSpace
open scoped BoundedContinuousFunction ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.HeegaardPlug

/-- The profile of a vortex has width one half. -/
private theorem isProfile_vortexProfile : IsProfile (1 / 2) vortexProfile :=
  (VortexLine.exists_isProfile (κ := 1 / 2) (by norm_num)).choose_spec

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {E : AnalyticDiagram o} {or : E.Orientations}
  {c : OpenPartialHomeomorph E.Surface ℂ} {T L : ℝ} {thin : ℕ → Set (E.Surface × ℝ)}
  {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} {w : ℝ} {A : ℕ → Set Y}
  {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}
  (hA : IsAligning F w A P ν ε δ δ₀) (hF : IsThinning F)
  (hwind : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2) (hw : 0 < w)
  (Ω : StripSigns E or P ν δ₀) {m : Y → Fin 3 → ℝ} (hm1 : ∀ y, m y ⬝ᵥ m y = 1)

include hA hF hwind hw hm1

/-- **The official sign of a line beside a static end** of another copy. It is the sign `ς` of both
ends beside the static end `l₀`, times the sign on the strip. Either copy can be named first. -/
theorem holdsWithScale_hasClockSign_stop (n₀ : ℕ)
    (b : ℕ → ∀ {d : ℝ}, FineScale w d → StripBounds)
    (hb : ∀ (n : ℕ) {d : ℝ} (sc : FineScale w d) (K : ℝ), b n { sc with bound := K } = b n sc)
    (m' k' : ℕ) :
    HoldsWithScale F w A P ν ε δ fun {n _ H _ B} sc _ N => ∀ {Z}, N.IsStripSize sc Z →
      Z.toStripBounds = b n sc → ∀ {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
        {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
        {u : (y : Y) → TangentSpace (𝓡 3) y},
      Z.HoldsForCuts fun ξ χ C => ξ = Z.cutoff → ∀ {C₀ : Matrix _ _ ℝ} {v : ℝ → Y → Fin 3 → ℝ}
        {θ : ℝ → Y → ℝ} {G : Fin m' → ℝ → ℝ → Y → SpinorPair} {w' : Fin k' → ℝ → ℝ}
        {η' : Fin k' → Y → Fin 3 → ℝ} {A' φ : ℝ → ℝ → Y → ℍ[ℝ]}
        {z : ℝ → ℝ → MonopoleFloer.Field Y} {l l' l₀ : N.StripLabel Ω sc n₀ m}
        {X₀ X₁ X : WideCurve Y (E.genus + 1 - 1)} {K K' : ExactField (-o)} {Q : Partner Y _}
        {p q : ℕ}
        {S₁ : SquarePaths (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β) × (Fin p → ℝ) →L[ℝ]
          SquarePaths (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β) × (Fin q → ℝ)}, X.Z = C →
        (∀ y, u y = l.1.1.1.vector (m y) y) →
        N.IsLabelledCurve Ω sc Z he u v θ G (fun j => clockField he (w' j) (η' j)) A' φ z l l' X₀ X₁
          X → N.IsEndPartner Ω sc Z C₀ K K' A' φ l₀ Q → K.form = N.form → K'.form = N.form →
        K.frame = e → K'.frame = Q.frame → X.HasPartner he u v Z vortexProfile θ G A' φ Q →
        C₀ ∈ Matrix.orthogonalGroup _ ℝ → (∀ i j, C₀ i j ≠ 0 → i.isLeft = j.isLeft ∧
          IsFrameIdentification e Q.frame (N.exchange i j (H.radius 0)) ∧
            ∀ p ∈ ball 0 B, m (N.handle j p) = m (N.handle i p)) →
        Q.AreLinear he u v Z vortexProfile G →
        (∃ ε₁ > 0, ∀ᶠ r in atTop, ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
          (P : DataPath Y V) (a : V), WideCurve.HasStripSign (D := P.datum a) he u v Z vortexProfile
            Z.cutoff χ ε₁ r m' (fun j => (clockField he (w' j) (η' j) : ℝ → Y → SpinorPair)) (A' r)
              (φ r) Q S₁ X) →
      ∀ᶠ r in atTop, ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {Q₁ Q₂ : DataPath Y V}
          {a : V}, Q₁.direction = m → Q₂.direction = m → (Q₁.frame a = fun k y => -e k y) →
          (Q₂.frame a = fun k y => -Q.frame k y) →
        let D := Q₁.datum a
        ∀ {ρ ρ'} {ς : ℤˣ}, D.IsLimitLine ρ →
          ((∃ S, N.AreStopSigns Ω n₀ sc r Q₁ Q₂ a ρ ρ' C₀ S ∧ ς = S l.1 l₀.1.1 * S l'.1 l₀.1.1) ∨
            (l.1.2 = 0 ∧ l'.1.2 = 0 ∧ (greenOperator Z.green (X.stripTerm Z)).IsInvertible) ∧
              ∃ S, N.AreStopSigns Ω n₀ sc r Q₂ Q₁ a ρ' ρ C₀ᵀ S ∧
                ς = S (l₀.1.1, 0) l.1.1 * S (l₀.1.1, 0) l'.1.1) →
        ∀ {W : ℝ → Y → Fin 3 → ℝ} {T' : ℝ} {left right : MonopoleFloer.Field Y} {γ : Y → ℂ},
          γ ∈ gaugeGroup Y →
          let path t := gaugeField D.isLocalFrameOn D.field γ (reverseField (z r) t)
          D.IsRigidLine W T' (fun j t => w' j (-t)) η' left right path →
        ∀ {s₀ t₀ : D.Limit}, D.IsLimitAt (W (-T')) left s₀ → D.IsLimitAt (W T') right t₀ →
          D.HasClockSign ρ (fun j t => w' j (-t)) η' s₀ t₀ path
            (frameSign (Pi.basisFun ℝ (Fin k')) * (-1) ^ k' *
              (N.stripSigns Ω sc n₀ m Z l l' S₁ * ς)) := by
  borelize Y
  refine (((holdsWithScale_isRatioBeside_stop hA hF hwind hw Ω hm1 n₀ b hb m' k').and
    (holdsWithScale_isRatioBeside_stop_snd hA hF hwind hw Ω hm1 n₀ b hb m' k')).and
      ((holdsWithScale_hasMildChange hA Ω n₀ hm1).and (holdsWithScale_of_holdsForStrips hA
        (fun B => exists_hasSharedSigns m' B isProfile_vortexProfile) b hb))).mono ?_
  rintro n d H μ B sc η N ⟨⟨h0, h0'⟩, hmild, hL⟩ Z hZ hZb e he u Z₁ hfin hre ξ hξ
  refine (hL Z hZb hZ Z₁ hfin hre ξ hξ).imp fun δ₁ => .imp_right fun hL χ hχ =>
    (hL χ hχ).imp fun t => .imp_right fun hL C hC => ?_
  rintro rfl C₀ v θ G w' η' A' φ z l l' l₀ X₀ X₁ X K K' Q p q S₁ hXC hu hX hQ hK hK' he' heQ hpart
    hC₀ hC₁ hG hS₁
  have h0 := h0 hZ hZb (χ := χ) hu hX hQ hK hK' he' heQ hpart hC₀ hC₁
  have h0' := h0' hZ hZb (χ := χ) hu hX hQ hK hK' he' heQ hpart hC₀ hC₁
  have hm := hmild hZ hu hX hQ
  have hconv (i s) : Convex ℝ (Q.first.handle i s).source := by
    rw [hQ.first_eq]
    show Convex ℝ (N.core (sc.right + sc.room) (edgeHandle i s)).source
    rw [AlignedField.core, OpenPartialHomeomorph.restrOpen_source, (N.isScaled _).source_eq]
    exact (convex_ball _ _).inter (convex_ball _ _)
  refine (hL C hC hXC hX.hasLine hpart hX.isEnd_start hX.isEnd_end hconv
    (fun y => (hX.tendsto_direction y).1) (fun y => (hX.tendsto_direction y).2) hm.1 hm.2.1 hm.2.2.1
      hm.2.2.2 hG hS₁).elim fun τ hτ => hτ.2.elim fun K₀ hL => hL.elim fun ε₁ hL => ?_
  replace hτ := hτ.1
  filter_upwards [h0 K₀, eventually_imp_distrib_left.2 fun h : _ ∧ _ ∧ _ => h0' h.1 h.2.1 h.2.2 K₀,
    Real.tendsto_sqrt_atTop.eventually hL.2, hX.tendsToField, eventually_ge_atTop 0] with r h0 h0'
      hL hgauge hr
  intro V _ _ Q₁ Q₂ a hQ₁ hQ₂ hfr hfr' D ρ ρ' ς hρ hς W T' left right γ hγ path hpath s₀ t₀ hs₀ ht₀
  have hends : D.AreEndSigns D.massTerm ρ Z.green (AlignedField.StripLabel.term Z)
      (N.stripSigns Ω sc n₀ m Z) (N.endSigns Ω sc n₀ m Z D ρ) :=
    hς.elim (fun ⟨S, h, _⟩ => by subst hQ₁; exact (h Z hZ).2.1) fun ⟨_, S, h, _⟩ => by
      subst hQ₂; exact (h Z hZ).2.2.1
  subst hQ₁
  have hopp : AreOpposite e D.frame u D.field 0 0 := by
    refine ⟨hfr, funext fun (y : Y) => ?_, fun _ => Prod.ext (neg_neg 0).symm neg_zero.symm⟩
    show ∑ j, Q₁.direction y j • Q₁.frame a j y = -u y
    rw [hu, ExactField.vector, hX.frame_eq.1]
    simp only [hfr, smul_neg, Finset.sum_neg_distrib]
  -- the limits are those of the static ends
  have hlim := exists_eq_smul_of_isRigidLine rfl hopp hgauge hγ hpath hs₀ ht₀
  simp only [Real.sq_sqrt hr] at hL
  refine (hL Q₁ a rfl hopp hρ hends hγ hpath hs₀ ht₀).elim fun k h₁ => h₁.elim fun s₁ h₁ =>
    h₁.elim fun t₁ h₁ => h₁.elim fun b₁ h₁ => h₁.elim fun W₁ h₁ => h₁.elim fun N₁ h₁ =>
      h₁.elim fun N₂ h₁ => ?_
  have hR := ((Q₂.datum a).isGreen_green (Q₂.isInvertible_massTerm a)).opposite
  obtain ⟨S, hS, rfl⟩ | ⟨h, S, hS, rfl⟩ := hς
  · have h2 := h0 (v₁ := a) rfl hQ₂ hfr hfr' hρ hS h₁.1
      (fun y hy => h₁.2.1 y (subset_tsupport _ hy)) hτ h₁.2.2.1 h₁.2.2.2.1 (fun _ h => hlim.1 h)
        (fun _ h => hlim.2 h) h₁.2.2.2.2.1
    exact h2.2.2.elim fun s₂ h3 => h3.elim fun B' h3 => h3.elim fun J h3 => h3.elim fun C' h3 =>
      (h₁.2.2.2.2.2 h3.1 hR).2 h2.1 h2.2.1 (h3.2 (h₁.2.2.2.2.2 h3.1 hR).1)
  · have h2 := h0' h (v₁ := a) rfl hQ₂ hfr hfr' hρ hS h₁.1
      (fun y hy => h₁.2.1 y (subset_tsupport _ hy)) hτ h₁.2.2.1 h₁.2.2.2.1 (fun _ h => hlim.1 h)
        (fun _ h => hlim.2 h) h₁.2.2.2.2.1
    exact h2.2.2.elim fun s₂ h3 => h3.elim fun B' h3 => h3.elim fun J h3 => h3.elim fun C' h3 =>
      (h₁.2.2.2.2.2 h3.1 hR).2 h2.1 h2.2.1 (h3.2 (h₁.2.2.2.2.2 h3.1 hR).1)

/-- **The official sign of a line**, from its sign on the strip and the common signs of its ends. -/
theorem holdsWithScale_hasClockSign_common {s : Manifold.VectorFieldClass (𝓡 3) Y}
    {x' : E.spinGenerators s → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ} (n₀ : ℕ)
    (b : ℕ → ∀ {d : ℝ}, FineScale w d → StripBounds)
    (hb : ∀ (n : ℕ) {d : ℝ} (sc : FineScale w d) (K : ℝ), b n { sc with bound := K } = b n sc)
    (m' k' : ℕ) :
    HoldsWithScale F w A P ν ε δ fun {n _ _ _ _} sc η N => ∀ G G₀ Q, N.IsStar η x' G G₀ Q →
      Q.direction = m → ∀ {v : (y : Y) → TangentSpace (𝓡 3) y}, (∀ y, v y = N.vector (m y) y) →
      ∀ {Z : StripSize (E.genus + 1 - 1)}, N.IsStripSize sc Z → Z.toStripBounds = b n sc →
        N.HasEnds Ω sc η n₀ Q Z →
      Z.HoldsForCuts fun ξ χ C => ξ = Z.cutoff → ∀ {θ : ℝ → Y → ℝ}
        {G : Fin m' → ℝ → ℝ → Y → SpinorPair} {w' : Fin k' → ℝ → ℝ} {η' : Fin k' → Y → Fin 3 → ℝ}
        {A' φ : ℝ → ℝ → Y → ℍ[ℝ]} {z : ℝ → ℝ → MonopoleFloer.Field Y}
        {l l' : N.StripLabel Ω sc n₀ m} {x y : E.Generator} {u u' : EndLabel (E.genus + 1 - 1)}
        {k₁ k₂ : ℤ} {X₀ X₁ X : WideCurve Y (E.genus + 1 - 1)} {v₁ : ℝ → Y → Fin 3 → ℝ} {p q : ℕ}
        {S₁ : SquarePaths (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β) × (Fin p → ℝ) →L[ℝ]
          SquarePaths (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β) × (Fin q → ℝ)}, X.Z = C →
        l.1 = (N.liftEnd η x u, k₁) → l'.1 = (N.liftEnd η y u', k₂) → IsEndLabel P n₀ x u →
        IsEndLabel P n₀ y u' →
        N.IsLabelledCurve Ω sc Z N.isFrame v v₁ θ G (fun j => clockField N.isFrame (w' j) (η' j))
          A' φ z l l' X₀ X₁ X →
        (∀ l₀ : N.StripLabel Ω sc n₀ m, l₀.1.2 = 0 → l₀.IsOver Z → l₀.1.1.1.frame = N.frame →
          ∃ Q₀, N.IsEndPartner Ω sc Z 1 N.toExactField N.toExactField A' φ l₀ Q₀ ∧
            X.HasPartner N.isFrame v v₁ Z vortexProfile θ G A' φ Q₀ ∧
            Q₀.AreLinear N.isFrame v v₁ Z vortexProfile G ∧
          ∃ ε₁ > 0, ∀ᶠ r in atTop, ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
            (P : DataPath Y V) (a : V), WideCurve.HasStripSign (D := P.datum a) N.isFrame v v₁ Z
              vortexProfile Z.cutoff χ ε₁ r m'
                (fun j => (clockField N.isFrame (w' j) (η' j) : ℝ → Y → SpinorPair)) (A' r) (φ r)
                  Q₀ S₁ X) →
      ∀ᶠ r in atTop, let B := Q.opposite.datum r
        ∀ ρ, B.IsLimitLine ρ → ∀ σ₀ e, N.IsCommonSign Ω n₀ sc η Q r ρ σ₀ e →
        ∀ γ ∈ gaugeGroup Y, ∀ {W : ℝ → Y → Fin 3 → ℝ} {S : ℝ} {left right : MonopoleFloer.Field Y},
          let path t := gaugeField B.isLocalFrameOn B.field γ (reverseField (z r) t)
          B.IsRigidLine W S (fun j t => w' j (-t)) η' left right path →
          ∀ s t, B.IsLimitAt (W (-S)) left s → B.IsLimitAt (W S) right t →
            B.HasClockSign ρ (fun j t => w' j (-t)) η' s t path
              (frameSign (Pi.basisFun ℝ (Fin k')) * (-1) ^ k' * (N.stripSigns Ω sc n₀ m Z l l' S₁ *
                (Ω.endSign σ₀ (x, k₁) * Ω.endSign σ₀ (y, k₂) * e u' * e u))) := by
  refine ((holdsWithScale_hasClockSign_stop hA hF hwind hw Ω hm1 n₀ b hb m' k').and
    (holdsWithScale_isFrameIdentification_one m)).mono ?_
  intro n d H μ B sc η N ⟨h0, hone⟩ G G₀ Q hN hQ v hvN Z hZ hZb hends Z₁ hfin hre ξ hξ
  refine (h0 hZ hZb (he := N.isFrame) (u := v) Z₁ hfin hre ξ hξ).imp fun δ₁ =>
    .imp_right fun h0 χ hχ => (h0 χ hχ).imp fun t => .imp_right fun h0 C hC => ?_
  rintro rfl θ G w' η' A' φ z l l' x y u u' k₁ k₂ X₀ X₁ X v₁ p q S₁ hXC hl hl' hu hu' hX hpart
  subst hQ
  -- the other end
  let 𝓠 := {q : E.Generator × EndLabel (E.genus + 1 - 1) // IsEndLabel P n₀ q.1 q.2 ∧
    (q.2.2 : ℝ) < T ∧ (∃ s', q.1 ∈ E.spinGenerators s' ∧
      (Q.opposite.datum 0).IsOver o s' (.refl (𝓡 3) Y ∞)) ∧
      N.HasEndCurve Ω sc Q.direction (N.liftEnd η q.1 q.2)}
  have : Finite 𝓠 := ((finite_setOf_isEndLabel hA hw n₀).subset fun q hq => hq.1).to_subtype
  let l₀ (q : 𝓠) : N.StripLabel Ω sc n₀ Q.direction :=
    ⟨(N.liftEnd η q.1.1 q.1.2, 0), by simp, q.2.2.2.2⟩
  have h1 (q : 𝓠) : (l₀ q).1.1.1.frame = N.frame ∧ (l₀ q).IsOver Z := by
    obtain ⟨s', hs', hs₁⟩ := q.2.2.2.1
    exact hends s' _ _ hs' hs₁ q.2.1 q.2.2.1
  choose Q₀ hQ₀ hp hG hstrip using fun q => hpart (l₀ q) rfl (h1 q).2 (h1 q).1
  have hfr (q : 𝓠) : (Q₀ q).frame = N.frame := (hQ₀ q).frame_eq.trans (h1 q).1
  have hv' (y : Y) : v y = l.1.1.1.vector (Q.direction y) y := by
    rw [hvN, ExactField.vector, ExactField.vector, hX.frame_eq.1]
  have h2 (q : 𝓠) := h0 C hC rfl (C₀ := 1) hXC hv' hX (hQ₀ q) rfl rfl rfl (hfr q).symm (hp q)
    (one_mem _) (by simpa only [hfr] using hone) (hG q) (hstrip q)
  filter_upwards [eventually_all.2 h2] with r h2
  rintro D ρ hρ σ₀ e ⟨e', y₀, v₀, hv₀, hT, hs', hc, ⟨S, hS, hSe⟩, he⟩ γ hγ W S' left right path
    hpath s₁ t₁ hs₁ ht₁
  let q : 𝓠 := ⟨(y₀, v₀), hv₀, hT, hs', hc⟩
  have hfr' : Q.opposite.frame r = fun k y => -N.frame k y := by
    funext k y
    show -Q.frame r k y = _
    rw [hN.isFieldPath.frame_eq, hN.frame_eq]
  have h3 := h2 q (Q₁ := Q.opposite) (Q₂ := Q.opposite) (a := r) rfl rfl hfr' (by rw [hfr', hfr]) hρ
    (.inl ⟨S, hS, rfl⟩) hγ hpath hs₁ ht₁
  convert h3 using 3
  have h4 : S l.1 (l₀ q).1.1 = Ω.endSign σ₀ (x, k₁) * e u :=
    (congrArg (S · _) hl).trans ((hSe _ _ _ _ _ hu hv₀).trans (congrArg _ (he u).symm))
  have h5 : S l'.1 (l₀ q).1.1 = Ω.endSign σ₀ (y, k₂) * e u' :=
    (congrArg (S · _) hl').trans ((hSe _ _ _ _ _ hu' hv₀).trans (congrArg _ (he u').symm))
  rw [h4, h5]
  push_cast
  ring

end SeibergWitten.HeegaardPlug
