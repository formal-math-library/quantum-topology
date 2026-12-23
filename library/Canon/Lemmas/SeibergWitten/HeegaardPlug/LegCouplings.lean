/-
The couplings of a static end along a resting leg.
-/
import Canon.Lemmas.MonopoleFloer.Levels.TurnedMonopoles
import Canon.Lemmas.MonopoleFloer.Lines.CarriedPartners
import Canon.Lemmas.MonopoleFloer.Lines.SquareEntries
import Canon.Lemmas.SeibergWitten.HeegaardPlug.AlmostLinearLegs
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ChangedEnds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExchangeScale
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TurnedParts

/-!
# The couplings of a static end along a resting leg

On a resting leg nothing moves near the line of a static end. So the couplings of this end with the
strip also belong to the monopoles on the leg. Near the line these monopoles agree with pairs near
the explicit pair of the line, and elsewhere their equations have a large mass.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.StripLabel.IsRestingLeg.exists_isCarriedCoupling`
-/

open Filter FloerAnalysis HeegaardFloer Manifold MeasureTheory MonopoleFloer Set
open FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.VortexSurface SymmetricProductSpace UniformSpace
open scoped BoundedContinuousFunction ContDiff Matrix Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {E : AnalyticDiagram o} {or : E.Orientations}
  {c : OpenPartialHomeomorph E.Surface ℂ} {thin : Set (E.Surface × ℝ)} {T L w d : ℝ}
  {F : PlugField (-o) E.inclusion E.upper E.lower c thin T L} {A : Set Y} {H : Handle w d}
  {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ δ₀ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {Ω : StripSigns E or P ν δ₀} {n₀ : ℕ} {s : FineScale w d}
  {m : Y → Fin 3 → ℝ} {l : N.StripLabel Ω s n₀ m} {ε₁ : ℝ} {K : ℝ → ExactField (-o)}
  {B₀ B₁ : Set Y}

/-- **The couplings of the static end `l` along a resting leg**, if the monopoles `z` with the
limits `x` are given. Near the line of the end the part at `z v` is that of the pair `ξ v`, which is
near the explicit pair `(a, φ)`. -/
theorem AlignedField.StripLabel.IsRestingLeg.exists_isCarriedCoupling
    (hK : l.IsRestingLeg ε₁ K B₀ B₁) (hm1 : ∀ y, m y ⬝ᵥ m y = 1) (hH : H.core < B)
    {Z : StripSize (E.genus + 1 - 1)} (hN : N.IsExchangeScale s Z)
    (hη : ∃ η, IsEdgeCutoff Z.p₁ Z.q η) {k : ℕ} (hk : Z.toStripBounds.IsAtLeast k)
    (hl : N.IsEndCurve Ω s k m l.1.1 l.curve) {P₀ : DataPath Y ℝ} (hP₀ : P₀.direction = m)
    (hP₀f : ∀ t, P₀.form t = 0) (hP₀K : ∀ t, P₀.frame t = fun k y => -(K t).frame k y)
    {O : Set Y} (hO : IsOpen O) (hO₁ : closure O ⊆ interior B₁) {ϕ θ : C(Y, ℝ)}
    (hϕ : DataPath.AreCutoffs B₀ O ϕ θ) {I : ℝ → C(Y, SpinorPair →L[ℝ] SpinorPair)} {τ : ℝ}
    (hτ : τ ^ 2 = 1) (hI : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∉ B₀, ∀ p,
      I t y p = τ • VortexSurface.turnPair (N.exchangeUnit (N.inFrame (K t)).field y) (m y) p)
    (hIO : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ O, I t y = I 0 y) {c C : ℝ} (hc : 0 < c) :
    let he := l.1.1.1.isFrame
    let u (y : Y) : TangentSpace (𝓡 3) y := l.1.1.1.vector (m y) y
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ᶠ r in atTop, ∀ {w n : Y → Fin 3 → ℝ} {a φ : Y → ℍ[ℝ]},
      Continuous w → Continuous n →
      (∃ V₀, IsNearbyOver he u w n (1 / 128) √r a φ univ V₀ (l.curve.monopole r)) →
      -- the data with the references
      ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {Q : DataPath Y V} {S : Set V}
        {γ : ℝ → S} {ψ : ℝ → ℝ} {v₀ : unitInterval}, Q.direction = m → (∀ z, Q.form z = 0) →
      ContDiff ℝ ∞ (fun v => (γ v : V)) → ContDiff ℝ ∞ ψ → (∀ v, ψ v ∈ Icc 0 1) → ψ v₀ = 0 →
      (∀ v, Q.frame (γ v) = fun k y => -(K (ψ v)).frame k y) →
      ∀ {t : ∀ z : S, (Q.datum z).Limit}, (∀ z, (t z).term.toLinearMap.IsSymmetric) →
      -- the monopoles
      ∀ {z : ℝ → MonopoleFloer.Field Y} {U : ℝ → Y → SpinorPair}
        {x : ∀ v : unitInterval, (Q.datum (γ v)).Limit},
      ContinuousOn (fun q : ℝ × Y => ((z q.1).1 q.2, (z q.1).2 q.2)) (Icc 0 1 ×ˢ univ) →
      (∀ v : unitInterval, (Q.datum (γ v)).IsLimitAt (r • (K (ψ v)).field) (z v) (x v)) →
      (∀ v ∈ Icc (0 : ℝ) 1,
        IsNearbyOver he u w n (1 / 128) √r a φ B₁ (U v) (oppositeField (z v))) →
      (∀ v ∈ Icc (0 : ℝ) 1, ∀ y ∉ interior B₀, ‖(z v).2 y‖ ≤ C * √r ∧
        c * √r ^ 2 + ∑ j, ‖VortexSurface.spinorDeriv (Q.isLocalFrameOn (γ v)) (Q.datum (γ v)).field
          (fun _ y => imQ ((z v).1 y)) (fun _ => (z v).2) 0 y (VortexSurface.unit j)‖ ≤
            ‖(z v).2 y‖ ^ 2 ∧
        ‖betaPart ((√((K (ψ v)).field y ⬝ᵥ (K (ψ v)).field y))⁻¹ • (K (ψ v)).field y) (m y)
          ((z v).2 y)‖ ≤ C) →
      -- the end of the label
      ∀ {a₀}, l.IsPath Q (γ v₀) Z r (t (γ v₀)).term (x v₀) a₀ →
      ∃ (T₀ T₁ T' : unitInterval → C(Y, SpinorPair →L[ℝ] SpinorPair))
        (T : ∀ v, Path (T₀ v) (T₁ v)) (b : unitInterval → (Q.datum (γ v₀)).ZeroTerm)
        (ξ : unitInterval → MonopoleFloer.Field Y),
        (∀ v : unitInterval, N.IsTurnedPart (K (ψ v)) (x v) (T v)) ∧
        Q.IsCarriedCoupling (fun v => γ v) (fun v => I (ψ v)) B₀ O θ (C₁ / √r) C₂
          (fun v => t (γ v)) x T T' b a₀.toCoupledEnd ∧ ∀ v,
          (∃ V₀, IsNearbyOver he u w n (1 / 64) √r a φ univ V₀ (ξ v)) ∧
          IsPairOperator he u (fun V => (Q.datum (γ v₀)).oppositePath 1
            (turnBack (fun _ => N.exchangeUnit l.curve.form)
              (N.exchangeUnit (N.inFrame l.1.1.1).field) 1 V))
            (oppositeOperator ((Q.datum (γ v₀)).green (t (γ v₀)).term)) (.const ℝ (b v))
              (fun _ q => imQ ((ξ v).1 q)) fun _ => (ξ v).2 := by
  intro he u
  have hB := hN.right_add_le
  have hB1 : 1 / 10 < B := by linarith [s.right_pos, s.room_pos, s.nine_le_room]
  obtain ⟨C₁, hC₁, h1⟩ := hK.exists_isChangedEnd hm1 hB1 hH hN.isStripSize hη hk hl hP₀ hP₀f hP₀K
    hO hO₁ hϕ C hc
  obtain ⟨C₂, h2⟩ := hK.exists_isAlmostLinear hB hH hm1 hP₀K hτ C
  obtain ⟨k₀, hk₀, h3⟩ := hK.exists_le
  refine ⟨C₁, max 0 C₂, hC₁, le_max_left _ _, ?_⟩
  filter_upwards [h1] with r h1 w n a φ hw hn h0 V _ _ Q S γ ψ v₀ hQ hQf hγ hψ hψI hψ0 hQK t hts z U
    x hz hx hU hfar a₀ ha₀
  have hc : Q.comp hγ = P₀.comp hψ := DataPath.eq_of_frame_eq
    (funext fun v => (hQK v).trans (hP₀K (ψ v)).symm) (hQ.trans hP₀.symm)
    (funext fun v => (hQf _).trans (hP₀f _).symm)
  -- the turned parts
  have h4 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun p : ℝ × Y => (ψ p.1, p.2) :=
    (hψ.comp_contMDiff contMDiff_fst).prodMk contMDiff_snd
  have h5 := contMDiff_exchangeUnit_prod (N := N) hB1 hH (v := fun z => (K (ψ z)).field)
    (hK.contMDiff_field.comp h4) fun z x h => hK.eq_zero (hψI z) h
  have h6 := (contMDiff_exchangeUnit_frames (N := N) hB1 hH (Q := P₀)
    (G := fun z => N.inFrame (K z)) (fun _ => rfl) hP₀K).comp h4
  have hz' : Continuous fun p : unitInterval × Y => ((z p.1).1 p.2, (z p.1).2 p.2) :=
    hz.comp_continuous (by fun_prop : Continuous fun p : unitInterval × Y => ((p.1 : ℝ), p.2))
      fun p => ⟨p.1.2, mem_univ _⟩
  obtain ⟨T₀, T₁, T, hTc, hT₀, hTf, hT, hTa, hTi⟩ := (Q.comp hγ).exists_turnedPaths
    (γ := fun v : unitInterval => (v : ℝ)) continuous_subtype_val
    (v := fun z => N.exchangeUnit (K (ψ z)).field)
    (w := fun z => N.exchangeUnit (N.inFrame (K (ψ z))).field) h5 h6 hk₀ (fun a y => h3 _ (hψI a) y)
    (m := fun v => r • (K (ψ v)).field) (z := fun v => z v) hz' (x := x) (t := fun v => t (γ v)) hx
    fun v => hts _
  have hT₁ (v : unitInterval) (y : Y) : T₁ v y = (Q.datum (γ v)).turnedPart
      (N.exchangeUnit (K (ψ v)).field) (N.exchangeUnit (N.inFrame (K (ψ v))).field) (T₀ v) 1 y :=
    (DFunLike.congr_fun (T v).target y).symm.trans (hT v 1 y)
  have hzs (v : unitInterval) : IsSmoothField (z v) := by
    obtain ⟨-, h, -⟩ := hx v
    exact h
  choose T' b ξ h7 h8 h9 using fun v : unitInterval => h1 hw hn h0 hQ hQf hγ hψ (hψI v) hψ0 hQK
    (t (γ v)).isInvertible_line (hts _) (t (γ v₀)).isInvertible_line (hts _) ha₀ (hzs v)
    ⟨_, hU v v.2⟩ (fun y hy => ⟨(hfar v v.2 y fun h => hy (interior_subset h)).1,
      (hfar v v.2 y fun h => hy (interior_subset h)).2.1⟩) (hTf v) (hT₁ v)
  -- they are almost complex linear
  have h10 (R : DataPath Y ℝ) (hR : R = P₀.comp hψ) (v : ℝ) (f f' : Y → Fin 3 → ℝ)
      (T : Y → SpinorPair →L[ℝ] SpinorPair) (r : ℝ) (y : Y) :
      (R.datum v).turnedPart f f' T r y = (P₀.datum (ψ v)).turnedPart f f' T r y := by
    subst hR
    rfl
  have h11 (v : ℝ) (y : Y) :
      SeibergWitten.direction (Q.isLocalFrameOn (γ v)) (Q.datum (γ v)).field y = m y := by
    have h11 : ∑ j, m y j ^ 2 = 1 := by simpa only [dotProduct, sq] using hm1 y
    rw [Q.direction_datum, hQ, h11, Real.sqrt_one, inv_one, one_smul]
  refine ⟨T₀, T₁, T', T, b, ξ, fun v => ⟨hT₀ v, hT v⟩, ⟨hTc, hT₀, h7, fun v => ?_, fun v y hy => ?_,
    hTa, hTi⟩, fun v => ⟨h8 v, h9 v⟩⟩
  · have h12 := h2 (ψ v) (hψI v) (J := I (ψ v)) (T := T₀ v) (T' := T₁ v)
      (a := fun y => imQ ((z v).1 y)) (φ := (z v).2) (hI _ (hψI v))
      (fun y p => (hTf v y p).trans (by rw [← h11 v y]; rfl))
      (fun y hy => (hfar v v.2 y fun h => hy (interior_subset h)).2.2)
      fun y => (hT₁ v y).trans (h10 _ hc v _ _ _ _ _)
    exact fun y hy p => (h12 y hy p).trans (by gcongr; exact le_max_right _ _)
  · exact (hIO _ (hψI v) y hy).trans (congrArg (I · y) hψ0).symm

end SeibergWitten.HeegaardPlug
