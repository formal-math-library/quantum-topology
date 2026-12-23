/-
Bounded inverses near two static ends of a plug.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlugCopies
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RestingLeg
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StillPartners
import Canon.Lemmas.SeibergWitten.VortexSurface.NearbyEnds
import Canon.Lemmas.SeibergWitten.VortexSurface.OppositeCouplings
import Canon.Lemmas.SeibergWitten.VortexSurface.UnturnedCurves

/-!
# Bounded inverses near two static ends

Two copies of a plug are exchanged beside each other. Near the explicit pairs of two static ends,
one for each copy, the coupled static operators have bounded inverses. The bound does not depend on
the scale.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.PlugLine.IsStill.exists_areBoundedEnds`: the bounds for
  two lines at rest.
* `SeibergWitten.HeegaardPlug.AlignedField.StripLabel.IsLine.exists_areBoundedEnds`: **bounded
  inverses** near two static ends.
-/

open ContinuousLinearMap (adjoint)
open Filter FloerAnalysis FloerAnalysis.Orientation HeegaardFloer Manifold MeasureTheory Metric
open MonopoleFloer FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot
open SeibergWitten.VortexLine SeibergWitten.VortexSurface Set UniformSpace
open scoped BoundedContinuousFunction ContDiff Matrix Quaternion RealInnerProductSpace

open private exists_isPairOperator_turnBack from
  Canon.Lemmas.SeibergWitten.VortexSurface.OppositeCouplings
open private WideCurve.IsStaticEnd.of_isPairOperator from
  Canon.Lemmas.SeibergWitten.VortexSurface.RestingPartners

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.HeegaardPlug

section Lines

variable {M : Type} {S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M] [MeasurableSpace M]
  [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {w d : ℝ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L}
  {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ}
  {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B} {s : FineScale w d} {Z : StripSize g}
  {f : ℂ → ℝ} {e e' : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ}
  {u u' : (y : M) → TangentSpace (𝓡 3) y} {m : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ}

/-- The coordinates of a copy whose direction does not move, and the terms of its explicit pairs. -/
private theorem exists_isPairOperator {P : CurveCopy M g} {k : ℕ}
    {G : Fin k → ℝ → ℝ → M → SpinorPair} (hP : P.IsExchangeable Z f G)
    (ht : ∀ t, P.turn t = P.turn 0) {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Q : DataPath M V} {t : V} {β : (Q.datum t).ZeroTerm}
    (ho : AreOpposite e (Q.datum t).frame u (Q.datum t).field 0 0)
    (hβ : ((Q.datum t).line (.const ℝ β)).IsInvertible) {ρ : ℝ} {A φ : M → ℍ[ℝ]}
    {x : MonopoleFloer.Field M} (hx : IsNearStart he u ρ A φ x) :
    let ι (V : ℝ → M → SpinorPair) := (Q.datum t).oppositePath 1 (turnBack P.turn P.v 1 V)
    (∀ V V', IsTestField univ V → IsTestField univ V' →
      ⟪ι V, ι V'⟫ = ∫ p : ℝ × M, ⟪V p.1 p.2, V' p.1 p.2⟫ ∂(volume.prod (frameVolume e))) ∧
    ∃ γ, IsPairOperator he u ι (oppositeOperator ((Q.datum t).green β)) (.const ℝ γ) (fun _ => A)
      fun _ => φ := by
  obtain ⟨K, τ, w, v, n, V, -, hS, -⟩ := hx
  obtain ⟨c, hc, h⟩ := hP.exists_le_dotProduct
  have h1 : ContMDiff (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun y : M => ((0 : ℝ), y) :=
    contMDiff_const.prodMk contMDiff_id
  have h2 := hP.isSteady_turn.contMDiff.comp h1
  have h3 := hP.contMDiff_unitField
  have hA := hS.contMDiff_form.comp h1
  have hφ := hS.contMDiff_spinor.comp h1
  rw [show P.turn = fun _ => P.turn 0 from funext ht]
  obtain rfl : ‹MeasurableSpace M› = borel M := BorelSpace.measurable_eq
  refine ⟨fun V V' hV hV' => ?_, exists_isPairOperator_turnBack (D := Q.datum t) h2 h3
    (const_mem_gaugeGroup norm_one) (a := (Q.form t, 0)) rfl hβ ho hA hφ hc (h 0)⟩
  exact (SliceDatum.IsTurned.mk (D := Q.datum t) (s := 0) (const_mem_gaugeGroup norm_one)
    contMDiff_const (h2.comp contMDiff_snd) h3 (fun _ y => hc.trans_le (h 0 y))
      fun h => (h rfl).elim).inner_oppositePath he ho hV hV'

/-- **Bounded inverses near two lines at rest**, one for each copy of the plug. -/
theorem AlignedField.PlugLine.IsStill.exists_areBoundedEnds {Λ : N.PlugLine s Z f he u}
    {Λ' : N.PlugLine s Z f he' u'} (hΛ : Λ.IsStill) (hΛ' : Λ'.IsStill)
    (hP : Z.HasRestingBounds f Z.cutoff) (hN : N.IsExchangeScale s Z) (hH : H.core < B)
    (hs : s.handle.IsRaised H s.left s.right) (hA : Disjoint A (F.short.image F.short.radius))
    (hf : IsProfile (1 / 2) f) (h1 : Λ.AgreesWith Λ' 1) (hm : Λ.AgreesWith Λ' m)
    (hS : (greenOperator Z.green (.const ℝ (Λ.curve.stripTerm Z 0))).IsInvertible)
    (hS' : (greenOperator Z.green (.const ℝ (Λ'.curve.stripTerm Z 0))).IsInvertible) :
    ∃ K ≥ 0, ∀ᶠ ρ in atTop, ∀ {x x' : MonopoleFloer.Field M},
      IsNearStart he u ρ (Λ.start.A ρ 0) (Λ.start.φ ρ 0) x →
      IsNearStart he' u' ρ (Λ'.start.A ρ 0) (Λ'.start.φ ρ 0) x' →
    ∀ {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V']
      [NormedSpace ℝ V'] {Q : DataPath M V} {Q' : DataPath M V'} {t : V} {t' : V'} {β β' a a'},
      AreOpposite e (Q.datum t).frame u (Q.datum t).field 0 0 →
      AreOpposite e' (Q'.datum t').frame u' (Q'.datum t').field 0 0 →
      β.toLinearMap.IsSymmetric → β'.toLinearMap.IsSymmetric →
      ((Q.datum t).line (.const ℝ β)).IsInvertible →
      ((Q'.datum t').line (.const ℝ β')).IsInvertible →
      Λ.curve.IsStaticEnd he u Z f Z.cutoff ρ (fun y => imQ (x.1 y)) x.2
        (fun V => (Q.datum t).oppositePath 1 (turnBack Λ.turn (N.exchangeUnit Λ.base.field) 1 V))
        (oppositeOperator ((Q.datum t).green β)) a →
      Λ'.curve.IsStaticEnd he' u' Z f Z.cutoff ρ (fun y => imQ (x'.1 y)) x'.2
        (fun V => (Q'.datum t').oppositePath 1
          (turnBack Λ'.turn (N.exchangeUnit Λ'.base.field) 1 V))
        (oppositeOperator ((Q'.datum t').green β')) a' →
      ∀ {C₀ J C}, (∀ i j, C₀ i j ≠ 0 → m i j ≠ 0) → N.IsExchange s Z Λ.base Λ'.base C₀ β β' J C →
        AreBoundedEnds K Z.green (-(Q.datum t).green β) Z.green (-(Q'.datum t').green β') J C
          (Z.M / Z.r) a a' := by
  have h2 := hΛ.hasPartner hN hH hs hA hf h1 hm hΛ'
  have h3 := h1.pair_eq_self hN.right_add_le
  refine (hP.exists_areBoundedEnds hΛ.region_eq hΛ.hasLine h2
    (AlignedField.PlugLine.hasMildChange (τ := -1) h3)
    (AlignedField.PlugLine.hasMildChange (τ := 1) fun ρ t y hy => by simp [h3 ρ t y hy]) hS hS'
    hΛ.pair_eq).imp fun K h4 => ⟨h4.1, h4.2.mono fun ρ h4 x x' hx hx' V V' _ _ _ _ Q Q' t t' β β' a
      a' ho ho' hβ hβ' hi hi' ha ha' C₀ J C hC hJ => ?_⟩
  have ht (t : ℝ) : Λ.turn t = Λ.turn 0 := congrArg N.exchangeUnit (hΛ.field_eq t)
  have ht' (t : ℝ) : Λ'.turn t = Λ'.turn 0 := congrArg N.exchangeUnit (hΛ'.field_eq t)
  have h5 := exists_isPairOperator h2.isExchangeable ht ho hi hx
  have h6 := exists_isPairOperator h2.isExchangeable' ht' ho' hi' hx'
  refine h5.2.elim fun γ hγ => h6.2.elim fun γ' hγ' => ?_
  refine (congr (congrArg (AreBoundedEnds K Z.green · Z.green · J C (Z.M / Z.r) a a')
    ((Q.datum t).adjoint_oppositeOperator_green hβ hi))
    ((Q'.datum t').adjoint_oppositeOperator_green hβ' hi')).mp ?_
  exact h4 hx hx' h5.1 hγ hγ' ha ha' (B := fun e i j => C₀ (edgeHandle i e) (edgeHandle j e))
    fun hs => hJ.isCopy hN h2 rfl rfl hC ho ho' (const_mem_gaugeGroup norm_one)
      (const_mem_gaugeGroup norm_one) (fun _ _ => rfl) (fun _ _ => rfl) hβ hβ' hi hi' hs

end Lines

section Ends

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {E : AnalyticDiagram o} {or : E.Orientations}
  {c : OpenPartialHomeomorph E.Surface ℂ} {thin : Set (E.Surface × ℝ)} {T L w d : ℝ}
  {F : PlugField (-o) E.inclusion E.upper E.lower c thin T L} {A : Set Y} {H : Handle w d}
  {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ δ₀ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {Ω : StripSigns E or P ν δ₀} {s : FineScale w d} {n₀ : ℕ}
  {m : Y → Fin 3 → ℝ} {Z : StripSize (E.genus + 1 - 1)} {l l' : N.StripLabel Ω s n₀ m}
  {Λ : N.PlugLine s Z vortexProfile l.1.1.1.isFrame fun y => l.1.1.1.vector (m y) y}
  {Λ' : N.PlugLine s Z vortexProfile l'.1.1.1.isFrame fun y => l'.1.1.1.vector (m y) y}

omit [MeasurableSpace Y] [BorelSpace Y] in
/-- Data over opposite frames. -/
private theorem areOpposite_datum {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Q : DataPath Y V} {v : V} {G : ExactField (-o)} (h : Q.frame v = fun k y => -G.frame k y)
    (hm : Q.direction = m) :
    AreOpposite G.frame (Q.datum v).frame (fun y => G.vector (m y) y) (Q.datum v).field 0 0 where
  frame := h
  field := funext fun (y : Y) => by
    change ∑ k, Q.direction y k • Q.frame v k y = -∑ k, m y k • G.frame k y
    simp [h, hm]
  perturbation _ := Prod.ext (neg_neg 0).symm neg_zero.symm

omit [CompactSpace Y] [ConnectedSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- The field at rest in the frame of the data. -/
private theorem eq_inFrame {G G₀ : ExactField (-o)} {f : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    (h : f = fun k y => -G₀.frame k y) (hG : G.form = N.form) (hf : f = fun k y => -G.frame k y) :
    G = N.inFrame G₀ :=
  ExactField.eq_of_form_eq (funext₂ fun k y =>
    neg_injective (congrFun (congrFun (hf.symm.trans h) k) y)) hG

omit [ConnectedSpace Y] in
/-- The field beneath a line. -/
private theorem base_eq : Λ.base = N.inFrame l.1.1.1 :=
  ExactField.eq_of_form_eq Λ.surface.frame_first rfl

/-- **The coupled static operators of a static end**, with the equations at the pair `x`. -/
private theorem AlignedField.StripLabel.IsLine.isStaticEnd (hΛ : l.IsLine Λ)
    (hl : l.curve.form = l.1.1.1.field) (hl0 : l.1.2 = 0) {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {Q : DataPath Y V} {v : V} (hQ : Q.direction = m) {r : ℝ}
    {β γ : (Q.datum v).ZeroTerm} {t a} (ha : l.IsPath Q v Z r β t a) {x : MonopoleFloer.Field Y}
    (hγ : IsPairOperator l.1.1.1.isFrame (fun y => l.1.1.1.vector (m y) y)
      (fun V => (Q.datum v).oppositePath 1 (turnBack (fun _ => N.exchangeUnit l.1.1.1.field)
        (N.exchangeUnit (N.inFrame l.1.1.1).field) 1 V))
      (oppositeOperator ((Q.datum v).green β)) (.const ℝ γ) (fun _ y => imQ (x.1 y)) fun _ => x.2) :
    AreOpposite l.1.1.1.frame (Q.datum v).frame (fun y => l.1.1.1.vector (m y) y)
        (Q.datum v).field 0 0 ∧
      Λ.curve.IsStaticEnd l.1.1.1.isFrame (fun y => l.1.1.1.vector (m y) y) Z vortexProfile
        Z.cutoff √r (fun y => imQ (x.1 y)) x.2
        (fun V => (Q.datum v).oppositePath 1 (turnBack Λ.turn (N.exchangeUnit Λ.base.field) 1 V))
        (oppositeOperator ((Q.datum v).green β)) { a.toCoupledEnd with β₂ := γ } := by
  have h1 : Λ.turn = fun _ => N.exchangeUnit l.1.1.1.field := funext fun t => by
    rw [AlignedField.PlugLine.turn, hΛ.isStill.field_eq, hΛ.field_eq]
  have h2 : N.wholeTurn 0 = 1 := funext fun _ => congrFun middleTurn_zero _
  have h3 := ha.2.isStaticEnd
  rw [hl0, h2, WideCurve.turned_one, ← hΛ.curve_eq, hl] at h3
  rw [h1, base_eq]
  obtain rfl : ‹MeasurableSpace Y› = borel Y := BorelSpace.measurable_eq
  exact ⟨areOpposite_datum ha.1 hQ, WideCurve.IsStaticEnd.of_isPairOperator h3 hγ⟩

/-- **Bounded inverses near two static ends** with the labels `l` and `l'`, one for each copy of the
plug. In the paths of their limits the equations at the pairs `x` and `x'` replace those at the
monopoles. -/
theorem AlignedField.StripLabel.IsLine.exists_areBoundedEnds (hΛ : l.IsLine Λ) (hΛ' : l'.IsLine Λ')
    (hP : Z.HasRestingBounds vortexProfile Z.cutoff) (hN : N.IsExchangeScale s Z) (hH : H.core < B)
    (hs : s.handle.IsRaised H s.left s.right) (hA : Disjoint A (F.short.image F.short.radius))
    {k : ℕ} (hl : N.IsEndCurve Ω s k m l.1.1 l.curve) (hl' : N.IsEndCurve Ω s k m l'.1.1 l'.curve)
    (hl0 : l.1.2 = 0) (hl0' : l'.1.2 = 0)
    (hS : (greenOperator Z.green (.const ℝ (l.curve.curve.stripTerm Z 0))).IsInvertible)
    (hS' : (greenOperator Z.green (.const ℝ (l'.curve.curve.stripTerm Z 0))).IsInvertible)
    {M : Matrix (Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1))
      (Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1)) ℝ}
    (hM : ∀ i j, M i j ≠ 0 → i.isLeft = j.isLeft)
    (hm : ∀ i j, M i j ≠ 0 → ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) (s.right + s.room),
      m (N.handle j p) = m (N.handle i p)) :
    ∃ K ≥ 0, ∀ᶠ r in atTop, ∀ {x x' : MonopoleFloer.Field Y},
      IsNearStart l.1.1.1.isFrame (fun y => l.1.1.1.vector (m y) y) √r (Λ.start.A √r 0)
        (Λ.start.φ √r 0) x →
      IsNearStart l'.1.1.1.isFrame (fun y => l'.1.1.1.vector (m y) y) √r (Λ'.start.A √r 0)
        (Λ'.start.φ √r 0) x' →
    ∀ {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V']
      [NormedSpace ℝ V'] {Q : DataPath Y V} {Q' : DataPath Y V'} {v : V} {v' : V'}
      {β β' t t' a a' γ γ'}, Q.direction = m → Q'.direction = m →
      β.toLinearMap.IsSymmetric → β'.toLinearMap.IsSymmetric →
      ((Q.datum v).line (.const ℝ β)).IsInvertible →
      ((Q'.datum v').line (.const ℝ β')).IsInvertible →
      l.IsPath Q v Z r β t a → l'.IsPath Q' v' Z r β' t' a' →
      IsPairOperator l.1.1.1.isFrame (fun y => l.1.1.1.vector (m y) y)
        (fun V => (Q.datum v).oppositePath 1 (turnBack (fun _ => N.exchangeUnit l.1.1.1.field)
          (N.exchangeUnit (N.inFrame l.1.1.1).field) 1 V))
        (oppositeOperator ((Q.datum v).green β)) (.const ℝ γ) (fun _ y => imQ (x.1 y))
        (fun _ => x.2) →
      IsPairOperator l'.1.1.1.isFrame (fun y => l'.1.1.1.vector (m y) y)
        (fun V => (Q'.datum v').oppositePath 1 (turnBack (fun _ => N.exchangeUnit l'.1.1.1.field)
          (N.exchangeUnit (N.inFrame l'.1.1.1).field) 1 V))
        (oppositeOperator ((Q'.datum v').green β')) (.const ℝ γ') (fun _ y => imQ (x'.1 y))
        (fun _ => x'.2) →
      ∀ {G G' : ExactField (-o)} {J C}, G.form = N.form → G'.form = N.form →
      (Q.frame v = fun k y => -G.frame k y) → (Q'.frame v' = fun k y => -G'.frame k y) →
      N.IsExchange s Z G G' M β β' J C →
        AreBoundedEnds K Z.green (-(Q.datum v).green β) Z.green (-(Q'.datum v').green β') J C
          (Z.M / Z.r) { a.toCoupledEnd with β₂ := γ } { a'.toCoupledEnd with β₂ := γ' } := by
  have h1 : Λ.AgreesWith Λ' M := Λ.agreesWith Λ' hN.right_add_le fun i j hij =>
    ⟨hM i j hij, fun p hp => by
      rw [ExactField.direction_vector, ExactField.direction_vector, hm i j hij p hp]⟩
  have h2 : Λ.AgreesWith Λ' 1 := Λ.agreesWith Λ' hN.right_add_le fun i j hij => by
    obtain rfl := not_imp_comm.1 Matrix.one_apply_ne hij
    exact ⟨rfl, fun p hp => by rw [ExactField.direction_vector, ExactField.direction_vector]⟩
  refine (hΛ.isStill.exists_areBoundedEnds hΛ'.isStill hP hN hH hs hA
    (exists_isProfile (κ := 1 / 2) (by norm_num)).choose_spec h2 h1 (by rwa [hΛ.curve_eq])
      (by rwa [hΛ'.curve_eq])).imp fun K h3 => ⟨h3.1,
        (Real.tendsto_sqrt_atTop.eventually h3.2).mono fun r h3 x x' hx hx' V V' _ _ _ _ Q Q' v v' β
          β' t t' a a' γ γ' hQ hQ' hβ hβ' hi hi' ha ha' hγ hγ' G G' J C hG hG' hf hf' hJ => ?_⟩
  have h4 := hΛ.isStaticEnd hl.form_eq hl0 hQ ha hγ
  have h5 := hΛ'.isStaticEnd hl'.form_eq hl0' hQ' ha' hγ'
  refine h3 hx hx' h4.1 h5.1 hβ hβ' hi hi' h4.2 h5.2 (fun _ _ h => h) ?_
  rwa [base_eq, ← eq_inFrame ha.1 hG hf, base_eq, ← eq_inFrame ha'.1 hG' hf']

end Ends

end SeibergWitten.HeegaardPlug
