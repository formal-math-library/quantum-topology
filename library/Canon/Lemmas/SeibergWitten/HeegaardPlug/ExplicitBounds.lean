/-
Bounded inverses at the explicit pairs of two static ends of a plug.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PartnerPaths
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StopBounds

/-!
# Bounded inverses at explicit pairs

Two copies of a plug are exchanged beside each other. At the explicit pairs of two static ends, one
for each copy, all coupled static operators are invertible. One number bounds these operators and
their inverses at all large scales.

## Main definition

* `SeibergWitten.HeegaardPlug.AlignedField.StripLabel.IsExplicitEnd`: the coupled operators at an
  explicit pair.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.StripLabel.IsLine.exists_isExplicitEnd`: **bounded
  inverses** at the explicit pairs of two static ends.
-/

open ContinuousLinearMap (adjoint)
open Filter FloerAnalysis FloerAnalysis.Orientation HeegaardFloer Manifold Metric
open MonopoleFloer FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot
open SeibergWitten.VortexLine SeibergWitten.VortexSurface Set UniformSpace
open scoped ContDiff Quaternion

open private areOpposite_datum base_eq eq_inFrame exists_isPairOperator from
  Canon.Lemmas.SeibergWitten.HeegaardPlug.StopBounds
open private isProfile_vortexProfile wholeTurn_zero AlignedField.PlugLine.IsStill.turn_eq from
  Canon.Lemmas.SeibergWitten.HeegaardPlug.PartnerPaths
open private WideCurve.IsStaticEnd.of_isPairOperator from
  Canon.Lemmas.SeibergWitten.VortexSurface.RestingPartners

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.HeegaardPlug

/-- Static pairs near explicit pairs, at one large scale. -/
private theorem _root_.SeibergWitten.VortexSurface.IsNearExplicit.eventually_isNearStart {Y : Type*}
    [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
    {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : Y) → TangentSpace (𝓡 3) y} {w : Y → Fin 3 → ℝ} {A φ : ℝ → Y → ℍ[ℝ]}
    {x : ℝ → MonopoleFloer.Field Y} (h : IsNearExplicit he u w A φ x) :
    ∀ᶠ ρ in atTop, IsNearStart he u ρ (A ρ) (φ ρ) (x ρ) := by
  obtain ⟨K, τ₀, τ, -, h1, h2, h⟩ := h
  filter_upwards [h, eventually_ge_atTop 1] with ρ h hρ
  obtain ⟨v, m, V, hS, hV, hx⟩ := h
  exact ⟨K, τ₀, _, v, m, V, by linarith, hS, (IsNearbyOver.mk hx.contMDiff hV
    (fun y _ => hx.form_eq y) fun y _ => hx.spinor_eq y).mono hρ (by linarith) Subset.rfl⟩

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

/-- **Bounded inverses at the explicit pairs** of two lines at rest, one for each copy of the
plug. -/
private theorem AlignedField.PlugLine.IsStill.exists_isStaticEnd {Λ : N.PlugLine s Z f he u}
    {Λ' : N.PlugLine s Z f he' u'} (hΛ : Λ.IsStill) (hΛ' : Λ'.IsStill)
    (hP : Z.HasRestingBounds f Z.cutoff) (hN : N.IsExchangeScale s Z) (hH : H.core < B)
    (hs : s.handle.IsRaised H s.left s.right) (hA : Disjoint A (F.short.image F.short.radius))
    (hf : IsProfile (1 / 2) f) (h1 : Λ.AgreesWith Λ' 1) (hm : Λ.AgreesWith Λ' m)
    (hS : (greenOperator Z.green (.const ℝ (Λ.curve.stripTerm Z 0))).IsInvertible)
    (hS' : (greenOperator Z.green (.const ℝ (Λ'.curve.stripTerm Z 0))).IsInvertible) :
    ∃ K₀, ∀ K ≥ K₀, ∀ᶠ ρ in atTop, ∀ {x x' : MonopoleFloer.Field M},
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
      ∃ a₀ a₀',
        (Λ.curve.IsStaticEnd he u Z f Z.cutoff ρ (Λ.start.A ρ 0) (Λ.start.φ ρ 0)
            (fun V => (Q.datum t).oppositePath 1
              (turnBack Λ.turn (N.exchangeUnit Λ.base.field) 1 V))
            (oppositeOperator ((Q.datum t).green β)) a₀ ∧
          (greenOperator (oppositeOperator ((Q.datum t).green β)) (.const ℝ a₀.β₂)).IsInvertible ∧
          Z.M / Z.r * (‖a₀.n‖ + ‖a₀.n'‖) ≤ K) ∧
        (Λ'.curve.IsStaticEnd he' u' Z f Z.cutoff ρ (Λ'.start.A ρ 0) (Λ'.start.φ ρ 0)
            (fun V => (Q'.datum t').oppositePath 1
              (turnBack Λ'.turn (N.exchangeUnit Λ'.base.field) 1 V))
            (oppositeOperator ((Q'.datum t').green β')) a₀' ∧
          (greenOperator (oppositeOperator ((Q'.datum t').green β'))
            (.const ℝ a₀'.β₂)).IsInvertible ∧
          Z.M / Z.r * (‖a₀'.n‖ + ‖a₀'.n'‖) ≤ K) ∧ ‖J‖ ≤ K ∧ Z.M / Z.r ∈ Icc 0 K ∧
        IsNearlyLinear K (greenSum ((Q.datum t).besideStrip Z β) ((Q'.datum t').besideStrip Z β'))
          J C (termSum (a₀.path (Z.M / Z.r) 1) (a₀'.path (Z.M / Z.r) 1)) ∧
        AreBoundedEnds K Z.green (adjoint (oppositeOperator ((Q.datum t).green β))) Z.green
          (adjoint (oppositeOperator ((Q'.datum t').green β'))) J C (Z.M / Z.r) a₀ a₀' := by
  have h2 := hΛ.hasPartner hN hH hs hA hf h1 hm hΛ'
  have h3 := h1.pair_eq_self hN.right_add_le
  refine (hP hΛ.region_eq hΛ.hasLine h2 (AlignedField.PlugLine.hasMildChange (τ := -1) h3)
    (AlignedField.PlugLine.hasMildChange (τ := 1) fun ρ t y hy => by simp [h3 ρ t y hy]) hS hS'
    hΛ.pair_eq).elim fun K₀ h4 => ⟨max K₀ 1, fun K hK => (h4 K ((le_max_left _ _).trans hK)).mono
      fun ρ h4 x x' hx hx' V V' _ _ _ _ Q Q' t t' β β' a a' ho ho' hβ hβ' hi hi' ha ha' C₀ J C hC
        hJ => ?_⟩
  have ht (t : ℝ) : Λ.turn t = Λ.turn 0 := congrArg N.exchangeUnit (hΛ.field_eq t)
  have ht' (t : ℝ) : Λ'.turn t = Λ'.turn 0 := congrArg N.exchangeUnit (hΛ'.field_eq t)
  have h5 := exists_isPairOperator h2.isExchangeable ht ho hi hx
  have h6 := exists_isPairOperator h2.isExchangeable' ht' ho' hi' hx'
  refine h5.2.elim fun γ hγ => h6.2.elim fun γ' hγ' => ?_
  have h7 := WideCurve.IsStaticEnd.of_isPairOperator ha hγ
  have h8 := WideCurve.IsStaticEnd.of_isPairOperator ha' hγ'
  have h9 := hJ.isCopy hN h2 rfl rfl hC ho ho' (const_mem_gaugeGroup norm_one)
      (const_mem_gaugeGroup norm_one) (fun _ _ => rfl) (fun _ _ => rfl) hβ hβ' hi hi' h8
  have h10 := h4 h5.1 h7 h9
  refine ⟨_, _, ⟨h7, h10.2.2.2.1.isInvertible_snd, h10.2.1⟩, ⟨h8, h10.2.2.2.2.2.2, h10.2.2.1⟩,
    J.opNorm_le_bound (by linarith [le_max_right K₀ 1]) fun x => ?_, ⟨h10.1.1.le, h10.1.2⟩,
    h10.2.2.2.2.2.1, h10.2.2.2.2.1⟩
  rw [h9.norm_apply]
  exact le_mul_of_one_le_left (norm_nonneg _) ((le_max_right K₀ 1).trans hK)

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

/-- **The static ends `a₀` at the explicit pair** of the line `Λ` of the label `l`. Their operators
are invertible, and `K` bounds the couplings. -/
structure AlignedField.StripLabel.IsExplicitEnd (l : N.StripLabel Ω s n₀ m)
    (Λ : N.PlugLine s Z vortexProfile l.1.1.1.isFrame fun y => l.1.1.1.vector (m y) y) (K r : ℝ)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {Q : DataPath Y V} {v : V}
    (β : (Q.datum v).ZeroTerm) (a₀ : CoupledEnd (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β)
      (Completion (SmoothSection (Q.datum v).pairs))) : Prop where
  isStaticEnd : l.curve.curve.IsStaticEnd l.1.1.1.isFrame (fun y => l.1.1.1.vector (m y) y) Z
    vortexProfile Z.cutoff √r (Λ.start.A √r 0) (Λ.start.φ √r 0)
    (fun V => (Q.datum v).oppositePath 1 (turnBack (fun _ => N.exchangeUnit l.curve.form)
      (N.exchangeUnit (N.inFrame l.1.1.1).field) 1 V)) (oppositeOperator ((Q.datum v).green β)) a₀
  isInvertible : (greenOperator (oppositeOperator ((Q.datum v).green β))
    (.const ℝ a₀.β₂)).IsInvertible
  norm_le : Z.M / Z.r * (‖a₀.n‖ + ‖a₀.n'‖) ≤ K

/-- The limit at a monopole, along the line. -/
private theorem AlignedField.StripLabel.IsLine.isStaticEnd_monopole (hΛ : l.IsLine Λ)
    (hl : l.curve.form = l.1.1.1.field) (hl0 : l.1.2 = 0) {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {Q : DataPath Y V} {v : V} {r : ℝ} {β : (Q.datum v).ZeroTerm} {t a}
    (ha : l.IsPath Q v Z r β t a) :
    Λ.curve.IsStaticEnd l.1.1.1.isFrame (fun y => l.1.1.1.vector (m y) y) Z vortexProfile Z.cutoff
      √r (fun y => imQ ((l.curve.monopole r).1 y)) (l.curve.monopole r).2
      (fun V => (Q.datum v).oppositePath 1 (turnBack Λ.turn (N.exchangeUnit Λ.base.field) 1 V))
      (oppositeOperator ((Q.datum v).green β)) a.toCoupledEnd := by
  have h3 := ha.2.isStaticEnd
  rw [hl0, wholeTurn_zero, WideCurve.turned_one, ← hΛ.curve_eq] at h3
  rw [AlignedField.PlugLine.IsStill.turn_eq hΛ.isStill hΛ.field_eq hl, base_eq]
  obtain rfl : ‹MeasurableSpace Y› = borel Y := BorelSpace.measurable_eq
  exact h3

/-- Static ends along the line. -/
private theorem AlignedField.StripLabel.IsLine.isExplicitEnd (hΛ : l.IsLine Λ)
    (hl : l.curve.form = l.1.1.1.field) {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Q : DataPath Y V} {v : V} {K r : ℝ} {β : (Q.datum v).ZeroTerm} {a₀}
    (h : Λ.curve.IsStaticEnd l.1.1.1.isFrame (fun y => l.1.1.1.vector (m y) y) Z vortexProfile
        Z.cutoff √r (Λ.start.A √r 0) (Λ.start.φ √r 0)
        (fun V => (Q.datum v).oppositePath 1 (turnBack Λ.turn (N.exchangeUnit Λ.base.field) 1 V))
        (oppositeOperator ((Q.datum v).green β)) a₀ ∧
      (greenOperator (oppositeOperator ((Q.datum v).green β)) (.const ℝ a₀.β₂)).IsInvertible ∧
      Z.M / Z.r * (‖a₀.n‖ + ‖a₀.n'‖) ≤ K) : l.IsExplicitEnd Λ K r β a₀ := by
  rw [AlignedField.PlugLine.IsStill.turn_eq hΛ.isStill hΛ.field_eq hl, base_eq, hΛ.curve_eq] at h
  exact ⟨h.1, h.2.1, h.2.2⟩

/-- **Bounded inverses at the explicit pairs** of two static ends `l` and `l'`, one for each copy of
the plug. -/
theorem AlignedField.StripLabel.IsLine.exists_isExplicitEnd (hΛ : l.IsLine Λ) (hΛ' : l'.IsLine Λ')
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
    ∃ K₀, ∀ K ≥ K₀, ∀ᶠ r in atTop,
      ∀ {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V']
        [NormedSpace ℝ V'] {Q : DataPath Y V} {Q' : DataPath Y V'} {v : V} {v' : V'}
        {β β' t t' a a'}, Q.direction = m → Q'.direction = m →
      β.toLinearMap.IsSymmetric → β'.toLinearMap.IsSymmetric →
      ((Q.datum v).line (.const ℝ β)).IsInvertible →
      ((Q'.datum v').line (.const ℝ β')).IsInvertible →
      l.IsPath Q v Z r β t a → l'.IsPath Q' v' Z r β' t' a' →
      ∀ {G G' : ExactField (-o)} {C₀ J C}, G.form = N.form → G'.form = N.form →
      (Q.frame v = fun k y => -G.frame k y) → (Q'.frame v' = fun k y => -G'.frame k y) →
      (∀ i j, C₀ i j ≠ 0 → M i j ≠ 0) → N.IsExchange s Z G G' C₀ β β' J C → ∃ a₀ a₀',
        l.IsExplicitEnd Λ K r β a₀ ∧ l'.IsExplicitEnd Λ' K r β' a₀' ∧ ‖J‖ ≤ K ∧
        Z.M / Z.r ∈ Icc 0 K ∧
        IsNearlyLinear K (greenSum ((Q.datum v).besideStrip Z β) ((Q'.datum v').besideStrip Z β'))
          J C (termSum (a₀.path (Z.M / Z.r) 1) (a₀'.path (Z.M / Z.r) 1)) ∧
        AreBoundedEnds K Z.green (adjoint (oppositeOperator ((Q.datum v).green β))) Z.green
          (adjoint (oppositeOperator ((Q'.datum v').green β'))) J C (Z.M / Z.r) a₀ a₀' := by
  have h1 : Λ.AgreesWith Λ' M := Λ.agreesWith Λ' hN.right_add_le fun i j hij =>
    ⟨hM i j hij, fun p hp => by
      rw [ExactField.direction_vector, ExactField.direction_vector, hm i j hij p hp]⟩
  have h2 : Λ.AgreesWith Λ' 1 := Λ.agreesWith Λ' hN.right_add_le fun i j hij => by
    obtain rfl := not_imp_comm.1 Matrix.one_apply_ne hij
    exact ⟨rfl, fun p hp => by rw [ExactField.direction_vector, ExactField.direction_vector]⟩
  refine (hΛ.isStill.exists_isStaticEnd hΛ'.isStill hP hN hH hs hA isProfile_vortexProfile h2 h1
    (by rwa [hΛ.curve_eq]) (by rwa [hΛ'.curve_eq])).imp fun K₀ h3 K hK => ?_
  filter_upwards [Real.tendsto_sqrt_atTop.eventually (h3 K hK),
    Real.tendsto_sqrt_atTop.eventually hΛ.isNearExplicit.eventually_isNearStart,
    Real.tendsto_sqrt_atTop.eventually hΛ'.isNearExplicit.eventually_isNearStart,
    eventually_ge_atTop 0] with r h3 hx hx' hr
  intro V V' _ _ _ _ Q Q' v v' β β' t t' a a' hQ hQ' hβ hβ' hi hi' ha ha' G G' C₀ J C hG hG' hf hf'
    hC hJ
  rw [Real.sq_sqrt hr] at hx hx'
  have h4 := hΛ.isStaticEnd_monopole hl.form_eq hl0 ha
  have h5 := hΛ'.isStaticEnd_monopole hl'.form_eq hl0' ha'
  rw [eq_inFrame ha.1 hG hf, ← base_eq (Λ := Λ), eq_inFrame ha'.1 hG' hf',
    ← base_eq (Λ := Λ')] at hJ
  refine (h3 hx hx' (areOpposite_datum ha.1 hQ) (areOpposite_datum ha'.1 hQ') hβ hβ' hi hi' h4 h5 hC
    hJ).elim fun a₀ h6 => h6.elim fun a₀' h6 => ⟨a₀, a₀', ?_, ?_, h6.2.2⟩
  · exact hΛ.isExplicitEnd hl.form_eq h6.1
  · exact hΛ'.isExplicitEnd hl'.form_eq h6.2.1

end Ends

end SeibergWitten.HeegaardPlug
