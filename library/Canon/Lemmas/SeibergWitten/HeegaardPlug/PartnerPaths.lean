/-
Static ends of a plug are partners.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CommonSigns
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlugCopies
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StillPartners
import Canon.Lemmas.SeibergWitten.VortexSurface.ExplicitTerms
import Canon.Lemmas.SeibergWitten.VortexSurface.RestingPartners
import Canon.Lemmas.SeibergWitten.VortexSurface.UnturnedCurves

/-!
# Static ends are partners

The limits of a line in a plug are coupled with a wide strip. Beside the limits of a static line in
a second copy of the plug they become complex linear. So any two static ends have a sign, if the
paths from their official limits to the coupled ones are partners. We show this for all large
multiples of the one-form.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.PlugLine.IsStill.eventually_arePartnerPaths`: lines at
  rest are partners.
* `SeibergWitten.HeegaardPlug.eventually_arePartnerPaths`: **static ends are partners.**
-/

open ContinuousLinearMap (adjoint)
open Filter FloerAnalysis FloerAnalysis.Orientation HeegaardFloer Manifold Metric
open MonopoleFloer FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot
open SeibergWitten.VortexSurface Set UniformSpace
open scoped ContDiff Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.HeegaardPlug

section Still

variable {M : Type} {S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M]
  [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {w d : ℝ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L}
  {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ}
  {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B} {s : FineScale w d} {Z : StripSize g}
  {f : ℂ → ℝ} {e e' : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ}
  {u u' : (y : M) → TangentSpace (𝓡 3) y} {Λ : N.PlugLine s Z f he u} {Λ' : N.PlugLine s Z f he' u'}
  {m : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ}

private theorem isProfile_vortexProfile : VortexLine.IsProfile (1 / 2) vortexProfile :=
  (VortexLine.exists_isProfile (κ := 1 / 2) (by norm_num)).choose_spec

omit [CompactSpace M] [T2Space M] in
/-- The directions of a copy at rest are smooth, and they are never opposite. -/
private theorem isTurnable {P : CurveCopy M g} {k : ℕ} {G : Fin k → ℝ → ℝ → M → SpinorPair}
    (h : P.IsExchangeable Z f G) : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (P.turn 0) ∧
      ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ P.v ∧ ∃ c > 0, ∀ y, c ≤ 1 + P.v y ⬝ᵥ P.turn 0 y := by
  obtain ⟨c, hc, h2⟩ := h.exists_le_dotProduct
  exact ⟨h.isSteady_turn.contMDiff.comp (contMDiff_const.prodMk contMDiff_id :
    ContMDiff (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun y : M => ((0 : ℝ), y)), h.contMDiff_unitField, c, hc,
      h2 0⟩

/-- The directions of lines at rest are smooth, and they are never opposite. -/
private theorem AlignedField.PlugLine.IsStill.contMDiff_turn (hΛ' : Λ'.IsStill)
    (hN : N.IsExchangeScale s Z) (hH : H.core < B) (hs : s.handle.IsRaised H s.left s.right)
    (hA : Disjoint A (F.short.image F.short.radius)) (hf : VortexLine.IsProfile (1 / 2) f)
    (h : Λ.AgreesWith Λ' 1) :
    (ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (Λ.turn 0) ∧
      ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (N.exchangeUnit Λ.base.field) ∧
        ∃ c > 0, ∀ y, c ≤ 1 + N.exchangeUnit Λ.base.field y ⬝ᵥ Λ.turn 0 y) ∧
    ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (Λ'.turn 0) ∧
      ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (N.exchangeUnit Λ'.base.field) ∧
        ∃ c > 0, ∀ y, c ≤ 1 + N.exchangeUnit Λ'.base.field y ⬝ᵥ Λ'.turn 0 y :=
  have h1 := AlignedField.PlugLine.hasPartner hN hH hs hA hf h h hΛ'
  ⟨isTurnable h1.isExchangeable, isTurnable h1.isExchangeable'⟩

/-- **Lines at rest are partners**: at all large scales the paths of their limits are partners in
two copies of the plug. -/
theorem AlignedField.PlugLine.IsStill.eventually_arePartnerPaths [ConnectedSpace M]
    {Λ : N.PlugLine s Z vortexProfile he u} {Λ' : N.PlugLine s Z vortexProfile he' u'}
    (hΛ : Λ.IsStill) (hΛ' : Λ'.IsStill) (hZ : Z.HasPartnerPaths.{0} vortexProfile Z.cutoff)
    (hN : N.IsExchangeScale s Z) (hH : H.core < B) (hs : s.handle.IsRaised H s.left s.right)
    (hA : Disjoint A (F.short.image F.short.radius)) (h1 : Λ.AgreesWith Λ' 1)
    (hm : Λ.AgreesWith Λ' m)
    (hS : (greenOperator Z.green (.const ℝ (Λ.curve.stripTerm Z 0))).IsInvertible)
    (hS' : (greenOperator Z.green (.const ℝ (Λ'.curve.stripTerm Z 0))).IsInvertible)
    {q q' : M → Fin 3 → ℝ} {x x' : ℝ → MonopoleFloer.Field M}
    (hx : IsNearExplicit he u q (Λ.start.A · 0) (Λ.start.φ · 0) x)
    (hx' : IsNearExplicit he' u' q' (Λ'.start.A · 0) (Λ'.start.φ · 0) x') : ∀ᶠ ρ in atTop,
    ∀ {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V']
      [NormedSpace ℝ V'] {Q : DataPath M V} {Q' : DataPath M V'} {t : V} {t' : V'} {β β' a a'},
      AreOpposite e (Q.datum t).frame u (Q.datum t).field 0 0 →
      AreOpposite e' (Q'.datum t').frame u' (Q'.datum t').field 0 0 →
      β.toLinearMap.IsSymmetric → β'.toLinearMap.IsSymmetric →
      ((Q.datum t).line (.const ℝ β)).IsInvertible →
      ((Q'.datum t').line (.const ℝ β')).IsInvertible →
      Λ.curve.IsMovedEnd he u Z vortexProfile Z.cutoff ρ (Λ.start.A ρ 0) (Λ.start.φ ρ 0) (x ρ)
        (fun V => (Q.datum t).oppositePath (fun _ => 1)
          (turnBack Λ.turn (N.exchangeUnit Λ.base.field) 1 V))
        (oppositeOperator ((Q.datum t).green β)) a →
      Λ'.curve.IsMovedEnd he' u' Z vortexProfile Z.cutoff ρ (Λ'.start.A ρ 0) (Λ'.start.φ ρ 0) (x' ρ)
        (fun V => (Q'.datum t').oppositePath (fun _ => 1)
          (turnBack Λ'.turn (N.exchangeUnit Λ'.base.field) 1 V))
        (oppositeOperator ((Q'.datum t').green β')) a' →
      ∀ {C₀ J C}, (∀ i j, C₀ i j ≠ 0 → m i j ≠ 0) → N.IsExchange s Z Λ.base Λ'.base C₀ β β' J C →
        ArePartnerPaths (greenSum Z.green (adjoint (oppositeOperator ((Q.datum t).green β))))
          (greenSum Z.green (adjoint (oppositeOperator ((Q'.datum t').green β')))) J C
          (a.path (Z.M / Z.r)) (a'.path (Z.M / Z.r)) := by
  have h6 := h1.pair_eq_self hN.right_add_le
  have h7 := hΛ.hasPartner hN hH hs hA isProfile_vortexProfile h1 hm hΛ'
  have h8 := hZ hΛ.region_eq hΛ.hasLine h7 (AlignedField.PlugLine.hasMildChange h6)
    (AlignedField.PlugLine.hasMildChange fun ρ t y hy => (h6 ρ t y hy).imp Eq.symm Eq.symm) hS hS'
    hΛ.pair_eq hx hx'
  filter_upwards [h8] with ρ h8
  intro V V' _ _ _ _ Q Q' t t' β β' a a' ho ho' hβ hβ' hi hi' ha ha' C₀ J C hC hJ
  refine h8 ha ha' (B := fun e i j => C₀ (edgeHandle i e) (edgeHandle j e)) fun hs => ?_
  exact hJ.isCopy hN h7 rfl rfl hC ho ho' (const_mem_gaugeGroup norm_one)
    (const_mem_gaugeGroup norm_one) (fun _ _ => rfl) (fun _ _ => rfl) hβ hβ' hi hi' hs

end Still

section Path

/-- The explicit pairs near static pairs are smooth. -/
private theorem _root_.SeibergWitten.VortexSurface.IsNearExplicit.eventually_contMDiff {Y : Type*}
    [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
    {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : Y) → TangentSpace (𝓡 3) y} {w : Y → Fin 3 → ℝ} {A φ : ℝ → Y → ℍ[ℝ]}
    {x : ℝ → MonopoleFloer.Field Y} (h : IsNearExplicit he u w A φ x) :
    ∀ᶠ ρ in atTop, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (A ρ) ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (φ ρ) := by
  obtain ⟨K, τ₀, τ, -, -, -, h⟩ := h
  filter_upwards [h] with ρ h
  obtain ⟨v, m, V, hS, -⟩ := h
  have h1 : ContMDiff (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun y : Y => ((0 : ℝ), y) :=
    contMDiff_const.prodMk contMDiff_id
  exact ⟨hS.contMDiff_form.comp h1, hS.contMDiff_spinor.comp h1⟩

variable {D : SliceDatum} {g : ℕ} {e : Fin 3 → (y : D.Slice) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : D.Slice) → TangentSpace (𝓡 3) y} {v w : D.Slice → Fin 3 → ℝ} {Z : StripSize g} {r : ℝ}
  {β : D.ZeroTerm} {X : EndCurve D.Slice g} {l : ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)} {t : D.Limit}
  {s : MovedEnd (IntervalFunctions g Z.α Z.β) (Completion (SmoothSection D.pairs))}

/-- **The path of the limits of a static end** without turns, and the explicit pairs near it. -/
private theorem EndCurve.IsPath.isMovedEnd_borel (h : X.IsPath he u v w Z r β 1 t s)
    (ho : AreOpposite e D.frame u D.field 0 0) (hβ : (D.line (.const ℝ β)).IsInvertible)
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hw : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ w) {c : ℝ}
    (hc : 0 < c) (hvw : ∀ y, c ≤ 1 + w y ⬝ᵥ v y) (hx : IsSmoothField (X.monopole r)) (hr : 0 ≤ r)
    {A φ : D.Slice → ℍ[ℝ]} (hA : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ A)
    (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ)
    (hs : ∀ z, (greenOperator (oppositeOperator (D.green β)) (.const ℝ (s.terms z))).IsInvertible) :
    X.curve.IsMovedEnd he u Z vortexProfile Z.cutoff √r A φ (X.monopole (√r ^ 2))
      (fun V => D.oppositePath 1 (turnBack (fun _ => v) w 1 V)) (oppositeOperator (D.green β))
        s where
  inner_eq hV hV' := (SliceDatum.IsTurned.mk (s := 0) (const_mem_gaugeGroup norm_one)
    contMDiff_const (hv.comp contMDiff_snd) hw (fun _ y => hc.trans_le (hvw y))
      fun h => (h rfl).elim).inner_oppositePath he ho hV hV'
  isStaticEnd := by
    rw [Real.sq_sqrt hr, ← X.curve.turned_one]
    exact h.isStaticEnd
  exists_isPairOperator := by
    have h1 := h.isPairOperator 0
    have h2 (V : ℝ → D.Slice → SpinorPair) : turnBack (fun _ => v) w (0 : unitInterval) V = V :=
      funext₂ fun _ _ => by
        rw [turnBack, Icc.coe_zero, turnPath_zero, star_one, formMul_apply, mul_one]
        rfl
    simp only [h2] at h1
    exact h1.exists_turnBack ho (const_mem_gaugeGroup norm_one) (imQCLM.contMDiff.comp hx.1) hx.2 hA
      hφ hβ hv hw hc hvw 1
  isInvertible := hs

/-- **The path of the limits of a static end** without turns, and the explicit pairs near it. -/
private theorem EndCurve.IsPath.isMovedEnd {Y V : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y]
    [ConnectedSpace Y] [MeasurableSpace Y] [BorelSpace Y] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Q : DataPath Y V} {q : V} {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : Y) → TangentSpace (𝓡 3) y} {v w : Y → Fin 3 → ℝ} {β : (Q.datum q).ZeroTerm}
    {X : EndCurve Y g} {t : (Q.datum q).Limit}
    {s : MovedEnd (IntervalFunctions g Z.α Z.β) (Completion (SmoothSection (Q.datum q).pairs))}
    (h : EndCurve.IsPath (D := Q.datum q) he u v w Z r β X 1 t s)
    (ho : AreOpposite e (Q.datum q).frame u (Q.datum q).field 0 0)
    (hβ : ((Q.datum q).line (.const ℝ β)).IsInvertible)
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hw : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ w) {c : ℝ}
    (hc : 0 < c) (hvw : ∀ y, c ≤ 1 + w y ⬝ᵥ v y) (hx : IsSmoothField (X.monopole r)) (hr : 0 ≤ r)
    {A φ : Y → ℍ[ℝ]} (hA : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ A) (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ)
    (hs : ∀ z, (greenOperator (oppositeOperator ((Q.datum q).green β))
      (.const ℝ (s.terms z))).IsInvertible) :
    X.curve.IsMovedEnd he u Z vortexProfile Z.cutoff √r A φ (X.monopole (√r ^ 2))
      (fun V => (Q.datum q).oppositePath 1 (turnBack (fun _ => v) w 1 V))
        (oppositeOperator ((Q.datum q).green β)) s := by
  obtain rfl : ‹MeasurableSpace Y› = borel Y := BorelSpace.measurable_eq
  exact h.isMovedEnd_borel ho hβ hv hw hc hvw hx hr hA hφ hs

end Path

section Ends

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {E : AnalyticDiagram o} {or : E.Orientations}
  {c : OpenPartialHomeomorph E.Surface ℂ} {thin : Set (E.Surface × ℝ)} {T L w d : ℝ}
  {F : PlugField (-o) E.inclusion E.upper E.lower c thin T L} {A : Set Y} {H : Handle w d}
  {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ δ₀ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {Ω : StripSigns E or P ν δ₀} {s : FineScale w d} {n₀ : ℕ}
  {m : Y → Fin 3 → ℝ} {Z : StripSize (E.genus + 1 - 1)}

omit [MeasurableSpace Y] [BorelSpace Y] in
/-- The frames of a datum and of an exact field are opposite. -/
private theorem areOpposite_frame {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Q : DataPath Y V} {v : V} {G : ExactField (-o)} (h : Q.frame v = fun k y => -G.frame k y)
    (hm : Q.direction = m) :
    AreOpposite G.frame (Q.datum v).frame (fun y => G.vector (m y) y) (Q.datum v).field 0 0 := by
  subst hm
  refine ⟨h, funext fun (y : Y) => ?_, fun _ => Prod.ext (neg_neg 0).symm neg_zero.symm⟩
  simp only [DataPath.datum, ExactField.vector, h, smul_neg, Finset.sum_neg_distrib]
  rfl

omit [ConnectedSpace Y] in
/-- The directions by which the fields of a line at rest are turned. -/
private theorem AlignedField.PlugLine.IsStill.turn_eq {l : N.StripLabel Ω s n₀ m}
    {Λ : N.PlugLine s Z vortexProfile l.1.1.1.isFrame fun y => l.1.1.1.vector (m y) y}
    (hΛ : Λ.IsStill) (h : (Λ.surface.field 0).field = l.1.1.1.field)
    (hl : l.curve.form = l.1.1.1.field) :
    Λ.turn = fun _ => N.exchangeUnit l.curve.form := funext fun t => by
  rw [AlignedField.PlugLine.turn, hΛ.field_eq, h, hl]

omit [CompactSpace Y] [ConnectedSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
private theorem wholeTurn_zero : N.wholeTurn 0 = 1 :=
  funext fun _ => congrFun middleTurn_zero _

/-- **Static ends are partners**: for all large `r` the paths of the limits of two labels without
turns are partners in two copies of the plug. The exchange of the copies may mix the cores which the
matrix `m₀` mixes. These are of one kind, and the direction `m` is the same there. -/
theorem eventually_arePartnerPaths (hP : Z.HasPartnerPaths.{0} vortexProfile Z.cutoff)
    (hN : N.IsExchangeScale s Z) (hH : H.core < B) (hs : s.handle.IsRaised H s.left s.right)
    (hA : Disjoint A (F.short.image F.short.radius)) {k : ℕ} (hk : Z.toStripBounds.IsAtLeast k)
    {l l' : N.StripLabel Ω s n₀ m} (hl : N.IsEndCurve Ω s k m l.1.1 l.curve)
    (hl' : N.IsEndCurve Ω s k m l'.1.1 l'.curve)
    (hS : (greenOperator Z.green (.const ℝ (l.curve.curve.stripTerm Z 0))).IsInvertible)
    (hS' : (greenOperator Z.green (.const ℝ (l'.curve.curve.stripTerm Z 0))).IsInvertible)
    {m₀ : Matrix (Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1))
      (Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1)) ℝ}
    (hm : ∀ i j, m₀ i j ≠ 0 → i.isLeft = j.isLeft)
    (hd : ∀ i j, m₀ i j ≠ 0 → ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) (s.right + s.room),
      m (N.handle j p) = m (N.handle i p)) :
    ∀ᶠ r in atTop, ∀ {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V']
      [NormedSpace ℝ V'] {Q : DataPath Y V} {Q' : DataPath Y V'} {v : V} {v' : V'} {β β' t t' a a'},
      Q.direction = m → Q'.direction = m → β.toLinearMap.IsSymmetric → β'.toLinearMap.IsSymmetric →
      ((Q.datum v).line (.const ℝ β)).IsInvertible →
      ((Q'.datum v').line (.const ℝ β')).IsInvertible →
      l.1.2 = 0 → l'.1.2 = 0 → l.IsPath Q v Z r β t a → l'.IsPath Q' v' Z r β' t' a' →
      (∀ z, (greenOperator (oppositeOperator ((Q.datum v).green β))
        (.const ℝ (a.terms z))).IsInvertible) →
      (∀ z, (greenOperator (oppositeOperator ((Q'.datum v').green β'))
        (.const ℝ (a'.terms z))).IsInvertible) → ∀ {C₀ J C}, (∀ i j, C₀ i j ≠ 0 → m₀ i j ≠ 0) →
      N.IsExchange s Z (N.inFrame l.1.1.1) (N.inFrame l'.1.1.1) C₀ β β' J C →
        ArePartnerPaths ((Q.datum v).besideStrip Z β) ((Q'.datum v').besideStrip Z β') J C
          (a.path (Z.M / Z.r)) (a'.path (Z.M / Z.r)) := by
  have h := hl.exists_line hN.isStripSize hk
  have h' := hl'.exists_line hN.isStripSize hk
  obtain ⟨Λ, hΛ, h1, h2, h3, h4⟩ := h
  obtain ⟨Λ', hΛ', h1', h2', h3', h4'⟩ := h'
  have h5 : Λ.AgreesWith Λ' m₀ :=
    Λ.agreesWith Λ' hN.right_add_le fun i j hij => ⟨hm i j hij, fun p hp => by
      rw [ExactField.direction_vector, ExactField.direction_vector, hd i j hij p hp]⟩
  have h6 : Λ.AgreesWith Λ' 1 := Λ.agreesWith Λ' hN.right_add_le fun i j hij => by
    rw [not_imp_comm.1 Matrix.one_apply_ne hij]
    exact ⟨rfl, fun p _ => by rw [ExactField.direction_vector, ExactField.direction_vector]⟩
  rw [← h2] at hS
  rw [← h2'] at hS'
  have e1 := hΛ.turn_eq h1 hl.form_eq
  have e1' := hΛ'.turn_eq h1' hl'.form_eq
  have e2 : Λ.base = N.inFrame l.1.1.1 := ExactField.eq_of_form_eq Λ.surface.frame_first rfl
  have e2' : Λ'.base = N.inFrame l'.1.1.1 := ExactField.eq_of_form_eq Λ'.surface.frame_first rfl
  have h7 := hΛ'.contMDiff_turn hN hH hs hA isProfile_vortexProfile h6
  obtain ⟨⟨c1, c2, c, hc, hc1⟩, c1', c2', c', hc', hc1'⟩ := h7
  filter_upwards [Real.tendsto_sqrt_atTop.eventually
    (hΛ.eventually_arePartnerPaths hΛ' hP hN hH hs hA h6 h5 hS hS' h4 h4'),
    Real.tendsto_sqrt_atTop.eventually h4.eventually_contMDiff,
    Real.tendsto_sqrt_atTop.eventually h4'.eventually_contMDiff, hl.isStationary, hl'.isStationary,
    eventually_ge_atTop 0] with r h8 hX hX' hx hx' hr
  intro V V' _ _ _ _ Q Q' v v' β β' t t' a a' hQ hQ' hβ hβ' hi hi' h0 h0' ha ha' hT hT' C₀ J C hC
    hJ
  obtain ⟨ha, hp⟩ := ha
  obtain ⟨ha', hp'⟩ := ha'
  have ho := areOpposite_frame ha hQ
  have ho' := areOpposite_frame ha' hQ'
  rw [h0, wholeTurn_zero, ← congrFun e1 0, ← e2] at hp
  rw [h0', wholeTurn_zero, ← congrFun e1' 0, ← e2'] at hp'
  have f1 := hp.isMovedEnd ho hi c1 c2 hc hc1 hx.smooth hr hX.1 hX.2
  have f1' := hp'.isMovedEnd ho' hi' c1' c2' hc' hc1' hx'.smooth hr hX'.1 hX'.2
  replace f1 := f1 hT
  replace f1' := f1' hT'
  have t1 : (fun _ => Λ.turn 0) = Λ.turn := by rw [e1]
  have t1' : (fun _ => Λ'.turn 0) = Λ'.turn := by rw [e1']
  rw [← h2, t1] at f1
  rw [← h2', t1'] at f1'
  rw [← e2, ← e2'] at hJ
  exact h8 ho ho' hβ hβ' hi hi' f1 f1' hC hJ

end Ends

end SeibergWitten.HeegaardPlug
