/-
The official signs of late solutions near a holomorphic curve, from one copy of a partner.
-/
import Canon.Lemmas.MonopoleFloer.Signs.OfficialSums
import Canon.Lemmas.SeibergWitten.VortexSurface.BesideCopies
import Canon.Lemmas.SeibergWitten.VortexSurface.BoundedEnds
import Canon.Lemmas.SeibergWitten.VortexSurface.ExchangedTurns
import Canon.Lemmas.SeibergWitten.VortexSurface.LateSigns
import Canon.Lemmas.SeibergWitten.VortexSurface.SharedSigns
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.Order.EventuallyMono

/-!
# The signs of late solutions beside a partner

A holomorphic curve is exchanged with a partner. At late scales there are exact solutions near the
curve. Their operators are coupled with the strip of the curve. If the two ends of these operators
have a sign beside one copy of the partner, then we find the official sign of the solution: it is
the sign of the equations on the strip, times the sign of the ends. To find the sign of the ends we
may use that they are bounded.

## Main definitions

* `SeibergWitten.VortexSurface.Partner.AreLinear`: columns become complex linear beside a partner.
* `SeibergWitten.VortexSurface.WideCurve.HasSharedSigns`: the official sign of a line, from the
  sign of its ends.

## Main results

* `SeibergWitten.VortexSurface.exists_hasSharedSigns`: **late solutions near a holomorphic curve**
  have such signs.
-/

open ContinuousLinearMap (adjoint)
open FloerAnalysis Filter Manifold MeasureTheory MonopoleFloer Set Topology UniformSpace
open FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot SeibergWitten.VortexLine
open scoped BoundedContinuousFunction ContDiff Matrix Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

variable {g : ℕ}

/-- **The columns `G` become complex linear** beside each copy of the partner `Q`. -/
def Partner.AreLinear {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
    [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (v : ℝ → Y → Fin 3 → ℝ) (Z : StripSize g) (f : ℂ → ℝ)
    {m : ℕ} (G : Fin m → ℝ → ℝ → Y → SpinorPair) (Q : Partner Y g) : Prop :=
  ∀ ε > 0, ∀ᶠ ρ in atTop, ∀ {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']
    {ι : (ℝ → Y → SpinorPair) → SquarePaths H} {R : PathOperator H}
    {ι' : (ℝ → Y → SpinorPair) → SquarePaths H'} {R' : PathOperator H'} {η : Fin g → ℝ → ℝ}
    {s : CoupledEnd (IntervalFunctions g Z.α Z.β) H'} {B J C},
    (∀ V V', IsTestField univ V → IsTestField univ V' →
      ⟪ι V, ι V'⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, V' p.1 p.2⟫ ∂(volume.prod (frameVolume e))) →
    Q.IsCopy v he u Z f η ρ ι R ι' R' s B J C →
      AreLinearColumns J ε fun i => (lpProd _ _ volume).symm
        ((lpProd _ H volume).symm (0, ι (G i ρ)), 0)

/-- If there is no column, nothing is to be shown. -/
theorem Partner.areLinear_zero {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
    [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (v : ℝ → Y → Fin 3 → ℝ) (Z : StripSize g) (f : ℂ → ℝ)
    (G : Fin 0 → ℝ → ℝ → Y → SpinorPair) (Q : Partner Y g) : Q.AreLinear he u v Z f G := by
  intro ε hε
  refine .of_forall fun ρ => ?_
  intro H H' _ _ _ _ _ _ ι R ι' R' η s B J C _ _ y
  simp only [Finset.univ_eq_empty, Finset.sum_empty, map_zero, add_zero, norm_zero]
  positivity

/-- **One line along the curve `X` has the sign of the operator `S`** on the strip, beside each copy
of the partner `Q`: it has operators, whose ends are bounded by `K` beside a copy, and if the ends
have the sign `c` there, then the official sign of the line is that of `S`, times `c`. -/
def WideCurve.HasSharedSigns {D : SliceDatum} {e : Fin 3 → (y : D.Slice) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : D.Slice) → TangentSpace (𝓡 3) y) (Z : StripSize g) (f : ℂ → ℝ) (ξ : Fin g → ℝ → ℝ)
    (τ K r : ℝ) (χ : ℂ → ℝ) (ε : ℝ) {n : ℕ} (b₀ : Fin n → ℝ → ℝ) (η : Fin n → D.Slice → Fin 3 → ℝ)
    (A φ : ℝ → D.Slice → ℍ[ℝ]) (z : ℝ → MonopoleFloer.Field D.Slice)
    (v : ℝ → D.Slice → Fin 3 → ℝ) (x x' : D.Slice → Fin 3 → ℝ) (Q : Partner D.Slice g) {p q : ℕ}
    (S : SquarePaths (IntervalFunctions g Z.α Z.β) × (Fin p → ℝ) →L[ℝ]
      SquarePaths (IntervalFunctions g Z.α Z.β) × (Fin q → ℝ)) (X Xs Xt : WideCurve D.Slice g) :
    Prop :=
  ∀ {u₁ : (y : D.Slice) → TangentSpace (𝓡 3) y}, direction he u₁ = direction he u →
    AreOpposite e D.frame u₁ D.field 0 0 →
  ∀ {ρ}, D.IsLimitLine ρ → ∀ {β : D.ZeroTerm} {𝓛 : Type}
    {β₁ : 𝓛 → IntervalFunctions g Z.α Z.β →L[ℝ] IntervalFunctions g Z.α Z.β} {σ₁ τ₀},
    D.AreEndSigns β ρ Z.green β₁ σ₁ τ₀ →
  ∀ {w' : ℝ → D.Slice → Fin 3 → ℝ} {T : ℝ} {left right : MonopoleFloer.Field D.Slice}
    {γ : D.Slice → ℂ}, γ ∈ gaugeGroup D.Slice →
  let path t := gaugeField D.isLocalFrameOn D.field γ (reverseField z t)
  D.IsRigidLine w' T (fun i t => b₀ i (-t)) η left right path →
  ∀ {s₀ t₀ : D.Limit}, D.IsLimitAt (w' (-T)) left s₀ → D.IsLimitAt (w' T) right t₀ →
  let R : PathOperator (Completion (SmoothSection D.pairs)) := oppositeOperator (D.green β)
  let κ := Z.M / Z.r
  ∃ k s t b W N N', k ∈ gaugeGroup D.Slice ∧ (∀ y ∈ tsupport Q.first.cosine, k y = 1) ∧
    s.start = β - t₀.term ∧ t.start = β - s₀.term ∧
    WideCurve.HasOperators he u Z f ξ τ r χ ε (fun i => clockField he (b₀ i) (η i)) A φ β k v x x'
      Q.first.v s t b W N N' X Xs Xt ∧
    ∀ {H' : Type} [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']
      {ι' : (ℝ → D.Slice → SpinorPair) → SquarePaths H'} {R' : PathOperator H'}
      {s' : CoupledEnd (IntervalFunctions g Z.α Z.β) H'} {B J C},
      Q.IsCopy v he u Z f ξ r (fun V => D.oppositePath k (turnBack v Q.first.v 1 V)) R ι' R' s' B J
        C → IsGreen R' →
        (∀ y, y = s.toCoupledEnd ∨ y = t.toCoupledEnd → IsBoundedEnd K Z.green R
          (greenSum Z.green (adjoint R')) J C κ y (s'.path κ 1)) ∧
        ∀ {l l' : 𝓛} {c : ℤˣ}, s.β₁ = β₁ l → t.β₁ = β₁ l' →
          IsRatioBeside 1 (greenSum Z.green (adjoint R)) (greenSum Z.green (adjoint R')) J C
            (s.path κ) (t.path κ) (s'.path κ 1) (τ₀ (l, t₀) (l', s₀)) c →
          D.HasClockSign ρ (fun i t => b₀ i (-t)) η s₀ t₀ path
            (frameSign (Pi.basisFun ℝ (Fin n)) * (-1) ^ n * (σ₁ l l' S * c))

/-- **Late solutions near a holomorphic curve have the sign of their strip**, beside each copy of
the partner. -/
theorem exists_hasSharedSigns (m : ℕ) (B : StripBounds) {f : ℂ → ℝ} (hf : IsProfile (1 / 2) f) :
    HoldsForStrips (g := g) B fun Z ξ χ C => ∀ {Y : Type} [TopologicalSpace Y]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y]
      [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y] [BorelSpace Y]
      {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
      {u : (y : Y) → TangentSpace (𝓡 3) y} {n : ℕ} {θ : ℝ → Y → ℝ}
      {G : Fin m → ℝ → ℝ → Y → SpinorPair} {b₀ : Fin n → ℝ → ℝ} {η : Fin n → Y → Fin 3 → ℝ}
      {A φ : ℝ → ℝ → Y → ℍ[ℝ]} {z : ℝ → ℝ → MonopoleFloer.Field Y} {X Xs Xt : WideCurve Y g}
      {Q : Partner Y g} {v : ℝ → Y → Fin 3 → ℝ} {x x' : Y → Fin 3 → ℝ} {p q : ℕ}
      {S : SquarePaths (IntervalFunctions g Z.α Z.β) × (Fin p → ℝ) →L[ℝ]
        SquarePaths (IntervalFunctions g Z.α Z.β) × (Fin q → ℝ)}, X.Z = C →
      X.HasLine he u Z f θ G (fun _ i => clockField he (b₀ i) (η i)) A φ z →
      X.HasPartner he u v Z f θ G A φ Q → X.IsEnd he u Z (-1) Xs → X.IsEnd he u Z 1 Xt →
      (∀ i s, Convex ℝ (Q.first.handle i s).source) →
      (∀ y, Tendsto (fun t => v t y) atBot (𝓝 (x y))) →
      (∀ y, Tendsto (fun t => v t y) atTop (𝓝 (x' y))) →
      (greenOperator Z.green (.const ℝ (Xs.stripTerm Z 0))).IsInvertible →
      (greenOperator Z.green (.const ℝ (Xt.stripTerm Z 0))).IsInvertible →
      (Q.firstCopy he u v θ A φ X).HasMildChange → Q.toCurveCopy.HasMildChange →
      Q.AreLinear he u v Z f G →
      (∃ ε > 0, ∀ᶠ r in atTop, ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
        (P : DataPath Y V) (a : V), WideCurve.HasStripSign (D := P.datum a) he u v Z f ξ χ ε r m
          (fun i => (clockField he (b₀ i) (η i) : ℝ → Y → SpinorPair)) (A r) (φ r) Q S X) →
      ∃ τ ∈ Ioc (0 : ℝ) (1 / 64), ∃ K, ∃ ε > 0, ∀ᶠ r in atTop,
        ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (P : DataPath Y V) (a : V),
          WideCurve.HasSharedSigns (D := P.datum a) he u Z f ξ τ K r χ ε b₀ η (A r) (φ r) (z r) v x
            x' Q S X Xs Xt := by
  refine (exists_hasSignedOperators m B hf).mono₃ (exists_isBoundedEnd m B hf)
    (exists_isBesideCopies m B hf) ?_
  intro Z ξ χ C hξ f₁ f₂ f₃ Y _ _ _ _ _ _ _ _ e he u n θ G b₀ η A φ z X Xs Xt Q v x x' p q S hXC hX
    hQ hs ht hcore hx hx' hsi hti hm hm' hG hS
  borelize Y
  have hE := hQ.isExchangeable
  refine (f₁ hXC hX hQ hs ht hcore hx hx').elim fun τ h₁ => (f₂ hXC hX hQ hm hm').elim fun ε₁ h₂ =>
    (f₃ hXC hX hQ).elim fun ε₂ h₃ => (h₂.2 hs hsi).elim fun K₁ h₄ => (h₂.2 ht hti).elim fun K₂ h₅ =>
      hS.elim fun ε₃ h₆ => hE.exists_le_dotProduct.elim fun c hc => ?_
  have hε := lt_min h₂.1 h₃.1
  refine ⟨τ, h₁.1, max K₁ K₂, _, lt_min hε h₆.1, ?_⟩
  refine Eventually.mono₃ (h₄ (max K₁ K₂) (le_max_left ..)) (h₅ (max K₁ K₂) (le_max_right ..))
    ((h₁.2 _ (lt_min hε h₆.1)).and (h₆.2.and (h₃.2.and (hG _ hε)))) fun r r₁ r₂ r₃ => ?_
  intro V _ _ P a u₁ hu₁ ho ρ hρ β 𝓛 β₁ σ₁ τ₀ hτ w' T left right γ hγ path hpath s₀ t₀ hs₀ ht₀ R κ
  refine hτ.2.elim fun σ hσ => ?_
  refine Exists₃.imp (fun k s t => Exists₃.imp fun b W N => .imp fun N' h₅ => ⟨h₅.1, h₅.2.1,
    h₅.2.2.1, h₅.2.2.2.1, h₅.2.2.2.2.1, fun {H' _ _ _ ι' R' s' B' J C'} hcopy hR' => ?_⟩)
      (r₃.1 P a hu₁ ho hρ hτ.1 hσ.1 hγ hpath hs₀ ht₀)
  have hop := h₅.2.2.2.2.1
  have hR : IsGreen R := ((P.datum a).isGreen_green hτ.1).opposite
  let A' i := (P.datum a).oppositePath k (turnBack v Q.first.v 1 (G i r))
  have hA' (i) : ‖A' i - (P.datum a).oppositePath k (turnBack v Q.first.v 1 (G i r))‖ = 0 := by
    simp [A']
  have hT {l : Filter ℝ} (hl : l = atTop ∨ l = atBot) {x : Y → Fin 3 → ℝ}
      (hx : ∀ y, Tendsto (fun t => v t y) l (𝓝 (x y))) (V V' : ℝ → Y → SpinorPair)
      (hV : IsTestField univ V) (hV' : IsTestField univ V') :
      ⟪(P.datum a).oppositePath k (turnBack (fun _ => x) Q.first.v 1 V),
        (P.datum a).oppositePath k (turnBack (fun _ => x) Q.first.v 1 V')⟫ =
          ∫ p : ℝ × Y, ⟪V p.1 p.2, V' p.1 p.2⟫ ∂(volume.prod (frameVolume e)) := by
    have : l.NeBot := by rcases hl with rfl | rfl <;> infer_instance
    have h1 := (hE.isSteady_turn.tendsSmoothly he hl hx).1
    have h2 (y : Y) : c ≤ 1 + Q.first.v y ⬝ᵥ x y := ge_of_tendsto
      ((((continuous_const.dotProduct continuous_id).const_add 1).tendsto (x y)).comp (hx y))
        (.of_forall fun t => hc.2 t y)
    have h3 : SliceDatum.IsTurned (P.datum a) k 0 (fun _ => x) Q.first.v :=
      ⟨h₅.1, contMDiff_const, h1.comp contMDiff_snd, hE.contMDiff_unitField,
        fun _ y => hc.1.trans_le (h2 y), fun h => absurd rfl h⟩
    exact h3.inner_oppositePath he ho hV hV'
  have hcol := r₃.2.2.2 (fun _ _ => hop.inner_eq) hcopy
  have hline := { hop with isNearCoupling := hop.isNearCoupling.mono (min_le_left ..) }
    |>.isCoupledLine r₃.2.2.1 (min_le_right ..) hcopy (a := A') (fun i => (hA' i).trans_le h₃.1.le)
      (hcol.mono (min_le_right ..))
  have h6 (y) (hy : y = s.toCoupledEnd ∨ y = t.toCoupledEnd) : IsBoundedEnd (max K₁ K₂) Z.green R
      (greenSum Z.green (adjoint R')) J C' κ y (s'.path κ 1) := by
    refine hop.eventually_isLineEnd.exists.elim fun T hend => hy.elim (fun hy => ?_) fun hy => ?_
    · exact r₁ (fun _ _ => hop.inner_eq) (hT (.inr rfl) hx) hop.isPairOperator
        (hop.isNearCoupling.mono ((min_le_left ..).trans (min_le_left ..))) hcopy A'
        (fun i => (hA' i).trans_le h₂.1.le) (hcol.mono (min_le_left ..)) hR hR' hline (.inl hy)
        (hy ▸ hend.1.isStaticEnd) (hy ▸ s.terms.target ▸ hend.1.isInvertible 1)
    · exact r₂ (fun _ _ => hop.inner_eq) (hT (.inl rfl) hx') hop.isPairOperator
        (hop.isNearCoupling.mono ((min_le_left ..).trans (min_le_left ..))) hcopy A'
        (fun i => (hA' i).trans_le h₂.1.le) (hcol.mono (min_le_left ..)) hR hR' hline (.inr hy)
        (hy ▸ hend.2.isStaticEnd) (hy ▸ t.terms.target ▸ hend.2.isInvertible 1)
  refine ⟨h6, fun {l l' c'} hl hl' hc' => ?_⟩
  have h7 := r₃.2.1 P a
    { hop with isNearCoupling := hop.isNearCoupling.mono (min_le_right ..) } hcopy hσ.2
      (l := (l, t₀)) (l' := (l', s₀)) hl.symm hl'.symm h₅.2.2.1.symm h₅.2.2.2.1.symm fun _ _ => hc'
  -- the sign on the strip is one or minus one
  have h8 := Int.isUnit_mul_self (isUnit_of_mul_isUnit_left (h7 ▸ Units.isUnit _))
  convert h₅.2.2.2.2.2 using 2
  rw [← h7, ← mul_assoc, h8, one_mul]

end SeibergWitten.VortexSurface
