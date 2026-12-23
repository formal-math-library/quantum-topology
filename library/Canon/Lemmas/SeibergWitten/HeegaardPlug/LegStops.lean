/-
The monopoles of a leg at its stops.
-/
import Canon.Lemmas.MonopoleFloer.Levels.OnlyMonopoles
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CommonSigns
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LabelEnds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LabelSet
import Canon.Lemmas.SeibergWitten.HeegaardPlug.OppositeMonopole
import Canon.Lemmas.SeibergWitten.HeegaardPlug.OwnEnds
import Canon.Lemmas.SeibergWitten.VortexSurface.UnturnedCurves

/-!
# The monopoles of a leg at its stops

A leg of fields begins at one stop and ends at another one. There its monopoles and their ends meet
the reference monopoles of the stops.

## Main results

* `SeibergWitten.HeegaardPlug.exists_gaugeField_eq_oppositeField`: **the monopole of a leg at a stop
  is a gauge transform of the monopole of the stop.**
* `SeibergWitten.HeegaardPlug.AlignedField.StripLabel.IsPath.isStaticEnd`: the reference end of a
  static end without turns.
* `SeibergWitten.HeegaardPlug.AlignedField.IsOwnEnd.congr`: an end depends on the frame and on the
  field alone.
* `SeibergWitten.HeegaardPlug.AlignedField.IsEndCurve.eventually_mem_labelSet`: the monopoles of a
  static end have its label.
-/

open ContinuousLinearMap Filter FloerAnalysis HeegaardFloer Manifold MonopoleFloer Set
open FloerAnalysis.Orientation FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot
open SeibergWitten.VortexSurface UniformSpace
open scoped ContDiff Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

/-- The operators beside a strip, read backwards. -/
theorem FurtherProofs.MonopoleKnot.SliceDatum.arePartnerPaths_besideStrip {g : ℕ}
    {Z : StripSize g} {D D' : SliceDatum} {β : D.ZeroTerm} {β' : D'.ZeroTerm}
    (hβ : β.toLinearMap.IsSymmetric) (hi : (D.line (.const ℝ β)).IsInvertible)
    (hβ' : β'.toLinearMap.IsSymmetric) (hi' : (D'.line (.const ℝ β')).IsInvertible) {J C p p'}
    (h : ArePartnerPaths (greenSum Z.green (-D.green β)) (greenSum Z.green (-D'.green β')) J C p
      p') :
    ArePartnerPaths (D.besideStrip Z β) (D'.besideStrip Z β') J C p p' := by
  rw [besideStrip, besideStrip, D.adjoint_oppositeOperator_green hβ hi,
    D'.adjoint_oppositeOperator_green hβ' hi']
  exact h

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {m : Y → Fin 3 → ℝ} {r : ℝ}

/-- **The monopole of a leg at a stop** is a gauge transform of the monopole of this stop. -/
theorem exists_gaugeField_eq_oppositeField {X : DataPath Y V} {τ : ℝ → V}
    {S : Set (MonopoleFloer.Field Y)} {z : ℝ → MonopoleFloer.Field Y} (h : X.IsMonopolePath τ S z)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {G : ExactField o} (hd : X.direction = m)
    (hf : X.frame (τ t) = fun k y => -G.frame k y) (hF : X.form (τ t) = r • G.field)
    {x : MonopoleFloer.Field Y} (hx : IsStationary G.isFrame (fun y => G.vector (m y) y)
      (fun _ => (r • G.field, 0)) x) (hxS : oppositeField x ∈ S) :
    IsStationary G.isFrame (fun y => G.vector (m y) y) (fun _ => (r • G.field, 0))
      (oppositeField (z t)) ∧ ∃ g ∈ gaugeGroup Y,
        gaugeField G.isFrame (fun y => G.vector (m y) y) g x = oppositeField (z t) := by
  subst hd
  have ho := ExactField.areOpposite_smul hf X.direction r
  have h1 := ho.symm.isStationary G.isFrame (X.isLocalFrameOn (τ t)) hx
  have h2 : (X.datum (τ t)).perturbation = fun _ => (r • G.field, 0) := by
    rw [← hF]
    rfl
  obtain ⟨γ, hγ, h3⟩ := (h.1 t ht).2.2 _ hxS (by rw [h2]; exact h1)
  have h4 := ho.gaugeField (X.isLocalFrameOn (τ t)) G.isFrame γ (z t)
  have h5 : gaugeField (X.isLocalFrameOn (τ t)) (X.datum (τ t)).field γ (z t) = oppositeField x :=
    h3
  have h6 : gaugeField G.isFrame (fun y => G.vector (X.direction y) y) γ (oppositeField (z t)) =
    x := h4.trans ((congrArg oppositeField h5).trans (oppositeField_oppositeField x))
  have hu0 (y : Y) : G.vector (X.direction y) y ≠ 0 :=
    (congrFun ho.field y).symm ▸ neg_ne_zero.2 ((X.datum (τ t)).field_ne_zero y)
  refine ⟨?_, _, inv_mem_gaugeGroup hγ, h6 ▸ gaugeField_inv_gaugeField hu0 hγ _⟩
  have h7 := (h.1 t ht).2.1.1.toIsStationary
  rw [h2] at h7
  exact ho.isStationary (X.isLocalFrameOn (τ t)) G.isFrame h7

variable {E : AnalyticDiagram o} {or : E.Orientations} {c : OpenPartialHomeomorph E.Surface ℂ}
  {thin : Set (E.Surface × ℝ)} {T L w d : ℝ}
  {F : PlugField (-o) E.inclusion E.upper E.lower c thin T L} {A : Set Y} {H : Handle w d}
  {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ δ₀ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {Ω : StripSigns E or P ν δ₀} {n₀ k : ℕ}
  {s : FineScale w d}

/-- The end of a monopole depends on the frame and on the field alone. -/
theorem AlignedField.IsOwnEnd.congr {K K' : ExactField (-o)} {Q : DataPath Y V} {v : V}
    {β : (Q.datum v).ZeroTerm} {y : MonopoleFloer.Field Y} {x : (Q.datum v).Limit} {H₁ : Type}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    {a : MovedEnd H₁ (Completion (SmoothSection (Q.datum v).pairs))}
    (h : N.IsOwnEnd m r K β y x a) (hf : K.frame = K'.frame) (hF : K.field = K'.field) :
    N.IsOwnEnd m r K' β y x a := by
  have h2 : N.inFrame K' = N.inFrame K := ExactField.eq_of_form_eq hf.symm rfl
  refine ⟨hf ▸ h.frame_eq, hF ▸ h.isLimitAt, h.start_eq, fun θ => ?_⟩
  have h1 := h.isPairOperator θ
  rw [h2, ← hF]
  have h3 : ∀ {e e' : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
      {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ}
      {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      {ι : (ℝ → Y → SpinorPair) → SquarePaths H} {R : PathOperator H} {S A φ}, e = e' →
      IsPairOperator he (fun q => ∑ i, m q i • e i q) ι R S A φ →
      IsPairOperator he' (fun q => ∑ i, m q i • e' i q) ι R S A φ := by
    rintro e _ he he' H _ _ _ ι R S A φ rfl h
    exact h
  exact h3 hf h1

variable [MeasurableSpace Y] [BorelSpace Y]

omit [ConnectedSpace Y] in
/-- The monopoles of a static end have its label. -/
theorem AlignedField.IsEndCurve.eventually_mem_labelSet {e : StopEnd E}
    {X : EndCurve Y (E.genus + 1 - 1)} (h : N.IsEndCurve Ω s k m e X) {ε₁ : ℝ} (hε : F.IsFine ε₁) :
    ∀ᶠ r in atTop, oppositeField (X.monopole r) ∈ F.labelSet m ε₁ r e.2.1.1 e.2.2 := by
  filter_upwards [h.isStationary, h.hasLabel hε] with r h1 h2
  exact ⟨((X.monopole r).1, (√r)⁻¹ • (X.monopole r).2), ⟨h1.smooth.1,
    ((√r)⁻¹ • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp h1.smooth.2⟩, h2, fun y => by
      simp [oppositeField]⟩

/-- **The reference end of a static end** without turns. -/
theorem AlignedField.StripLabel.IsPath.isStaticEnd {l : N.StripLabel Ω s n₀ m} {Q : DataPath Y V}
    {v : V} {Z : StripSize (E.genus + 1 - 1)} {β : (Q.datum v).ZeroTerm} {t : (Q.datum v).Limit}
    {a : MovedEnd (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β)
      (Completion (SmoothSection (Q.datum v).pairs))} (h : l.IsPath Q v Z r β t a) (hl : l.1.2 = 0)
    (hf : l.curve.form = l.1.1.1.field) :
    l.curve.curve.IsStaticEnd l.1.1.1.isFrame (fun y => l.1.1.1.vector (m y) y) Z vortexProfile
      Z.cutoff √r (fun y => imQ ((l.curve.monopole r).1 y)) (l.curve.monopole r).2
      (fun V => (Q.datum v).oppositePath 1 (turnBack (fun _ => N.exchangeUnit l.1.1.1.field)
        (N.exchangeUnit (N.inFrame l.1.1.1).field) 1 V)) (oppositeOperator ((Q.datum v).green β))
      a.toCoupledEnd := by
  borelize Y
  have h1 := h.2.isStaticEnd
  have h2 : N.wholeTurn 0 = 1 := funext fun _ => congrFun middleTurn_zero _
  rw [hl, h2, WideCurve.turned_one, hf] at h1
  exact h1

end SeibergWitten.HeegaardPlug
