/-
The ends of operators at monopoles along a leg of fields.
-/
import Canon.Lemmas.MonopoleFloer.Levels.MovingEnds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LabelPaths
import Canon.Lemmas.SeibergWitten.HeegaardPlug.OwnEnds

/-!
# Turned parts of order zero

A monopole of an exact field belongs to a part of order zero of the linearised equations. This part
turns with the one-forms, from the direction of the field to that of the plug. With any couplings
the turned parts make the end of the monopole. If this is done for the couplings of a static end, it
is the path of this end again.

## Main definition

* `SeibergWitten.HeegaardPlug.AlignedField.IsTurnedPart`: the parts of order zero of a monopole,
  which turn to the direction of the plug.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.IsTurnedPart.isOwnEnd`: **the end of the monopole.**
* `SeibergWitten.HeegaardPlug.AlignedField.StripLabel.IsPath.moved`: the path of a static end.
-/

open FloerAnalysis HeegaardFloer Manifold MeasureTheory MonopoleFloer Set
open FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot SeibergWitten.VortexSurface
open SymmetricProductSpace UniformSpace
open scoped BoundedContinuousFunction ContDiff Matrix Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {Q : DataPath Y V} {m : Y → Fin 3 → ℝ} {r : ℝ}

section Turned

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {ι : S → Y}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {T L w d : ℝ} {thin : Set (S × ℝ)}
  {F : PlugField o ι a b c thin T L} {A : Set Y} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}

/-- **The parts of order zero at the limit `x`** of a monopole of the field `G`, which turn from the
direction of `G` to that of `N`. -/
structure AlignedField.IsTurnedPart (N : AlignedField F A H P ν ε δ μ B) (G : ExactField o) {v : V}
    (x : (Q.datum v).Limit) {T₀ T₁ : C(Y, SpinorPair →L[ℝ] SpinorPair)} (T : Path T₀ T₁) :
    Prop where
  term_eq : x.term = (Q.datum v).fieldTerm T₀
  apply_eq (θ : unitInterval) (y : Y) : T θ y = (Q.datum v).turnedPart (N.exchangeUnit G.field)
    (N.exchangeUnit (N.inFrame G).field) T₀ θ y

/-- **The end of the monopole** `y`, with any couplings `s`. -/
theorem AlignedField.IsTurnedPart.isOwnEnd {N : AlignedField F A H P ν ε δ μ B} {G : ExactField o}
    {v v₀ : V} {x : (Q.datum v).Limit} {T₀ T₁ : C(Y, SpinorPair →L[ℝ] SpinorPair)} {T : Path T₀ T₁}
    (hT : N.IsTurnedPart G x T) (hB : 1 / 10 < B) (hH : H.core < B)
    (h0 : ∀ y, G.field y = 0 → N.field y = 0) {κ : ℝ} (hκ : 0 < κ)
    (h : ∀ y, κ ≤ 1 + N.exchangeUnit (N.inFrame G).field y ⬝ᵥ N.exchangeUnit G.field y)
    (hQ : Q.direction = m) (hv : Q.frame v = fun k y => -G.frame k y) {β : (Q.datum v).ZeroTerm}
    (hβ : ((Q.datum v).line (.const ℝ β)).IsInvertible) {y : MonopoleFloer.Field Y}
    (hx : (Q.datum v).IsLimitAt (r • G.field) (reverseField (fun _ => y) 0) x) {H₁ : Type}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    (s : CoupledEnd H₁ (Completion (SmoothSection (Q.datum v₀).pairs))) :
    N.IsOwnEnd m r G β y x
      (s.moved (Q.sliceChange v₀ v).toContinuousLinearMap (Q.partPath β T)) :=
  AlignedField.isOwnEnd_of_terms_eq hQ hβ (contMDiff_exchangeUnit hB hH G.contMDiff h0)
    (contMDiff_exchangeUnit hB hH (N.inFrame G).contMDiff fun _ =>
      (ExactField.field_eq_zero_iff (F := N.toExactField) (G := N.inFrame G) rfl).1) hκ h hT.term_eq
    hv hx (congrArg (β - ·) hT.term_eq).symm fun θ => ⟨T θ, rfl, hT.apply_eq θ⟩

end Turned

section Label

/-- Equal frames. -/
private theorem isPairOperator_congr {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {e e' : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ}
    {u u' : (y : Y) → TangentSpace (𝓡 3) y} (h : e = e') (hu : u = u') {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    {ι : (ℝ → Y → SpinorPair) → SquarePaths K} {R : PathOperator K} {b : ℝ →ᵇ K →L[ℝ] K}
    {A φ : ℝ → Y → ℍ[ℝ]} (h' : IsPairOperator he u ι R b A φ) :
    IsPairOperator he' u' ι R b A φ := by
  subst h hu
  exact h'

variable [MeasurableSpace Y] [BorelSpace Y] {E : AnalyticDiagram o} {or : E.Orientations}
  {c : OpenPartialHomeomorph E.Surface ℂ} {thin : Set (E.Surface × ℝ)} {T L w d : ℝ}
  {F : PlugField (-o) E.inclusion E.upper E.lower c thin T L} {A : Set Y} {H : Handle w d}
  {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ δ₀ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {Ω : StripSigns E or P ν δ₀} {n₀ : ℕ} {s : FineScale w d}

/-- **The path of a static end** does not change if its terms are the turned parts of its monopole.
-/
theorem AlignedField.StripLabel.IsPath.moved {l : N.StripLabel Ω s n₀ m} {v : V}
    {Z : StripSize (E.genus + 1 - 1)} {β : (Q.datum v).ZeroTerm} {x : (Q.datum v).Limit} {a}
    (h : l.IsPath Q v Z r β x a) {G : ExactField (-o)} (hG : l.1.1.1.frame = G.frame)
    (hf : l.curve.form = G.field) {γ₀ γ₁ : (Q.datum v).ZeroTerm} {γ : Path γ₀ γ₁}
    (ha : N.IsOwnEnd m r G β (l.curve.monopole r) x
      (a.toCoupledEnd.moved (Q.sliceChange v v).toContinuousLinearMap γ)) :
    l.IsPath Q v Z r β x (a.toCoupledEnd.moved (Q.sliceChange v v).toContinuousLinearMap γ) := by
  have h1 : (Q.sliceChange v v).toContinuousLinearMap = .id ℝ _ := ContinuousLinearMap.ext fun f =>
    (Q.sliceChange v v).injective (Q.sliceChange_sliceChange v v v f)
  have h2 : N.inFrame G = N.inFrame l.1.1.1 := ExactField.eq_of_form_eq hG.symm rfl
  have h3 (θ : unitInterval) : IsPairOperator l.1.1.1.isFrame (fun y => l.1.1.1.vector (m y) y)
      (fun V => (Q.datum v).oppositePath 1 (turnBack (fun _ => N.exchangeUnit l.curve.form)
        (N.exchangeUnit (N.inFrame l.1.1.1).field) θ V)) (oppositeOperator ((Q.datum v).green β))
      (.const ℝ (γ θ)) (fun _ y => imQ ((l.curve.monopole r).1 y))
      fun _ => (l.curve.monopole r).2 := by
    rw [hf, ← h2]
    exact isPairOperator_congr hG.symm (by simp only [ExactField.vector, hG]) (ha.isPairOperator θ)
  have h4 := h3 1
  rw [γ.target] at h4
  refine ⟨h.1, h.2.isLimitAt, ha.start_eq, h3, h.2.isStaticEnd.isStatic,
    h.2.isStaticEnd.stripTerm_eq, h4, ?_⟩
  have h5 : (Q.sliceChange v v).toContinuousLinearMap ∘L a.n = a.n := by rw [h1]; rfl
  have h6 : (Q.sliceChange v v).toContinuousLinearMap ∘L a.n' = a.n' := by rw [h1]; rfl
  change WideCurve.IsNearCoupling _ _ _ _ _ _ _ _ _ _ _
    (ContinuousLinearMap.compLpL 2 volume (_ ∘L a.n))
    (ContinuousLinearMap.compLpL 2 volume (_ ∘L a.n')) _
  rw [h5, h6]
  exact h.2.isStaticEnd.isNearCoupling

end Label

end SeibergWitten.HeegaardPlug
