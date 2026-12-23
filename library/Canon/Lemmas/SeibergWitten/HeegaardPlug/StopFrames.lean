/-
The signs of pairs of static ends see the frames of the data, but not their one-forms.
-/
import Canon.Lemmas.MonopoleFloer.Levels.ConstantPerturbation
import Canon.Lemmas.MonopoleFloer.Signs.OfficialSigns
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CommonSigns

/-!
# The signs of static ends for other one-forms

The signs of pairs of static ends belong to two data on a manifold. Each static end has its own
one-form, so the one-forms of the data do not matter.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.AreStopSigns.congr`: **data with the same frames** have
  the same signs.
-/

open ContinuousLinearMap FloerAnalysis HeegaardFloer Manifold MeasureTheory MonopoleFloer
open FloerAnalysis.Orientation FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot
open SeibergWitten.VortexSurface UniformSpace
open scoped ContDiff Manifold

noncomputable section

set_option maxSynthPendingDepth 3

/-- Official signs of ends do not see the perturbation. -/
private theorem FurtherProofs.MonopoleKnot.SliceDatum.areEndSigns_perturb (D : SliceDatum)
    {q : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
    (hq : IsTame D.isLocalFrameOn D.field q) {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {𝓛 : Type*} (β : D.ZeroTerm)
    (ρ : D.Limit → D.Limit → BorderFunction D.spinc.pairs.jets
      (Lp PairSpace 2 D.metric.cylinder.volume)) (R : PathOperator H) (b : 𝓛 → H →L[ℝ] H) (σ) :
    (D.perturb hq).AreEndSigns β ρ R b σ = D.AreEndSigns β ρ R b σ := by
  have h : IsPathLine (D := D.perturb hq) β ρ = IsPathLine (D := D) β ρ := funext fun _ => propext
    ⟨fun h => ⟨h.isGreenLine, h.apply_eq⟩, fun h => ⟨h.isGreenLine, h.apply_eq⟩⟩
  funext τ₀
  exact congrArg (fun p : (_ → Prop) => (D.line (.const ℝ β)).IsInvertible ∧ ∃ σ', p σ' ∧
    AreAdjointSums (one_mul (1 : ℝ)) R (oppositeOperator (D.green β)) (fun l : 𝓛 × D.Limit => b l.1)
      (fun l => β - l.2.term) (fun l m => σ l.1 m.1) (fun l m => oppositeSigns σ' l.2 m.2) τ₀) h

namespace SeibergWitten.HeegaardPlug

section Rest

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V V' : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V']

/-- The frame at `v`, without one-form. -/
private abbrev atRest (Q : DataPath Y V) (v : V) : DataPath Y where
  frame _ := Q.frame v
  isLocalFrameOn _ := Q.isLocalFrameOn v
  contMDiff_frame i j := (contMDiff_frameMatrix (Q.isLocalFrameOn v) (Q.isLocalFrameOn v) i j).comp
    contMDiff_snd
  direction := Q.direction
  contMDiff_direction := Q.contMDiff_direction
  direction_ne_zero := Q.direction_ne_zero
  form := 0
  contMDiff_form := contMDiff_const
  isTame _ := (Q.datum v).unperturbed.isTame

private theorem rest_eq {Q : DataPath Y V} {Q₁ : DataPath Y V'} {v : V} {v₁ : V'}
    (hf : Q₁.frame v₁ = Q.frame v) (hd : Q₁.direction = Q.direction) :
    atRest Q v = atRest Q₁ v₁ := by
  unfold atRest
  congr 1
  · rw [hf]
  · rw [hd]

end Rest

namespace AlignedField

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {E : AnalyticDiagram o} {or : E.Orientations}
  {c : OpenPartialHomeomorph E.Surface ℂ} {thin : Set (E.Surface × ℝ)} {T L w d : ℝ}
  {F : PlugField (-o) E.inclusion E.upper E.lower c thin T L} {A : Set Y} {H : Handle w d}
  {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ δ₀ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {Ω : StripSigns E or P ν δ₀} {n₀ : ℕ} {s : FineScale w d}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {Q Q' : DataPath Y V} {v : V}
  {Z : StripSize (E.genus + 1 - 1)} {m : Y → Fin 3 → ℝ} {r : ℝ}

omit [MeasurableSpace Y] [BorelSpace Y] in
private theorem IsExchange.of_rest {G G' : ExactField (-o)} {C} {β : (Q.datum v).ZeroTerm}
    {β' : (Q'.datum v).ZeroTerm} {J K} (h : N.IsExchange s Z G G' C (Q := atRest Q v)
      (Q' := atRest Q' v) (z := 0) (z' := 0) β β' J K) :
    N.IsExchange s Z G G' C β β' J K := by
  obtain ⟨⟨h1, h2, h3, ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9⟩, h5, h6, h7⟩, hJ, hC⟩ := h
  exact ⟨⟨h1, h2, h3, ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9⟩, h5, h6, h7⟩, hJ, hC⟩

omit [MeasurableSpace Y] [BorelSpace Y] in
private theorem IsExchange.rest {G G' : ExactField (-o)} {C} {β : (Q.datum v).ZeroTerm}
    {β' : (Q'.datum v).ZeroTerm} {J K} (h : N.IsExchange s Z G G' C β β' J K) :
    N.IsExchange s Z G G' C (Q := atRest Q v) (Q' := atRest Q' v) (z := 0) (z' := 0) β β' J K := by
  obtain ⟨⟨h1, h2, h3, ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9⟩, h5, h6, h7⟩, hJ, hC⟩ := h
  exact ⟨⟨h1, h2, h3, ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9⟩, h5, h6, h7⟩, hJ, hC⟩

private theorem StripLabel.IsPath.of_rest {l : N.StripLabel Ω s n₀ m} {β : (Q.datum v).ZeroTerm}
    {t a} (h : l.IsPath (atRest Q v) 0 Z r β t a) : l.IsPath Q v Z r β t a := by
  obtain ⟨h, h1, h2, h3, h4⟩ := h
  exact ⟨h, h1, h2, h3, h4⟩

private theorem StripLabel.IsPath.rest {l : N.StripLabel Ω s n₀ m} {β : (Q.datum v).ZeroTerm} {t a}
    (h : l.IsPath Q v Z r β t a) : l.IsPath (atRest Q v) 0 Z r β t a := by
  obtain ⟨h, h1, h2, h3, h4⟩ := h
  exact ⟨h, h1, h2, h3, h4⟩

private theorem AreEndNumbers.rest {β : (Q.datum v).ZeroTerm} {β' : (Q'.datum v).ZeroTerm}
    {J K E' S} (h : N.AreEndNumbers Ω n₀ s m r Z Q Q' v β β' J K E' S) :
    N.AreEndNumbers Ω n₀ s m r Z (atRest Q v) (atRest Q' v) 0 β β' J K E' S := by
  intro l l' t t' a a' p p' i hl hi hp hp' h3 h4 h5
  have h1 : l.IsPath Q v Z r β t a := StripLabel.IsPath.of_rest (Q := Q) (v := v) hp
  have h2 : l'.IsPath Q' v Z r β' t' a' := StripLabel.IsPath.of_rest (Q := Q') (v := v) hp'
  obtain ⟨-, hx, -⟩ := h2.2.isLimitAt
  have hi' := (SliceDatum.hasDegree_iff_of_const (D := Q'.datum v) rfl ((atRest Q' v).isTame 0)
    hx).1 hi
  exact h l l' t t' a a' p p' i hl hi' h1 h2 h3 h4 h5

private theorem AreEndNumbers.of_rest {β : (Q.datum v).ZeroTerm} {β' : (Q'.datum v).ZeroTerm}
    {J K E' S} (h : N.AreEndNumbers Ω n₀ s m r Z (atRest Q v) (atRest Q' v) 0 β β' J K E' S) :
    N.AreEndNumbers Ω n₀ s m r Z Q Q' v β β' J K E' S := by
  intro l l' t t' a a' p p' i hl hi hp hp' h3 h4 h5
  have h1 : l.IsPath (atRest Q v) 0 Z r β t a := StripLabel.IsPath.rest (Q := Q) (v := v) hp
  have h2 : l'.IsPath (atRest Q' v) 0 Z r β' t' a' := StripLabel.IsPath.rest (Q := Q') (v := v) hp'
  obtain ⟨-, hx, -⟩ := hp'.2.isLimitAt
  have hi' := (SliceDatum.hasDegree_iff_of_const (D := Q'.datum v) rfl ((atRest Q' v).isTame 0)
    hx).2 hi
  exact h l l' t t' a a' p p' i hl hi' h1 h2 h3 h4 h5

omit [ConnectedSpace Y] in
private theorem endSigns_perturb (D : SliceDatum) {q} (hq : IsTame D.isLocalFrameOn D.field q) (ρ) :
    N.endSigns Ω s n₀ m Z (D.perturb hq) ρ = N.endSigns Ω s n₀ m Z D ρ :=
  congrArg Classical.epsilon (D.areEndSigns_perturb hq D.massTerm ρ Z.green (StripLabel.term Z)
    (N.stripSigns Ω s n₀ m Z))

set_option maxHeartbeats 400000 in -- the types of both sides are compared
private theorem AreStopSigns.rest {ρ ρ' C S} (h : N.AreStopSigns Ω n₀ s r Q Q' v ρ ρ' C S) :
    N.AreStopSigns Ω n₀ s r (atRest Q v) (atRest Q' v) 0 ρ ρ' C S := by
  intro Z hZ
  have h0 := h Z hZ
  clear h
  intro b τ₀ τ₀'
  have e : τ₀ = _ := endSigns_perturb (Q.datum v) ((atRest Q v).isTame 0) ρ
  have e' : τ₀' = _ := endSigns_perturb (Q'.datum v) ((atRest Q' v).isTame 0) ρ'
  clear_value τ₀ τ₀'
  subst e e'
  refine ⟨h0.1, ?_, ?_, fun G G' hG hG' hQ hQ' J K hJ => ?_⟩
  · exact (congrFun ((Q.datum v).areEndSigns_perturb ((atRest Q v).isTame 0)
      (Q.datum v).massTerm ρ Z.green (StripLabel.term Z) (N.stripSigns Ω s n₀ Q.direction Z)) _).mpr
        h0.2.1
  · exact (congrFun ((Q'.datum v).areEndSigns_perturb ((atRest Q' v).isTame 0)
      (Q'.datum v).massTerm ρ' Z.green (StripLabel.term Z) (N.stripSigns Ω s n₀ Q.direction Z))
        _).mpr h0.2.2.1
  · have h1 := h0.2.2.2 G G' hG hG' hQ hQ' _ _ (IsExchange.of_rest (Q := Q) (Q' := Q') (v := v)
      (β := (Q.datum v).massTerm) (β' := (Q'.datum v).massTerm) hJ)
    obtain ⟨τ, E', h1, h2⟩ := h1
    exact ⟨τ, E', h1, h2.rest⟩

set_option maxHeartbeats 400000 in -- the types of both sides are compared
private theorem AreStopSigns.of_rest {ρ ρ' C S}
    (h : N.AreStopSigns Ω n₀ s r (atRest Q v) (atRest Q' v) 0 ρ ρ' C S) :
    N.AreStopSigns Ω n₀ s r Q Q' v ρ ρ' C S := by
  intro Z hZ
  have h0 := h Z hZ
  clear h
  intro b τ₀ τ₀'
  have e : τ₀ = _ := (endSigns_perturb (Q.datum v) ((atRest Q v).isTame 0) ρ).symm
  have e' : τ₀' = _ := (endSigns_perturb (Q'.datum v) ((atRest Q' v).isTame 0) ρ').symm
  clear_value τ₀ τ₀'
  subst e e'
  refine ⟨h0.1, ?_, ?_, fun G G' hG hG' hQ hQ' J K hJ => ?_⟩
  · exact (congrFun ((Q.datum v).areEndSigns_perturb ((atRest Q v).isTame 0)
      (Q.datum v).massTerm ρ Z.green (StripLabel.term Z) (N.stripSigns Ω s n₀ Q.direction Z)) _).mp
        h0.2.1
  · exact (congrFun ((Q'.datum v).areEndSigns_perturb ((atRest Q' v).isTame 0)
      (Q'.datum v).massTerm ρ' Z.green (StripLabel.term Z) (N.stripSigns Ω s n₀ Q.direction Z))
        _).mp h0.2.2.1
  · have h1 := h0.2.2.2 G G' hG hG' hQ hQ' _ _ (IsExchange.rest (Q := Q) (Q' := Q') (v := v)
      (β := (Q.datum v).massTerm) (β' := (Q'.datum v).massTerm) hJ)
    obtain ⟨τ, E', h1, h2⟩ := h1
    exact ⟨τ, E', h1, h2.of_rest⟩

/-- **Data with the same frames** have the same signs: their one-forms do not matter. -/
theorem AreStopSigns.congr {V' : Type} [NormedAddCommGroup V'] [NormedSpace ℝ V']
    {Q₁ Q₁' : DataPath Y V'} {v₁ : V'} {O : OfficialLines} {C S}
    (h : N.AreStopSigns Ω n₀ s r Q Q' v (O.line _) (O.line _) C S) (hf : Q₁.frame v₁ = Q.frame v)
    (hf' : Q₁'.frame v₁ = Q'.frame v) (hd : Q₁.direction = Q.direction)
    (hd' : Q₁'.direction = Q'.direction) :
    N.AreStopSigns Ω n₀ s r Q₁ Q₁' v₁ (O.line _) (O.line _) C S := by
  have h1 {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (Q : DataPath Y W) (v : W) :
      O.line ((atRest Q v).datum 0) = O.line (Q.datum v) :=
    O.line_perturb (Q.datum v) ((atRest Q v).isTame 0)
  have h2 := h.rest
  rw [← h1 Q v, ← h1 Q' v, rest_eq hf hd, rest_eq hf' hd'] at h2
  refine AreStopSigns.of_rest ?_
  rw [← h1 Q₁ v₁, ← h1 Q₁' v₁]
  exact h2

end AlignedField

end SeibergWitten.HeegaardPlug
