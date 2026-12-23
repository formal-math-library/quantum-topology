/-
The numbers of static ends with other labels.
-/
import Canon.Lemmas.MonopoleFloer.Signs.MovingStaticEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.StaticLabels
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CommonSigns

/-!
# The numbers of static ends with other labels

The number of a pair of static ends is known for the steps from the limits of their own labels. We
give it for the same steps with other labels of the same limits on the strip.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.AreEndSigns.isStaticSign_of_eq`: two labels of one limit
  beside an official limit.
* `SeibergWitten.HeegaardPlug.AlignedField.AreEndNumbers.eq_of_term_eq`: **the numbers of static
  ends with other labels.**
-/

open ContinuousLinearMap HeegaardFloer MeasureTheory
open FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot
open SeibergWitten.VortexSurface UniformSpace
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum} {β : D.ZeroTerm} {ρ : D.Limit → D.Limit →
    BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}
  {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  {𝓛 : Type*} {R₁ : PathOperator H₁} {β₁ : 𝓛 → H₁ →L[ℝ] H₁}
  {σ₁ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H₁) (SquarePaths H₁)}
  {τ₀ : 𝓛 × D.Limit → 𝓛 × D.Limit →
    BorderFunction (SquarePaths (WithLp 2 (H₁ × Completion (SmoothSection D.pairs))))
      (SquarePaths (WithLp 2 (H₁ × Completion (SmoothSection D.pairs))))}

/-- **Two labels of one limit** have static signs beside an official limit. -/
theorem AreEndSigns.isStaticSign_of_eq (h : D.AreEndSigns β ρ R₁ β₁ σ₁ τ₀) (hρ : D.IsLimitLine ρ)
    {l l' : 𝓛} (hl : β₁ l' = β₁ l) (hσ : IsStaticSign 1 R₁ (fun _ => β₁ l) (σ₁ l l'))
    (t : D.Limit) : IsStaticSign 1 (greenSum R₁ (adjoint (oppositeOperator (D.green β))))
      (fun _ => termSum (β₁ l) (adjoint (β - t.term))) (τ₀ (l, t) (l', t)) := by
  have h1 := h.isStaticSign_of_path hρ (γ := ⟨⟨fun _ => β₁ l, continuous_const⟩, rfl, hl.symm⟩)
    (fun _ => ?_) hσ (u := 1) rfl (by simpa using continuous_const) (s := t)
      (by simpa using continuous_const)
  · simp only [Pi.one_apply, one_smul] at h1
    exact h1
  · obtain ⟨-, _, -, h⟩ := h
    exact h.isGreenLine_left.isInvertible (l, t)

end FurtherProofs.MonopoleKnot.SliceDatum

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {E : AnalyticDiagram o} {or : E.Orientations}
  {c : OpenPartialHomeomorph E.Surface ℂ} {thin : Set (E.Surface × ℝ)} {T L w d : ℝ}
  {F : PlugField (-o) E.inclusion E.upper E.lower c thin T L} {A : Set Y} {H : Handle w d}
  {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ δ₀ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {Ω : StripSigns E or P ν δ₀} {n₀ : ℕ} {s : FineScale w d}
  {m : Y → Fin 3 → ℝ} {r : ℝ} {Z : StripSize (E.genus + 1 - 1)} {b : StripBounds}

/-- **The numbers of static ends with other labels.** The labels `k` and `k'` belong to the same
limits on the strip as the static ends `l` and `l'`. -/
theorem AlignedField.AreEndNumbers.eq_of_term_eq {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Q Q' : DataPath Y V} {v : V} {β : (Q.datum v).ZeroTerm} {β' : (Q'.datum v).ZeroTerm} {J K E' S}
    (h : N.AreEndNumbers Ω n₀ s m r { Z with toStripBounds := b } Q Q' v β β' J K E' S)
    {ρ ρ' σ τ₀ τ₀' τ} (hρ : (Q.datum v).IsLimitLine ρ) (hρ' : (Q'.datum v).IsLimitLine ρ')
    (h₀ : (Q.datum v).AreEndSigns β ρ Z.green
      (fun l : N.StripLabel Ω s n₀ m => l.term Z) σ τ₀)
    (h₀' : (Q'.datum v).AreEndSigns β' ρ' Z.green
      (fun l : N.StripLabel Ω s n₀ m => l.term Z) σ τ₀')
    (hE : FurtherProofs.InstantonKnot.ArePairSigns (one_mul (1 : ℝ))
      ((Q.datum v).besideStrip Z β) ((Q'.datum v).besideStrip Z β') J K
        ((Q.datum v).besideLimit Z β fun l : N.StripLabel Ω s n₀ m => l.term Z)
          ((Q'.datum v).besideLimit Z β' fun l : N.StripLabel Ω s n₀ m => l.term Z) τ₀ τ₀' τ E')
    {k k' l l' : N.StripLabel Ω s n₀ m} (hkl : l.term Z = k.term Z) (hkl' : l'.term Z = k'.term Z)
    (hσ : IsStaticSign 1 Z.green (fun _ => k.term Z) (σ k l))
    (hσ' : IsStaticSign 1 Z.green (fun _ => k'.term Z) (σ k' l')) (hl' : l'.1.2 = 0) {i : ℤ}
    (hi : (Q'.datum v).HasDegree (reverseField (fun _ => l'.curve.monopole r) 0) i)
    {t t' a a' p p'} (ha : l.IsPath Q v { Z with toStripBounds := b } r β t a)
    (ha' : l'.IsPath Q' v { Z with toStripBounds := b } r β' t' a')
    (hp : p.1 = ((k, t), ⇑(a.path (Z.M / Z.r)))) (hp' : p'.1 = ((k', t'), ⇑(a'.path (Z.M / Z.r))))
    (hpp' : ArePartnerPaths ((Q.datum v).besideStrip Z β) ((Q'.datum v).besideStrip Z β') J K p.1.2
      p'.1.2) : E' p p' = ((i / 2).negOnePow * S l.1 l'.1.1 : ℤˣ) := by
  have e (t : (Q.datum v).Limit) : (Q.datum v).besideLimit Z β (StripLabel.term Z) (l, t) =
      (Q.datum v).besideLimit Z β (StripLabel.term Z) (k, t) := congrArg (termSum · _) hkl
  have e' (t : (Q'.datum v).Limit) : (Q'.datum v).besideLimit Z β' (StripLabel.term Z) (l', t) =
      (Q'.datum v).besideLimit Z β' (StripLabel.term Z) (k', t) := congrArg (termSum · _) hkl'
  have h1 : p.1.1 = (k, t) := congrArg Prod.fst hp
  have h1' : p'.1.1 = (k', t') := congrArg Prod.fst hp'
  let p₁ : LimitPath ((Q.datum v).besideLimit Z β fun l : N.StripLabel Ω s n₀ m => l.term Z) :=
    ⟨((l, t), p.1.2), p.2.trans ((congrArg _ h1).trans (e t).symm)⟩
  let p₁' : LimitPath ((Q'.datum v).besideLimit Z β' fun l : N.StripLabel Ω s n₀ m => l.term Z) :=
    ⟨((l', t'), p'.1.2), p'.2.trans ((congrArg _ h1').trans (e' t').symm)⟩
  refine (hE.eq_of_snd_eq (p := p) (p' := p₁) (q := p') (q' := p₁') rfl rfl hpp' ?_ ?_).trans <|
    h l l' t t' a a' p₁ p₁' i hl' hi ha ha' (congrArg _ (congrArg Prod.snd hp))
      (congrArg _ (congrArg Prod.snd hp')) hpp'
  · rw [h1]
    exact h₀.isStaticSign_of_eq hρ hkl hσ t
  · rw [h1']
    exact h₀'.isStaticSign_of_eq hρ' hkl' hσ' t'

end SeibergWitten.HeegaardPlug
