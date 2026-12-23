/-
The order of two static ends in a plug does not matter for their common sign.
-/
import Canon.Lemmas.MonopoleFloer.Levels.DegreeExists
import Canon.Lemmas.MonopoleFloer.Signs.LimitDegrees
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.EndOrder
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CommonSigns
import Canon.Lemmas.SeibergWitten.HeegaardPlug.UniqueExchange

/-!
# The order of two static ends

Two static ends over the same data have a sign beside the exchange of two copies of the plug. It
does not matter which of them stands in the first copy.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.AreStopSigns.symm`: **the order of two static ends.**
* `SeibergWitten.HeegaardPlug.AlignedField.ArePairSigns.symm`: the order of two labels.
-/

open ContinuousLinearMap FloerAnalysis HeegaardFloer Manifold MeasureTheory MonopoleFloer
open FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot SeibergWitten.VortexSurface
open UniformSpace
open scoped ContDiff Manifold

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.HeegaardPlug.AlignedField

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {E : AnalyticDiagram o} {or : E.Orientations}
  {c : OpenPartialHomeomorph E.Surface ℂ} {thin : Set (E.Surface × ℝ)} {T L w d : ℝ}
  {F : PlugField (-o) E.inclusion E.upper E.lower c thin T L} {A : Set Y} {H : Handle w d}
  {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ δ₀ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {Ω : StripSigns E or P ν δ₀} {s : FineScale w d} {n₀ : ℕ}
  {r : ℝ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {Q : DataPath Y V} {v : V}
  {Z : StripSize (E.genus + 1 - 1)}
  {m : Matrix (Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1))
    (Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1)) ℝ}

/-- **The order of two static ends** without turns does not matter, if they have operators on the
strip with the index zero. -/
theorem AreStopSigns.symm {ρ} {S : StopEnd E × ℤ → StopEnd E → ℤˣ}
    (h : N.AreStopSigns Ω n₀ s r Q Q v ρ ρ m S) (hm : m.IsSymm) (hZ : N.IsStripSize s Z)
    {G : ExactField (-o)} (hG : G.form = N.form) (hGQ : Q.frame v = fun k y => -G.frame k y) {J C}
    (hJ : N.IsExchange s Z G G m (Q.datum v).massTerm (Q.datum v).massTerm J C)
    {l l' : N.StripLabel Ω s n₀ Q.direction} (hl : l.1.2 = 0) (hl' : l'.1.2 = 0) {t t' a a'}
    (ha : l.IsPath Q v Z r (Q.datum v).massTerm t a)
    (ha' : l'.IsPath Q v Z r (Q.datum v).massTerm t' a')
    (hp : ArePartnerPaths ((Q.datum v).besideStrip Z (Q.datum v).massTerm)
      ((Q.datum v).besideStrip Z (Q.datum v).massTerm) J C (a.path (Z.M / Z.r))
        (a.path (Z.M / Z.r)))
    (hq : ArePartnerPaths ((Q.datum v).besideStrip Z (Q.datum v).massTerm)
      ((Q.datum v).besideStrip Z (Q.datum v).massTerm) J C (a.path (Z.M / Z.r))
        (a'.path (Z.M / Z.r)))
    (hn : ∃ h, ((Q.datum v).perturb (q := fun _ => (r • l.curve.form, 0)) h).IsNondegenerate
      (reverseField (fun _ => l.curve.monopole r) 0))
    (hn' : ∃ h, ((Q.datum v).perturb (q := fun _ => (r • l'.curve.form, 0)) h).IsNondegenerate
      (reverseField (fun _ => l'.curve.monopole r) 0))
    {T : PathOperator (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β)}
    (hT : T ∈ greenHull 1 Z.green (l'.term Z) (l.term Z)) (iT : T.IsInvertible) :
    S l.1 l'.1.1 = S l'.1 l.1.1 := by
  obtain ⟨-, -, -, h1⟩ := h Z hZ
  obtain ⟨τ, E', hE, h1⟩ := h1 G G hG hG hGQ hGQ J C hJ
  obtain ⟨hn, h2⟩ := hn
  obtain ⟨hn', h2'⟩ := hn'
  obtain ⟨i, hi⟩ : ∃ i, (Q.datum v).HasDegree (reverseField (fun _ => l.curve.monopole r) 0) i :=
    SliceDatum.exists_hasFlow (SliceDatum.zeroPart_mem_symmOps h2.1.smooth)
  obtain ⟨i', hi'⟩ : ∃ i, (Q.datum v).HasDegree (reverseField (fun _ => l'.curve.monopole r) 0) i :=
    SliceDatum.exists_hasFlow (SliceDatum.zeroPart_mem_symmOps h2'.1.smooth)
  have h3 : (Q.datum v).perturbation = fun _ => (Q.form v, 0) := rfl
  have h4 := ha.2.isLimitAt
  have h4' := ha'.2.isLimitAt
  have h5 := h4'.exists_index_eq h3 (Q.isInvertible_massTerm v) hn' hn h4 h2' h2 hi' hi
  obtain ⟨T', hT', iT'⟩ := h5
  have h6 {l : N.StripLabel Ω s n₀ Q.direction} {t a}
      (ha : l.IsPath Q v Z r (Q.datum v).massTerm t a) : a.path (Z.M / Z.r) 0 =
        (Q.datum v).besideLimit Z (Q.datum v).massTerm (StripLabel.term Z) (l, t) := by
    have h7 : a.β₁ = l.term Z := (ha.2.isStaticEnd.stripTerm_eq 0).symm
    exact (a.path _).source.trans (congrArg₂ (fun β γ => termSum β (adjoint γ)) h7 ha.2.start_eq)
  let p : LimitPath ((Q.datum v).besideLimit Z (Q.datum v).massTerm (StripLabel.term Z)) :=
    ⟨((l, t), a.path (Z.M / Z.r)), h6 ha⟩
  let q : LimitPath ((Q.datum v).besideLimit Z (Q.datum v).massTerm (StripLabel.term Z)) :=
    ⟨((l', t'), a'.path (Z.M / Z.r)), h6 ha'⟩
  obtain ⟨hJ, hC⟩ := hJ.swap hm
  have h7 := hE.mul_apply_eq_mul_apply_swap hJ hC (p := p) (q := q) hp hq
    (greenSum_mem_greenHull hT hT') ((index_greenSum iT T').trans iT')
  have hq' := hq.swap hE.isComplexFor hE.isComplexFor hJ hC
  have h8 := h1 l l' t t' a a' p q i' hl' hi' ha ha' rfl rfl hq
  have h9 := h1 l' l t' t a' a q p i hl hi ha' ha rfl rfl hq'
  rw [h8, h9, ← Units.val_mul, ← Units.val_mul, ← mul_assoc, ← mul_assoc, Int.units_mul_self,
    Int.units_mul_self, one_mul, one_mul] at h7
  exact Units.val_injective h7

/-- **The order of two labels** of one generator does not matter. -/
theorem ArePairSigns.symm {Q : DataPath Y} {η ρ σ₀ e} (h : N.ArePairSigns Ω n₀ s η Q r ρ σ₀ e)
    {x u u'} (hu : IsEndLabel P n₀ x u) (hu' : IsEndLabel P n₀ x u')
    (hS : ∀ S, N.AreStopSigns Ω n₀ s r Q.opposite Q.opposite r ρ ρ 1 S →
      S (N.liftEnd η x u, 0) (N.liftEnd η x u') = S (N.liftEnd η x u', 0) (N.liftEnd η x u)) :
    e u u' = e u' u := by
  obtain ⟨S, hS', he⟩ := h
  have h1 := hS S hS'
  rw [he x u x u' 0 hu hu', he x u' x u 0 hu' hu] at h1
  exact mul_left_cancel h1

end SeibergWitten.HeegaardPlug.AlignedField
