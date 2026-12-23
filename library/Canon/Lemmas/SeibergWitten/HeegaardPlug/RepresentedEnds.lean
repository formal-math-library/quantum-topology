/-
Numbers of pairs of paths which represent static ends.
-/
import Canon.Lemmas.MonopoleFloer.Levels.DiscSigns
import Canon.Lemmas.MonopoleFloer.Signs.OfficialSigns
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CommonSigns

/-!
# Pairs of paths which represent static ends

A pair of paths in two copies of a plug has a number, and for the reference paths of two static ends
this number is the sign of these ends. Another pair of paths represents two static ends if it has
the number of their reference paths.

## Main definitions

* `SeibergWitten.HeegaardPlug.AlignedField.RepresentEnds`: **a pair of paths represents a pair of
  static ends.**
-/

open ContinuousLinearMap FloerAnalysis HeegaardFloer Manifold MonopoleFloer Set
open FloerAnalysis.Orientation FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot
open SeibergWitten.VortexSurface UniformSpace
open scoped ContDiff Manifold Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

private theorem arePartnerPaths_congr {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']
    {R : PathOperator H} {R' : PathOperator H'} {J C p q p' q'}
    (h : ArePartnerPaths R R' J C p p') (hq : q = p) (hq' : q' = p') :
    ArePartnerPaths R R' J C q q' := by
  rwa [hq, hq']

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {E : AnalyticDiagram o} {or : E.Orientations}
  {c : OpenPartialHomeomorph E.Surface ℂ} {thin : Set (E.Surface × ℝ)} {T L w d : ℝ}
  {F : PlugField (-o) E.inclusion E.upper E.lower c thin T L} {A : Set Y} {H : Handle w d}
  {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ δ₀ μ B : ℝ}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {Q Q' : DataPath Y V} {v : V}

/-- **The paths `p` and `p'` represent the static ends** `e` and `e'`: their number, for signs of
pairs of paths, is the sign of these ends. The paths begin at the labels `l` and `l'` of the strip
and at the official limits `x` and `x'`, and `i` is the degree of the second end. -/
def AlignedField.RepresentEnds (N : AlignedField F A H P ν ε δ μ B) (Ω : StripSigns E or P ν δ₀)
    (n₀ : ℕ) (s : FineScale w d) (m : Y → Fin 3 → ℝ) (r : ℝ) (Z : StripSize (E.genus + 1 - 1))
    (β : (Q.datum v).ZeroTerm) (β' : (Q'.datum v).ZeroTerm)
    (J C : DataPath.CopiesAt (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β) Q Q' v →L[ℝ]
      DataPath.CopiesAt (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β) Q Q' v)
    (e e' : StopEnd E) (i : ℤ) (l l' : N.StripLabel Ω s n₀ m) (x : (Q.datum v).Limit)
    (x' : (Q'.datum v).Limit)
    (p : unitInterval → WithLp 2 (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β ×
        Completion (SmoothSection (Q.datum v).pairs)) →L[ℝ]
      WithLp 2 (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β ×
        Completion (SmoothSection (Q.datum v).pairs)))
    (p' : unitInterval → WithLp 2 (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β ×
        Completion (SmoothSection (Q'.datum v).pairs)) →L[ℝ]
      WithLp 2 (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β ×
        Completion (SmoothSection (Q'.datum v).pairs))) : Prop :=
  ∀ (O : OfficialLines) (τ₀ : _) (τ₀' : _) (τ : _) (E' : _)
    (S : StopEnd E × ℤ → StopEnd E → ℤˣ),
    (Q.datum v).AreEndSigns β (O.line _) Z.green (StripLabel.term Z)
      (N.stripSigns Ω s n₀ m Z) τ₀ →
    (Q'.datum v).AreEndSigns β' (O.line _) Z.green (StripLabel.term Z)
      (N.stripSigns Ω s n₀ m Z) τ₀' →
    FurtherProofs.InstantonKnot.ArePairSigns (one_mul (1 : ℝ)) ((Q.datum v).besideStrip Z β)
      ((Q'.datum v).besideStrip Z β') J C ((Q.datum v).besideLimit Z β (StripLabel.term Z))
        ((Q'.datum v).besideLimit Z β' (StripLabel.term Z)) τ₀ τ₀' τ E' →
    (∀ b : StripBounds,
      N.AreEndNumbers Ω n₀ s m r { Z with toStripBounds := b } Q Q' v β β' J C E' S) →
      ∀ q q', q.1 = ((l, x), p) → q'.1 = ((l', x'), p') →
        E' q q' = ((i / 2).negOnePow * S (e, 0) e' : ℤˣ)

variable {N : AlignedField F A H P ν ε δ μ B} {Ω : StripSigns E or P ν δ₀} {n₀ : ℕ}
  {s : FineScale w d} {m : Y → Fin 3 → ℝ} {r : ℝ} {Z : StripSize (E.genus + 1 - 1)}
  {β : (Q.datum v).ZeroTerm} {β' : (Q'.datum v).ZeroTerm}

/-- **The reference paths of two static ends represent these ends.** -/
theorem AlignedField.StripLabel.IsPath.representEnds {l l' : N.StripLabel Ω s n₀ m}
    {b : StripBounds} {x : (Q.datum v).Limit} {x' : (Q'.datum v).Limit}
    {a : MovedEnd (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β)
      (Completion (SmoothSection (Q.datum v).pairs))}
    {a' : MovedEnd (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β)
      (Completion (SmoothSection (Q'.datum v).pairs))}
    (h : l.IsPath Q v { Z with toStripBounds := b } r β x a)
    (h' : l'.IsPath Q' v { Z with toStripBounds := b } r β' x' a') (hl : l.1.2 = 0)
    (hl' : l'.1.2 = 0) {i : ℤ}
    (hi : (Q'.datum v).HasDegree (reverseField (fun _ => l'.curve.monopole r) 0) i)
    {J C : DataPath.CopiesAt (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β) Q Q' v →L[ℝ]
      DataPath.CopiesAt (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β) Q Q' v}
    (hp : ArePartnerPaths ((Q.datum v).besideStrip Z β) ((Q'.datum v).besideStrip Z β') J C
      (a.path (Z.M / Z.r)) (a'.path (Z.M / Z.r))) :
    N.RepresentEnds Ω n₀ s m r Z β β' J C l.1.1 l'.1.1 i l l' x x' (a.path (Z.M / Z.r))
      (a'.path (Z.M / Z.r)) := by
  intro O τ₀ τ₀' τ E' S _ _ _ hE q q' hq hq'
  rw [hE b l l' x x' a a' q q' i hl' hi h h' hq hq'
    (arePartnerPaths_congr hp (congrArg Prod.snd hq) (congrArg Prod.snd hq')), ← hl]

end SeibergWitten.HeegaardPlug
