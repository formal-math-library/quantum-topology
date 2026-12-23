/-
The signs of static ends in a plug, if both copies change places.
-/
import Canon.Lemmas.MonopoleFloer.Signs.LimitDegrees
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.SecondRatios
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CommonSigns
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SwappedExchange

/-!
# Static ends in the second copy

Pairs of static ends in two copies of the plug have signs. If the copies change places, then two
ends of the second copy have the same signs beside an end of the first one.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.AreStopSigns.exists_arePairSigns_swap`: **the signs of
  pairs of ends**, if the copies change places.
-/

open HeegaardFloer FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H'] {𝓛 𝓜 : Type*} {σ : ℝ}
  {hσ : σ * σ = 1} {R : PathOperator H} {R' : PathOperator H'}
  {J C : WithLp 2 (H × H') →L[ℝ] WithLp 2 (H × H')}
  {J' C' : WithLp 2 (H' × H) →L[ℝ] WithLp 2 (H' × H)} {β : 𝓛 → H →L[ℝ] H} {β' : 𝓜 → H' →L[ℝ] H'}
  {τ₀ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H) (SquarePaths H)}
  {τ' : 𝓜 → 𝓜 → BorderFunction (SquarePaths H') (SquarePaths H')}
  {τ : 𝓛 × 𝓜 → 𝓛 × 𝓜 → BorderFunction (SquarePaths (WithLp 2 (H × H')))
    (SquarePaths (WithLp 2 (H × H')))} {E : LimitPath β → LimitPath β' → ℤ}

/-- The signs of pairs, if the operators change places. -/
private theorem ArePairSigns.exists_mul_eq (h : ArePairSigns hσ R R' J C β β' τ₀ τ' τ E)
    (hc : IsComplexFor (greenSum R' R) J' C')
    (hJ : (swapCopies H' H).arrowCongr (swapCopies H' H) J' = -J)
    (hC : (swapCopies H' H).arrowCongr (swapCopies H' H) C' = -C) :
    ∃ υ E', ArePairSigns hσ R' R J' C' β' β τ' τ₀ υ E' ∧
      (∀ {p q}, ArePartnerPaths R' R J' C' q p → ArePartnerPaths R R' J C p q) ∧
      ∀ {p : LimitPath β} {q q' : LimitPath β'}, ArePartnerPaths R R' J C p.1.2 q.1.2 →
        ArePartnerPaths R R' J C p.1.2 q'.1.2 → ∀ {T : PathOperator H'} {i j : ℤ} {e e' : ℤˣ},
          T ∈ greenHull σ R' (β' q.1.1) (β' q'.1.1) → T.toLinearMap.index = i - j →
            E p q = ((i / 2).negOnePow * e : ℤˣ) → E p q' = ((j / 2).negOnePow * e' : ℤˣ) →
              E' q p * E' q' p = (e * e' : ℤˣ) := by
  have h0 {K K'} (hK : (swapCopies H' H).arrowCongr (swapCopies H' H) K' = -K) :
      (swapCopies H H').arrowCongr (swapCopies H H') K = -K' := by
    rw [← neg_neg K, ← hK, map_neg]
    rfl
  obtain ⟨υ, E', hE⟩ := h.isGreenLine_right.exists_arePairSigns h.isGreenLine_left hc
  exact ⟨υ, E', hE, fun hp => hp.swap hc h.isComplexFor hJ hC, fun {_ _ _} hq hq' {_ _ _ _ _} hT
    hi he he' => h.mul_eq_of_swap hE (h0 hJ) (h0 hC) hq hq' hT hi he he'⟩

end FurtherProofs.InstantonKnot

namespace SeibergWitten.HeegaardPlug.AlignedField

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {E : AnalyticDiagram o} {or : E.Orientations}
  {c : OpenPartialHomeomorph E.Surface ℂ} {thin : Set (E.Surface × ℝ)} {T L w d : ℝ}
  {F : PlugField (-o) E.inclusion E.upper E.lower c thin T L} {A : Set Y} {H : Handle w d}
  {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ δ₀ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {Ω : StripSigns E or P ν δ₀} {s : FineScale w d} {n₀ : ℕ}
  {r : ℝ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {Q Q' : DataPath Y V} {v : V}
  {Z : StripSize (E.genus + 1 - 1)}
  {m : Matrix (Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1))
    (Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1)) ℝ}

/-- The signs of two static ends in the second copy, if the copies change places. -/
private theorem AreEndNumbers.exists_mul_eq {n : Y → Fin 3 → ℝ} {J C J' C' τ₀ τ₀' τ E₁}
    {S : StopEnd E × ℤ → StopEnd E → ℤˣ}
    (h : N.AreEndNumbers Ω n₀ s n r Z Q Q' v (Q.datum v).massTerm (Q'.datum v).massTerm J C E₁ S)
    (hE : FurtherProofs.InstantonKnot.ArePairSigns (one_mul (1 : ℝ))
      ((Q.datum v).besideStrip Z (Q.datum v).massTerm)
      ((Q'.datum v).besideStrip Z (Q'.datum v).massTerm) J C
      ((Q.datum v).besideLimit Z (Q.datum v).massTerm
        fun l : N.StripLabel Ω s n₀ n => l.term Z)
      ((Q'.datum v).besideLimit Z (Q'.datum v).massTerm
        fun l : N.StripLabel Ω s n₀ n => l.term Z) τ₀ τ₀' τ E₁)
    (hc : IsComplexFor (greenSum ((Q'.datum v).besideStrip Z (Q'.datum v).massTerm)
      ((Q.datum v).besideStrip Z (Q.datum v).massTerm)) J' C')
    (hJ : (swapCopies _ _).arrowCongr (swapCopies _ _) J' = -J)
    (hC : (swapCopies _ _).arrowCongr (swapCopies _ _) C' = -C) :
    ∃ τ' E', FurtherProofs.InstantonKnot.ArePairSigns (one_mul (1 : ℝ))
      ((Q'.datum v).besideStrip Z (Q'.datum v).massTerm)
      ((Q.datum v).besideStrip Z (Q.datum v).massTerm) J' C'
      ((Q'.datum v).besideLimit Z (Q'.datum v).massTerm
        fun l : N.StripLabel Ω s n₀ n => l.term Z)
      ((Q.datum v).besideLimit Z (Q.datum v).massTerm
        fun l : N.StripLabel Ω s n₀ n => l.term Z) τ₀' τ₀ τ' E' ∧
      ∀ {l l' l₀ : N.StripLabel Ω s n₀ n} {t t' t₀ a a' a₀ p p' q}, l.1.2 = 0 → l'.1.2 = 0 →
        (∃ h, ((Q'.datum v).perturb (q := fun _ => (r • l.curve.form, 0)) h).IsNondegenerate
          (reverseField (fun _ => l.curve.monopole r) 0)) →
        (∃ h, ((Q'.datum v).perturb (q := fun _ => (r • l'.curve.form, 0)) h).IsNondegenerate
          (reverseField (fun _ => l'.curve.monopole r) 0)) →
        (∃ T ∈ greenHull 1 Z.green (l.term Z) (l'.term Z), T.IsInvertible) →
        l.IsPath Q' v Z r (Q'.datum v).massTerm t a →
        l'.IsPath Q' v Z r (Q'.datum v).massTerm t' a' →
        l₀.IsPath Q v Z r (Q.datum v).massTerm t₀ a₀ →
        p.1 = ((l, t), ⇑(a.path (Z.M / Z.r))) → p'.1 = ((l', t'), ⇑(a'.path (Z.M / Z.r))) →
        q.1 = ((l₀, t₀), ⇑(a₀.path (Z.M / Z.r))) →
        ArePartnerPaths ((Q'.datum v).besideStrip Z (Q'.datum v).massTerm)
          ((Q.datum v).besideStrip Z (Q.datum v).massTerm) J' C' p.1.2 q.1.2 →
        ArePartnerPaths ((Q'.datum v).besideStrip Z (Q'.datum v).massTerm)
          ((Q.datum v).besideStrip Z (Q.datum v).massTerm) J' C' p'.1.2 q.1.2 →
        E' p q * E' p' q = (S l₀.1 l.1.1 * S l₀.1 l'.1.1 : ℤˣ) := by
  refine (hE.exists_mul_eq hc hJ hC).elim fun τ' h1 => h1.elim fun E' h1 =>
    ⟨τ', E', h1.1, ?_⟩
  intro l l' l₀ t t' t₀ a a' a₀ p p' q hl hl' hn hn' hT ha ha' ha₀ hp hp' hq hpq hpq'
  obtain ⟨hn, h5⟩ := hn
  obtain ⟨hn', h5'⟩ := hn'
  obtain ⟨i, hi⟩ : ∃ i, (Q'.datum v).HasDegree (reverseField (fun _ => l.curve.monopole r) 0) i :=
    SliceDatum.exists_hasFlow (SliceDatum.zeroPart_mem_symmOps h5.1.smooth)
  obtain ⟨j, hj⟩ : ∃ i, (Q'.datum v).HasDegree (reverseField (fun _ => l'.curve.monopole r) 0) i :=
    SliceDatum.exists_hasFlow (SliceDatum.zeroPart_mem_symmOps h5'.1.smooth)
  have h6 : (Q'.datum v).perturbation = fun _ => (Q'.form v, 0) := rfl
  obtain ⟨T', hT', iT'⟩ := ha.2.isLimitAt.exists_index_eq h6 (Q'.isInvertible_massTerm v) hn hn'
    ha'.2.isLimitAt h5 h5' hi hj
  obtain ⟨T, hT, iT⟩ := hT
  have hqp := h1.2.1 hpq
  have hqp' := h1.2.1 hpq'
  refine h1.2.2 hqp hqp' (T := greenSum T T') ?_
    ((index_greenSum iT T').trans iT') (h l₀ l t₀ t a₀ a q p i hl hi ha₀ ha hq hp hqp)
      (h l₀ l' t₀ t' a₀ a' q p' j hl' hj ha₀ ha' hq hp' hqp')
  let b := (Q'.datum v).besideLimit Z (Q'.datum v).massTerm fun l : N.StripLabel Ω s n₀ n =>
    l.term Z
  exact (congrArg₂ (fun x y => greenSum T T' ∈ greenHull 1 _ (b x) (b y)) (congrArg Prod.fst hp)
    (congrArg Prod.fst hp')).mpr (greenSum_mem_greenHull hT hT')

/-- **The signs of pairs of ends, if the copies change places.** Two ends without turns have the
signs `S` beside an end of the other copy, if an operator between them on the strip is
invertible. -/
theorem AreStopSigns.exists_arePairSigns_swap {ρ ρ'} {S : StopEnd E × ℤ → StopEnd E → ℤˣ}
    (h : N.AreStopSigns Ω n₀ s r Q' Q v ρ' ρ mᵀ S) (hZ : N.IsStripSize s Z)
    {G G' : ExactField (-o)} (hG : G.form = N.form) (hG' : G'.form = N.form)
    (hGQ : Q.frame v = fun k y => -G.frame k y) (hGQ' : Q'.frame v = fun k y => -G'.frame k y)
    {J C} (hJ : N.IsExchange s Z G G' m (Q.datum v).massTerm (Q'.datum v).massTerm J C) :
    ∃ τ E', FurtherProofs.InstantonKnot.ArePairSigns (one_mul (1 : ℝ))
      ((Q.datum v).besideStrip Z (Q.datum v).massTerm)
      ((Q'.datum v).besideStrip Z (Q'.datum v).massTerm) J C
      ((Q.datum v).besideLimit Z (Q.datum v).massTerm
        fun l : N.StripLabel Ω s n₀ Q'.direction => l.term Z)
      ((Q'.datum v).besideLimit Z (Q'.datum v).massTerm
        fun l : N.StripLabel Ω s n₀ Q'.direction => l.term Z)
      (N.endSigns Ω s n₀ Q'.direction Z (Q.datum v) ρ)
      (N.endSigns Ω s n₀ Q'.direction Z (Q'.datum v) ρ') τ E' ∧
      ∀ {l l' l₀ : N.StripLabel Ω s n₀ Q'.direction} {t t' t₀ a a' a₀ p p' q},
        l.1.2 = 0 → l'.1.2 = 0 →
        (∃ h, ((Q.datum v).perturb (q := fun _ => (r • l.curve.form, 0)) h).IsNondegenerate
          (reverseField (fun _ => l.curve.monopole r) 0)) →
        (∃ h, ((Q.datum v).perturb (q := fun _ => (r • l'.curve.form, 0)) h).IsNondegenerate
          (reverseField (fun _ => l'.curve.monopole r) 0)) →
        (∃ T ∈ greenHull 1 Z.green (l.term Z) (l'.term Z), T.IsInvertible) →
        l.IsPath Q v Z r (Q.datum v).massTerm t a →
        l'.IsPath Q v Z r (Q.datum v).massTerm t' a' →
        l₀.IsPath Q' v Z r (Q'.datum v).massTerm t₀ a₀ →
        p.1 = ((l, t), ⇑(a.path (Z.M / Z.r))) → p'.1 = ((l', t'), ⇑(a'.path (Z.M / Z.r))) →
        q.1 = ((l₀, t₀), ⇑(a₀.path (Z.M / Z.r))) →
        ArePartnerPaths ((Q.datum v).besideStrip Z (Q.datum v).massTerm)
          ((Q'.datum v).besideStrip Z (Q'.datum v).massTerm) J C p.1.2 q.1.2 →
        ArePartnerPaths ((Q.datum v).besideStrip Z (Q.datum v).massTerm)
          ((Q'.datum v).besideStrip Z (Q'.datum v).massTerm) J C p'.1.2 q.1.2 →
        E' p q * E' p' q = (S l₀.1 l.1.1 * S l₀.1 l'.1.1 : ℤˣ) := by
  refine hJ.exists_swap.elim fun J' h1 => h1.elim fun C' hJ' => ?_
  refine ((h Z hZ).2.2.2 G' G hG' hG hGQ' hGQ J' C' hJ'.1).elim fun τ h1 => h1.elim fun E₁ h1 => ?_
  exact h1.2.exists_mul_eq h1.1 hJ.isComplexFor hJ'.2.1 hJ'.2.2

end SeibergWitten.HeegaardPlug.AlignedField
