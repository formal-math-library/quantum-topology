import Canon.Other.Proofs.FiniteType.Kontsevich.LinkRenormalized
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.Reversal.Hump

/-!
# The renormalised integral of a link with reversed components

Running a component backwards keeps its number of critical points, and reversal fixes the integral
of the hump, so the renormalised integral is reversed like the preliminary one.

## Main results

* `Canon.Link.IsRenormalizedKontsevichIntegral.reverseComponents`.
-/

noncomputable section

open Set Function

namespace Canon

open FiniteType Kontsevich

/-- Running components backwards keeps the numbers of critical points of the height. -/
theorem Link.numCriticalPoints_reverseComponents (L : Link) (r : Fin L.numComponents → Bool)
    (i : Fin L.numComponents) :
    (L.reverseComponents r).numCriticalPoints i = L.numCriticalPoints i := by
  have hinv : ∀ x ∈ Ico (0 : ℝ) 1, Int.fract (-Int.fract (-x)) = x := fun x hx => by
    simpa [flipEnd] using
      congrArg Prod.snd (flipEnd_flipEnd (r := fun _ : Fin 1 => true) (a := (0, x)) hx)
  show {s ∈ Ico (0 : ℝ) 1 |
      deriv (height ∘ fun t => if r i then L.curve i (-t) else L.curve i t) s = 0}.ncard = _
  cases hr : r i
  · simp only [Bool.false_eq_true, if_false]
    rfl
  have hd : ∀ s, deriv (height ∘ fun t => L.curve i (-t)) s =
      -deriv (height ∘ L.curve i) (Int.fract (-s)) := fun s =>
    deriv_flip (f := height ∘ L.curve i) (L.periodic_height i) s
  refine Set.ncard_congr (fun s _ => Int.fract (-s)) ?_ ?_ ?_
  · intro s hs
    exact ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, by simpa [hd] using hs.2⟩
  · intro a b ha hb h
    rw [← hinv a ha.1, ← hinv b hb.1, h]
  · intro b hb
    refine ⟨Int.fract (-b), ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_⟩, hinv b hb.1⟩
    simpa [hd, hinv b hb.1] using hb.2

/-- The renormalised integral of a link with reversed components is the reversed one. -/
theorem Link.IsRenormalizedKontsevichIntegral.reverseComponents {L : Link}
    {Zt : ∀ m, ChordSpace ℂ (Skeleton.circles L.numComponents) m}
    (h : L.IsRenormalizedKontsevichIntegral Zt) (r : Fin L.numComponents → Bool) :
    (L.reverseComponents r).IsRenormalizedKontsevichIntegral
      fun m => ChordSpace.reverse (reversedCircles r) (Zt m) := by
  obtain ⟨Z, H, hZ, hH, hE⟩ := h
  refine ⟨_, H, hZ.reverseComponents r, hH, ?_⟩
  rw [← hE]
  have e := UnframedCircleSeries.reverse_foldr_connectSumAt
    (X := Skeleton.circles L.numComponents) (reversedCircles r)
    (List.finRange L.numComponents) id
    (fun i => UnframedCircleSeries.mk H ^ (L.numCriticalPoints i / 2 - 1))
    (fun i => (isReversalInvariant_hump hH).pow _) Zt
  refine Eq.trans ?_ e.symm
  unfold Link.humpCorrection
  show List.foldr (fun i : Fin L.numComponents => _) _ (List.finRange L.numComponents) = _
  exact congrArg (fun f => List.foldr f _ _)
    (funext fun i => by rw [L.numCriticalPoints_reverseComponents r i]; rfl)

end Canon
