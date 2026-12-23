import Canon.Other.Proofs.Lemmas.FiniteType.LMO.CableClosure
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.SlideBeads

/-!
# The slide of a closed braid

The algebra of a band slide read on closures by nested cups: a closed word against the closure of
its block cable with one letter between the second and the third place on top. Every circle
carries the correction by the hump once more than it has strands, on both sides, and the joined
circle changes its framing by the opposite of the sign of the letter.

## Main results

* `Canon.FiniteType.LMO.iotaSeries_glue_slide_closure`.
-/

noncomputable section

namespace Canon.FiniteType.LMO

open Gluing CupTree BraidWord CableFormula Function StrandBlocks Kontsevich ChordSeries

variable {n k N nn : ℕ} {s : Fin (n + 2) → ℕ} {w : BraidWord (n + 2)}
  {x : Fin (k + 2) → Fin (n + 2)}

/-- The braided strands of a circle before the last one. -/
def innerBraided (π : Equiv.Perm (Fin (n + 2))) (y : Fin (n + 2)) :
    List (Fin ((n + 2) + (n + 2))) :=
  ((List.range (minimalPeriod π y - 1)).map fun j => π^[j] y).map rightStrand

/-- They lie on the circle, each once, and the last is not among them. -/
theorem innerBraided_spec (π : Equiv.Perm (Fin (n + 2))) (x : Fin (k + 2) → Fin (n + 2))
    (c : Fin (k + 2)) :
    (innerBraided π (x c)).Nodup ∧ rightStrand (π.symm (x c)) ∉ innerBraided π (x c) ∧
      (innerBraided π (x c)).length + 1 = minimalPeriod π (x c) ∧
      ∀ q ∈ innerBraided π (x c), (q, true) ∈ closureGluing π x c := by
  have hpos : 0 < minimalPeriod π (x c) :=
    minimalPeriod_pos_of_mem_periodicPts (π.injective.mem_periodicPts _)
  have hinj : ∀ i < minimalPeriod π (x c), ∀ j < minimalPeriod π (x c),
      π^[i] (x c) = π^[j] (x c) → i = j := fun i hi j hj h =>
    iterate_injOn_Iio_minimalPeriod hi hj h
  have hlast : π^[minimalPeriod π (x c) - 1] (x c) = π.symm (x c) := by
    rw [Equiv.eq_symm_apply, ← iterate_succ_apply' π, Nat.succ_eq_add_one,
      Nat.sub_add_cancel hpos, iterate_minimalPeriod]
  refine ⟨?_, fun h => ?_, by simp [innerBraided]; omega, fun q hq => ?_⟩
  · refine List.Nodup.map (fun a b => (Fin.natAdd_inj _).1) (List.Nodup.map_on ?_ List.nodup_range)
    intro i hi j hj h
    exact hinj i (by have := List.mem_range.1 hi; omega) j (by have := List.mem_range.1 hj; omega) h
  · simp only [innerBraided, List.map_map, List.mem_map, List.mem_range, comp_apply] at h
    obtain ⟨j, hj, h⟩ := h
    have := hinj j (by omega) _ (by omega) (((Fin.natAdd_inj _).1 h).trans hlast.symm)
    omega
  · simp only [innerBraided, List.map_map, List.mem_map, List.mem_range, comp_apply] at hq
    obtain ⟨j, hj, rfl⟩ := hq
    rw [closureGluing_eq]
    exact List.mem_flatMap.2 ⟨_, List.mem_map.2 ⟨j, List.mem_range.2 (by omega), rfl⟩, by simp⟩

/-- A band slide on closed braids: `ι_n` of a closed word, with the correction by the hump once
more than the strands of each circle, is that of the closure of its cable with a letter on top,
with the framing of the joined circle changed, once the value of the cable has the shape of the
algebra of a slide. -/
theorem iotaSeries_glue_slide_closure (hs : ∀ q, 1 ≤ s q) (hN : ∑ q, s q = N)
    (hs2 : ∀ q, s q =
      if (BraidGroup.toPerm (BraidGroup.ofWord w)).SameCycle 0 q then 2 else 1)
    (hp : IsGluing (closureGluing (BraidGroup.toPerm (BraidGroup.ofWord w))⁻¹ x))
    (hx0 : x 0 = 0) (hx1 : x 1 = 1) (g : Fin (N - 1)) (hg : (g : ℕ) = 1) (b : Bool)
    {f : Fin (N + N) → Fin ((n + 2) + (n + 2))} (hf : ∀ a, cablePlaces N s a = some (f a))
    (P : Fin ((n + 2) + (n + 2)) → Fin 2 ↪ Fin (N + N))
    (hP : ∀ q, q ∈ (closureGluing (BraidGroup.toPerm (BraidGroup.ofWord w))⁻¹ x 0).map Prod.fst →
      P q 0 = bothSides (lastPlace hs hN) q ∧ P q 1 = bothSides (firstPlace hs hN) q)
    (ι₃ : Fin 3 ↪ Fin (N + N))
    (hι₃ : ι₃ 0 = bothSides (firstPlace hs hN)
          (rightStrand (BraidGroup.toPerm (BraidGroup.ofWord w) 1)) ∧
      ι₃ 1 = bothSides (lastPlace hs hN)
          (rightStrand (BraidGroup.toPerm (BraidGroup.ofWord w) 0)) ∧
      ι₃ 2 = bothSides (firstPlace hs hN)
          (rightStrand (BraidGroup.toPerm (BraidGroup.ofWord w) 0)))
    {H : ∀ l, ChordSpace ℂ Skeleton.circle l} {ν : UnframedCircleSeries ℂ}
    (hH : hump.IsKontsevichIntegral H) (hν : ν * UnframedCircleSeries.mk H = 1)
    {e : ℤ} (he : e = 1 ∨ e = -1) {F T W : ChordSeries ℂ ((n + 2) + (n + 2))} (hTF : T * F = 1)
    {W' : ChordSeries ℂ (N + N)}
    (hW' : ∀ Y : ChordSeries ℂ (N + N), (∀ y, Commute Y y) → ∀ d,
      FramedChordSpace.glue (isGluing_closureGluing_cable hs hN hs2 hp hx0 hx1 g hg b hf)
          (component ℂ (N + N) d (W' * Y)) =
        FramedChordSpace.glue (isGluing_closureGluing_cable hs hN hs2 hp hx0 hx1 g hg b hf)
          (component ℂ (N + N) d
          (extendStrands (Equiv.swap
              (bothSides (firstPlace hs hN)
                (rightStrand (BraidGroup.toPerm (BraidGroup.ofWord w) 1)))
              (bothSides (lastPlace hs hN)
                (rightStrand (BraidGroup.toPerm (BraidGroup.ofWord w) 0)))).toEmbedding
              (pullStrands f T) *
            extendStrands ι₃ (extendStrands (⟨![0, 2], by decide⟩ : Fin 2 ↪ Fin 3)
                (capTurn kzSeries) * toChordSeries (blockCrossing {2} {0} {1} e kzSeries)) *
            pullStrands f F *
            ((innerBraided (BraidGroup.toPerm (BraidGroup.ofWord w))⁻¹ 0).map fun q =>
              extendStrands (P q) (capTurn kzSeries)).prod *
            pullStrands f W *
            ((innerBraided (BraidGroup.toPerm (BraidGroup.ofWord w))⁻¹ 0).map fun q =>
              extendStrands (P q) (cupTurn kzSeries)).prod *
            extendStrands (P (rightStrand (BraidGroup.toPerm (BraidGroup.ofWord w) 0)))
              (cupTurn kzSeries) * Y))) :
    iotaSeries nn ((List.finRange (k + 2)).foldr (fun j => CircleChordSeries.connectSumAt (.inl j)
        (ν.deframe ^ (minimalPeriod ((BraidGroup.toPerm (BraidGroup.ofWord w))⁻¹ :
          Equiv.Perm (Fin (n + 2))) (x j) + 1)))
        fun d => FramedChordSpace.glue hp (component ℂ ((n + 2) + (n + 2)) d W)) =
      iotaSeries nn ((List.finRange (k + 2)).foldr (fun j => CircleChordSeries.connectSumAt (.inl j)
        (ν.deframe ^ (minimalPeriod ((BraidGroup.toPerm (BraidGroup.ofWord
            (toWord N (blockLetters w s) ++ [(g, b)] : BraidWord N)))⁻¹ : Equiv.Perm (Fin N))
              (cableStart hs hN x j) + 1) * framingFactor (if j = 1 then -e else 0)))
        fun d => FramedChordSpace.glue (isGluing_closureGluing_cable hs hN hs2 hp hx0 hx1 g hg b hf)
          (component ℂ (N + N) d W')) := by
  set σ := BraidGroup.toPerm (BraidGroup.ofWord w)
  set π : Equiv.Perm (Fin (n + 2)) := σ⁻¹
  have hπ : ∀ y, π.symm y = σ y := fun y => rfl
  obtain ⟨P₀, hc⟩ := exists_closureGluing_eq_append π x 0
  obtain ⟨P₁, hi⟩ := exists_closureGluing_eq_append π x 1
  rw [hx0, hπ] at hc
  rw [hx1, hπ] at hi
  obtain ⟨hnd, hnc, hlen, hmem⟩ := innerBraided_spec π x 0
  rw [hx0] at hnd hnc hlen hmem
  rw [hπ] at hnc
  have hh := iotaSeries_glue_slide_beads (n := nn) hp
    (isGluing_closureGluing_cable hs hN hs2 hp hx0 hx1 g hg b hf)
    (f := f) (κ := bothSides (firstPlace hs hN)) (μ := bothSides (lastPlace hs hN))
    (fun z hz => cable_double hs hN hs2 hx0 hf hz)
    (fun z hz => cable_single hs hN hs2 hx0 hf hz)
    (closureGluing_cable_of_ne_one hs hN hs2 hp hx1 g hg b zero_ne_one)
    (closureGluing_cable_one hs hN hs2 hx0 hx1 g hg b)
    (fun e => closureGluing_cable_of_ne_one hs hN hs2 hp hx1 g hg b
      (succ_succ_ne_zero_one e).2)
    hc hi P hP ι₃ hι₃ _ hnd hnc hmem (fun d => rightStrand (x d.succ.succ))
    (fun d => by
      rw [closureGluing_eq]
      exact List.mem_flatMap.2 ⟨x d.succ.succ, List.mem_map.2 ⟨0, List.mem_range.2
        (minimalPeriod_pos_of_mem_periodicPts (π.injective.mem_periodicPts _)), rfl⟩, by simp⟩)
    (minimalPeriod π (x 1)) (fun d => minimalPeriod π (x d.succ.succ) + 1) hH hν he hTF hW'
  refine Eq.trans (congrArg _ (List.foldr_ext _ _ _ fun j _ Y => ?_))
    (hh.trans (congrArg _ (List.foldr_ext _ _ _ fun j _ Y => ?_))) <;> congr 1
  · induction j using Fin.cases with
    | zero => rw [hx0, Fin.cases_zero]; congr 1; simp only [π, σ] at hlen ⊢; omega
    | succ j =>
      induction j using Fin.cases with
      | zero => rw [Fin.cases_succ, Fin.cases_zero]; rfl
      | succ d => rfl
  · induction j using Fin.cases with
    | zero =>
      rw [cableStart, if_neg zero_ne_one, (period_firstPlace hs hN hs2 hp hx1 g hg b zero_ne_one).1,
        if_neg zero_ne_one, hx0]
      simp only [Fin.cases_zero]
      congr 2
      simp only [π, σ] at hlen ⊢
      omega
    | succ j =>
      induction j using Fin.cases with
      | zero =>
        simp only [Fin.cases_succ, Fin.cases_zero]
        simp only [Fin.succ_zero_eq_one, if_true, cableStart]
        rw [(period_lastPlace hs hN hs2 hx0 hx1 g hg b).1, hx0]
        congr 2
        simp only [π, σ] at hlen ⊢
        omega
      | succ d =>
        rw [cableStart, if_neg (succ_succ_ne_zero_one d).2, if_neg (succ_succ_ne_zero_one d).2,
          (period_firstPlace hs hN hs2 hp hx1 g hg b (succ_succ_ne_zero_one d).2).1]
        rfl

end Canon.FiniteType.LMO

end
