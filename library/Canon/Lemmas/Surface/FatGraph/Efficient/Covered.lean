/-
An uncovered dart at a puncture goes to an uncovered dart.
-/
import Canon.Lemmas.Surface.FatGraph.Efficient.FoldRuns

/-!
# Uncovered darts

* `Surface.FatGraph.FatMap.IsLegal.not_covered_base`: if no chord of the turns passes over a
  marked dart, none passes over the dart under its first strand.
-/

noncomputable section

open Classical

namespace Surface

namespace FatGraph

variable {G : FatGraph}

namespace FatMap

/-- **An uncovered dart at a puncture goes to an uncovered dart.** -/
theorem IsLegal.not_covered_base {g : FatMap G G} (hg : g.IsLegal) {a : G.Dart} (ha : a ∈ G.marked)
    (hn : ∀ (b : G.Dart) (i r : ℕ), (G.σ ^ i) b = a → 0 < i → i < r → r ≤ G.valence b →
      (b, r) ∉ g.takenEnds)
    (b' : G.Dart) (i r : ℕ) (hA : (G.σ ^ i) b' = (g.first a).over) (hi : 0 < i) (hir : i < r)
    (hr : r ≤ G.valence b') : (b', r) ∉ g.takenEnds := by
  intro hmem
  set z := g.first a with hz
  have hzm : z.IsMarked := g.isMarked_first ha
  have hne : b' ≠ z.over := fun e => by
    have h := pow_ne_pow (a := b') (i := 0) hi
      (show i < 0 + G.steps b' b' by change i < 0 + G.valence b'; omega)
    exact h (by rw [hA, ← e]; simp)
  have hvz : G.SameVertex b' z.over := hA ▸ sameVertex_σ_pow b' i
  have hzi : ∀ x : g.Strands, x.over = b' → g.arcLen x z = i := fun x hx => by
    rw [g.arcLen_of_over_ne (hx ▸ hne), hx]
    exact pow_inj_of_le_valence (steps_pos hvz) hi (steps_le_self hvz) (by omega)
      ((pow_steps hvz).trans hA.symm)
  -- the chord cannot be the image of a turn free of marked strands
  have free : ∀ x y : g.Strands, x ≠ y → x.SameVertex y → x.over = b' → g.arcLen x y = r →
      g.IsFree x y → False := fun x y hxy hsv hxo hlen hf => by
    refine hf z hzm (g.cycBtw_of_arcLen_lt (g.sameVertex_over hsv) (hxo ▸ hvz)
      (fun e => hne (hxo.symm.trans (congrArg Strand.over e.symm))) (Ne.symm hxy) ?_)
    rw [hzi x hxo, hlen]
    exact hir
  obtain ⟨s, hs, k, hk⟩ := hmem
  cases k with
  | zero =>
    obtain ⟨hso, hkey⟩ :=
      Prod.mk.inj (show (s.over, g.turnKey s (g.nextStrand s)) = (b', r) from hk)
    obtain ⟨h₁, h₂, -, -, -⟩ := g.nextStrand_spec hs
    obtain ⟨hlen, hf⟩ := g.turnKey_eq_arcLen h₁ (by omega) (by rw [hso]; omega)
    exact free _ _ h₂ h₁ hso (hlen.symm.trans hkey) hf
  | succ k =>
    rw [Function.iterate_succ_apply'] at hk
    have he : g.endImage^[k] (g.turnEnd s) ∈ g.takenEnds := ⟨s, hs, k, rfl⟩
    revert hk he
    generalize g.endImage^[k] (g.turnEnd s) = e
    obtain ⟨b, q⟩ := e
    intro hk he
    obtain ⟨hbo, hkey⟩ := Prod.mk.inj (show ((g.first b).over, g.imageKey (b, q)) = (b', r) from hk)
    obtain ⟨hlen, hle, hfree⟩ := g.imageKey_eq_arcLen (e := (b, q)) (by omega)
      (show g.imageKey (b, q) ≤ G.valence (g.first b).over by rw [hbo]; omega)
    rw [hkey] at hlen
    have hsv := g.first_sameVertex (sameVertex_mateDart (b, q))
    by_cases hb : b ∈ G.marked
    · have hqN : q ≤ G.valence b := hle hb
      rw [mateDart_of_le hqN] at hlen
      have hab : G.SameVertex b a := g.marked_injective b hb a ha (by
        rw [g.base_eq, g.base_eq, List.head_eq_getElem, List.head_eq_getElem]
        exact (show G.SameVertex (g.first b).over z.over from hbo ▸ hvz))
      have hj0 := steps_pos hab
      have hjN : G.steps b a ≤ G.valence b := steps_le_self hab
      by_cases hjq : G.steps b a < q
      · exact hn b _ q (pow_steps hab) hj0 hjq hqN he
      by_cases hjq' : G.steps b a = q
      · rw [← hjq', pow_steps hab, hzi _ hbo] at hlen
        omega
      have hjN' : G.steps b a < G.valence b := lt_of_le_of_ne hjN fun e => by
        have h := pow_steps hab
        rw [e, σ_pow_valence] at h
        exact hne (hbo.symm.trans (by rw [hz, h]))
      have hbtw := btw_pow (a := b) (hg.isChordEnd he).1 (show q < G.steps b a by omega) hjN'
      rw [pow_steps hab] at hbtw
      have hadd := g.arcLen_add (g.ordered (g.first b) (g.first _) z rfl rfl rfl hbtw)
      rw [hzi _ hbo, ← hlen] at hadd
      omega
    · refine free _ _ (fun e => ?_) hsv hbo hlen.symm (hfree hb)
      have hq := hg.isChordEnd he
      have hqN := hq.le_valence_of_notMem hb
      have hqlt := hq.2
      rw [keyBound_of_notMem hb] at hqlt
      have e' := g.first_injective e
      rw [mateDart_of_le hqN] at e'
      exact pow_ne_pow (a := b) (i := 0) hq.1 (by change q < 0 + G.valence b; omega)
        (by simpa using e')

end FatMap

end FatGraph

end Surface

end
