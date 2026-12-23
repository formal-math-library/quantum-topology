/-
Closed edge paths conjugated by an edge path.
-/
import Canon.Lemmas.Surface.FatGraph.CyclicReduce

/-!
# Conjugated closed paths

* `Surface.FatGraph.loopHomotopic_walkLoop_conj`: conjugation does not change the free homotopy
  class of the loop of a closed path.
* `Surface.FatGraph.loopHomotopic_walkLoop_of_pathEquiv`: nor do backtracks.
-/

noncomputable section

open Set Function

namespace Surface

namespace FatGraph

variable {G : FatGraph} {u v : G.Dart} {p m l : List G.Dart}

/-- Closed paths which differ by backtracks have freely homotopic loops. -/
theorem loopHomotopic_walkLoop_of_pathEquiv (h : G.IsWalk u l u) (h' : G.IsWalk u m u)
    (he : G.PathEquiv l m) : LoopHomotopic (G.walkLoop u l) (G.walkLoop u m) :=
  loopHomotopic_walkLoop_of_homotopicRel h h' (h.homotopicRel_of_pathEquiv h' he)

/-- A closed path and a conjugate of it have freely homotopic loops. -/
theorem loopHomotopic_walkLoop_conj (hp : G.IsWalk u p v) (hm : G.IsWalk v m v) :
    LoopHomotopic (G.walkLoop u (p ++ (m ++ G.revWalk p))) (G.walkLoop v m) := by
  set W := p ++ (m ++ G.revWalk p) with hW
  have hW' : G.IsWalk u W u := hp.append (hm.append hp.revWalk)
  set L : ℝ := (W.length : ℝ) with hL
  set a : ℝ := (p.length : ℝ) with ha
  have hLa : L = a + (m.length + a) := by simp [hL, ha, hW]
  have hm0 : (0 : ℝ) ≤ m.length := Nat.cast_nonneg _
  let c : ℝ → ℝ := fun s => (projIcc (0 : ℝ) 1 zero_le_one s : ℝ)
  have hend : ∀ x ∈ Icc 0 a, G.pathPoint u W (L - x) = G.pathPoint u W x := fun x hx => by
    rw [hW, hp.pathPoint_append_of_le (hm.append hp.revWalk) hx.2,
      hp.pathPoint_append_of_ge (hm.append hp.revWalk) (by linarith [hx.2]),
      hm.pathPoint_append_of_ge hp.revWalk (by linarith [hx.2]), ← hp.pathPoint_revWalk]
    congr 1
    linarith
  refine ⟨fun q => G.toThickening (G.pathPoint u W
    (c q.1 * a + (L - 2 * (c q.1 * a)) * Int.fract q.2)), ?_, fun t => ?_, fun t => ?_,
    fun s t => by simp [Int.fract_add_one]⟩
  · refine ContinuousOn.comp_fract' (f := fun s t : ℝ => G.toThickening
      (G.pathPoint u W (c s * a + (L - 2 * (c s * a)) * t))) ?_ fun s => ?_
    · refine (G.toThickening.continuous.comp ((continuous_pathPoint hW').comp ?_)).continuousOn
      have hc : Continuous fun z : ℝ × ℝ => c z.1 * a :=
        (continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).mul continuous_const
      exact hc.add ((continuous_const.sub (hc.const_mul 2)).mul continuous_snd)
    · have h01 := (projIcc (0 : ℝ) 1 zero_le_one s).2
      have ha0 : 0 ≤ a := Nat.cast_nonneg _
      rw [mul_zero, add_zero, mul_one,
        show c s * a + (L - 2 * (c s * a)) = L - c s * a by ring,
        hend _ ⟨mul_nonneg h01.1 ha0, mul_le_of_le_one_left ha0 h01.2⟩]
  · simp [c, walkLoop, hL]
  · have hx : (m.length : ℝ) * Int.fract t ≤ m.length :=
      mul_le_of_le_one_right hm0 (Int.fract_lt_one t).le
    simp only [c, projIcc_right, one_mul, hLa, show a + ((m.length : ℝ) + a) - 2 * a = m.length by
      ring]
    rw [hW, hp.pathPoint_append_of_ge (hm.append hp.revWalk)
        (le_add_of_nonneg_right (mul_nonneg hm0 (Int.fract_nonneg t))), add_sub_cancel_left,
      hm.pathPoint_append_of_le hp.revWalk hx]
    rfl

end FatGraph

end Surface

end
