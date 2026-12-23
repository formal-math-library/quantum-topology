/-
The full twist of two strands closes to the Hopf link.
-/
import Canon.Lemmas.Tangle.Closure.ClaspClosure
import Canon.Lemmas.Tangle.Isotopy
import Canon.Lemmas.Tangle.StrandExamples

/-!
# The closure of a full twist

The full twist of two descending strands and the clasp turn the same way: the horizontal vectors
from one strand to the other lie, at every height, on one side of a line or point in the same
direction.  So the straight family between them consists of string links with the same ends.

## Main results

* `TangleB.twoHelix_two_pi_fixedEndIsotopic_clasp`: the full twist is fixed-end isotopic to the
  clasp.
* `TangleB.twoHelix_two_pi_closesTo_hopfLink`: it closes to the Hopf link, whose linking number
  is `-1` (`Knot.Link.linkingNumber_hopfLink`).
-/

noncomputable section

open Set
open scoped Manifold ContDiff Real

namespace TangleB

namespace FullTwist

open Real (smoothTransition)

/-- The strands between the full twist, at the weight `0`, and the clasp, at the weight `1`. -/
def blend (w : ℝ) (i : Fin 2) (s : ℝ) : ℝ × ℝ × ℝ :=
  ((1 - w) * (1 / 2 + twoHelixRadius i * Real.cos (2 * π * s)) +
      w * (ClaspLoops.strand i.castSucc s).1,
    (1 - w) * (twoHelixRadius i * Real.sin (2 * π * s)) + w * (ClaspLoops.strand i.castSucc s).2.1,
    1 - s)

/-- The strands in between are smooth in the weight and the parameter. -/
theorem contDiff_blend (i : Fin 2) : ContDiff ℝ ∞ fun p : ℝ × ℝ => blend p.1 i p.2 := by
  have hc : ContDiff ℝ ∞ fun p : ℝ × ℝ => ClaspLoops.strand i.castSucc p.2 :=
    (ClaspLoops.contDiff_strand _).comp contDiff_snd
  have hk : ContDiff ℝ ∞ fun p : ℝ × ℝ => 2 * π * p.2 := contDiff_const.mul contDiff_snd
  exact (((contDiff_const.sub contDiff_fst).mul
      (contDiff_const.add (contDiff_const.mul (Real.contDiff_cos.comp hk)))).add
    (contDiff_fst.mul (contDiff_fst.comp hc))).prodMk
    ((((contDiff_const.sub contDiff_fst).mul (contDiff_const.mul (Real.contDiff_sin.comp hk))).add
      (contDiff_fst.mul (contDiff_fst.comp (contDiff_snd.comp hc)))).prodMk
        (contDiff_const.sub contDiff_snd))

/-- The ends stay over `1 / 4` and `3 / 4`. -/
theorem blend_ends (w : ℝ) (i : Fin 2) :
    blend w i 0 = (ClaspLoops.place i.castSucc, 0, 1) ∧
      blend w i 1 = (ClaspLoops.place i.castSucc, 0, 0) := by
  constructor <;> fin_cases i <;>
    simp [blend, (ClaspLoops.strand_ends _).1, (ClaspLoops.strand_ends _).2, ClaspLoops.place,
      twoHelixRadius] <;> ring

/-- At no height do the two strands meet. -/
theorem blend_zero_ne_one {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    blend w 0 s ≠ blend w 1 s := by
  intro h
  have hx := congrArg Prod.fst h
  have hy := congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) h
  simp [blend, ClaspLoops.strand, ClaspLoops.place, twoHelixRadius] at hx hy
  have hh := ClaspLoops.hook_mem ((2 * s - 1) / 4)
  -- the two parts of the second coordinate have the same sign
  rcases lt_trichotomy s (1 / 2) with h' | h' | h'
  · rcases hs.1.eq_or_lt with rfl | hs0
    · norm_num [ClaspLoops.hook, Real.smoothTransition.zero_of_nonpos] at hx
      linarith
    · have hn : 0 < Real.sin (2 * π * s) :=
        Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
      have hb : BentLoops.bend s < 0 := mul_neg_of_pos_of_neg
        (smoothTransition.pos_of_pos (by nlinarith)) (by linarith)
      rcases hw.1.eq_or_lt with rfl | hw0
      · linarith
      · nlinarith [mul_neg_of_pos_of_neg hw0 hb,
          mul_nonneg (sub_nonneg.2 hw.2) hn.le]
  · subst h'
    rw [show (2 : ℝ) * π * (1 / 2) = π by ring, Real.cos_pi] at hx
    norm_num [ClaspLoops.hook_zero] at hx
    linarith [hw.1, hw.2]
  · rcases hs.2.eq_or_lt with rfl | hs1
    · norm_num [ClaspLoops.hook, Real.smoothTransition.zero_of_nonpos] at hx
      linarith
    · have hn : Real.sin (2 * π * s) < 0 := by
        have := Real.sin_pos_of_pos_of_lt_pi (x := 2 * π * s - π) (by nlinarith [Real.pi_pos])
          (by nlinarith [Real.pi_pos])
        rw [Real.sin_sub_pi] at this
        linarith
      have hb : 0 < BentLoops.bend s :=
        mul_pos (smoothTransition.pos_of_pos (by nlinarith)) (by linarith)
      rcases hw.1.eq_or_lt with rfl | hw0
      · linarith
      · nlinarith [mul_pos hw0 hb,
          mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hw.2) hn.le]

/-- Between their ends the strands stay inside the box. -/
theorem blend_mem_openBox {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) (i : Fin 2) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) : blend w i s ∈ openBox 1 1 := by
  obtain ⟨a1, a2, a3, a4, -, -⟩ := ClaspLoops.strand_mem_openBox i.castSucc hs
  have hr : |twoHelixRadius i| = 1 / 4 := abs_twoHelixRadius i
  obtain ⟨b1, b2, b3, b4, -, -⟩ := helixStrand_mem_box (c := 1 / 2) (r := twoHelixRadius i)
    (w := 1) (a := 2 * π) one_pos (by rw [hr]; norm_num) (by rw [hr]; norm_num)
    (by rw [hr]; norm_num) hs
  simp only [helixStrand] at b1 b2 b3 b4
  have hw' := sub_nonneg.2 hw.2
  refine ⟨?_, ?_, ?_, ?_, by simp [blend, hs.2], by simp [blend, hs.1]⟩ <;>
    simp only [blend] <;> rcases hw.1.eq_or_lt with rfl | hw0
  · simpa using b1
  · nlinarith [mul_pos hw0 a1, mul_nonneg hw' b1.le]
  · simpa using b2
  · nlinarith [mul_pos hw0 (sub_pos.2 a2), mul_nonneg hw' (sub_nonneg.2 b2.le)]
  · simpa using b3
  · nlinarith [mul_pos hw0 (sub_pos.2 a3), mul_nonneg hw' (sub_nonneg.2 b3.le)]
  · simpa using b4
  · nlinarith [mul_pos hw0 (sub_pos.2 a4), mul_nonneg hw' (sub_nonneg.2 b4.le)]

/-- The tangles in between. -/
def family (u : ℝ) : TangleB 2 0 :=
  ofStrands 1 1 one_pos one_pos (blend (smoothTransition u))
    (fun i => (contDiff_blend i).comp (contDiff_const.prodMk contDiff_id))
    (fun i s _ h => by
      have hd : HasDerivAt (fun s => (blend (smoothTransition u) i s).2.2) (-1) s :=
        (hasDerivAt_id s).const_sub 1
      have h' := (((contDiff_blend i).comp ((contDiff_const (c := smoothTransition u)).prodMk
        contDiff_id)).differentiable (by simp) s).hasDerivAt
      have h3 : HasDerivAt (fun s => (blend (smoothTransition u) i s).2.2)
          (deriv (blend (smoothTransition u) i) s).2.2 s :=
        (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivAt s
          ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ)).comp_hasDerivAt s h')
      rw [h] at h3
      exact absurd (hd.unique h3) (by norm_num))
    (fun i i' s hs s' _ h => by
      obtain rfl : s = s' := by
        have := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) h
        simpa [blend] using this
      obtain rfl | rfl : i = 0 ∨ i = 1 := (by omega) <;>
        obtain rfl | rfl : i' = 0 ∨ i' = 1 := (by omega)
      · exact ⟨rfl, rfl⟩
      · exact absurd h (blend_zero_ne_one (BentLoops.weight_mem u) hs)
      · exact absurd h.symm (blend_zero_ne_one (BentLoops.weight_mem u) hs)
      · exact ⟨rfl, rfl⟩)
    (fun i _ hs => blend_mem_openBox (BentLoops.weight_mem u) i hs)
    (fun i => by
      rw [(blend_ends _ i).1]
      refine ⟨?_, ?_, rfl, Or.inr rfl⟩ <;> fin_cases i <;> norm_num [ClaspLoops.place])
    (fun i => by
      rw [(blend_ends _ i).2]
      refine ⟨?_, ?_, rfl, Or.inl rfl⟩ <;> fin_cases i <;> norm_num [ClaspLoops.place])

end FullTwist

open FullTwist

/-- The full twist of two strands is fixed-end isotopic to the clasp. -/
theorem twoHelix_two_pi_fixedEndIsotopic_clasp :
    (twoHelix 1 one_pos (2 * π) Real.sin_two_pi).FixedEndIsotopic
      (ClaspLoops.clasp Fin.castSuccEmb) := by
  refine ⟨family, ⟨fun _ => rfl, fun _ => rfl,
    fun i => (contDiff_blend i).comp
      ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd),
    fun j => j.elim0⟩, fun u i => ?_, ?_, ?_⟩
  · exact ⟨(blend_ends _ i).1.trans (blend_ends _ i).1.symm,
      (blend_ends _ i).2.trans (blend_ends _ i).2.symm⟩
  · refine isReparam_of_eqOn rfl rfl (fun i s _ => ?_) fun j => j.elim0
    simp [family, ofStrands, blend, twoHelix_arc]
  · refine isReparam_of_eqOn rfl rfl (fun i s _ => ?_) fun j => j.elim0
    simp [family, ofStrands, blend, ClaspLoops.clasp, ClaspLoops.strand]

/-- **The full twist of two strands closes to the Hopf link.** -/
theorem twoHelix_two_pi_closesTo_hopfLink :
    (twoHelix 1 one_pos (2 * π) Real.sin_two_pi).ClosesTo Knot.hopfLink := by
  obtain ⟨-, T', K, hT, ho, hK, hf⟩ := ClaspLoops.clasp_closesTo_hopfLink
  refine ⟨⟨fun i => ClaspLoops.place i.castSucc, rfl, fun i => ?_⟩, T', K,
    twoHelix_two_pi_fixedEndIsotopic_clasp.trans hT, fun i => (ho i).trans ?_, hK, hf⟩
  · constructor <;> fin_cases i <;>
      simp [twoHelix_arc, twoHelixRadius, ClaspLoops.place] <;> ring
  · rw [twoHelix_arc, ClaspLoops.clasp_arc]
    refine (ClaspLoops.strand_ends _).1.trans ?_
    fin_cases i <;> simp [twoHelixRadius, ClaspLoops.place] <;> ring

end TangleB

end
