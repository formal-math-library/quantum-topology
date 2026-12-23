import Canon.Other.Proofs.DiagramAlgebra.PresentedTwoCategory.Adjoint
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Brundan.DotCyclic
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Brundan.RespectsLocal
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Brundan.SidewaysInverse

/-!
# The relations of the cyclic categorified quantum group hold in a 2-Kac–Moody algebra

The map `fromCyclic` respects the relations of `U(g)`, given the right rotation of the crossing,
and each downward strand is left adjoint to the upward strand of its colour.

## Main statements

* `Canon.TwoKacMoody.Brundan.respects_fromCyclic`: the relations of `U(g)` in `A`.
* `Canon.TwoKacMoody.Brundan.isAdjointPair_neg_pos`: the second adjunction.
-/

noncomputable section

namespace Canon

namespace TwoKacMoody.Brundan

open CategorifiedQuantumGroup SignedIndex TwoPresentation
open GradedTwoQuiver hiding degree source target

variable {I X k : Type*} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] [CommRing k]
  {D : CartanDatum I} {R : RootDatum D X} {P : KLRParameters D k} (C : BubbleParameters R P)

/-- The dot between the second cup and cap is the downward dot. -/
theorem cupL_mul_xA_mul_capL {lam : X} (u : SignedSequence I) (i : I) (v : SignedSequence I) :
    cupLA C lam (u ++ [neg i]) i v *
        (xA R P lam (u ++ [neg i]) i (neg i :: v) * capLA C lam u i (neg i :: v)) =
      xD R P lam u i v := by
  rw [← mul_assoc, cupL_mul_xA, mul_assoc]
  have hs : xD R P lam (u ++ [neg i, pos i]) i v * capLA C lam u i (neg i :: v) =
      capLA C lam u i (neg i :: v) * xD R P lam u i v := by
    have h := localArrow_slide (S := A R P) (lam := lam) u [] v
      (capLDiagram_mem C i (lam + R.seqWeight (neg i :: v))) (dotDownDiagram_mem (R := R) i)
    simp only [List.cons_append, List.nil_append, List.append_nil] at h
    rw [← loc_dotDownDiagram, ← loc_dotDownDiagram]
    exact h.symm
  rw [List.append_assoc, List.cons_append, List.nil_append, hs, ← mul_assoc, cupL_mul_capL_neg,
    e_mul_xD rfl]

lemma fromCyclic_zigzagLeft_pos (x : X) (i : I) :
    fromAr C x [pos i] ((CategorifiedQuantumGroup.quiver R).slice k [] (.cup (pos i)) [pos i] *
        (CategorifiedQuantumGroup.quiver R).slice k [pos i] (.cap (neg i)) []) =
      fromAr C x [pos i] 1 := by
  rw [fromAr_cupL_mul C (w := [pos i]) [] i [pos i] rfl,
    ← mul_one ((CategorifiedQuantumGroup.quiver R).slice k [pos i] (.cap (neg i)) [])]
  simp only [List.nil_append]
  rw [fromAr_capL_mul C (w := [pos i, neg i, pos i]) [pos i] i [] rfl, fromAr_one,
    capL_mul_e C (by simp), fromAr_one]
  exact cupL_mul_capL_pos C [] i []

lemma fromCyclic_zigzagRight_neg (x : X) (i : I) :
    fromAr C x [neg i] ((CategorifiedQuantumGroup.quiver R).slice k [neg i] (.cup (pos i)) [] *
        (CategorifiedQuantumGroup.quiver R).slice k [] (.cap (neg i)) [neg i]) =
      fromAr C x [neg i] 1 := by
  rw [fromAr_cupL_mul C (w := [neg i]) [neg i] i [] rfl,
    ← mul_one ((CategorifiedQuantumGroup.quiver R).slice k [] (.cap (neg i)) [neg i])]
  simp only [List.cons_append, List.nil_append]
  rw [fromAr_capL_mul C (w := [neg i, pos i, neg i]) [] i [neg i] rfl, fromAr_one,
    capL_mul_e C (by simp), fromAr_one]
  exact cupL_mul_capL_neg C [] i []

lemma fromCyclic_dotCyclicRight (x : X) (i : I) :
    fromAr C x [neg i] ((CategorifiedQuantumGroup.quiver R).slice k [neg i] (.cup (pos i)) [] *
        CategorifiedQuantumGroup.dotAt k R [neg i] (pos i) [neg i] *
        (CategorifiedQuantumGroup.quiver R).slice k [] (.cap (neg i)) [neg i]) =
      fromAr C x [neg i] (CategorifiedQuantumGroup.dotAt k R [] (neg i) []) := by
  have hd : fromAr C x [neg i] (CategorifiedQuantumGroup.dotAt k R [] (neg i) []) =
      xD R P x [] i [] := by
    show ar x [neg i] (fromCyclicDiagrams C x _) = _
    rw [CategorifiedQuantumGroup.dotAt, fromCyclic_slice, whisker_nil_nil]
    exact loc_dotDownDiagram [] [] i
  rw [mul_assoc, fromAr_cupL_mul C (w := [neg i]) [neg i] i [] rfl,
    ← mul_one ((CategorifiedQuantumGroup.quiver R).slice k [] (.cap (neg i)) [neg i]),
    ← pow_one (CategorifiedQuantumGroup.dotAt k R [neg i] (pos i) [neg i]), hd]
  simp only [List.cons_append, List.nil_append]
  rw [fromAr_dot_pow_mul C (w := [neg i, pos i, neg i]) [neg i] i [neg i] rfl,
    fromAr_capL_mul C (w := [neg i, pos i, neg i]) [] i [neg i] rfl, fromAr_one,
    capL_mul_e C (by simp), pow_one]
  exact cupL_mul_xA_mul_capL C [] i []

lemma fromAr_crossFE (x : X) (i j : I) :
    fromAr C x [neg j, pos i] (crossFE k R j i) =
      cupLA C x [neg j, pos i] j [] *
        (tauA R P x [neg j] i j [neg j] * capLA C x [] j [pos i, neg j]) := by
  rw [crossFE, mul_assoc, fromAr_cupL_mul C (w := [neg j, pos i]) [neg j, pos i] j [] rfl]
  simp only [List.cons_append, List.nil_append]
  rw [fromAr_crossUp_mul C (w := [neg j, pos i, pos j, neg j]) [neg j] i j [neg j] rfl,
    ← mul_one ((CategorifiedQuantumGroup.quiver R).slice k [] (.cap (neg j)) [pos i, neg j])]
  simp only [List.cons_append, List.nil_append]
  rw [fromAr_capL_mul C (w := [neg j, pos j, pos i, neg j]) [] j [pos i, neg j] rfl, fromAr_one,
    capL_mul_e C (by simp)]

lemma fromAr_crossFE_of_ne (x : X) {i j : I} (hij : i ≠ j) :
    fromAr C x [neg j, pos i] (crossFE k R j i) = sigmaInvA R P x [] i j [] := by
  rw [fromAr_crossFE]
  exact cupL_mul_cross_mul_capL C hij [] []

lemma fromAr_crossFE_self (x : X) (i : I) :
    fromAr C x [neg i, pos i] (crossFE k R i i) = -sigmaInvA R P x [] i i [] := by
  rw [fromAr_crossFE]
  exact cupL_mul_cross_mul_capL_self C [] i []

/-- The relations of `U(g)` hold in `A`, given the right rotation of the crossing. -/
theorem respects_fromCyclic_of_crossCyclicRight
    (hX : ∀ (x : X) (i j : I), fromAr C x [neg i, neg j]
      ((CategorifiedQuantumGroup.quiver R).slice k [neg i, neg j] (.cup (pos i)) [] *
        (CategorifiedQuantumGroup.quiver R).slice k [neg i, neg j, pos i] (.cup (pos j)) [neg i] *
        (CategorifiedQuantumGroup.quiver R).slice k [neg i, neg j] (.crossUp i j) [neg j, neg i] *
        (CategorifiedQuantumGroup.quiver R).slice k [neg i] (.cap (neg j)) [pos i, neg j, neg i] *
        (CategorifiedQuantumGroup.quiver R).slice k [] (.cap (neg i)) [neg j, neg i]) =
      fromAr C x [neg i, neg j]
        ((CategorifiedQuantumGroup.quiver R).slice k [] (.crossDown i j) [])) :
    (fromCyclic C).Respects := by
  rintro x s t _ ⟨a, b, h, rfl⟩
  refine mem_relations_fromCyclic C h ?_
  cases h with
  | zigzagLeft s =>
    cases s with
    | pos i => exact fromCyclic_zigzagLeft_pos C x i
    | neg i => exact fromCyclic_zigzagLeft_neg C x i
  | zigzagRight s =>
    cases s with
    | pos i => exact fromCyclic_zigzagRight_pos C x i
    | neg i => exact fromCyclic_zigzagRight_neg C x i
  | dotCyclicLeft i => exact congrArg (ar x [neg i]) (fromCyclic_dotCyclicLeft C x i)
  | dotCyclicRight i => exact fromCyclic_dotCyclicRight C x i
  | crossCyclicRight i j => exact hX x i j
  | crossCyclicLeft i j => exact congrArg (ar x [neg i, neg j]) (fromCyclic_crossCyclicLeft C x i j)
  | nilHeckeLeft i => exact fromCyclic_nilHeckeLeft C x i
  | nilHeckeRight i => exact fromCyclic_nilHeckeRight C x i
  | dotSlideLeft hij => exact fromCyclic_dotSlideLeft C x hij
  | dotSlideRight hij => exact fromCyclic_dotSlideRight C x hij
  | crossSquare i j => exact fromCyclic_crossSquare C x i j
  | braid i j l hil => exact fromCyclic_braid C x i j l hil
  | braidDifference hij => exact fromCyclic_braidDifference C x hij
  | mixedEF hij => exact fromCyclic_mixedEF C x hij (fromAr_crossFE_of_ne C x hij)
  | mixedFE hij => exact fromCyclic_mixedFE C x hij (fromAr_crossFE_of_ne C x hij.symm)
  | clockwiseNegative i m hm => exact fromCyclic_clockwiseNegative C x i m hm
  | counterclockwiseNegative i m hm => exact fromCyclic_counterclockwiseNegative C x i m hm
  | clockwiseDegreeZero i hi => exact fromCyclic_clockwiseDegreeZero C x i hi
  | counterclockwiseDegreeZero i hi => exact fromCyclic_counterclockwiseDegreeZero C x i hi
  | curlRight i => exact fromCyclic_curlRight C x i
  | curlLeft i => exact fromCyclic_curlLeft C x i
  | decomposeEF i => exact fromCyclic_decomposeEF C x i (fromAr_crossFE_self C x i)
  | decomposeFE i => exact fromCyclic_decomposeFE C x i (fromAr_crossFE_self C x i)

/-- The zigzag of the second cup and cap on a downward strand as a congruence of diagrams. -/
lemma congr_cupLDiagram_mul_capLDiagram_neg (i : I) (x : X) :
    (A R P).Congr x [neg i] [neg i]
      ((qA R).whisker k [neg i] [] (cupLDiagram C i x) *
        (qA R).whisker k [] [neg i] (capLDiagram C i (x + R.seqWeight [neg i]))) 1 := by
  have h₁ := whisker_mem_diagrams [neg i] [] (cupLDiagram_mem C i x)
  have h₂ := whisker_mem_diagrams [] [neg i] (capLDiagram_mem C i (x + R.seqWeight [neg i]))
  simp only [List.nil_append, List.append_nil, List.cons_append] at h₁ h₂
  refine congr_of_toA (mul_mem_diagrams h₁ h₂) (one_mem_diagrams _) ?_
  have h := cupL_mul_capL_neg (lam := x) C [] i []
  rw [cupLA, capLA, loc_apply, loc_apply] at h
  simp only [List.nil_append, List.append_nil, List.cons_append, RootDatum.seqWeight_nil,
    add_zero] at h
  rw [map_mul, map_one, mul_one, ← mul_assoc]
  refine Eq.trans ?_ h
  rw [toA, e, e, idArrow_mul_toArrows (S := A R P) h₁, idArrow_mul_toArrows (S := A R P) h₂,
    ← idArrow_mul_toArrows (S := A R P) h₂, ← mul_assoc, arrow_mul_idArrow]

include C in
/-- Each downward strand is left adjoint to the upward strand of its colour, up to a shift. -/
theorem isAdjointPair_neg_pos (i : I) (x : X) :
    (A R P).IsAdjointPair x (x + R.root i) [neg i] [pos i] := by
  have hp : ∀ l, (A R P).quiver.pathWeight l = R.seqWeight l :=
    fun l => R.toGeneralized_seqWeight l
  have hpos : R.seqWeight [pos i] = R.root i := by simp [RootDatum.seqWeight]
  have hneg : x + R.root i + R.seqWeight [neg i] = x := by
    simp [RootDatum.seqWeight]
  refine ⟨by rw [hp, hpos], by rw [hp, hneg],
    (CategorifiedQuantumGroup.Generator.cup (pos i)).degree R (x + R.root i),
    cupLDiagram C i (x + R.root i), capLDiagram C i x,
    fromImage_mem C (x + R.root i) (.cup (pos i)), ?_, ?_, ?_⟩
  · have h := fromImage_mem C x (.cap (neg i))
    have hd : -CategorifiedQuantumGroup.Generator.degree R (x + R.root i) (.cup (pos i)) =
        CategorifiedQuantumGroup.Generator.degree R x (.cap (neg i)) := by
      simp [CategorifiedQuantumGroup.Generator.degree, SignedIndex.sign, SignedIndex.index,
        R.coroot_root, D.a_self]
      ring
    rw [hd]
    exact h
  · have h := congr_cupLDiagram_mul_capLDiagram C i x
    rwa [hpos] at h
  · have h := congr_cupLDiagram_mul_capLDiagram_neg C i (x + R.root i)
    rwa [hneg] at h

end TwoKacMoody.Brundan

end Canon

end
