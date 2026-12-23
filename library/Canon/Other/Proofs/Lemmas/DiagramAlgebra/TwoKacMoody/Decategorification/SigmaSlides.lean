import Canon.Other.Proofs.Lemmas.DiagramAlgebra.PresentedTwoCategory.Turn
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Decategorification.StrandMaps

/-!
# Dots and crossings of two colours slide through the comparison

For `i ≠ j` the comparison 2-arrow `E i F j → F j E i` is a crossing turned by the unit and the
counit of colour `j`, so a dot and a crossing of colour `i`, and the mates of those of colour `j`,
slide through it by the quiver Hecke relations.

## Main statements

* `Canon.TwoKacMoody.dot_mul_sigma`, `Canon.TwoKacMoody.mateDot_mul_sigma`: the dots.
* `Canon.TwoKacMoody.cross_mul_sigma`, `Canon.TwoKacMoody.mateCross_mul_sigma`: the crossings.
-/

noncomputable section

namespace Canon

universe u

namespace TwoKacMoody

open Generator SignedIndex TwoPresentation
open GradedTwoQuiver hiding degree source target

variable {I : Type u} {X k Γ : Type*} [AddCommGroup X] [CommRing k] [AddCommGroup Γ]
  {C : GeneralizedCartanMatrix I} {R : GeneralizedRootDatum C X}
  {deg : X → TwoKacMoody.Generator I → Γ} {Q : I → I → MvPolynomial (Fin 2) k}
  {i j : I}

/-- The comparison is a turned crossing. -/
lemma sigma_eq_turn (i j : I) :
    sigma k R deg i j = turn (S := presentation R deg Q) [pos i] [pos i] [neg j] [neg j]
      ((quiver R deg).slice k [] (unit j) []) ((quiver R deg).slice k [] (counit j) [])
      ((quiver R deg).slice k [] (cross j i) []) := by
  simp [sigma, turn, quiver_whisker_slice]

/-- The mate of an endomorphism of one upward strand. -/
lemma strandDuals_mate_singleton (hdeg : IsBalanced R deg) (a : (quiver R deg).DiagramAlgebra k) :
    (strandDuals (k := k) (Q := Q) hdeg).mate [j] [j] a =
      mateBetween (S := presentation R deg Q) [neg j] [neg j]
        ((quiver R deg).slice k [] (unit j) []) ((quiver R deg).slice k [] (counit j) []) a := by
  refine (StrandDuals.mate_apply _ _ _ _).trans ?_
  simp [StrandDuals.dualPath, StrandDuals.pathUnit, StrandDuals.pathCounit, strandDuals]

/-- The mate of an endomorphism of two upward strands. -/
lemma strandDuals_mate_pair (hdeg : IsBalanced R deg) (a : (quiver R deg).DiagramAlgebra k) :
    (strandDuals (k := k) (Q := Q) hdeg).mate [j, j] [j, j] a =
      mateBetween (S := presentation R deg Q) ([neg j] ++ [neg j]) ([neg j] ++ [neg j])
        ((quiver R deg).slice k [] (unit j) [] *
          (quiver R deg).whisker k [neg j] [pos j] ((quiver R deg).slice k [] (unit j) []))
        ((quiver R deg).whisker k [pos j] [neg j] ((quiver R deg).slice k [] (counit j) []) *
          (quiver R deg).slice k [] (counit j) []) a := by
  refine (StrandDuals.mate_apply _ _ _ _).trans ?_
  simp [StrandDuals.dualPath, StrandDuals.pathUnit, StrandDuals.pathCounit, strandDuals]

/-- A dot of colour `i` slides through the comparison. -/
theorem dot_mul_sigma (hdeg : IsBalanced R deg) (hij : i ≠ j) (lam : X) :
    (presentation R deg Q).Congr lam [pos i, neg j] [neg j, pos i]
      (dotAt k R deg [] i [neg j] * sigma k R deg i j)
      (sigma k R deg i j * dotAt k R deg [neg j] i []) := by
  have hp := isDualPair_single (k := k) (Q := Q) hdeg j
  have hx := slice_mem_diagrams (k := k) (Q := quiver R deg) [] (dot i) []
  have hc := slice_mem_diagrams (k := k) (Q := quiver R deg) [] (cross j i) []
  simp only [List.nil_append, List.append_nil, Generator.source, Generator.target] at hx hc
  have r := Congr.of_relation_sub (S := presentation R deg Q)
    (Relation.dotSlideRight (R := R) (deg := deg) (Q := Q)
      (lam + (quiver R deg).pathWeight [neg j]) hij.symm)
  have h₁ := whisker_mul_turn (S := presentation R deg Q) (lam := lam) (A := [pos i])
    (B := [pos i]) (A' := [pos i]) hp hp hc hx
  have h₂ := turn_mul_whisker (S := presentation R deg Q) (lam := lam) (A := [pos i])
    (B := [pos i]) (B' := [pos i]) hp hp hc hx
  rw [sigma_eq_turn (Q := Q)]
  simpa [dotAt, quiver_whisker_slice] using h₁.trans ((turn_congr hp hp
    (by simpa [dotAt, quiver_whisker_slice] using r)).trans h₂.symm)

/-- The mate of a dot of colour `j` slides through the comparison. -/
theorem mateDot_mul_sigma (hdeg : IsBalanced R deg) (hij : i ≠ j) (lam : X) :
    (presentation R deg Q).Congr lam [pos i, neg j] [neg j, pos i]
      ((quiver R deg).whisker k [pos i] []
        ((strandDuals (k := k) (Q := Q) hdeg).mate [j] [j]
          ((quiver R deg).slice k [] (dot j) [])) * sigma k R deg i j)
      (sigma k R deg i j * (quiver R deg).whisker k [] [pos i]
        ((strandDuals (k := k) (Q := Q) hdeg).mate [j] [j]
          ((quiver R deg).slice k [] (dot j) []))) := by
  have hp := isDualPair_single (k := k) (Q := Q) hdeg j
  have hy := slice_mem_diagrams (k := k) (Q := quiver R deg) [] (dot j) []
  have hc := slice_mem_diagrams (k := k) (Q := quiver R deg) [] (cross j i) []
  simp only [List.nil_append, List.append_nil, Generator.source, Generator.target] at hy hc
  have r := Congr.of_relation_sub (S := presentation R deg Q)
    (Relation.dotSlideLeft (R := R) (deg := deg) (Q := Q)
      (lam + (quiver R deg).pathWeight [neg j]) hij.symm)
  have h₁ := mateBetween_mul_turn (S := presentation R deg Q) (lam := lam) (A := [pos i])
    (B := [pos i]) hp hp hp hc hy
  have h₂ := turn_mul_mateBetween (S := presentation R deg Q) (lam := lam) (A := [pos i])
    (B := [pos i]) hp hp hp hc hy
  rw [sigma_eq_turn (Q := Q), strandDuals_mate_singleton hdeg]
  exact h₁.trans ((turn_congr hp hp
    (by simpa [dotAt, quiver_whisker_slice] using r.symm)).trans h₂.symm)

/-- A crossing of colour `i` slides through two comparisons. -/
theorem cross_mul_sigma (hdeg : IsBalanced R deg) (i j : I) (lam : X) :
    (presentation R deg Q).Congr lam [pos i, pos i, neg j] [neg j, pos i, pos i]
      ((quiver R deg).slice k [] (cross i i) [neg j] *
        ((quiver R deg).whisker k [pos i] [] (sigma k R deg i j) *
          (quiver R deg).whisker k [] [pos i] (sigma k R deg i j)))
      (((quiver R deg).whisker k [pos i] [] (sigma k R deg i j) *
        (quiver R deg).whisker k [] [pos i] (sigma k R deg i j)) *
          (quiver R deg).slice k [neg j] (cross i i) []) := by
  have hp := isDualPair_single (k := k) (Q := Q) hdeg j
  have hc := slice_mem_diagrams (k := k) (Q := quiver R deg) [] (cross j i) []
  have ht := slice_mem_diagrams (k := k) (Q := quiver R deg) [] (cross i i) []
  simp only [List.nil_append, List.append_nil, Generator.source, Generator.target] at hc ht
  have r := Congr.of_relation_sub (S := presentation R deg Q)
    (Relation.braid (R := R) (deg := deg) (Q := Q)
      (lam + (quiver R deg).pathWeight [neg j]) j i i fun h => h)
  have h₀ := turn_comp_horizontal (S := presentation R deg Q) (lam := lam) (A := [pos i])
    (B := [pos i]) (A' := [pos i]) (B' := [pos i]) hp hp hp hc hc
  have hf : (quiver R deg).slice k [] (cross j i) [pos i] *
      (quiver R deg).slice k [pos i] (cross j i) [] ∈
        (quiver R deg).diagrams k ([pos j] ++ [pos i, pos i]) ([pos i, pos i] ++ [pos j]) :=
    mul_mem_diagrams (y := [pos i, pos j, pos i])
      (slice_mem_diagrams_of_eq _ _ _ rfl rfl) (slice_mem_diagrams_of_eq _ _ _ rfl rfl)
  have h₁ := whisker_mul_turn (S := presentation R deg Q) (lam := lam) (A := [pos i, pos i])
    (B := [pos i, pos i]) (A' := [pos i, pos i]) hp hp hf ht
  have h₂ := turn_mul_whisker (S := presentation R deg Q) (lam := lam) (A := [pos i, pos i])
    (B := [pos i, pos i]) (B' := [pos i, pos i]) hp hp hf ht
  simp only [← sigma_eq_turn, List.cons_append, List.nil_append, quiver_whisker_slice,
    List.append_nil] at h₀ h₁ h₂
  have hl : (quiver R deg).slice k [] (cross i i) [neg j] ∈
      (quiver R deg).diagrams k [pos i, pos i, neg j] [pos i, pos i, neg j] :=
    slice_mem_diagrams_of_eq _ _ _ rfl rfl
  have hr : (quiver R deg).slice k [neg j] (cross i i) [] ∈
      (quiver R deg).diagrams k [neg j, pos i, pos i] [neg j, pos i, pos i] :=
    slice_mem_diagrams_of_eq _ _ _ rfl rfl
  refine (Congr.mul_left hl h₀).trans
    (h₁.trans ((turn_congr (A := [pos i, pos i]) (B := [pos i, pos i]) hp hp ?_).trans
    (h₂.symm.trans (h₀.symm.mul_right hr))))
  simpa [mul_assoc] using r.symm

/-- The mate of a crossing of colour `j` slides through two comparisons. -/
theorem mateCross_mul_sigma (hdeg : IsBalanced R deg) (i j : I) (lam : X) :
    (presentation R deg Q).Congr lam [pos i, neg j, neg j] [neg j, neg j, pos i]
      ((quiver R deg).whisker k [pos i] []
        ((strandDuals (k := k) (Q := Q) hdeg).mate [j, j] [j, j]
          ((quiver R deg).slice k [] (cross j j) [])) *
        ((quiver R deg).whisker k [] [neg j] (sigma k R deg i j) *
          (quiver R deg).whisker k [neg j] [] (sigma k R deg i j)))
      (((quiver R deg).whisker k [] [neg j] (sigma k R deg i j) *
        (quiver R deg).whisker k [neg j] [] (sigma k R deg i j)) *
          (quiver R deg).whisker k [] [pos i]
            ((strandDuals (k := k) (Q := Q) hdeg).mate [j, j] [j, j]
              ((quiver R deg).slice k [] (cross j j) []))) := by
  have hp := isDualPair_single (k := k) (Q := Q) hdeg j
  have hpp := hp.comp hp
  have hc := slice_mem_diagrams (k := k) (Q := quiver R deg) [] (cross j i) []
  have ht := slice_mem_diagrams (k := k) (Q := quiver R deg) [] (cross j j) []
  simp only [List.nil_append, List.append_nil, Generator.source, Generator.target] at hc ht
  have r := Congr.of_relation_sub (S := presentation R deg Q)
    (Relation.braid (R := R) (deg := deg) (Q := Q)
      (lam + (quiver R deg).pathWeight [neg j, neg j]) j j i fun _ => rfl)
  have h₀ := turn_comp_vertical (S := presentation R deg Q) (lam := lam) (A := [pos i])
    (B := [pos i]) (C := [pos i]) hp hp hp hp hc hc
  have hf : (quiver R deg).slice k [pos j] (cross j i) [] *
      (quiver R deg).slice k [] (cross j i) [pos j] ∈
        (quiver R deg).diagrams k ([pos j] ++ [pos j] ++ [pos i])
          ([pos i] ++ ([pos j] ++ [pos j])) :=
    mul_mem_diagrams (y := [pos j, pos i, pos j])
      (slice_mem_diagrams_of_eq _ _ _ rfl rfl) (slice_mem_diagrams_of_eq _ _ _ rfl rfl)
  have h₁ := mateBetween_mul_turn (S := presentation R deg Q) (lam := lam) (A := [pos i])
    (B := [pos i]) hpp hpp hpp hf ht
  have h₂ := turn_mul_mateBetween (S := presentation R deg Q) (lam := lam) (A := [pos i])
    (B := [pos i]) hpp hpp hpp hf ht
  simp only [← sigma_eq_turn, List.cons_append, List.nil_append, quiver_whisker_slice,
    List.append_nil] at h₀ h₁ h₂
  have hm : (strandDuals (k := k) (Q := Q) hdeg).mate [j, j] [j, j]
      ((quiver R deg).slice k [] (cross j j) []) ∈
        (quiver R deg).diagrams k [neg j, neg j] [neg j, neg j] :=
    (strandDuals (k := k) (Q := Q) hdeg).mate_mem (slice_mem_diagrams_of_eq _ _ _ rfl rfl)
  rw [strandDuals_mate_pair hdeg] at hm ⊢
  simp only [List.cons_append, List.nil_append, quiver_whisker_slice, List.append_nil]
    at hm hpp ⊢
  refine (Congr.mul_left (by simpa using whisker_mem_diagrams [pos i] [] hm) h₀).trans
    (h₁.trans ((turn_congr (A := [pos i]) (B := [pos i]) hpp hpp ?_).trans
      (h₂.symm.trans (h₀.symm.mul_right (by simpa using whisker_mem_diagrams [] [pos i] hm)))))
  simpa [mul_assoc] using r.symm

end TwoKacMoody

end Canon

end
