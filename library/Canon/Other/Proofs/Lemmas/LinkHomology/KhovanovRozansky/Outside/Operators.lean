import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Elimination
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Outside.SkewExtension
import Canon.Other.Proofs.LinkHomology.KhovanovRozansky.LocalMap

/-!
# The operators of the outside of a cube

Exterior multiplication and contraction with the rows, and the two maps that change one crossing
between wide and smoothed, form a fermion family: rows anticommute with rows, crossings with
crossings, and rows commute with crossings.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky

open Outside

namespace LinkMarking

variable {D : LinkDiagram} (μ : LinkMarking D)

/-- The sign of the cube is the Koszul sign of the set of wide edges. -/
lemma edgeSign_eq_koszulSign (s : Finset (Fin D.numCrossings)) (c : Fin D.numCrossings) :
    (Marking.edgeSign (VirtualTangleDiagram.ofLinkDiagram D) s c : ℚ) = koszulSign s c := by
  simp [Marking.edgeSign, koszulSign, Units.val_pow_eq_pow_val]
  rfl

lemma rowUp_apply_eq_koszulTerm (r : Fin μ.numRows) (v : μ.Chain)
    (s : Finset (Fin D.numCrossings)) :
    μ.rowUp r v s = koszulTerm (R := μ.Ring) (Pi.single r 1) 0 r (v s) := by
  show koszulDifferential (R := μ.Ring) (Pi.single r 1) 0 (v s) = _
  rw [koszulDifferential_eq_sum, LinearMap.sum_apply, Finset.sum_eq_single r]
  · intro i _ hi
    funext S
    simp [koszulTerm, Pi.single_eq_of_ne hi]
  · simp

lemma rowDown_apply_eq_koszulTerm (r : Fin μ.numRows) (v : μ.Chain)
    (s : Finset (Fin D.numCrossings)) :
    μ.rowDown r v s = koszulTerm (R := μ.Ring) 0 (Pi.single r 1) r (v s) := by
  show koszulDifferential (R := μ.Ring) 0 (Pi.single r 1) (v s) = _
  rw [koszulDifferential_eq_sum, LinearMap.sum_apply, Finset.sum_eq_single r]
  · intro i _ hi
    funext S
    simp [koszulTerm, Pi.single_eq_of_ne hi]
  · simp

lemma rowUp_apply_apply (r : Fin μ.numRows) (v : μ.Chain) (s : Finset (Fin D.numCrossings))
    (S : Finset (Fin μ.numRows)) :
    μ.rowUp r v s S =
      if r ∈ S then koszulSign S r * v s (symmDiff S {r}) else 0 := by
  rw [rowUp_apply_eq_koszulTerm]
  by_cases h : r ∈ S <;> simp [koszulTerm, h]

lemma rowDown_apply_apply (r : Fin μ.numRows) (v : μ.Chain) (s : Finset (Fin D.numCrossings))
    (S : Finset (Fin μ.numRows)) :
    μ.rowDown r v s S =
      if r ∈ S then 0 else koszulSign S r * v s (symmDiff S {r}) := by
  rw [rowDown_apply_eq_koszulTerm]
  by_cases h : r ∈ S <;> simp [koszulTerm, h]

lemma wideUp_apply (c : Fin D.numCrossings) (v : μ.Chain) (s : Finset (Fin D.numCrossings)) :
    μ.wideUp c v s = if c ∈ s then
      (koszulSign s c : ℚ) • v (symmDiff s {c})
    else 0 := by
  show (if c ∈ s then _ else (0 : μ.Chain →ₗ[ℚ] _)) v = _
  by_cases h : c ∈ s
  · have e : symmDiff s {c} = s.erase c := by
      ext a
      by_cases ha : a = c <;> simp [Finset.mem_symmDiff, ha, h]
    simp [h, e, edgeSign_eq_koszulSign]
  · simp [h]

lemma wideDown_apply (c : Fin D.numCrossings) (v : μ.Chain) (s : Finset (Fin D.numCrossings)) :
    μ.wideDown c v s = if c ∈ s then 0 else
      (koszulSign s c : ℚ) • v (symmDiff s {c}) := by
  show (if c ∈ s then (0 : μ.Chain →ₗ[ℚ] _) else _) v = _
  by_cases h : c ∈ s
  · simp [h]
  · have e : symmDiff s {c} = insert c s := by
      ext a
      by_cases ha : a = c <;> simp [Finset.mem_symmDiff, ha, h]
    simp [h, e, edgeSign_eq_koszulSign]

/-- Exterior multiplication by two different rows or contraction with them anticommute. -/
lemma skew_rows {i j : Fin μ.numRows} (hij : i ≠ j) :
    Skew (μ.rowUp i) (μ.rowUp j) (μ.rowUp j) (-1) ∧
      Skew (μ.rowUp i) (μ.rowDown j) (μ.rowDown j) (-1) ∧
      Skew (μ.rowDown i) (μ.rowUp j) (μ.rowUp j) (-1) ∧
      Skew (μ.rowDown i) (μ.rowDown j) (μ.rowDown j) (-1) := by
  have key : ∀ (x y x' y' : μ.Ring) (f : Finset (Fin μ.numRows) → μ.Ring),
      koszulTerm (R := μ.Ring) (Pi.single i x) (Pi.single i y) i
          (koszulTerm (Pi.single j x') (Pi.single j y') j f) =
        -koszulTerm (R := μ.Ring) (Pi.single j x') (Pi.single j y') j
          (koszulTerm (Pi.single i x) (Pi.single i y) i f) := by
    intro x y x' y' f
    have h := koszulTerm_anticomm (Pi.single i x + Pi.single j x' : Fin μ.numRows → μ.Ring)
      (Pi.single i y + Pi.single j y') hij f
    have ei : koszulTerm (Pi.single i x + Pi.single j x' : Fin μ.numRows → μ.Ring)
        (Pi.single i y + Pi.single j y') i = koszulTerm (Pi.single i x) (Pi.single i y) i := by
      refine LinearMap.ext fun g => funext fun S => ?_; simp [koszulTerm, hij]
    have ej : koszulTerm (Pi.single i x + Pi.single j x' : Fin μ.numRows → μ.Ring)
        (Pi.single i y + Pi.single j y') j = koszulTerm (Pi.single j x') (Pi.single j y') j := by
      refine LinearMap.ext fun g => funext fun S => ?_; simp [koszulTerm, Ne.symm hij]
    rw [ei, ej] at h
    exact eq_neg_of_add_eq_zero_left h
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine .of_apply fun v => funext fun s => ?_ <;>
    simp only [Pi.smul_apply, rowUp_apply_eq_koszulTerm, rowDown_apply_eq_koszulTerm]
  · simpa using key 1 0 1 0 (v s)
  · simpa using key 1 0 0 1 (v s)
  · simpa using key 0 1 1 0 (v s)
  · simpa using key 0 1 0 1 (v s)

/-- The changes of two different crossings anticommute. -/
lemma skew_crossings {c d : Fin D.numCrossings} (hcd : c ≠ d) :
    Skew (μ.wideUp c) (μ.wideUp d) (μ.wideUp d) (-1) ∧
      Skew (μ.wideUp c) (μ.wideDown d) (μ.wideDown d) (-1) ∧
      Skew (μ.wideDown c) (μ.wideUp d) (μ.wideUp d) (-1) ∧
      Skew (μ.wideDown c) (μ.wideDown d) (μ.wideDown d) (-1) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine .of_apply fun v => funext fun s => ?_ <;>
  · have e₁ : c ∈ symmDiff s {d} ↔ c ∈ s := by simp [Finset.mem_symmDiff, hcd]
    have e₂ : d ∈ symmDiff s {c} ↔ d ∈ s := by simp [Finset.mem_symmDiff, Ne.symm hcd]
    simp only [Pi.smul_apply, wideUp_apply, wideDown_apply, koszulSign_symmDiff, e₁, e₂,
      symmDiff_right_comm s {d} {c}]
    by_cases hc : c ∈ s <;> by_cases hd : d ∈ s <;> simp only [hc, hd, if_true, if_false,
      smul_zero, smul_smul]
    rcases lt_or_gt_of_ne hcd with h | h
    · simp only [h, h.asymm, if_true, if_false]
      congr 1
      ring
    · simp only [h, h.asymm, if_true, if_false]
      congr 1
      ring

/-- The operators of a row commute with the changes of a crossing. -/
lemma skew_row_crossing (r : Fin μ.numRows) (c : Fin D.numCrossings) :
    Skew (μ.rowUp r) (μ.wideUp c) (μ.wideUp c) 1 ∧
      Skew (μ.rowUp r) (μ.wideDown c) (μ.wideDown c) 1 ∧
      Skew (μ.rowDown r) (μ.wideUp c) (μ.wideUp c) 1 ∧
      Skew (μ.rowDown r) (μ.wideDown c) (μ.wideDown c) 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine .of_apply fun v => funext fun s => ?_ <;>
    simp only [Pi.smul_apply, one_smul, wideUp_apply, wideDown_apply, rowUp_apply_eq_koszulTerm,
      rowDown_apply_eq_koszulTerm] <;>
    by_cases hc : c ∈ s <;>
    simp [hc, LinearMap.map_smul_of_tower]

lemma rowUp_rowUp (r : Fin μ.numRows) : μ.rowUp r ∘ₗ μ.rowUp r = 0 := by
  refine LinearMap.ext fun v => funext fun s => funext fun S => ?_
  simp only [LinearMap.comp_apply, rowUp_apply_apply]
  by_cases h : r ∈ S <;> simp [h, Finset.mem_symmDiff]

lemma rowDown_rowDown (r : Fin μ.numRows) : μ.rowDown r ∘ₗ μ.rowDown r = 0 := by
  refine LinearMap.ext fun v => funext fun s => funext fun S => ?_
  simp only [LinearMap.comp_apply, rowDown_apply_apply]
  by_cases h : r ∈ S <;> simp [h, Finset.mem_symmDiff]

lemma rowDown_rowUp_add (r : Fin μ.numRows) :
    μ.rowDown r ∘ₗ μ.rowUp r + μ.rowUp r ∘ₗ μ.rowDown r = LinearMap.id := by
  refine LinearMap.ext fun v => funext fun s => funext fun S => ?_
  have h2 := koszulSign_mul_self (R := μ.Ring) S r
  simp only [LinearMap.add_apply, LinearMap.comp_apply, Pi.add_apply, rowUp_apply_apply,
    rowDown_apply_apply, LinearMap.id_apply]
  by_cases h : r ∈ S <;>
    simp [h, Finset.mem_symmDiff, koszulSign_symmDiff, ← mul_assoc, h2]

lemma wideUp_wideUp (c : Fin D.numCrossings) : μ.wideUp c ∘ₗ μ.wideUp c = 0 := by
  refine LinearMap.ext fun v => funext fun s => ?_
  simp only [LinearMap.comp_apply, wideUp_apply]
  by_cases h : c ∈ s <;> simp [h, Finset.mem_symmDiff]

lemma wideDown_wideDown (c : Fin D.numCrossings) : μ.wideDown c ∘ₗ μ.wideDown c = 0 := by
  refine LinearMap.ext fun v => funext fun s => ?_
  simp only [LinearMap.comp_apply, wideDown_apply]
  by_cases h : c ∈ s <;> simp [h, Finset.mem_symmDiff]

lemma wideDown_wideUp_add (c : Fin D.numCrossings) :
    μ.wideDown c ∘ₗ μ.wideUp c + μ.wideUp c ∘ₗ μ.wideDown c = LinearMap.id := by
  refine LinearMap.ext fun v => funext fun s => ?_
  simp only [LinearMap.add_apply, LinearMap.comp_apply, Pi.add_apply, wideUp_apply,
    wideDown_apply, LinearMap.id_apply]
  by_cases h : c ∈ s <;>
    simp [h, Finset.mem_symmDiff, koszulSign_symmDiff, smul_smul,
      koszulSign_mul_self]

/-- The operators of a row commute with multiplication by polynomials. -/
lemma skew_smul_row (P : μ.Ring) (r : Fin μ.numRows) :
    let C : (μ.Chain →ₗ[ℚ] μ.Chain) := DistribSMul.toLinearMap ℚ μ.Chain P
    Skew (μ.rowUp r) C C 1 ∧ Skew (μ.rowDown r) C C 1 := by
  intro C
  refine ⟨?_, ?_⟩ <;> refine .of_apply fun v => funext fun s => ?_ <;>
    simp only [C, DistribSMul.toLinearMap_apply, Pi.smul_apply, one_smul, rowUp_apply_eq_koszulTerm,
      rowDown_apply_eq_koszulTerm] <;>
    exact map_smul _ P (v s)

/-- The changes of a crossing commute with multiplication by polynomials. -/
lemma skew_smul_crossing (P : μ.Ring) (c : Fin D.numCrossings) :
    let C : (μ.Chain →ₗ[ℚ] μ.Chain) := DistribSMul.toLinearMap ℚ μ.Chain P
    Skew (μ.wideUp c) C C 1 ∧ Skew (μ.wideDown c) C C 1 := by
  intro C
  refine ⟨?_, ?_⟩ <;> refine .of_apply fun v => funext fun s => ?_ <;>
    simp only [C, DistribSMul.toLinearMap_apply, Pi.smul_apply, one_smul, wideUp_apply,
      wideDown_apply] <;>
    by_cases h : c ∈ s <;> simp [h, smul_comm _ P]

end LinkMarking

end Canon.LinkHomology.KhovanovRozansky
