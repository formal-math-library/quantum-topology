import Canon.Lemmas.Soergel.Bridge
import Canon.Lemmas.Soergel.Relations
import Canon.Lemmas.Braid.WordProduct

/-!
# Rouquier complexes of words of the same braid are homotopy equivalent

The complexes `F_i = (B_i → R(1))` and `F_i⁻¹ = (R(-1) → B_i)` of the positive and the negative
crossing of the strands `i`, `i + 1` satisfy, up to homotopy equivalence of complexes of graded
bimodules over any commutative ring `k`,

* `F_i ⊗ F_i⁻¹ ≃ R ≃ F_i⁻¹ ⊗ F_i` (`htpyEquiv_positiveEH_tensor_negativeEH`,
  `htpyEquiv_negativeEH_tensor_positiveEH`),
* `F_i ⊗ F_j ≃ F_j ⊗ F_i` for `i + 2 ≤ j` (`htpyEquiv_positiveEH_tensor_comm`),
* `(F_i ⊗ F_j) ⊗ F_i ≃ (F_j ⊗ F_i) ⊗ F_j` for `j = i + 1` (`htpyEquiv_positiveEH_tensor_braid`),

and therefore the Rouquier complexes of two words that represent the same braid are homotopy
equivalent (`rouquierEH_htpyEquiv_of_mk_eq`, `homotopyEquivalent_rouquierEH_of_mk_eq`).

Each relation is transported to the model: tensoring with `F_i` or `F_i⁻¹` is the functor
`Fp (lo i) (hi i)` or `Fm (lo i) (hi i)` (`positiveEH_tensor`, `negativeEH_tensor`), and the
relations between these functors on the regular bimodule are the explicit homotopy equivalences
of `Canon.Lemmas.Soergel.Relations`.
-/

namespace Soergel

open BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

/-- Tensoring with the complex of a positive crossing, computed in the model, up to a homotopy
equivalence of the second factor. -/
theorem htpyEquiv_positiveEH_tensor_of (i : Fin (n - 1)) {X Y : BimoduleComplex k n}
    (h : HtpyEquiv X Y) : HtpyEquiv ((positiveEH k n i).tensor X) (Fp (lo n i) (hi n i) Y) :=
  ((HtpyEquiv.refl _).tensor h).trans (positiveEH_tensor k n i Y)

/-- Tensoring with the complex of a negative crossing, computed in the model, up to a homotopy
equivalence of the second factor. -/
theorem htpyEquiv_negativeEH_tensor_of (i : Fin (n - 1)) {X Y : BimoduleComplex k n}
    (h : HtpyEquiv X Y) : HtpyEquiv ((negativeEH k n i).tensor X) (Fm (lo n i) (hi n i) Y) :=
  ((HtpyEquiv.refl _).tensor h).trans (negativeEH_tensor k n i Y)

variable (k n)

/-- The complex of a positive crossing is its model over the regular bimodule. -/
theorem htpyEquiv_positiveEH_Fp (i : Fin (n - 1)) :
    HtpyEquiv (positiveEH k n i) (Fp (lo n i) (hi n i) (regular k n)) :=
  (HtpyEquiv.rightUnit (positiveEH k n i)).symm.trans (positiveEH_tensor k n i (regular k n))

/-- The complex of a negative crossing is its model over the regular bimodule. -/
theorem htpyEquiv_negativeEH_Fm (i : Fin (n - 1)) :
    HtpyEquiv (negativeEH k n i) (Fm (lo n i) (hi n i) (regular k n)) :=
  (HtpyEquiv.rightUnit (negativeEH k n i)).symm.trans (negativeEH_tensor k n i (regular k n))

/-- Rouquier's relation `F_i ⊗ F_i⁻¹ ≃ R`. -/
theorem htpyEquiv_positiveEH_tensor_negativeEH (i : Fin (n - 1)) :
    HtpyEquiv ((positiveEH k n i).tensor (negativeEH k n i)) (regular k n) :=
  (htpyEquiv_positiveEH_tensor_of i (htpyEquiv_negativeEH_Fm k n i)).trans
    (htpyEquiv_Fp_Fm_regular _ _ (lo_ne_hi n i))

/-- Rouquier's relation `F_i⁻¹ ⊗ F_i ≃ R`. -/
theorem htpyEquiv_negativeEH_tensor_positiveEH (i : Fin (n - 1)) :
    HtpyEquiv ((negativeEH k n i).tensor (positiveEH k n i)) (regular k n) :=
  (htpyEquiv_negativeEH_tensor_of i (htpyEquiv_positiveEH_Fp k n i)).trans
    (htpyEquiv_Fm_Fp_regular _ _ (lo_ne_hi n i))

/-- Far commutation: `F_i ⊗ F_j ≃ F_j ⊗ F_i` for `i + 2 ≤ j`. -/
theorem htpyEquiv_positiveEH_tensor_comm (i j : Fin (n - 1)) (hij : i.val + 2 ≤ j.val) :
    HtpyEquiv ((positiveEH k n i).tensor (positiveEH k n j))
      ((positiveEH k n j).tensor (positiveEH k n i)) := by
  have h1 : lo n i ≠ lo n j := fun h => by
    have h' := congrArg Fin.val h
    simp only [lo] at h'
    omega
  have h2 : lo n i ≠ hi n j := fun h => by
    have h' := congrArg Fin.val h
    simp only [lo, hi] at h'
    omega
  have h3 : hi n i ≠ lo n j := fun h => by
    have h' := congrArg Fin.val h
    simp only [lo, hi] at h'
    omega
  have h4 : hi n i ≠ hi n j := fun h => by
    have h' := congrArg Fin.val h
    simp only [hi] at h'
    omega
  exact ((htpyEquiv_positiveEH_tensor_of i (htpyEquiv_positiveEH_Fp k n j)).trans
    (htpyEquiv_Fp_Fp_far _ _ _ _ h1 h2 h3 h4)).trans
    (htpyEquiv_positiveEH_tensor_of j (htpyEquiv_positiveEH_Fp k n i)).symm

/-- The braid relation: `(F_i ⊗ F_j) ⊗ F_i ≃ (F_j ⊗ F_i) ⊗ F_j` for `j = i + 1`. -/
theorem htpyEquiv_positiveEH_tensor_braid (i j : Fin (n - 1)) (hij : i.val + 1 = j.val) :
    HtpyEquiv (((positiveEH k n i).tensor (positiveEH k n j)).tensor (positiveEH k n i))
      (((positiveEH k n j).tensor (positiveEH k n i)).tensor (positiveEH k n j)) := by
  have h0 : lo n j = hi n i := Fin.ext (by
    simp only [lo, hi]
    omega)
  have h1 : lo n i ≠ hi n i := lo_ne_hi n i
  have h2 : lo n i ≠ hi n j := fun h => by
    have h' := congrArg Fin.val h
    simp only [lo, hi] at h'
    omega
  have h3 : hi n i ≠ hi n j := fun h => by
    have h' := congrArg Fin.val h
    simp only [hi] at h'
    omega
  have e1 : HtpyEquiv (((positiveEH k n i).tensor (positiveEH k n j)).tensor (positiveEH k n i))
      (Fp (lo n i) (hi n i) (Fp (hi n i) (hi n j) (Fp (lo n i) (hi n i) (regular k n)))) := by
    have e := (HtpyEquiv.assoc (positiveEH k n i) (positiveEH k n j) (positiveEH k n i)).trans
      (htpyEquiv_positiveEH_tensor_of i
        (htpyEquiv_positiveEH_tensor_of j (htpyEquiv_positiveEH_Fp k n i)))
    rwa [h0] at e
  have e2 : HtpyEquiv (((positiveEH k n j).tensor (positiveEH k n i)).tensor (positiveEH k n j))
      (Fp (hi n i) (hi n j) (Fp (lo n i) (hi n i) (Fp (hi n i) (hi n j) (regular k n)))) := by
    have e := (HtpyEquiv.assoc (positiveEH k n j) (positiveEH k n i) (positiveEH k n j)).trans
      (htpyEquiv_positiveEH_tensor_of j
        (htpyEquiv_positiveEH_tensor_of i (htpyEquiv_positiveEH_Fp k n j)))
    rwa [h0] at e
  exact (e1.trans (htpyEquiv_Fp_braid _ _ _ h1 h2 h3)).trans e2.symm

/-- The Rouquier complexes of two words that represent the same braid are homotopy equivalent,
over any commutative ring. -/
theorem rouquierEH_htpyEquiv_of_mk_eq (w w' : List (Fin (n - 1) × Bool))
    (h : Braid.BraidGroup.mk n (FreeGroup.mk w) = Braid.BraidGroup.mk n (FreeGroup.mk w')) :
    HtpyEquiv (rouquierEH k n w) (rouquierEH k n w') :=
  Braid.BraidGroup.foldr_rel_of_mk_eq (r := HtpyEquiv) (mul := BimoduleComplex.tensor)
    (one := regular k n) ⟨HtpyEquiv.refl, HtpyEquiv.symm, HtpyEquiv.trans⟩
    (fun _ _ _ _ h1 h2 => h1.tensor h2) HtpyEquiv.assoc HtpyEquiv.leftUnit HtpyEquiv.rightUnit
    (positiveEH k n) (negativeEH k n)
    (htpyEquiv_positiveEH_tensor_negativeEH k n) (htpyEquiv_negativeEH_tensor_positiveEH k n)
    (htpyEquiv_positiveEH_tensor_comm k n) (htpyEquiv_positiveEH_tensor_braid k n) h

/-- The Rouquier complexes of two words that represent the same braid are homotopy equivalent,
over any commutative ring. -/
theorem homotopyEquivalent_rouquierEH_of_mk_eq (w w' : List (Fin (n - 1) × Bool))
    (h : Braid.BraidGroup.mk n (FreeGroup.mk w) = Braid.BraidGroup.mk n (FreeGroup.mk w')) :
    (rouquierEH k n w).HomotopyEquivalent (rouquierEH k n w') :=
  (rouquierEH_htpyEquiv_of_mk_eq k n w w' h).homotopyEquivalent

end Soergel
