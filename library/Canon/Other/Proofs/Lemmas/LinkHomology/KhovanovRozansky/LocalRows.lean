import Canon.Other.Proofs.LinkHomology.KhovanovRozansky.LocalMap
import Mathlib.Algebra.MvPolynomial.Rename

/-!
# Operators on the rows of a marked diagram

The values of the exterior multiplications and contractions by rows, and the linearity over
polynomials of a map that is the identity outside when every mark is outside.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky

namespace LinkMarking

variable {D : LinkDiagram} (μ : LinkMarking D)

/-- The value of the exterior multiplication by a row. -/
lemma rowUp_apply_erase (r : Fin μ.numRows) (v : μ.Chain) (s : Finset (Fin D.numCrossings))
    (S : Finset (Fin μ.numRows)) :
    μ.rowUp r v s S = if r ∈ S then koszulSign (S.erase r) r * v s (S.erase r) else 0 := by
  show (∑ i ∈ S, koszulSign (S.erase i) i * (Pi.single r 1 : Fin _ → μ.Ring) i *
    v s (S.erase i)) + ∑ i ∈ Sᶜ, koszulSign S i * 0 * v s (insert i S) = _
  simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_const_zero, add_zero, Finset.sum_ite_eq']

end LinkMarking

/-- A map that is the identity outside is linear over the polynomials in the marks when all marks
are outside. -/
lemma DiagramMatching.IsOutsideLinear.map_smul_rename {D D' : LinkDiagram}
    {L : DiagramMatching D D'} {p h : ZMod 2} {f : L.marking.Chain →ₗ[ℚ] L.marking'.Chain}
    (hf : L.IsOutsideLinear p h f) (e : L.marking.InternalMark → L.marking'.InternalMark)
    (he : ∀ m, e m ∈ L.marks m) (q : L.marking.Ring) (v : L.marking.Chain) :
    f (q • v) = (MvPolynomial.rename e q : L.marking'.Ring) • f v := by
  induction q using MvPolynomial.induction_on generalizing v with
  | C a =>
    obtain ⟨c, rfl⟩ := MvPolynomial.C_surjective (Fin 0) a
    have h₁ : (MvPolynomial.C (MvPolynomial.C c) : L.marking.Ring) • v = c • v := by
      rw [← algebraMap_smul L.marking.Ring c v]; rfl
    have h₂ : (MvPolynomial.C (MvPolynomial.C c) : L.marking'.Ring) • f v = c • f v := by
      rw [← algebraMap_smul L.marking'.Ring c (f v)]; rfl
    rw [h₁, map_smul, MvPolynomial.rename_C, h₂]
  | add q r hq hr => rw [add_smul, map_add, hq, hr, map_add, add_smul]
  | mul_X q m hq =>
    rw [mul_smul, hq, hf.1 m (e m) (he m), map_mul, MvPolynomial.rename_X, mul_smul]

end Canon.LinkHomology.KhovanovRozansky
