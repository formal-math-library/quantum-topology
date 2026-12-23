/-
The determinant of the relations of a virtual diagram up to powers of `s t`, without a sign.
-/
import Canon.Lemmas.Diagram.Dart
import Canon.Lemmas.Perm.CycleCount
import Canon.Lemmas.Virtual.Alexander.Polynomials
import Canon.Lemmas.Virtual.Alexander.MoveInvariance
import Canon.Lemmas.Virtual.Arrow.LinkInvariance

/-!
# The generalised Alexander polynomial up to powers of `s t`

Renumbering the columns of `M - P` by the successor of a short arc costs the sign of the successor
permutation.  There are two short arcs at each crossing, so this sign is `-1` to the number of
components, which the moves keep.  With the invariance of the determinant of the classical code
this makes the polynomial invariant up to powers of `s t`.

## Main results

* `StandardForms.VirtualAlexander.componentCount_of_equivalent`: the components of a link.
* `StandardForms.VirtualAlexander.generalizedAlexanderPolynomial_eq_neg_one_pow_mul`: the
  polynomial in terms of the determinant of the classical code.
* `StandardForms.VirtualAlexander.exists_zpow_mul_of_equivalent`: invariance without a sign.
-/

open Matrix Diagram Reidemeister GaussCode Virtual Virtual.Alexander

namespace StandardForms.VirtualAlexander

/-- The sign of a permutation of `m` points with `l` cycles, fixed points counted, is
`(-1) ^ (m + l)`. -/
theorem sign_eq_neg_one_pow_add_numCycles {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) : Equiv.Perm.sign σ = (-1) ^ (Fintype.card α + numCycles σ) := by
  induction σ using Equiv.Perm.swap_induction_on' with
  | one =>
    rw [numCycles_eq_natCard, Equiv.Perm.card_cycles_one, Nat.card_eq_fintype_card, ← two_mul,
      pow_mul, neg_one_sq, one_pow, Equiv.Perm.sign_one]
  | mul_swap f x y hxy ih =>
    rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hxy, ih, numCycles_eq_natCard,
      numCycles_eq_natCard]
    by_cases h : f.SameCycle x y
    · rw [Equiv.Perm.card_cycles_mul_swap_of_sameCycle f h hxy, ← pow_succ, add_assoc]
    · rw [← Equiv.Perm.card_cycles_mul_swap_of_not_sameCycle f h, ← pow_succ, add_assoc,
        add_assoc, pow_add _ _ (_ + (1 + 1)), pow_add _ _ (1 + 1), neg_one_sq, mul_one, ← pow_add]

/-- Diagrams of one virtual link have the same number of components. -/
theorem componentCount_of_equivalent {X Y : OrientedDiagram} (h : X.Equivalent Y) :
    Arrow.componentCount (Arrow.diagramCode X) = Arrow.componentCount (Arrow.diagramCode Y) := by
  induction h with
  | rel U V h =>
    rcases h with h | (h | h) | h | h | h
    · exact (Arrow.sameSum_of_isPlanarIsotopic h).2.2
    · obtain ⟨-, -, -, -, hc⟩ := Arrow.arrowSum_of_addsCurl h
      exact hc.symm
    · obtain ⟨-, -, -, -, hc⟩ := Arrow.arrowSum_of_addsCurl h
      exact hc
    · exact (Arrow.sameSum_of_isClassicalMove2 h).2.2
    · exact (Arrow.sameSum_of_isClassicalMove3 h).2.2
    · exact (Arrow.sameSum_of_isVirtualMove h).2.2
  | refl U => rfl
  | symm U V _ ih => exact ih.symm
  | trans U V W _ _ ih₁ ih₂ => exact ih₁.trans ih₂

variable {R : Type*} [CommRing R] (X : OrientedDiagram)

/-- The determinant of `M - P` is that of the system of the classical code at the inverses, times
`-1` to the number of cycles of the successor. -/
theorem det_squareMatrix_eq (s t : Rˣ) :
    (X.squareMatrix s t).det = (-1) ^ numCycles (Arrow.diagramCode X).nxt *
      transferDet (Arrow.diagramCode X).nxt
        (crossingBlocks s⁻¹ t⁻¹ (Arrow.diagramCode X).sgn) := by
  set σ := (Arrow.diagramCode X).nxt
  have h := det_permute' σ (X.squareMatrix s t)
  rw [squareMatrix_submatrix_nxt, det_neg] at h
  have he : Even (Fintype.card X.Passage) := by simp [OrientedDiagram.Passage]
  have hs : ((Equiv.Perm.sign σ : ℤ) : R) = (-1) ^ numCycles σ := by
    rw [sign_eq_neg_one_pow_add_numCycles, pow_add, he.neg_one_pow, one_mul]
    simp
  rw [hs, he.neg_one_pow, one_mul] at h
  rw [transferDet, h, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

/-- The polynomial is the determinant of the classical code at the inverses, times `-1` to the
number of components. -/
theorem generalizedAlexanderPolynomial_eq_neg_one_pow_mul (s t : Rˣ) :
    X.generalizedAlexanderPolynomial s t =
      (-1) ^ Arrow.componentCount (Arrow.diagramCode X) *
        codeAlexander s⁻¹ t⁻¹ (Arrow.diagramCode X) := by
  unfold OrientedDiagram.generalizedAlexanderPolynomial codeAlexander
  rw [numCrossingFreeComponents_eq]
  split_ifs with h
  · rw [Arrow.componentCount, h, add_zero, det_squareMatrix_eq]
  · rw [mul_zero]

/-- Diagrams of one virtual link have polynomials that differ by a power of `s t`. -/
theorem exists_zpow_mul_of_equivalent {X Y : OrientedDiagram} (s t : Rˣ) (h : X.Equivalent Y) :
    ∃ k : ℤ, Y.generalizedAlexanderPolynomial s t =
      (((s * t) ^ k : Rˣ) : R) * X.generalizedAlexanderPolynomial s t := by
  obtain ⟨n, hn⟩ := codeAlexander_of_equivalent s⁻¹ t⁻¹ h
  refine ⟨-n, ?_⟩
  rw [generalizedAlexanderPolynomial_eq_neg_one_pow_mul,
    generalizedAlexanderPolynomial_eq_neg_one_pow_mul, ← componentCount_of_equivalent h, hn,
    ← mul_inv, _root_.inv_zpow, ← _root_.zpow_neg, mul_left_comm]

end StandardForms.VirtualAlexander
