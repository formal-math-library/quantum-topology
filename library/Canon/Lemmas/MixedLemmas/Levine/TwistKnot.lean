/-
The algebraic concordance classes of twist knots.
-/
import Canon.Lemmas.AlgebraicConcordance.GroupMaps
import Canon.Lemmas.AlgebraicConcordance.WitnessFour
import Canon.Lemmas.Knot.CassonGordon.TwistDiagram
import Canon.Lemmas.Knot.CassonGordon.TwistSeifert
import Canon.Lemmas.Knot.TwistKnotSmall
import Canon.Lemmas.MixedLemmas.Levine.Homomorphism

/-!
# The algebraic concordance classes of twist knots

The knot that bounds two plumbed bands with `-1` and `n` full twists has the Seifert matrix with
rows `-1, -1` and `0, n`.  For `n = 1` it is the figure-eight knot, and for `n = 5` twice its class
is not zero.

## Main results

* `MixedLemmas.Levine.eq_neg_mk_twistForm`: the class of a twist knot.
* `MixedLemmas.Levine.two_nsmul_mk_twistForm_ne_zero`: twice a class is not zero.
* `MixedLemmas.Levine.isSphereSeifertMatrix_figureEight`: a Seifert matrix of the figure-eight knot.
-/

open Knot Metric AbstractSeifertForm
open scoped Manifold

namespace MixedLemmas.Levine

/-- Twice the class of the form with rows `1, 1` and `0, -5` is not zero. -/
theorem two_nsmul_mk_twistForm_ne_zero :
    2 • AlgebraicConcordanceGroup.mk (twistForm 1 (-5)) ≠ 0 := fun h => by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h2 := (AlgebraicConcordanceGroup.sum_twist_eq_zero_iff (fun _ : Unit × Fin 2 => (1 : ℤ))
    fun _ => -((5 : ℕ) : ℤ)).1 (by simpa [Finset.sum_const] using h)
  exact AlgConc.Witness.not_hasMetaboliser_two_twistSum (fun _ : Unit => 5) () (q := 3)
    (by norm_num) (by norm_num) (by norm_num) (fun i hi => absurd rfl hi) h2

/-- **The class of a twist knot** is the opposite of the class of the form with rows `1, 1` and
`0, -n`. -/
theorem eq_neg_mk_twistForm
    {l : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → AlgebraicConcordanceGroup}
    (hl : ∀ K (r : ℕ) (S : Matrix (Fin r) (Fin r) ℤ), IsSphereSeifertMatrix K S →
      ∃ h : (Matrix.toBilin' S).IsSeifertForm,
        l K = AlgebraicConcordanceGroup.mk ⟨r, Matrix.toBilin' S, h⟩) (n : ℤ) :
    l (TwistModel.twistedKnot n).toSphere =
      -AlgebraicConcordanceGroup.mk (twistForm 1 (-n)) := by
  have hS := isSphereSeifertMatrix_toSphere (P := 1) (TwistModel.isSeifertMatrix_twistedKnot n)
    (by simp)
  rw [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one] at hS
  obtain ⟨_, he⟩ := hl _ 2 _ hS
  have e : Matrix.toBilin' !![-1, -1; 0, n] = -Matrix.toBilin' (AlgConc.Witness.twist 1 (-n)) := by
    rw [← map_neg]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [AlgConc.Witness.twist]
  rw [he]
  exact Quotient.sound (LinearMap.BilinForm.IsAlgebraicallyConcordant.of_isometry
    (LinearEquiv.refl ℤ _) fun x y => (LinearMap.congr_fun₂ e x y).symm)

/-- The figure-eight knot is the edge of two plumbed bands with full twists of both signs. -/
theorem isotopicB_figureEight_twistedKnot :
    figureEight.toSphere.IsotopicB (TwistModel.twistedKnot 1).toSphere := by
  have h := (TwistModel.isDiagramOf_twistedKnot (n := 1)
    (P := Braid.closureDiagram (n := 3) [(0, false), (1, true), (0, false), (1, true)])
    (o := Braid.closureOrientation _)
    (slot := fun d => Fin.cast (by decide : 8 = TwistSlot.count 1)
      (if d.2 = 1 ∨ d.2 = 3 then (![2, 5, 6, 1] : Fin 4 → Fin 8) d.1 else ![7, 0, 3, 4] d.1))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)).toSphere
  rcases isotopicB_or_reverse_of_closureDiagram_iso _ (by decide) (Diagram.PD.Iso.refl _) h
    Braid.ClosedBraid.isClosure_mk_figureEightWord_inv with h | h
  · exact h.symm
  · exact (h.trans figureEight_isotopic_reverse.symm.toSphere).symm

/-- The figure-eight knot has the Seifert matrix with rows `1, 1` and `0, -1`. -/
theorem isSphereSeifertMatrix_figureEight :
    IsSphereSeifertMatrix figureEight.toSphere !![1, 1; 0, -1] := by
  have h := isSphereSeifertMatrix_toSphere (P := (!![0, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℤ))
    (TwistModel.isSeifertMatrix_twistedKnot 1) (by simp [Matrix.det_fin_two])
  rw [show (!![0, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℤ).transpose * !![-1, -1; 0, 1] *
    !![0, 1; 1, 1] = !![1, 1; 0, -1] by decide] at h
  obtain ⟨k, F, ν, hk, h⟩ := h
  exact ⟨k, F, ν, isotopicB_figureEight_twistedKnot.trans hk, h⟩

end MixedLemmas.Levine
