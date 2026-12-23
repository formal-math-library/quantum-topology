/-
The antifield of a scalar on a point, as a classical observable.
-/
import Canon.Lemmas.FieldTheory.BV.FreeFieldPoint
import Canon.Lemmas.FieldTheory.BV.PointTheory
import Canon.Lemmas.FurtherTheory.BV.ClassicalDifferential

/-!
# The antifield of a scalar on a point

For a scalar `φ` with the action `q φ² / 2` on a point the antifield is a classical observable of
degree `-1` over the whole point alone, and its differential is the equation of motion `q φ`.
-/

namespace StatementNotions.ClassicalObservables

open BVTheory PointModel Finset
open scoped Manifold ContDiff

noncomputable section

/-- The antifield is a classical observable of degree `-1`. -/
theorem isClassicalObservable_antifield :
    IsClassicalObservable (E := bundle ![0, 1]) Set.univ (-1) (coord 1) where
  isDistribution _ := isDistribution_ofCoeff _
  isSymmetric k π s _ := by
    refine sum_congr rfl fun α _ => ?_
    by_cases h : k = 1 ∧ ∀ i, α i = 1
    · obtain rfl := h.1
      obtain rfl : π = 1 := Subsingleton.elim _ _
      simp [reindex, koszulSign]
    · exact (mul_eq_zero_of_left (if_neg h) _).trans (mul_eq_zero_of_left (if_neg h) _).symm
  isOfDegree k s _ hs := by
    refine sum_eq_zero fun α _ => ?_
    by_cases h : k = 1 ∧ ∀ i, α i = 1
    · obtain rfl := h.1
      exact mul_eq_zero_of_right _ (hs _ _ (by simp [FieldBundle.wordDegree, h.2]))
    · exact mul_eq_zero_of_left (if_neg h) _
  hasCompactSupportIn _ := hasCompactSupportIn_univ _

/-- It is no observable over the empty open set. -/
theorem not_isClassicalObservable_antifield :
    ¬IsClassicalObservable (E := bundle ![0, 1]) ∅ (-1) (coord 1) := fun h => by
  obtain ⟨C, hC, -, hsub⟩ := h.hasCompactSupportIn 1
  refine hC (hsub (a := origin 1) (fun W _ hW => ⟨fun _ _ => 1, isTestKernel _,
    fun x _ => by rwa [Subsingleton.elim x (origin 1)], ?_⟩) 0 trivial)
  rw [coord_one]
  exact one_ne_zero

/-- A scalar with the action `q φ² / 2` on a point. -/
abbrev scalar (q : ℝ) : ClassicalTheory 0 Pt where
  toPairedBundle := Models.doublet.toPairedBundle
  differential := matOp (deg := ![0, 1]) !![0, 0; q, 0]
  isEllipticComplex := isEllipticComplex_matOp _
    (fun a c h => by fin_cases a <;> fin_cases c <;> simp at h ⊢)
    (by ext a c; fin_cases a <;> fin_cases c <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
  pairing_differential p u v _ _ _ _ hu := by
    simp only [pairingIntegral, integral_point]
    by_cases hp : (0 : ℤ) = p
    · subst hp
      simp [matOp, Fin.sum_univ_two, Matrix.mulVec, dotProduct]
      ring
    · have h0 : u 0 0 = 0 := hu 0 0 (by simpa using hp)
      simp [matOp, Fin.sum_univ_two, Matrix.mulVec, dotProduct, h0]
  interaction := Models.doublet.interaction
  interaction_eq_zero := Models.doublet.interaction_eq_zero
  isDistribution_interaction := Models.doublet.isDistribution_interaction
  isSymmetric_interaction := Models.doublet.isSymmetric_interaction
  isOfDegree_interaction := Models.doublet.isOfDegree_interaction
  isLocalFunctional_interaction := Models.doublet.isLocalFunctional_interaction
  master_equation m w _ := by
    simp [opDerivation, bracketId, crossId, castFunctional]

/-- It has no interaction. -/
theorem bracketId_interaction (q : ℝ) {O : Jet (bundle ![0, 1])} (hO : ∀ k, O k 0 = 0) (m : ℕ)
    (w : Kernel (bundle ![0, 1]) m) :
    bracketId (scalar q).density (scalar q).coevaluation (scalar q).interaction O m w = 0 := by
  have hz (k : ℕ) :
      firstDerivative (scalar q).density ((scalar q).interaction (1 + k)) = 0 :=
    firstDerivative_eq_zero_of_eq_zero (scalar q).isSmoothPositiveDensity
      ((scalar q).isDistribution_interaction _) rfl
  refine neg_eq_zero.2 ((Finset.sum_apply _ _ _).trans (sum_eq_zero fun p _ =>
    sum_eq_zero fun π _ => (congrArg _ (funext fun y => funext fun γ => ?_)).trans (hO _)))
  exact sum_eq_zero fun c _ => by rw [hz]; exact mul_zero _

/-- The differential of the antifield is the equation of motion. -/
theorem observableDifferential_antifield (q : ℝ) (w : Kernel (bundle ![0, 1]) 1) :
    (scalar q).observableDifferential (coord (deg := ![0, 1]) 1) 1 w =
      q * w (origin 1) fun _ => 0 := by
  have hb := bracketId_interaction q (O := coord 1) (fun k => by simp [coord, ofCoeff]) 1 w
  refine (if_pos (isSmoothKernel_point w)).trans ((congrArg (_ + ·) hb).trans ?_)
  rw [add_zero]
  show ∑ i : Fin 1, coord (deg := ![0, 1]) 1 1 _ = _
  rw [Fin.sum_univ_one, coord_one]
  simp [applyAt, matOp, parity, Matrix.mulVec, dotProduct, FieldBundle.wordDegree,
    show Function.update (fun _ : Fin 1 => (1 : Fin 2)) 0 0 = fun _ => 0 from
      funext fun i => by fin_cases i; rfl]

end

end StatementNotions.ClassicalObservables
