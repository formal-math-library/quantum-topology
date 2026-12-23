import Canon.Lemmas.CliffordAlgebra.Injective
import Canon.Lemmas.Supergeometry.Line.Arcs
import Canon.Lemmas.Supergeometry.Line.GreenForm
import Canon.Lemmas.Supergeometry.Line.SpinorCoordinates

/-!
# The Clifford algebra of an object with several points

## Main results

* `Supermanifold.LineObject.exists_ι_mul_ne`: over a point the Clifford algebra of an object is not
  commutative if the core has more than one point.
* `Supermanifold.LineFamily.GlobalCoords.ZeroTime.exists_ι_mul_ne`: such an object is a circle that
  is cut at two points.
-/

open CliffordAlgebra (ι)

noncomputable section

universe u

/-- Orthogonal vectors do not commute in a Clifford algebra if one of them is not zero and the other
one is not isotropic. -/
theorem CliffordAlgebra.ι_mul_ne {K E : Type*} [Field K] [NeZero (2 : K)] [AddCommGroup E]
    [Module K E] {Q : QuadraticForm K E} {a b : E} (ha : Q a ≠ 0) (hb : b ≠ 0)
    (h : QuadraticMap.polar Q a b = 0) : ι Q a * ι Q b ≠ ι Q b * ι Q a := fun e => by
  have := invertibleOfNonzero (two_ne_zero (α := K))
  have h₁ := ι_mul_ι_add_swap (Q := Q) a b
  rw [← e, h, map_zero, ← two_smul K, smul_eq_zero_iff_right two_ne_zero] at h₁
  have h₂ := congrArg (ι Q a * ·) h₁
  simp only [mul_zero, ← mul_assoc, ι_sq_scalar, ← Algebra.smul_def,
    smul_eq_zero_iff_right ha] at h₂
  exact hb (ι_injective_of_invertible_two Q (h₂.trans (map_zero _).symm))

namespace Supermanifold

/-- Over a point the Clifford algebra of an object is not commutative if the core has more than one
point. -/
theorem LineObject.exists_ι_mul_ne {S : Supermanifold.{u}} (Y : LineObject S)
    [Nontrivial Y.core.space] {Q : QuadraticForm ℝ Y.Spinor} (hQ : Y.IsGreenForm Q) :
    ∃ a b, ι Q a * ι Q b ≠ ι Q b * ι Q a := by
  classical
  have := Y.finite_core hQ.1
  have := Fintype.ofFinite Y.core.space
  choose c hc hy using fun y => Y.exists_chart (Y.incl y)
  obtain ⟨e, -, he⟩ := Y.exists_coordinates hQ.1 hc hy
  obtain ⟨y, z, hyz⟩ := exists_pair_ne Y.core.space
  simp only [finsum_eq_sum_of_fintype] at he
  refine ⟨e.symm (Pi.single y 1), e.symm (Pi.single z 1), CliffordAlgebra.ι_mul_ne ?_ ?_ ?_⟩
  · rw [he Q hQ, e.apply_symm_apply, Finset.sum_eq_single y (by simp +contextual) (by simp)]
    rcases Y.direction_eq_one_or ⟨Y.incl y, y, rfl⟩ with h | h <;> simp [h]
  · simp
  · rw [QuadraticMap.polar, he Q hQ, he Q hQ, he Q hQ, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [map_add, e.apply_symm_apply, e.apply_symm_apply, Pi.add_apply, Pi.single_apply,
      Pi.single_apply]
    split_ifs with h₁ h₂
    · exact absurd (h₁.symm.trans h₂) hyz
    all_goals ring

/-- The Clifford algebra of a circle over the point that is cut at two points is not commutative. -/
theorem LineFamily.GlobalCoords.ZeroTime.exists_ι_mul_ne {S : Supermanifold.{0}} (hS : S.IsPoint)
    {Y : LineFamily S} {c : GlobalCoords Y} (z : c.ZeroTime) {ℓ : ℝ} (hℓ : 0 < ℓ) (ε : ℤˣ)
    {Q : QuadraticForm ℝ (z.cutCircle hℓ ε).Spinor} (hQ : (z.cutCircle hℓ ε).IsGreenForm Q) :
    ∃ a b, ι Q a * ι Q b ≠ ι Q b * ι Q a := by
  obtain ⟨s⟩ : Nonempty S.space := hS.2.2.elim fun _ => inferInstance
  obtain ⟨k, -⟩ := z.range_incl.superset (congrArg Prod.snd (c.homeomorph.apply_symm_apply (s, 0)))
  have : Nontrivial (z.cutCircle hℓ ε).core.space := ⟨.inl k, .inr k, Sum.inl_ne_inr⟩
  exact (z.cutCircle hℓ ε).exists_ι_mul_ne hQ

end Supermanifold

end
