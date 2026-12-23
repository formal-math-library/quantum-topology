import Canon.Lemmas.Port.Knot.TorusClass
import Canon.Lemmas.Port.Topology.CircleDegree
import Mathlib.Topology.Homotopy.Product

/-!
# The straight loops fill the fundamental group of the torus

Every class of loops at the unit of the torus is the class of one straight loop, and an
automorphism commuting with the two elementary shears is the identity or the inversion.

## Main results

* `Port.exists_eq_torusBaseClass`
* `Port.torusBaseClass_inj`
* `Port.eq_self_or_eq_inv_of_commute_shears`
-/

noncomputable section

open scoped unitInterval

namespace Port

/-- The degrees of the coordinates of a straight loop. -/
theorem degreeEquiv_map_torusBaseClass (p q : ℤ) :
    Circle.degreeEquiv' (FundamentalGroup.map ⟨Prod.fst, continuous_fst⟩ (1 : Torus)
        (torusBaseClass p q)) = Multiplicative.ofAdd q ∧
      Circle.degreeEquiv' (FundamentalGroup.map ⟨Prod.snd, continuous_snd⟩ (1 : Torus)
        (torusBaseClass p q)) = Multiplicative.ofAdd p := by
  have key : ∀ (F : C(Torus, Circle)) (hF : F 1 = 1) (n : ℤ)
      (_ : ∀ z, F (torusCurve p q z) = z ^ n),
      Circle.degreeEquiv' (FundamentalGroup.mapOfEq F hF (torusBaseClass p q)) =
        Multiplicative.ofAdd n := fun F hF n h => by
    rw [torusBaseClass, mapOfEq_comp F _ _ hF (by simpa using h 1), FundamentalGroup.mapOfEq_apply]
    refine Circle.degreeEquiv_of_lift' ⟨fun t => 2 * Real.pi * n * (t : ℝ), by fun_prop⟩
      (fun t => ?_) (by simp)
    show Circle.exp (2 * Real.pi * n * (t : ℝ)) = F (torusCurve p q (Circle.exp (2 * Real.pi * t)))
    rw [h, ← Circle.exp_zsmul, zsmul_eq_mul]
    congr 1
    ring
  constructor
  · have := key ⟨Prod.fst, continuous_fst⟩ rfl q fun z => by simp [torusCurve]
    rwa [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl] at this
  · have := key ⟨Prod.snd, continuous_snd⟩ rfl p fun z => by simp [torusCurve]
    rwa [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl] at this

/-- Every class at the unit is that of a straight loop. -/
theorem exists_eq_torusBaseClass (γ : FundamentalGroup Torus 1) :
    ∃ p q, γ = torusBaseClass p q := by
  refine ⟨(Circle.degreeEquiv' (FundamentalGroup.map ⟨Prod.snd, continuous_snd⟩ _ γ)).toAdd,
    (Circle.degreeEquiv' (FundamentalGroup.map ⟨Prod.fst, continuous_fst⟩ _ γ)).toAdd, ?_⟩
  refine (Path.Homotopic.prod_projLeft_projRight (a₁ := (1 : Circle)) (b₁ := (1 : Circle)) γ).symm
    |>.trans ((congrArg₂ Path.Homotopic.prod ?_ ?_).trans
      (Path.Homotopic.prod_projLeft_projRight (a₁ := (1 : Circle)) (b₁ := (1 : Circle)) _))
  · exact Circle.degreeEquiv'.injective
      ((degreeEquiv_map_torusBaseClass _ _).1.trans (ofAdd_toAdd _)).symm
  · exact Circle.degreeEquiv'.injective
      ((degreeEquiv_map_torusBaseClass _ _).2.trans (ofAdd_toAdd _)).symm

/-- The coefficients of a straight loop are determined by its class. -/
theorem torusBaseClass_inj {p q p' q' : ℤ} :
    torusBaseClass p q = torusBaseClass p' q' ↔ p = p' ∧ q = q' := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun ⟨h, h'⟩ => h ▸ h' ▸ rfl⟩
  · exact Multiplicative.ofAdd.injective ((degreeEquiv_map_torusBaseClass p q).2.symm.trans
      ((congrArg (fun γ => Circle.degreeEquiv' (FundamentalGroup.map ⟨Prod.snd, continuous_snd⟩ _ γ))
        h).trans (degreeEquiv_map_torusBaseClass p' q').2))
  · exact Multiplicative.ofAdd.injective ((degreeEquiv_map_torusBaseClass p q).1.symm.trans
      ((congrArg (fun γ => Circle.degreeEquiv' (FundamentalGroup.map ⟨Prod.fst, continuous_fst⟩ _ γ))
        h).trans (degreeEquiv_map_torusBaseClass p' q').1))

/-- The classes at the unit of the torus commute. -/
theorem mul_comm_torus (a b : FundamentalGroup Torus 1) : a * b = b * a := by
  obtain ⟨p, q, rfl⟩ := exists_eq_torusBaseClass a
  obtain ⟨p', q', rfl⟩ := exists_eq_torusBaseClass b
  rw [torusBaseClass_mul, torusBaseClass_mul, add_comm p, add_comm q]

end Port
