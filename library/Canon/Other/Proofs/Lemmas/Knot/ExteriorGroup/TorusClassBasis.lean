import Canon.Other.Proofs.Lemmas.Knot.TorusClass
import Canon.Other.Proofs.Lemmas.Topology.CircleDegree
import Mathlib.Topology.Homotopy.Product

/-!
# The straight loops fill the fundamental group of the torus

Every class of loops at the unit of the torus is the class of one straight loop, and an
automorphism commuting with the two elementary shears is the identity or the inversion.

## Main results

* `Canon.exists_eq_torusBaseClass`
* `Canon.torusBaseClass_inj`
* `Canon.eq_self_or_eq_inv_of_commute_shears`
-/

noncomputable section

open scoped unitInterval

namespace Canon

/-- The degrees of the coordinates of a straight loop. -/
theorem degreeEquiv_map_torusBaseClass (p q : ℤ) :
    Circle.degreeEquiv (FundamentalGroup.map ⟨Prod.fst, continuous_fst⟩ (1 : Torus)
        (torusBaseClass p q)) = Multiplicative.ofAdd q ∧
      Circle.degreeEquiv (FundamentalGroup.map ⟨Prod.snd, continuous_snd⟩ (1 : Torus)
        (torusBaseClass p q)) = Multiplicative.ofAdd p := by
  have key : ∀ (F : C(Torus, Circle)) (hF : F 1 = 1) (n : ℤ)
      (_ : ∀ z, F (torusCurve p q z) = z ^ n),
      Circle.degreeEquiv (FundamentalGroup.mapOfEq F hF (torusBaseClass p q)) =
        Multiplicative.ofAdd n := fun F hF n h => by
    rw [torusBaseClass, mapOfEq_comp F _ _ hF (by simpa using h 1), FundamentalGroup.mapOfEq_apply]
    refine Circle.degreeEquiv_of_lift ⟨fun t => 2 * Real.pi * n * (t : ℝ), by fun_prop⟩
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
  refine ⟨(Circle.degreeEquiv (FundamentalGroup.map ⟨Prod.snd, continuous_snd⟩ _ γ)).toAdd,
    (Circle.degreeEquiv (FundamentalGroup.map ⟨Prod.fst, continuous_fst⟩ _ γ)).toAdd, ?_⟩
  refine (Path.Homotopic.prod_projLeft_projRight (a₁ := (1 : Circle)) (b₁ := (1 : Circle)) γ).symm
    |>.trans ((congrArg₂ Path.Homotopic.prod ?_ ?_).trans
      (Path.Homotopic.prod_projLeft_projRight (a₁ := (1 : Circle)) (b₁ := (1 : Circle)) _))
  · exact Circle.degreeEquiv.injective
      ((degreeEquiv_map_torusBaseClass _ _).1.trans (ofAdd_toAdd _)).symm
  · exact Circle.degreeEquiv.injective
      ((degreeEquiv_map_torusBaseClass _ _).2.trans (ofAdd_toAdd _)).symm

/-- The coefficients of a straight loop are determined by its class. -/
theorem torusBaseClass_inj {p q p' q' : ℤ} :
    torusBaseClass p q = torusBaseClass p' q' ↔ p = p' ∧ q = q' := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun ⟨h, h'⟩ => h ▸ h' ▸ rfl⟩
  · exact Multiplicative.ofAdd.injective ((degreeEquiv_map_torusBaseClass p q).2.symm.trans
      ((congrArg (fun γ => Circle.degreeEquiv (FundamentalGroup.map ⟨Prod.snd, continuous_snd⟩ _ γ))
        h).trans (degreeEquiv_map_torusBaseClass p' q').2))
  · exact Multiplicative.ofAdd.injective ((degreeEquiv_map_torusBaseClass p q).1.symm.trans
      ((congrArg (fun γ => Circle.degreeEquiv (FundamentalGroup.map ⟨Prod.fst, continuous_fst⟩ _ γ))
        h).trans (degreeEquiv_map_torusBaseClass p' q').1))

/-- The classes at the unit of the torus commute. -/
theorem mul_comm_torus (a b : FundamentalGroup Torus 1) : a * b = b * a := by
  obtain ⟨p, q, rfl⟩ := exists_eq_torusBaseClass a
  obtain ⟨p', q', rfl⟩ := exists_eq_torusBaseClass b
  rw [torusBaseClass_mul, torusBaseClass_mul, add_comm p, add_comm q]

/-- An automorphism of the group of the torus commuting with the two elementary shears is the
identity or the inversion. -/
theorem eq_self_or_eq_inv_of_commute_shears
    {θ : FundamentalGroup Torus 1 →* FundamentalGroup Torus 1} (hθ : Function.Surjective θ)
    (hA : ∀ a, θ (FundamentalGroup.mapOfEq (torusMatrixMap 1 0 1 1) (torusMatrixMap_one ..) a) =
      FundamentalGroup.mapOfEq (torusMatrixMap 1 0 1 1) (torusMatrixMap_one ..) (θ a))
    (hB : ∀ a, θ (FundamentalGroup.mapOfEq (torusMatrixMap 1 1 0 1) (torusMatrixMap_one ..) a) =
      FundamentalGroup.mapOfEq (torusMatrixMap 1 1 0 1) (torusMatrixMap_one ..) (θ a)) :
    (∀ a, θ a = a) ∨ ∀ a, θ a = a⁻¹ := by
  obtain ⟨α, γ, he⟩ := exists_eq_torusBaseClass (θ (torusBaseClass 1 0))
  obtain ⟨β, δ, hf⟩ := exists_eq_torusBaseClass (θ (torusBaseClass 0 1))
  have hγ := hA (torusBaseClass 1 0)
  have hβ := hB (torusBaseClass 0 1)
  have hαδ := hA (torusBaseClass 0 1)
  rw [mapOfEq_torusMatrixMap, he, mapOfEq_torusMatrixMap] at hγ
  rw [mapOfEq_torusMatrixMap, hf, mapOfEq_torusMatrixMap] at hβ
  rw [mapOfEq_torusMatrixMap, hf, mapOfEq_torusMatrixMap] at hαδ
  norm_num at hγ hβ hαδ
  rw [he, torusBaseClass_inj] at hγ
  rw [hf, torusBaseClass_inj] at hβ
  rw [show torusBaseClass 1 1 = torusBaseClass 1 0 * torusBaseClass 0 1 from by
    rw [torusBaseClass_mul]; norm_num, map_mul, he, hf, torusBaseClass_mul, torusBaseClass_inj]
    at hαδ
  obtain rfl : γ = 0 := by omega
  obtain rfl : β = 0 := by omega
  obtain rfl : δ = α := by omega
  have hpow : ∀ p q : ℤ, θ (torusBaseClass p q) = torusBaseClass (δ * p) (δ * q) := by
    intro p q
    have hz : ∀ p q n : ℤ, torusBaseClass p q ^ n = torusBaseClass (n * p) (n * q) :=
      fun p q n => by
      induction n with
      | zero => simp [torusBaseClass_zero]
      | succ n ih => rw [zpow_add_one, ih, torusBaseClass_mul]; congr 1 <;> ring
      | pred n ih =>
        rw [zpow_sub_one, ih, ← torusBaseClass_neg, torusBaseClass_mul]; congr 1 <;> ring
    have e : torusBaseClass p q = torusBaseClass 1 0 ^ p * torusBaseClass 0 1 ^ q := by
      rw [hz, hz, torusBaseClass_mul]; congr 1 <;> ring
    rw [e, map_mul, map_zpow, map_zpow, he, hf, hz, hz, torusBaseClass_mul]
    congr 1 <;> ring
  obtain ⟨b, hb⟩ := hθ (torusBaseClass 1 0)
  obtain ⟨p, q, rfl⟩ := exists_eq_torusBaseClass b
  rw [hpow, torusBaseClass_inj] at hb
  rcases Int.isUnit_iff.1 (IsUnit.of_mul_eq_one _ hb.1) with rfl | rfl
  · exact .inl fun a => by
      obtain ⟨p, q, rfl⟩ := exists_eq_torusBaseClass a
      simp [hpow]
  · exact .inr fun a => by
      obtain ⟨p, q, rfl⟩ := exists_eq_torusBaseClass a
      simp [hpow, torusBaseClass_neg]

end Canon
