/-
The angle turned by a one-dimensional homology class under a map to the circle.
-/
import Canon.AlgebraicTopology.RelativeHomology
import Canon.Lemmas.SingularHomology.ChainFunctional
import Canon.Lemmas.SingularHomology.SweptAngle
import Canon.Lemmas.SingularHomology.RelativeFunctor
import Mathlib.Topology.ContinuousMap.Algebra

/-!
# The turn of a homology class

For a map `ψ` of a space to the circle, the angles swept by the edges of a cycle add up to a
number which depends only on the homology class: a multiple of `2π`, additive in the class and in
`ψ`, natural, and zero when `ψ` has a continuous angle.

* `SkeinsOnBranes.turn`: the turn.
* `SkeinsOnBranes.turn_map`, `turn_mul`, `turn_zpow`, `turn_exp`: naturality and additivity.
* `SkeinsOnBranes.exists_int_turn`: the turn is a multiple of `2π`.
-/

open CategoryTheory AlgebraicTopology Simplicial

noncomputable section

namespace SkeinsOnBranes

variable {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]

/-- The functional on edges given by the swept angles. -/
theorem exists_turnChain (ψ : C(Y, Circle)) :
    ∃ P : (singularChainComplexB ℤ Y).X 1 →ₗ[ℤ] ℝ,
      ∀ σ, P (simplexChain σ) = TopCat.sweptAngle (ψ.comp σ) :=
  exists_linearMap_simplexChain_of_addCommGroup (M := ℝ) fun σ =>
    TopCat.sweptAngle (ψ.comp σ)

/-- The sum of the swept angles over a chain. -/
def turnChain (ψ : C(Y, Circle)) : (singularChainComplexB ℤ Y).X 1 →ₗ[ℤ] ℝ :=
  (exists_turnChain ψ).choose

theorem turnChain_simplexChain (ψ : C(Y, Circle)) (σ : C(stdSimplex ℝ (Fin 2), Y)) :
    turnChain ψ (simplexChain σ) = TopCat.sweptAngle (ψ.comp σ) :=
  (exists_turnChain ψ).choose_spec σ

theorem turnChain_d (ψ : C(Y, Circle)) (c : (singularChainComplexB ℤ Y).X 2) :
    turnChain ψ (((singularChainComplexB ℤ Y).d 2 1).hom c) = 0 := by
  have h : (turnChain ψ).comp ((singularChainComplexB ℤ Y).d 2 1).hom = 0 := by
    refine linearMap_ext_simplexChain fun τ => ?_
    rw [LinearMap.comp_apply, d_simplexChain, map_sum, Fin.sum_univ_three]
    simp only [map_zsmul, turnChain_simplexChain, LinearMap.zero_apply]
    have := TopCat.sweptAngle_faces (ψ.comp τ)
    simp only [ContinuousMap.comp_assoc] at this
    norm_num
    linarith
  exact LinearMap.congr_fun h c

theorem exists_turn (ψ : C(Y, Circle)) :
    ∃ Φ : (singularChainComplexB ℤ Y).homology 1 →ₗ[ℤ] ℝ,
      ∀ z : (singularChainComplexB ℤ Y).cycles 1,
        Φ (((singularChainComplexB ℤ Y).homologyπ 1).hom z) =
          turnChain ψ (((singularChainComplexB ℤ Y).iCycles 1).hom z) :=
  exists_linearMap_homology_of_chainComplex _ (turnChain ψ) (turnChain_d ψ)

/-- The **turn** of a homology class under `ψ`: the sum of the angles swept by a cycle. -/
def turn (ψ : C(Y, Circle)) : (singularChainComplexB ℤ Y).homology 1 →ₗ[ℤ] ℝ :=
  (exists_turn ψ).choose

theorem turn_homologyπ (ψ : C(Y, Circle)) (z : (singularChainComplexB ℤ Y).cycles 1) :
    turn ψ (((singularChainComplexB ℤ Y).homologyπ 1).hom z) =
      turnChain ψ (((singularChainComplexB ℤ Y).iCycles 1).hom z) :=
  (exists_turn ψ).choose_spec z

/-- The turn of a class is computed on any chain of a cycle. -/
theorem turn_cycleClass (ψ : C(Y, Circle)) (x : (singularChainComplexB ℤ Y).X 1)
    (hx : ((singularChainComplexB ℤ Y).sc 1).g.hom x = 0) :
    turn ψ (cycleClass ℤ (singularChainComplexB ℤ Y) 1 x) = turnChain ψ x := by
  rw [cycleClass, dif_pos hx]
  refine (turn_homologyπ ψ _).trans (congrArg (turnChain ψ) ?_)
  exact congrArg (fun g => g.hom ⟨x, hx⟩)
    ((singularChainComplexB ℤ Y).sc 1).moduleCatCyclesIso_inv_iCycles

/-- Naturality. -/
theorem turn_map (ψ : C(Z, Circle)) (f : C(Y, Z)) (x : (singularChainComplexB ℤ Y).homology 1) :
    turn ψ ((HomologicalComplex.homologyMap (singularChainMap ℤ f) 1).hom x) =
      turn (ψ.comp f) x := by
  obtain ⟨z, rfl⟩ := HomologicalComplex.homologyπ_surjective_of_moduleCat _ 1 x
  have h1 : (HomologicalComplex.homologyMap (singularChainMap ℤ f) 1).hom
      (((singularChainComplexB ℤ Y).homologyπ 1).hom z) =
      ((singularChainComplexB ℤ Z).homologyπ 1).hom
        ((HomologicalComplex.cyclesMap (singularChainMap ℤ f) 1).hom z) :=
    congrArg (fun g => g.hom z) (HomologicalComplex.homologyπ_naturality (singularChainMap ℤ f) 1)
  have h2 : ((singularChainComplexB ℤ Z).iCycles 1).hom
      ((HomologicalComplex.cyclesMap (singularChainMap ℤ f) 1).hom z) =
      ((singularChainMap ℤ f).f 1).hom (((singularChainComplexB ℤ Y).iCycles 1).hom z) :=
    congrArg (fun g => g.hom z) (HomologicalComplex.cyclesMap_i (singularChainMap ℤ f) 1)
  have h3 : (turnChain ψ).comp ((singularChainMap ℤ f).f 1).hom = turnChain (ψ.comp f) := by
    refine linearMap_ext_simplexChain fun σ => ?_
    rw [LinearMap.comp_apply, map_simplexChain, turnChain_simplexChain, turnChain_simplexChain]
    rfl
  rw [h1, turn_homologyπ, h2, turn_homologyπ, ← h3]
  rfl

/-- Additivity in the map. -/
theorem turn_mul (ψ φ : C(Y, Circle)) (x : (singularChainComplexB ℤ Y).homology 1) :
    turn (ψ * φ) x = turn ψ x + turn φ x := by
  obtain ⟨z, rfl⟩ := HomologicalComplex.homologyπ_surjective_of_moduleCat _ 1 x
  have h : turnChain (ψ * φ) = turnChain ψ + turnChain φ := by
    refine linearMap_ext_simplexChain fun σ => ?_
    rw [LinearMap.add_apply, turnChain_simplexChain, turnChain_simplexChain,
      turnChain_simplexChain]
    obtain ⟨F, hF⟩ := TopCat.exists_circleSimplexLift (ψ.comp σ)
    obtain ⟨G, hG⟩ := TopCat.exists_circleSimplexLift (φ.comp σ)
    rw [TopCat.sweptAngle_eq _ F hF, TopCat.sweptAngle_eq _ G hG,
      TopCat.sweptAngle_eq ((ψ * φ).comp σ) (F + G) fun s => ?_]
    · simp only [ContinuousMap.add_apply]
      ring
    · rw [ContinuousMap.add_apply, Circle.exp_add, hF, hG]
      rfl
  rw [turn_homologyπ, turn_homologyπ, turn_homologyπ, h, LinearMap.add_apply]

theorem turn_one (x : (singularChainComplexB ℤ Y).homology 1) :
    turn (1 : C(Y, Circle)) x = 0 := by
  simpa using turn_mul (1 : C(Y, Circle)) 1 x

theorem turn_inv (ψ : C(Y, Circle)) (x : (singularChainComplexB ℤ Y).homology 1) :
    turn ψ⁻¹ x = -turn ψ x := by
  have := turn_mul ψ⁻¹ ψ x
  rw [inv_mul_cancel, turn_one] at this
  linarith

theorem turn_pow (ψ : C(Y, Circle)) (n : ℕ) (x : (singularChainComplexB ℤ Y).homology 1) :
    turn (ψ ^ n) x = n * turn ψ x := by
  induction n with
  | zero => simpa using turn_one x
  | succ n ih => rw [pow_succ, turn_mul, ih]; push_cast; ring

theorem turn_zpow (ψ : C(Y, Circle)) (n : ℤ) (x : (singularChainComplexB ℤ Y).homology 1) :
    turn (ψ ^ n) x = n * turn ψ x := by
  cases n with
  | ofNat n => simpa using turn_pow ψ n x
  | negSucc n =>
    rw [zpow_negSucc, turn_inv, turn_pow, Int.cast_negSucc]
    push_cast
    ring

theorem turn_prod {ι : Type*} (s : Finset ι) (ψ : ι → C(Y, Circle))
    (x : (singularChainComplexB ℤ Y).homology 1) :
    turn (∏ i ∈ s, ψ i) x = ∑ i ∈ s, turn (ψ i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using turn_one x
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, turn_mul, ih]

theorem stdFace_edge (i : Fin 2) (x : stdSimplex ℝ (Fin 1)) :
    stdFace i x = stdSimplex.vertex (i.succAbove 0) := by
  have : x = stdSimplex.vertex 0 := Subsingleton.elim _ _
  rw [this]
  exact stdSimplex.map_vertex _ _

/-- A map with a continuous angle does not turn. -/
theorem turn_exp (g : C(Y, ℝ)) (x : (singularChainComplexB ℤ Y).homology 1) :
    turn (Circle.exp.comp g) x = 0 := by
  obtain ⟨z, rfl⟩ := HomologicalComplex.homologyπ_surjective_of_moduleCat _ 1 x
  obtain ⟨Λ, hΛ⟩ := exists_linearMap_simplexChain_of_addCommGroup (X := Y) (n := 0) (M := ℝ)
    fun σ => g (σ (stdSimplex.vertex 0))
  have h : turnChain (Circle.exp.comp g) = Λ.comp ((singularChainComplexB ℤ Y).d 1 0).hom := by
    refine linearMap_ext_simplexChain fun σ => ?_
    rw [LinearMap.comp_apply, d_simplexChain, map_sum, Fin.sum_univ_two, turnChain_simplexChain,
      TopCat.sweptAngle_eq _ (g.comp σ) fun s => rfl]
    simp only [map_zsmul, hΛ, ContinuousMap.comp_apply, stdFace_edge]
    norm_num
    ring_nf
  rw [turn_homologyπ, h, LinearMap.comp_apply, d_iCycles_apply, map_zero]

/-- The turn is a multiple of `2π`. -/
theorem exists_int_turn (ψ : C(Y, Circle)) (x : (singularChainComplexB ℤ Y).homology 1) :
    ∃ m : ℤ, turn ψ x = 2 * Real.pi * m := by
  obtain ⟨z, rfl⟩ := HomologicalComplex.homologyπ_surjective_of_moduleCat _ 1 x
  obtain ⟨Λ, hΛ⟩ := exists_linearMap_simplexChain_of_addCommGroup (X := Y) (n := 0)
    (M := Additive Circle) fun σ => Additive.ofMul (ψ (σ (stdSimplex.vertex 0)))
  have h : Circle.expHom.toIntLinearMap.comp (turnChain ψ) =
      Λ.comp ((singularChainComplexB ℤ Y).d 1 0).hom := by
    refine linearMap_ext_simplexChain fun σ => ?_
    obtain ⟨F, hF⟩ := TopCat.exists_circleSimplexLift (ψ.comp σ)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, d_simplexChain, map_sum, Fin.sum_univ_two,
      turnChain_simplexChain, TopCat.sweptAngle_eq _ F hF]
    simp only [map_zsmul, hΛ, ContinuousMap.comp_apply, stdFace_edge]
    apply Additive.toMul.injective
    show Circle.exp (F (stdSimplex.vertex 1) - F (stdSimplex.vertex 0)) = _
    rw [Circle.exp_sub, hF, hF]
    simp [div_eq_mul_inv]
  have h0 := LinearMap.congr_fun h (((singularChainComplexB ℤ Y).iCycles 1).hom z)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, d_iCycles_apply, map_zero] at h0
  rw [turn_homologyπ]
  obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 (congrArg Additive.toMul h0)
  exact ⟨m, hm.trans (mul_comm _ _)⟩

/-- The homomorphism `turn / 2π`. -/
theorem exists_turn_hom (ψ : C(Y, Circle)) :
    ∃ k : (singularChainComplexB ℤ Y).homology 1 →+ ℤ, ∀ x, turn ψ x = 2 * Real.pi * k x := by
  choose k hk using exists_int_turn ψ
  refine ⟨AddMonoidHom.mk' k fun x y => ?_, hk⟩
  have h := (turn ψ).map_add x y
  rw [hk, hk, hk, ← mul_add] at h
  exact_mod_cast mul_left_cancel₀ (by positivity) h

end SkeinsOnBranes
