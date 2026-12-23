/-
A functional on second singular homology from two maps to the circle.
-/
import Canon.Lemmas.SingularHomology.ChainFunctional
import Canon.Lemmas.Topology.InvarianceOfDomainPlane
import Canon.Lemmas.Topology.CircleDegree

/-!
# The cup product of two maps to the circle, on singular 2-chains

Two continuous maps `f₁ f₂ : X → S¹` give a real-valued function on the singular triangles of
`X`: the variation of the angle of `f₁` along the edge from the vertex `0` to the vertex `1`,
times the variation of the angle of `f₂` along the edge from the vertex `1` to the vertex `2`.
This is the cup product of the two angle cocycles.  It vanishes on the boundary of every
singular tetrahedron, hence defines an additive map from `H₂(X; ℤ)` to the real numbers, which
can be evaluated on explicit cycles.  It detects the class of the torus.

## Main definitions and results

* `AlgebraicTopology.angleVariation g p q`: the variation of the angle of a map `g` from a
  simplex to the circle between two points, `θ q - θ p` for any continuous lift `θ` of `g`.
* `AlgebraicTopology.circleCup f₁ f₂ σ`: the value of the cup product on a singular triangle.
* `AlgebraicTopology.sum_circleCup_comp_stdFace`: the cocycle identity.
* `AlgebraicTopology.exists_circleCup_homology`: the induced map on `H₂(X; ℤ)`.
-/

open CategoryTheory

namespace AlgebraicTopology

variable {X : Type} [TopologicalSpace X]

/-- The standard simplex is contractible. -/
theorem contractibleSpace_stdSimplex (n : ℕ) : ContractibleSpace (stdSimplex ℝ (Fin (n + 1))) :=
  (convex_stdSimplex ℝ (Fin (n + 1))).contractibleSpace
    ⟨_, single_mem_stdSimplex ℝ (0 : Fin (n + 1))⟩

/-- Every continuous map from a simplex to the circle has a continuous lift to the real line
through the covering `Circle.exp`. -/
theorem exists_lift_stdSimplex {n : ℕ} (g : C(stdSimplex ℝ (Fin (n + 1)), Circle)) :
    ∃ θ : C(stdSimplex ℝ (Fin (n + 1)), ℝ), ∀ x, Circle.exp (θ x) = g x := by
  have hc := contractibleSpace_stdSimplex n
  have h : g.Nullhomotopic := by
    have h1 := (id_nullhomotopic (stdSimplex ℝ (Fin (n + 1)))).comp_right g
    simpa using h1
  exact Circle.exists_lift_of_nullhomotopic g h

/-- The variation of the angle of a continuous map `g` from a simplex to the circle between the
points `p` and `q`: the difference `θ q - θ p` for a continuous lift `θ` of `g` to the real
line.  It does not depend on the lift (`angleVariation_eq`). -/
noncomputable def angleVariation {n : ℕ} (g : C(stdSimplex ℝ (Fin (n + 1)), Circle))
    (p q : stdSimplex ℝ (Fin (n + 1))) : ℝ :=
  (exists_lift_stdSimplex g).choose q - (exists_lift_stdSimplex g).choose p

/-- The variation of the angle is computed by any continuous lift. -/
theorem angleVariation_eq {n : ℕ} (g : C(stdSimplex ℝ (Fin (n + 1)), Circle))
    {θ : stdSimplex ℝ (Fin (n + 1)) → ℝ} (hθ : Continuous θ)
    (h : ∀ x, Circle.exp (θ x) = g x) (p q : stdSimplex ℝ (Fin (n + 1))) :
    angleVariation g p q = θ q - θ p := by
  have hc := (exists_lift_stdSimplex g).choose_spec
  obtain ⟨m, hm⟩ := Circle.exists_int_of_exp_eq
    (F := fun x => (exists_lift_stdSimplex g).choose x) (G := θ)
    (exists_lift_stdSimplex g).choose.continuous hθ (fun a => by rw [hc a, h a])
  unfold angleVariation
  rw [hm q, hm p]
  exact add_sub_add_right_eq_sub _ _ _

/-- The cup product of the angle cocycles of two maps `f₁ f₂ : X → S¹`, evaluated on a singular
triangle `σ`: the variation of the angle of `f₁ ∘ σ` from the vertex `0` to the vertex `1`
times the variation of the angle of `f₂ ∘ σ` from the vertex `1` to the vertex `2`. -/
noncomputable def circleCup (f₁ f₂ : C(X, Circle)) (σ : C(stdSimplex ℝ (Fin 3), X)) : ℝ :=
  angleVariation (f₁.comp σ) (stdSimplex.vertex 0) (stdSimplex.vertex 1) *
    angleVariation (f₂.comp σ) (stdSimplex.vertex 1) (stdSimplex.vertex 2)

/-- The cup product on a singular triangle, computed from continuous lifts of the two angles. -/
theorem circleCup_eq (f₁ f₂ : C(X, Circle)) (σ : C(stdSimplex ℝ (Fin 3), X))
    {θ₁ θ₂ : stdSimplex ℝ (Fin 3) → ℝ} (hθ₁ : Continuous θ₁) (hθ₂ : Continuous θ₂)
    (h₁ : ∀ x, Circle.exp (θ₁ x) = f₁ (σ x)) (h₂ : ∀ x, Circle.exp (θ₂ x) = f₂ (σ x)) :
    circleCup f₁ f₂ σ =
      (θ₁ (stdSimplex.vertex 1) - θ₁ (stdSimplex.vertex 0)) *
        (θ₂ (stdSimplex.vertex 2) - θ₂ (stdSimplex.vertex 1)) := by
  unfold circleCup
  rw [angleVariation_eq (f₁.comp σ) hθ₁ h₁, angleVariation_eq (f₂.comp σ) hθ₂ h₂]

/-- The face maps of the standard simplex send vertices to vertices. -/
theorem stdFace_vertex {n : ℕ} (i : Fin (n + 2)) (k : Fin (n + 1)) :
    stdFace i (stdSimplex.vertex k) = stdSimplex.vertex (i.succAbove k) :=
  stdSimplex.map_vertex _ _

/-- The cocycle identity: the alternating sum of the cup product over the four faces of a
singular tetrahedron vanishes. -/
theorem sum_circleCup_comp_stdFace (f₁ f₂ : C(X, Circle)) (ρ : C(stdSimplex ℝ (Fin 4), X)) :
    ∑ i : Fin 4, (-1 : ℝ) ^ (i : ℕ) * circleCup f₁ f₂ (ρ.comp (stdFace i)) = 0 := by
  obtain ⟨M₁, hM₁⟩ := exists_lift_stdSimplex (f₁.comp ρ)
  obtain ⟨M₂, hM₂⟩ := exists_lift_stdSimplex (f₂.comp ρ)
  have key : ∀ i : Fin 4, circleCup f₁ f₂ (ρ.comp (stdFace i)) =
      (M₁ (stdSimplex.vertex (i.succAbove 1)) - M₁ (stdSimplex.vertex (i.succAbove 0))) *
        (M₂ (stdSimplex.vertex (i.succAbove 2)) - M₂ (stdSimplex.vertex (i.succAbove 1))) := by
    intro i
    rw [circleCup_eq f₁ f₂ (ρ.comp (stdFace i)) (θ₁ := fun x => M₁ (stdFace i x))
      (θ₂ := fun x => M₂ (stdFace i x)) (M₁.continuous.comp (stdFace i).continuous)
      (M₂.continuous.comp (stdFace i).continuous) (fun x => hM₁ _) (fun x => hM₂ _)]
    simp only [stdFace_vertex]
  simp only [key, Fin.sum_univ_four]
  have e01 : (0 : Fin 4).succAbove (0 : Fin 3) = 1 := rfl
  have e02 : (0 : Fin 4).succAbove (1 : Fin 3) = 2 := rfl
  have e03 : (0 : Fin 4).succAbove (2 : Fin 3) = 3 := rfl
  have e11 : (1 : Fin 4).succAbove (0 : Fin 3) = 0 := rfl
  have e12 : (1 : Fin 4).succAbove (1 : Fin 3) = 2 := rfl
  have e13 : (1 : Fin 4).succAbove (2 : Fin 3) = 3 := rfl
  have e21 : (2 : Fin 4).succAbove (0 : Fin 3) = 0 := rfl
  have e22 : (2 : Fin 4).succAbove (1 : Fin 3) = 1 := rfl
  have e23 : (2 : Fin 4).succAbove (2 : Fin 3) = 3 := rfl
  have e31 : (3 : Fin 4).succAbove (0 : Fin 3) = 0 := rfl
  have e32 : (3 : Fin 4).succAbove (1 : Fin 3) = 1 := rfl
  have e33 : (3 : Fin 4).succAbove (2 : Fin 3) = 2 := rfl
  rw [e01, e02, e03, e11, e12, e13, e21, e22, e23, e31, e32, e33]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one]
  have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  rw [h3]
  ring

/-- The cup product of two maps to the circle induces an additive map from the second singular
homology group to the real numbers: its value on the class of a cycle that is an integer
combination of singular triangles is the same combination of the values of the cup product. -/
theorem exists_circleCup_homology (f₁ f₂ : C(X, Circle)) :
    ∃ Φ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X) →ₗ[ℤ] ℝ,
      ∀ (z : (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)).cycles 2)
        {ι : Type} [Fintype ι] (σ : ι → C(stdSimplex ℝ (Fin 3), X)) (m : ι → ℤ),
        ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)).iCycles 2).hom z =
            ∑ i, m i • simplexChain (σ i) →
        Φ (((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)).homologyπ 2).hom z) =
            ∑ i, (m i : ℝ) * circleCup f₁ f₂ (σ i) := by
  obtain ⟨φ, hφ⟩ := exists_linearMap_simplexChain_of_addCommGroup (X := X) (n := 2)
    (circleCup f₁ f₂)
  have hd : ∀ c, φ (((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)).d 3 2).hom c) = 0 := by
    have h0 : φ ∘ₗ ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)).d 3 2).hom = 0 := by
      apply linearMap_ext_simplexChain
      intro ρ
      rw [LinearMap.comp_apply, d_simplexChain, map_sum, LinearMap.zero_apply,
        ← sum_circleCup_comp_stdFace f₁ f₂ ρ]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_zsmul, hφ, zsmul_eq_mul]
      push_cast
      rfl
    intro c
    exact congrArg (fun ψ => ψ c) h0
  obtain ⟨Φ, hΦ⟩ := exists_linearMap_homology φ hd
  refine ⟨Φ, fun z ι _ σ m hz => ?_⟩
  rw [hΦ z, hz, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, hφ, zsmul_eq_mul]

end AlgebraicTopology
