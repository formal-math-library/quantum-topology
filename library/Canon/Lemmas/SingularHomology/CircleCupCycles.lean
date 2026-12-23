/-
The cup product of two maps to the circle on singular 2-cycles: vanishing criteria, bilinearity,
antisymmetry, and the quadratic relation on a space with two generators.
-/
import Canon.Lemmas.SingularHomology.CircleCup
import Canon.Lemmas.SingularHomology.Subdivision
import Canon.Lemmas.ContinuousLog.Rank
import Mathlib.Topology.ContinuousMap.Algebra

/-!
# The cup product of two maps to the circle on cycles

The cup product `AlgebraicTopology.circleCup f g` of two continuous maps to the circle is a
function on singular triangles.  Summed over an integer combination of triangles with vanishing
boundary it only depends on the classes of `f` and `g` modulo maps with a continuous logarithm,
and it is bilinear and antisymmetric in these classes.  This file proves these facts on the
level of cycles, by the method of small simplices, and draws the consequence that is used to
bound the genus of a surface from below: on a space on which every map to the circle is a
product of powers of two fixed maps and a map with a logarithm, the four-term quadratic
expression in the cup products of four maps vanishes on every cycle.

## Main results

* `AlgebraicTopology.apply_eq_zero_of_small_of_d_eq_zero`: a functional on chains that kills
  boundaries and is a coboundary on the simplices subordinate to a cover kills all cycles.
* `AlgebraicTopology.sum_circleCup_eq_zero_of_cover`: if the space is covered by two open sets,
  `f` has a continuous logarithm on the first and `g` on the second, then the cup product of
  `f` and `g` vanishes on every cycle.
* `AlgebraicTopology.sum_circleCup_add_circleCup_swap`: antisymmetry on cycles.
* `AlgebraicTopology.pfaffian_circleCup_eq_zero`: the quadratic relation on a space with two
  generators.
* `AlgebraicTopology.circleDir`: the direction `F / ‖F‖` of a nowhere vanishing complex function,
  a map to the circle; `AlgebraicTopology.sum_circleCup_circleDir_eq_zero`: the cup product of
  two directions vanishes on cycles when at each point one of the functions avoids the negative
  real axis.
* `AlgebraicTopology.exists_circle_generators_of_isLogBasis`: a logarithmic basis with at most
  two elements gives two generators.
* `AlgebraicTopology.circleCup_homology_map`: the value of the functional induced on homology
  on the image of a class under a continuous map.
-/

open CategoryTheory Opposite Simplicial Limits

namespace AlgebraicTopology

variable {X : Type} [TopologicalSpace X]

/-- A linear functional on a coproduct of copies of a module, evaluated on the chain with
coefficients attached to an integral chain. -/
theorem apply_chainHom_hom {S : Type} {M : Type} [AddCommGroup M]
    (θ : ↑(∐ fun _ : S => ModuleCat.of ℤ (ULift.{0} ℤ)) →ₗ[ℤ] M) (e : S →₀ ℤ) :
    θ ((SingularHomology.chainHom (ModuleCat.of ℤ (ULift.{0} ℤ)) e).hom (ULift.up 1)) =
      e.sum fun τ a => a • θ ((Sigma.ι (fun _ : S => ModuleCat.of ℤ (ULift.{0} ℤ)) τ).hom
        (ULift.up 1)) := by
  induction e using Finsupp.induction_linear with
  | zero =>
    rw [SingularHomology.chainHom_zero, Finsupp.sum_zero_index]
    exact map_zero θ
  | add c d hc hd =>
    rw [SingularHomology.chainHom_add, ModuleCat.hom_add, LinearMap.add_apply, map_add, hc, hd]
    exact (Finsupp.sum_add_index' (h := fun τ a => a • θ ((Sigma.ι
      (fun _ : S => ModuleCat.of ℤ (ULift.{0} ℤ)) τ).hom (ULift.up 1)))
      (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)).symm
  | single s a =>
    rw [SingularHomology.chainHom_single]
    simp only [ModuleCat.hom_smul, LinearMap.smul_apply, map_zsmul]
    exact (Finsupp.sum_single_index (h := fun τ a => a • θ ((Sigma.ι
      (fun _ : S => ModuleCat.of ℤ (ULift.{0} ℤ)) τ).hom (ULift.up 1))) (zero_smul _ _)).symm

/-- A linear functional on singular chains, evaluated on the image of the chain of a singular
simplex under the operator induced by an operator on integral chains. -/
theorem apply_ofInt_simplexChain {m n : ℕ} {M : Type} [AddCommGroup M]
    (θ : (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)).X n →ₗ[ℤ] M)
    (f : ((TopCat.toSSet.obj (TopCat.of X)) _⦋m⦌ →₀ ℤ) →ₗ[ℤ]
      ((TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌ →₀ ℤ))
    (σ : C(stdSimplex ℝ (Fin (m + 1)), X)) :
    θ ((SingularHomology.ofInt (ModuleCat.of ℤ (ULift.{0} ℤ)) f).hom (simplexChain σ)) =
      (f (Finsupp.single ((TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋m⦌)).symm σ) 1)).sum
        fun τ a => a • θ (simplexChain (TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋n⦌) τ)) := by
  have h1 := congrArg (fun g => g.hom (ULift.up 1 : ULift.{0} ℤ))
    (SingularHomology.ι_ofInt (ModuleCat.of ℤ (ULift.{0} ℤ)) f
      ((TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋m⦌)).symm σ))
  have h2 : (SingularHomology.ofInt (ModuleCat.of ℤ (ULift.{0} ℤ)) f).hom (simplexChain σ) =
      (SingularHomology.chainHom (ModuleCat.of ℤ (ULift.{0} ℤ))
        (f (Finsupp.single ((TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋m⦌)).symm σ) 1))).hom
          (ULift.up 1) := h1
  rw [h2]
  refine (apply_chainHom_hom θ _).trans ?_
  refine Finsupp.sum_congr fun τ _ => ?_
  unfold simplexChain
  rw [Equiv.symm_apply_apply]
  rfl

/-- **Functionals and small simplices.**  Let `𝒰` be a family of subsets of `X` whose interiors
cover `X`.  Let `φ` be a functional on singular `(n + 1)`-chains that vanishes on boundaries, and
`ψ` a functional on `n`-chains with `φ σ = ψ (∂ σ)` for every singular simplex `σ` whose image
lies in a member of `𝒰`.  Then `φ` vanishes on every chain with vanishing boundary: by
barycentric subdivision a cycle is homologous to a cycle of small simplices. -/
theorem apply_eq_zero_of_small_of_d_eq_zero {n : ℕ} {M : Type} [AddCommGroup M]
    (𝒰 : Set (Set X)) (h𝒰 : ⋃ V ∈ 𝒰, interior V = Set.univ)
    (φ : (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)).X (n + 1) →ₗ[ℤ] M)
    (ψ : (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)).X n →ₗ[ℤ] M)
    (hφ : ∀ c, φ (((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)).d (n + 2) (n + 1)).hom c) = 0)
    (hsmall : ∀ σ : C(stdSimplex ℝ (Fin (n + 2)), X), (∃ V ∈ 𝒰, Set.range σ ⊆ V) →
      φ (simplexChain σ) = ψ (((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)).d (n + 1) n).hom (simplexChain σ)))
    (c : (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)).X (n + 1))
    (hc : ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)).d (n + 1) n).hom c = 0) : φ c = 0 := by
  obtain ⟨D, -, -, hD⟩ := SingularSubdivision.exists_homotopy_operator (X := TopCat.of X) 𝒰 h𝒰
  have hid : 𝟙 (((TopCat.toSSet.obj (TopCat.of X)).chainComplex
      (ModuleCat.of ℤ (ULift.{0} ℤ))).X (n + 1)) =
      SingularHomology.ofInt (ModuleCat.of ℤ (ULift.{0} ℤ))
        (SingularHomology.intDefect (TopCat.toSSet.obj (TopCat.of X)) D (n + 1)) +
      SingularHomology.ofInt (ModuleCat.of ℤ (ULift.{0} ℤ)) (D (n + 1)) ≫
        ((TopCat.toSSet.obj (TopCat.of X)).chainComplex
          (ModuleCat.of ℤ (ULift.{0} ℤ))).d (n + 2) (n + 1) +
      ((TopCat.toSSet.obj (TopCat.of X)).chainComplex
          (ModuleCat.of ℤ (ULift.{0} ℤ))).d (n + 1) n ≫
        SingularHomology.ofInt (ModuleCat.of ℤ (ULift.{0} ℤ)) (D n) := by
    rw [SingularHomology.intDefect_succ, SingularHomology.ofInt_sub, SingularHomology.ofInt_sub,
      SingularHomology.ofInt_comp, SingularHomology.ofInt_comp, SingularHomology.ofInt_id,
      ← SingularHomology.d_eq_ofInt, ← SingularHomology.d_eq_ofInt]
    abel
  have hcomm := SingularHomology.ofInt_intDefect_comp_d (TopCat.toSSet.obj (TopCat.of X))
    (ModuleCat.of ℤ (ULift.{0} ℤ)) D n
  -- the operators induced on singular chains
  obtain ⟨E₁, hE₁⟩ : ∃ E₁ : (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)).X (n + 1) →ₗ[ℤ]
      (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)).X (n + 1),
      E₁ = (SingularHomology.ofInt (ModuleCat.of ℤ (ULift.{0} ℤ))
        (SingularHomology.intDefect (TopCat.toSSet.obj (TopCat.of X)) D (n + 1))).hom := ⟨_, rfl⟩
  obtain ⟨E₀, hE₀⟩ : ∃ E₀ : (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)).X n →ₗ[ℤ]
      (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)).X n,
      E₀ = (SingularHomology.ofInt (ModuleCat.of ℤ (ULift.{0} ℤ))
        (SingularHomology.intDefect (TopCat.toSSet.obj (TopCat.of X)) D n)).hom := ⟨_, rfl⟩
  obtain ⟨D₁, hD₁⟩ : ∃ D₁ : (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)).X (n + 1) →ₗ[ℤ]
      (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)).X (n + 2),
      D₁ = (SingularHomology.ofInt (ModuleCat.of ℤ (ULift.{0} ℤ)) (D (n + 1))).hom := ⟨_, rfl⟩
  obtain ⟨D₀, hD₀⟩ : ∃ D₀ : (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)).X n →ₗ[ℤ]
      (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)).X (n + 1),
      D₀ = (SingularHomology.ofInt (ModuleCat.of ℤ (ULift.{0} ℤ)) (D n)).hom := ⟨_, rfl⟩
  -- on the image of the defect operator, `φ` is `ψ ∘ ∂`
  have key : ∀ σ : C(stdSimplex ℝ (Fin (n + 2)), X), (φ ∘ₗ E₁) (simplexChain σ) =
      ((ψ ∘ₗ ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)).d (n + 1) n).hom) ∘ₗ E₁)
          (simplexChain σ) := by
    intro σ
    subst hE₁
    have e1 := apply_ofInt_simplexChain φ
      (SingularHomology.intDefect (TopCat.toSSet.obj (TopCat.of X)) D (n + 1)) σ
    have e2 := apply_ofInt_simplexChain (ψ ∘ₗ
      ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)).d (n + 1) n).hom)
      (SingularHomology.intDefect (TopCat.toSSet.obj (TopCat.of X)) D (n + 1)) σ
    refine e1.trans (Eq.trans ?_ e2.symm)
    refine Finsupp.sum_congr fun τ hτ => ?_
    exact congrArg _ (hsmall _ (hD n _ τ hτ))
  have key' := linearMap_ext_simplexChain key
  have h2 : c = E₁ c + ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)).d (n + 2) (n + 1)).hom (D₁ c) +
      D₀ (((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)).d (n + 1) n).hom c) := by
    subst hE₁ hD₁ hD₀
    exact congrArg (fun g => g.hom c) hid
  have h4 : ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)).d (n + 1) n).hom (E₁ c) =
      E₀ (((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)).d (n + 1) n).hom c) := by
    subst hE₁ hE₀
    exact congrArg (fun g => g.hom c) hcomm
  have h5 : φ (E₁ c) = ψ (((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)).d (n + 1) n).hom (E₁ c)) :=
    congrArg (fun f => f c) key'
  rw [h2, map_add, map_add, hφ, hc, map_zero, map_zero, add_zero, add_zero, h5, h4, hc, map_zero,
    map_zero]

/-- The variation of the angle of a map `f : X → S¹` along a singular edge `e` of `X`. -/
noncomputable def edgeVariation (f : C(X, Circle)) (e : C(stdSimplex ℝ (Fin 2), X)) : ℝ :=
  angleVariation (f.comp e) (stdSimplex.vertex 0) (stdSimplex.vertex 1)

/-- The variation of the angle along an edge, computed from a continuous lift. -/
theorem edgeVariation_eq (f : C(X, Circle)) (e : C(stdSimplex ℝ (Fin 2), X))
    {θ : stdSimplex ℝ (Fin 2) → ℝ} (hθ : Continuous θ) (h : ∀ x, Circle.exp (θ x) = f (e x)) :
    edgeVariation f e = θ (stdSimplex.vertex 1) - θ (stdSimplex.vertex 0) :=
  angleVariation_eq (f.comp e) hθ h _ _

/-- The variation of the angle along an edge that lies in a set on which the map has a
continuous logarithm is the difference of the values of the logarithm at the end points. -/
theorem edgeVariation_eq_of_log (f : C(X, Circle)) (e : C(stdSimplex ℝ (Fin 2), X))
    {O : Set X} {l : X → ℝ} (hl : ContinuousOn l O) (hf : ∀ x ∈ O, Circle.exp (l x) = f x)
    (he : Set.range e ⊆ O) :
    edgeVariation f e = l (e (stdSimplex.vertex 1)) - l (e (stdSimplex.vertex 0)) :=
  edgeVariation_eq f e (θ := fun x => l (e x))
    (hl.comp_continuous e.continuous fun x => he (Set.mem_range_self x))
    fun x => hf _ (he (Set.mem_range_self x))

/-- The variations of the angle along the three edges of a singular triangle, from a continuous
lift of the angle on the triangle. -/
theorem edgeVariation_comp_stdFace (f : C(X, Circle)) (σ : C(stdSimplex ℝ (Fin 3), X))
    {θ : stdSimplex ℝ (Fin 3) → ℝ} (hθ : Continuous θ) (h : ∀ x, Circle.exp (θ x) = f (σ x))
    (i : Fin 3) :
    edgeVariation f (σ.comp (stdFace i)) =
      θ (stdSimplex.vertex (i.succAbove 1)) - θ (stdSimplex.vertex (i.succAbove 0)) := by
  rw [edgeVariation_eq f (σ.comp (stdFace i)) (θ := fun x => θ (stdFace i x))
    (hθ.comp (stdFace i).continuous) fun x => h _]
  simp only [stdFace_vertex]

/-- The cup product on a singular triangle is the product of the variations of the two angles
along the edge from the vertex `0` to the vertex `1` and along the edge from `1` to `2`. -/
theorem circleCup_eq_edgeVariation_mul (f g : C(X, Circle)) (σ : C(stdSimplex ℝ (Fin 3), X)) :
    circleCup f g σ =
      edgeVariation f (σ.comp (stdFace 2)) * edgeVariation g (σ.comp (stdFace 0)) := by
  obtain ⟨θ₁, hθ₁⟩ := exists_lift_stdSimplex (f.comp σ)
  obtain ⟨θ₂, hθ₂⟩ := exists_lift_stdSimplex (g.comp σ)
  rw [circleCup_eq f g σ θ₁.continuous θ₂.continuous hθ₁ hθ₂,
    edgeVariation_comp_stdFace f σ θ₁.continuous hθ₁,
    edgeVariation_comp_stdFace g σ θ₂.continuous hθ₂]
  rfl

/-- The variation of the angle is additive along the edges of a singular triangle. -/
theorem edgeVariation_comp_stdFace_one (f : C(X, Circle)) (σ : C(stdSimplex ℝ (Fin 3), X)) :
    edgeVariation f (σ.comp (stdFace 1)) =
      edgeVariation f (σ.comp (stdFace 2)) + edgeVariation f (σ.comp (stdFace 0)) := by
  obtain ⟨θ, hθ⟩ := exists_lift_stdSimplex (f.comp σ)
  rw [edgeVariation_comp_stdFace f σ θ.continuous hθ,
    edgeVariation_comp_stdFace f σ θ.continuous hθ, edgeVariation_comp_stdFace f σ θ.continuous hθ]
  have e1 : (1 : Fin 3).succAbove (1 : Fin 2) = 2 := rfl
  have e2 : (1 : Fin 3).succAbove (0 : Fin 2) = 0 := rfl
  have e3 : (2 : Fin 3).succAbove (1 : Fin 2) = 1 := rfl
  have e4 : (2 : Fin 3).succAbove (0 : Fin 2) = 0 := rfl
  have e5 : (0 : Fin 3).succAbove (1 : Fin 2) = 2 := rfl
  have e6 : (0 : Fin 3).succAbove (0 : Fin 2) = 1 := rfl
  rw [e1, e2, e3, e4, e5, e6]
  ring


/-- **A coboundary criterion.**  Let `𝒰` be a family of subsets of `X` whose interiors cover
`X`, let `w` be a real weight on singular triangles whose alternating sum over the faces of
every singular tetrahedron vanishes, and let `c` be a real weight on singular edges such that
`w σ = c (∂₀ σ) - c (∂₁ σ) + c (∂₂ σ)` for every singular triangle `σ` that lies in a member of
`𝒰`.  Then the weighted sum of `w` over every integer combination of singular triangles with
vanishing boundary is zero. -/
theorem sum_mul_eq_zero_of_small_coboundary (𝒰 : Set (Set X))
    (h𝒰 : ⋃ V ∈ 𝒰, interior V = Set.univ) (w : C(stdSimplex ℝ (Fin 3), X) → ℝ)
    (c : C(stdSimplex ℝ (Fin 2), X) → ℝ)
    (hw : ∀ ρ : C(stdSimplex ℝ (Fin 4), X),
      ∑ i : Fin 4, (-1 : ℝ) ^ (i : ℕ) * w (ρ.comp (stdFace i)) = 0)
    (hc : ∀ σ : C(stdSimplex ℝ (Fin 3), X), (∃ V ∈ 𝒰, Set.range σ ⊆ V) →
      w σ = c (σ.comp (stdFace 0)) - c (σ.comp (stdFace 1)) + c (σ.comp (stdFace 2)))
    {ι : Type} [Fintype ι] (σ : ι → C(stdSimplex ℝ (Fin 3), X)) (m : ι → ℤ)
    (hd : ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)).d 2 1).hom
        (∑ i, m i • simplexChain (σ i)) = 0) :
    ∑ i, (m i : ℝ) * w (σ i) = 0 := by
  obtain ⟨φ, hφ⟩ := exists_linearMap_simplexChain_of_addCommGroup (X := X) (n := 2) w
  obtain ⟨ψ, hψ⟩ := exists_linearMap_simplexChain_of_addCommGroup (X := X) (n := 1) c
  have hφd : ∀ b, φ (((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)).d 3 2).hom b) = 0 := by
    have h0 : φ ∘ₗ ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)).d 3 2).hom = 0 := by
      apply linearMap_ext_simplexChain
      intro ρ
      rw [LinearMap.comp_apply, d_simplexChain, map_sum, LinearMap.zero_apply, ← hw ρ]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_zsmul, hφ, zsmul_eq_mul]
      push_cast
      rfl
    intro b
    exact congrArg (fun χ => χ b) h0
  have hsmall : ∀ τ : C(stdSimplex ℝ (Fin 3), X), (∃ V ∈ 𝒰, Set.range τ ⊆ V) →
      φ (simplexChain τ) = ψ (((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)).d 2 1).hom (simplexChain τ)) := by
    intro τ hτ
    rw [hφ, hc τ hτ, d_simplexChain, map_sum, Fin.sum_univ_three]
    simp only [map_zsmul, hψ]
    simp
    ring
  have h1 := apply_eq_zero_of_small_of_d_eq_zero 𝒰 h𝒰 φ ψ hφd hsmall _ hd
  rw [map_sum] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, hφ, zsmul_eq_mul]

/-- The family consisting of the whole space covers it. -/
theorem iUnion_interior_singleton_univ :
    ⋃ V ∈ ({Set.univ} : Set (Set X)), interior V = Set.univ := by
  simp

/-- **Antisymmetry of the cup product on cycles.**  On an integer combination of singular
triangles with vanishing boundary, the cup product of `f` and `g` is the opposite of the cup
product of `g` and `f`. -/
theorem sum_circleCup_add_circleCup_swap (f g : C(X, Circle)) {ι : Type} [Fintype ι]
    (σ : ι → C(stdSimplex ℝ (Fin 3), X)) (m : ι → ℤ)
    (hd : ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)).d 2 1).hom
        (∑ i, m i • simplexChain (σ i)) = 0) :
    ∑ i, (m i : ℝ) * circleCup f g (σ i) + ∑ i, (m i : ℝ) * circleCup g f (σ i) = 0 := by
  have h := sum_mul_eq_zero_of_small_coboundary ({Set.univ} : Set (Set X))
    iUnion_interior_singleton_univ (fun τ => circleCup f g τ + circleCup g f τ)
    (fun e => -(edgeVariation f e * edgeVariation g e)) ?_ ?_ σ m hd
  · rw [← h, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  · intro ρ
    have h1 := sum_circleCup_comp_stdFace f g ρ
    have h2 := sum_circleCup_comp_stdFace g f ρ
    have h3 : ∑ i : Fin 4, (-1 : ℝ) ^ (i : ℕ) *
        (circleCup f g (ρ.comp (stdFace i)) + circleCup g f (ρ.comp (stdFace i))) =
        ∑ i : Fin 4, (-1 : ℝ) ^ (i : ℕ) * circleCup f g (ρ.comp (stdFace i)) +
          ∑ i : Fin 4, (-1 : ℝ) ^ (i : ℕ) * circleCup g f (ρ.comp (stdFace i)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h3, h1, h2, add_zero]
  · intro τ _
    rw [circleCup_eq_edgeVariation_mul f g τ, circleCup_eq_edgeVariation_mul g f τ,
      edgeVariation_comp_stdFace_one f τ, edgeVariation_comp_stdFace_one g τ]
    ring

/-- The end points of the edges of a singular triangle. -/
theorem comp_stdFace_vertex (σ : C(stdSimplex ℝ (Fin 3), X)) (i : Fin 3) (j : Fin 2) :
    (σ.comp (stdFace i)) (stdSimplex.vertex j) = σ (stdSimplex.vertex (i.succAbove j)) := by
  rw [ContinuousMap.comp_apply, stdFace_vertex]

/-- An edge of a singular triangle lies in every set that contains the triangle. -/
theorem range_comp_stdFace_subset (σ : C(stdSimplex ℝ (Fin 3), X)) (i : Fin 3) {A : Set X}
    (h : Set.range σ ⊆ A) : Set.range (σ.comp (stdFace i)) ⊆ A := by
  rintro _ ⟨x, rfl⟩
  exact h (Set.mem_range_self _)

/-- **Vanishing of the cup product for logarithms on a cover.**  Let `X` be the union of two
open sets `A` and `B`.  If `f` has a continuous logarithm on `A` and `g` has a continuous
logarithm on `B`, then the cup product of `f` and `g` vanishes on every integer combination of
singular triangles with vanishing boundary. -/
theorem sum_circleCup_eq_zero_of_cover {A B : Set X} (hA : IsOpen A) (hB : IsOpen B)
    (hAB : A ∪ B = Set.univ) (f g : C(X, Circle)) (l k : X → ℝ)
    (hl : ContinuousOn l A) (hf : ∀ x ∈ A, Circle.exp (l x) = f x)
    (hk : ContinuousOn k B) (hg : ∀ x ∈ B, Circle.exp (k x) = g x)
    {ι : Type} [Fintype ι] (σ : ι → C(stdSimplex ℝ (Fin 3), X)) (m : ι → ℤ)
    (hd : ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)).d 2 1).hom
        (∑ i, m i • simplexChain (σ i)) = 0) :
    ∑ i, (m i : ℝ) * circleCup f g (σ i) = 0 := by
  classical
  have h𝒰 : ⋃ V ∈ ({A, B} : Set (Set X)), interior V = Set.univ := by
    rw [Set.biUnion_pair, hA.interior_eq, hB.interior_eq, hAB]
  -- the value of the second form of the cochain
  have key : ∀ e : C(stdSimplex ℝ (Fin 2), X), Set.range e ⊆ B →
      (if Set.range e ⊆ A then l (e (stdSimplex.vertex 0)) * edgeVariation g e
        else -(edgeVariation f e) * k (e (stdSimplex.vertex 1)) +
          l (e (stdSimplex.vertex 1)) * k (e (stdSimplex.vertex 1)) -
          l (e (stdSimplex.vertex 0)) * k (e (stdSimplex.vertex 0))) =
        -(edgeVariation f e) * k (e (stdSimplex.vertex 1)) +
          l (e (stdSimplex.vertex 1)) * k (e (stdSimplex.vertex 1)) -
          l (e (stdSimplex.vertex 0)) * k (e (stdSimplex.vertex 0)) := by
    intro e heB
    split_ifs with heA
    · rw [edgeVariation_eq_of_log g e hk hg heB, edgeVariation_eq_of_log f e hl hf heA]
      ring
    · rfl
  refine sum_mul_eq_zero_of_small_coboundary ({A, B} : Set (Set X)) h𝒰 (circleCup f g)
    (fun e => if Set.range e ⊆ A then l (e (stdSimplex.vertex 0)) * edgeVariation g e
      else -(edgeVariation f e) * k (e (stdSimplex.vertex 1)) +
        l (e (stdSimplex.vertex 1)) * k (e (stdSimplex.vertex 1)) -
        l (e (stdSimplex.vertex 0)) * k (e (stdSimplex.vertex 0)))
    (sum_circleCup_comp_stdFace f g) ?_ σ m hd
  intro τ hτ
  have e01 : (0 : Fin 3).succAbove (0 : Fin 2) = 1 := rfl
  have e02 : (0 : Fin 3).succAbove (1 : Fin 2) = 2 := rfl
  have e11 : (1 : Fin 3).succAbove (0 : Fin 2) = 0 := rfl
  have e12 : (1 : Fin 3).succAbove (1 : Fin 2) = 2 := rfl
  have e21 : (2 : Fin 3).succAbove (0 : Fin 2) = 0 := rfl
  have e22 : (2 : Fin 3).succAbove (1 : Fin 2) = 1 := rfl
  obtain ⟨V, hV, hτV⟩ := hτ
  rcases hV with rfl | hV
  · -- the triangle lies in `A`
    rw [if_pos (range_comp_stdFace_subset τ 0 hτV), if_pos (range_comp_stdFace_subset τ 1 hτV),
      if_pos (range_comp_stdFace_subset τ 2 hτV), circleCup_eq_edgeVariation_mul f g τ,
      edgeVariation_eq_of_log f (τ.comp (stdFace 2)) hl hf (range_comp_stdFace_subset τ 2 hτV),
      edgeVariation_comp_stdFace_one g τ]
    simp only [comp_stdFace_vertex, e01, e11, e21, e22]
    ring
  · -- the triangle lies in `B`
    rw [Set.mem_singleton_iff] at hV
    subst hV
    rw [key _ (range_comp_stdFace_subset τ 0 hτV), key _ (range_comp_stdFace_subset τ 1 hτV),
      key _ (range_comp_stdFace_subset τ 2 hτV), circleCup_eq_edgeVariation_mul f g τ,
      edgeVariation_eq_of_log g (τ.comp (stdFace 0)) hk hg (range_comp_stdFace_subset τ 0 hτV),
      edgeVariation_comp_stdFace_one f τ]
    simp only [comp_stdFace_vertex, e01, e02, e11, e12, e21, e22]
    ring

/-- The exponential map to the circle turns integer multiples into powers. -/
theorem circle_exp_int_mul (n : ℤ) (t : ℝ) : Circle.exp (n * t) = Circle.exp t ^ n := by
  apply Subtype.ext
  rw [Circle.coe_exp, Circle.coe_zpow, Circle.coe_exp]
  push_cast
  rw [mul_assoc, Complex.exp_int_mul]

/-- The cup product on a singular triangle is additive in the first map, for the pointwise
product of maps to the circle. -/
theorem circleCup_mul_left {f f' h : C(X, Circle)} (hh : ∀ x, h x = f x * f' x)
    (g : C(X, Circle)) (σ : C(stdSimplex ℝ (Fin 3), X)) :
    circleCup h g σ = circleCup f g σ + circleCup f' g σ := by
  obtain ⟨θ, hθ⟩ := exists_lift_stdSimplex (f.comp σ)
  obtain ⟨θ', hθ'⟩ := exists_lift_stdSimplex (f'.comp σ)
  obtain ⟨η, hη⟩ := exists_lift_stdSimplex (g.comp σ)
  rw [circleCup_eq f g σ θ.continuous η.continuous hθ hη,
    circleCup_eq f' g σ θ'.continuous η.continuous hθ' hη,
    circleCup_eq h g σ (θ₁ := fun x => θ x + θ' x) (θ.continuous.add θ'.continuous) η.continuous
      (fun x => by rw [Circle.exp_add, hθ, hθ', hh]; rfl) hη]
  ring

/-- The cup product on a singular triangle is additive in the second map. -/
theorem circleCup_mul_right (f : C(X, Circle)) {g g' h : C(X, Circle)}
    (hh : ∀ x, h x = g x * g' x) (σ : C(stdSimplex ℝ (Fin 3), X)) :
    circleCup f h σ = circleCup f g σ + circleCup f g' σ := by
  obtain ⟨θ, hθ⟩ := exists_lift_stdSimplex (f.comp σ)
  obtain ⟨η, hη⟩ := exists_lift_stdSimplex (g.comp σ)
  obtain ⟨η', hη'⟩ := exists_lift_stdSimplex (g'.comp σ)
  rw [circleCup_eq f g σ θ.continuous η.continuous hθ hη,
    circleCup_eq f g' σ θ.continuous η'.continuous hθ hη',
    circleCup_eq f h σ (θ₂ := fun x => η x + η' x) θ.continuous (η.continuous.add η'.continuous)
      hθ (fun x => by rw [Circle.exp_add, hη, hη', hh]; rfl)]
  ring

/-- The cup product on a singular triangle and integer powers of the first map. -/
theorem circleCup_zpow_left {f h : C(X, Circle)} (n : ℤ) (hh : ∀ x, h x = f x ^ n)
    (g : C(X, Circle)) (σ : C(stdSimplex ℝ (Fin 3), X)) :
    circleCup h g σ = n * circleCup f g σ := by
  obtain ⟨θ, hθ⟩ := exists_lift_stdSimplex (f.comp σ)
  obtain ⟨η, hη⟩ := exists_lift_stdSimplex (g.comp σ)
  rw [circleCup_eq f g σ θ.continuous η.continuous hθ hη,
    circleCup_eq h g σ (θ₁ := fun x => n * θ x) (continuous_const.mul θ.continuous) η.continuous
      (fun x => by rw [circle_exp_int_mul, hθ, hh]; rfl) hη]
  ring

/-- The cup product on a singular triangle and integer powers of the second map. -/
theorem circleCup_zpow_right (f : C(X, Circle)) {g h : C(X, Circle)} (n : ℤ)
    (hh : ∀ x, h x = g x ^ n) (σ : C(stdSimplex ℝ (Fin 3), X)) :
    circleCup f h σ = n * circleCup f g σ := by
  obtain ⟨θ, hθ⟩ := exists_lift_stdSimplex (f.comp σ)
  obtain ⟨η, hη⟩ := exists_lift_stdSimplex (g.comp σ)
  rw [circleCup_eq f g σ θ.continuous η.continuous hθ hη,
    circleCup_eq f h σ (θ₂ := fun x => n * η x) θ.continuous (continuous_const.mul η.continuous)
      hθ (fun x => by rw [circle_exp_int_mul, hη, hh]; rfl)]
  ring

/-- The cup product with a map that has a continuous logarithm on the whole space vanishes on
every integer combination of singular triangles with vanishing boundary. -/
theorem sum_circleCup_eq_zero_of_log_left (f g : C(X, Circle)) (l : C(X, ℝ))
    (hf : ∀ x, Circle.exp (l x) = f x)
    {ι : Type} [Fintype ι] (σ : ι → C(stdSimplex ℝ (Fin 3), X)) (m : ι → ℤ)
    (hd : ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)).d 2 1).hom
        (∑ i, m i • simplexChain (σ i)) = 0) :
    ∑ i, (m i : ℝ) * circleCup f g (σ i) = 0 :=
  sum_circleCup_eq_zero_of_cover isOpen_univ isOpen_empty (Set.union_empty _) f g l (fun _ => 0)
    l.continuous.continuousOn (fun x _ => hf x) continuousOn_const
    (fun x hx => absurd hx (Set.notMem_empty x)) σ m hd

/-- The cup product with a map that has a continuous logarithm on the whole space vanishes on
every integer combination of singular triangles with vanishing boundary. -/
theorem sum_circleCup_eq_zero_of_log_right (f g : C(X, Circle)) (k : C(X, ℝ))
    (hg : ∀ x, Circle.exp (k x) = g x)
    {ι : Type} [Fintype ι] (σ : ι → C(stdSimplex ℝ (Fin 3), X)) (m : ι → ℤ)
    (hd : ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)).d 2 1).hom
        (∑ i, m i • simplexChain (σ i)) = 0) :
    ∑ i, (m i : ℝ) * circleCup f g (σ i) = 0 :=
  sum_circleCup_eq_zero_of_cover isOpen_empty isOpen_univ (Set.empty_union _) f g (fun _ => 0) k
    continuousOn_const (fun x hx => absurd hx (Set.notMem_empty x)) k.continuous.continuousOn
    (fun x _ => hg x) σ m hd

/-- On a cycle, the cup product of two maps to the circle that are products of powers of two
maps `v₁`, `v₂` and of maps with a continuous logarithm is an integer multiple of the cup
product of `v₁` and `v₂`: the multiple is the determinant of the exponents. -/
theorem sum_circleCup_eq_of_generators (v₁ v₂ f g : C(X, Circle)) (a b a' b' : ℤ)
    (w w' : C(X, ℝ)) (hf : ∀ x, f x = v₁ x ^ a * v₂ x ^ b * Circle.exp (w x))
    (hg : ∀ x, g x = v₁ x ^ a' * v₂ x ^ b' * Circle.exp (w' x))
    {ι : Type} [Fintype ι] (σ : ι → C(stdSimplex ℝ (Fin 3), X)) (m : ι → ℤ)
    (hd : ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)).d 2 1).hom
        (∑ i, m i • simplexChain (σ i)) = 0) :
    ∑ i, (m i : ℝ) * circleCup f g (σ i) =
      ((a : ℝ) * b' - b * a') * ∑ i, (m i : ℝ) * circleCup v₁ v₂ (σ i) := by
  -- expansion in the first map
  have hleft : ∀ (h f : C(X, Circle)) (a b : ℤ) (w : C(X, ℝ)),
      (∀ x, f x = v₁ x ^ a * v₂ x ^ b * Circle.exp (w x)) →
      ∑ i, (m i : ℝ) * circleCup f h (σ i) =
        a * ∑ i, (m i : ℝ) * circleCup v₁ h (σ i) + b * ∑ i, (m i : ℝ) * circleCup v₂ h (σ i) := by
    intro h f a b w hf
    have h0 := sum_circleCup_eq_zero_of_log_left (Circle.exp.comp w) h w (fun x => rfl) σ m hd
    have h1 : ∀ i, circleCup f h (σ i) = a * circleCup v₁ h (σ i) + b * circleCup v₂ h (σ i) +
        circleCup (Circle.exp.comp w) h (σ i) := by
      intro i
      rw [circleCup_mul_left (f := v₁ ^ a * v₂ ^ b) (f' := Circle.exp.comp w) hf h (σ i),
        circleCup_mul_left (f := v₁ ^ a) (f' := v₂ ^ b) (fun x => rfl) h (σ i),
        circleCup_zpow_left (f := v₁) (h := v₁ ^ a) a (fun x => rfl) h (σ i),
        circleCup_zpow_left (f := v₂) (h := v₂ ^ b) b (fun x => rfl) h (σ i)]
    simp only [h1, mul_add, Finset.sum_add_distrib, h0, add_zero, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun i _ => by ring
  -- expansion in the second map
  have hright : ∀ (h g : C(X, Circle)) (a b : ℤ) (w : C(X, ℝ)),
      (∀ x, g x = v₁ x ^ a * v₂ x ^ b * Circle.exp (w x)) →
      ∑ i, (m i : ℝ) * circleCup h g (σ i) =
        a * ∑ i, (m i : ℝ) * circleCup h v₁ (σ i) + b * ∑ i, (m i : ℝ) * circleCup h v₂ (σ i) := by
    intro h g a b w hg
    have h0 := sum_circleCup_eq_zero_of_log_right h (Circle.exp.comp w) w (fun x => rfl) σ m hd
    have h1 : ∀ i, circleCup h g (σ i) = a * circleCup h v₁ (σ i) + b * circleCup h v₂ (σ i) +
        circleCup h (Circle.exp.comp w) (σ i) := by
      intro i
      rw [circleCup_mul_right h (g := v₁ ^ a * v₂ ^ b) (g' := Circle.exp.comp w) hg (σ i),
        circleCup_mul_right h (g := v₁ ^ a) (g' := v₂ ^ b) (fun x => rfl) (σ i),
        circleCup_zpow_right h (g := v₁) (h := v₁ ^ a) a (fun x => rfl) (σ i),
        circleCup_zpow_right h (g := v₂) (h := v₂ ^ b) b (fun x => rfl) (σ i)]
    simp only [h1, mul_add, Finset.sum_add_distrib, h0, add_zero, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun i _ => by ring
  have h11 := sum_circleCup_add_circleCup_swap v₁ v₁ σ m hd
  have h22 := sum_circleCup_add_circleCup_swap v₂ v₂ σ m hd
  have h12 := sum_circleCup_add_circleCup_swap v₁ v₂ σ m hd
  rw [hleft g f a b w hf, hright v₁ g a' b' w' hg, hright v₂ g a' b' w' hg]
  linear_combination ((a : ℝ) * a' / 2) * h11 + ((b : ℝ) * b' / 2) * h22 + ((b : ℝ) * a') * h12

/-- **The Pfaffian identity.**  Suppose that every map from `X` to the circle is a product of
integer powers of two maps `v₁`, `v₂` and of a map with a continuous logarithm.  Then for any
four maps `x₁, y₁, x₂, y₂` to the circle and any integer combination of singular triangles with
vanishing boundary, the six cup products satisfy
`⟨x₁, y₁⟩ ⟨x₂, y₂⟩ - ⟨x₁, x₂⟩ ⟨y₁, y₂⟩ + ⟨x₁, y₂⟩ ⟨y₁, x₂⟩ = 0`. -/
theorem pfaffian_circleCup_eq_zero (v₁ v₂ : C(X, Circle))
    (hgen : ∀ f : C(X, Circle), ∃ (a b : ℤ) (w : C(X, ℝ)),
      ∀ x, f x = v₁ x ^ a * v₂ x ^ b * Circle.exp (w x))
    (x₁ y₁ x₂ y₂ : C(X, Circle))
    {ι : Type} [Fintype ι] (σ : ι → C(stdSimplex ℝ (Fin 3), X)) (m : ι → ℤ)
    (hd : ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)).d 2 1).hom
        (∑ i, m i • simplexChain (σ i)) = 0) :
    (∑ i, (m i : ℝ) * circleCup x₁ y₁ (σ i)) * (∑ i, (m i : ℝ) * circleCup x₂ y₂ (σ i)) -
      (∑ i, (m i : ℝ) * circleCup x₁ x₂ (σ i)) * (∑ i, (m i : ℝ) * circleCup y₁ y₂ (σ i)) +
      (∑ i, (m i : ℝ) * circleCup x₁ y₂ (σ i)) * (∑ i, (m i : ℝ) * circleCup y₁ x₂ (σ i)) = 0 := by
  obtain ⟨a₁, b₁, w₁, h₁⟩ := hgen x₁
  obtain ⟨a₂, b₂, w₂, h₂⟩ := hgen y₁
  obtain ⟨a₃, b₃, w₃, h₃⟩ := hgen x₂
  obtain ⟨a₄, b₄, w₄, h₄⟩ := hgen y₂
  rw [sum_circleCup_eq_of_generators v₁ v₂ x₁ y₁ a₁ b₁ a₂ b₂ w₁ w₂ h₁ h₂ σ m hd,
    sum_circleCup_eq_of_generators v₁ v₂ x₂ y₂ a₃ b₃ a₄ b₄ w₃ w₄ h₃ h₄ σ m hd,
    sum_circleCup_eq_of_generators v₁ v₂ x₁ x₂ a₁ b₁ a₃ b₃ w₁ w₃ h₁ h₃ σ m hd,
    sum_circleCup_eq_of_generators v₁ v₂ y₁ y₂ a₂ b₂ a₄ b₄ w₂ w₄ h₂ h₄ σ m hd,
    sum_circleCup_eq_of_generators v₁ v₂ x₁ y₂ a₁ b₁ a₄ b₄ w₁ w₄ h₁ h₄ σ m hd,
    sum_circleCup_eq_of_generators v₁ v₂ y₁ x₂ a₂ b₂ a₃ b₃ w₂ w₃ h₂ h₃ σ m hd]
  ring

/-- A non-zero complex number divided by its norm lies on the unit circle. -/
theorem div_norm_mem_unitSphere {z : ℂ} (hz : z ≠ 0) : z / ‖z‖ ∈ Submonoid.unitSphere ℂ := by
  rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_zero_iff_norm,
    norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hz)]

/-- The direction `F / |F|` of a continuous nowhere vanishing complex function, as a map to
the circle. -/
noncomputable def circleDir (F : X → ℂ) (hF : Continuous F) (h0 : ∀ x, F x ≠ 0) :
    C(X, Circle) where
  toFun x := ⟨F x / ‖F x‖, div_norm_mem_unitSphere (h0 x)⟩
  continuous_toFun := Continuous.subtype_mk
    (hF.div (Complex.continuous_ofReal.comp hF.norm) fun x => by
      show (‖F x‖ : ℂ) ≠ 0
      rw [Ne, Complex.ofReal_eq_zero, norm_eq_zero]
      exact h0 x) fun x => div_norm_mem_unitSphere (h0 x)

/-- The value of the direction of a function. -/
theorem coe_circleDir (F : X → ℂ) (hF : Continuous F) (h0 : ∀ x, F x ≠ 0) (x : X) :
    ((circleDir F hF h0 x : Circle) : ℂ) = F x / ‖F x‖ :=
  rfl

/-- A complex number of norm one that is a product of integer powers of two non-zero numbers
and of an exponential is the same product of powers of their directions, times the exponential
of the imaginary part of the exponent. -/
theorem coe_eq_zpow_div_norm_mul {u : Circle} {z₁ z₂ c : ℂ} (h₁ : z₁ ≠ 0) (h₂ : z₂ ≠ 0)
    (a b : ℤ) (h : (u : ℂ) = z₁ ^ a * z₂ ^ b * Complex.exp c) :
    (u : ℂ) = (z₁ / ‖z₁‖) ^ a * (z₂ / ‖z₂‖) ^ b * Complex.exp (c.im * Complex.I) := by
  have hn1 : (‖z₁‖ : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero, norm_eq_zero]
    exact h₁
  have hn2 : (‖z₂‖ : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero, norm_eq_zero]
    exact h₂
  have hn : ‖z₁‖ ^ a * ‖z₂‖ ^ b * Real.exp c.re = 1 := by
    have h1 := congrArg norm h
    rw [Circle.norm_coe, norm_mul, norm_mul, norm_zpow, norm_zpow, Complex.norm_exp] at h1
    exact h1.symm
  have hc : Complex.exp c = (Real.exp c.re : ℂ) * Complex.exp (c.im * Complex.I) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
  have e1 : z₁ ^ a = (‖z₁‖ : ℂ) ^ a * (z₁ / ‖z₁‖) ^ a := by
    rw [← mul_zpow, mul_div_cancel₀ _ hn1]
  have e2 : z₂ ^ b = (‖z₂‖ : ℂ) ^ b * (z₂ / ‖z₂‖) ^ b := by
    rw [← mul_zpow, mul_div_cancel₀ _ hn2]
  have hn' : (‖z₁‖ : ℂ) ^ a * (‖z₂‖ : ℂ) ^ b * (Real.exp c.re : ℂ) = 1 := by
    have := congrArg (fun t : ℝ => (t : ℂ)) hn
    simp only [Complex.ofReal_mul, Complex.ofReal_zpow, Complex.ofReal_one] at this
    exact this
  rw [h, hc, e1, e2]
  linear_combination ((z₁ / ‖z₁‖) ^ a * (z₂ / ‖z₂‖) ^ b * Complex.exp (c.im * Complex.I)) * hn'

/-- If every continuous nowhere vanishing complex function on `X` is a product of integer
powers of two such functions `V₁`, `V₂` and of an exponential, then every map from `X` to the
circle is a product of integer powers of the directions of `V₁` and `V₂` and of a map with a
continuous logarithm. -/
theorem exists_zpow_circleDir_mul_exp (V₁ V₂ : X → ℂ) (hV₁ : Continuous V₁)
    (hV₂ : Continuous V₂) (h₁ : ∀ x, V₁ x ≠ 0) (h₂ : ∀ x, V₂ x ≠ 0)
    (hgen : ∀ F : X → ℂ, Continuous F → (∀ x, F x ≠ 0) → ∃ (a b : ℤ) (φ : X → ℂ),
      Continuous φ ∧ ∀ x, F x = V₁ x ^ a * V₂ x ^ b * Complex.exp (φ x))
    (f : C(X, Circle)) :
    ∃ (a b : ℤ) (w : C(X, ℝ)), ∀ x, f x =
      circleDir V₁ hV₁ h₁ x ^ a * circleDir V₂ hV₂ h₂ x ^ b * Circle.exp (w x) := by
  obtain ⟨a, b, φ, hφ, h⟩ := hgen (fun x => (f x : ℂ))
    (continuous_subtype_val.comp f.continuous) fun x => Circle.coe_ne_zero (f x)
  refine ⟨a, b, ⟨fun x => (φ x).im, Complex.continuous_im.comp hφ⟩, fun x => ?_⟩
  apply Subtype.ext
  rw [Circle.coe_mul, Circle.coe_mul, Circle.coe_zpow, Circle.coe_zpow, Circle.coe_exp,
    coe_circleDir, coe_circleDir]
  exact coe_eq_zpow_div_norm_mul (h₁ x) (h₂ x) a b (h x)

/-- On a space with a logarithmic basis indexed by `Fin g ⊕ Fin g` with `g ≤ 1` (a sphere or
a torus), every map to the circle is a product of integer powers of two fixed maps and of a map
with a continuous logarithm. -/
theorem exists_circle_generators_of_isLogBasis {g : ℕ} (hg : g ≤ 1)
    {V : Fin g ⊕ Fin g → X → ℂ} (hV : ContinuousLog.IsLogBasis V) :
    ∃ v₁ v₂ : C(X, Circle), ∀ f : C(X, Circle), ∃ (a b : ℤ) (w : C(X, ℝ)),
      ∀ x, f x = v₁ x ^ a * v₂ x ^ b * Circle.exp (w x) := by
  obtain rfl | rfl : g = 0 ∨ g = 1 := by omega
  · refine ⟨_, _, exists_zpow_circleDir_mul_exp (fun _ => 1) (fun _ => 1) continuous_const
      continuous_const (fun _ => one_ne_zero) (fun _ => one_ne_zero) fun F hF h0 => ?_⟩
    obtain ⟨n, φ, hφ, h⟩ := hV.2.2.1 F hF h0
    refine ⟨0, 0, φ, hφ, fun x => ?_⟩
    rw [h x]
    simp
  · refine ⟨_, _, exists_zpow_circleDir_mul_exp (V (Sum.inl 0)) (V (Sum.inr 0)) (hV.1 _)
      (hV.1 _) (hV.2.1 _) (hV.2.1 _) fun F hF h0 => ?_⟩
    obtain ⟨n, φ, hφ, h⟩ := hV.2.2.1 F hF h0
    refine ⟨n (Sum.inl 0), n (Sum.inr 0), φ, hφ, fun x => ?_⟩
    rw [h x, Fintype.prod_sum_type, Fin.prod_univ_one, Fin.prod_univ_one]

/-- The direction of a complex function has the argument as a continuous logarithm on the
set where the function avoids the closed negative real axis. -/
theorem circle_exp_arg_eq_circleDir (F : X → ℂ) (hF : Continuous F) (h0 : ∀ x, F x ≠ 0)
    (x : X) : Circle.exp (F x).arg = circleDir F hF h0 x := by
  apply Subtype.ext
  rw [Circle.coe_exp, coe_circleDir]
  have h := Complex.norm_mul_exp_arg_mul_I (F x)
  have hn : (‖F x‖ : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero, norm_eq_zero]
    exact h0 x
  rw [eq_div_iff hn, mul_comm]
  exact h

/-- **Vanishing of the cup product of two directions.**  If at every point one of two
continuous nowhere vanishing complex functions `F`, `G` avoids the closed negative real axis,
then the cup product of their directions vanishes on every integer combination of singular
triangles with vanishing boundary. -/
theorem sum_circleCup_circleDir_eq_zero (F G : X → ℂ) (hF : Continuous F) (hG : Continuous G)
    (hF0 : ∀ x, F x ≠ 0) (hG0 : ∀ x, G x ≠ 0)
    (hcover : ∀ x, F x ∈ Complex.slitPlane ∨ G x ∈ Complex.slitPlane)
    {ι : Type} [Fintype ι] (σ : ι → C(stdSimplex ℝ (Fin 3), X)) (m : ι → ℤ)
    (hd : ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)).d 2 1).hom
        (∑ i, m i • simplexChain (σ i)) = 0) :
    ∑ i, (m i : ℝ) * circleCup (circleDir F hF hF0) (circleDir G hG hG0) (σ i) = 0 := by
  refine sum_circleCup_eq_zero_of_cover (A := F ⁻¹' Complex.slitPlane)
    (B := G ⁻¹' Complex.slitPlane) (Complex.isOpen_slitPlane.preimage hF)
    (Complex.isOpen_slitPlane.preimage hG) ?_ _ _ (fun x => (F x).arg) (fun x => (G x).arg)
    ?_ (fun x _ => circle_exp_arg_eq_circleDir F hF hF0 x) ?_
    (fun x _ => circle_exp_arg_eq_circleDir G hG hG0 x) σ m hd
  · exact Set.eq_univ_of_forall fun x => hcover x
  · exact fun x hx => ((Complex.continuousAt_arg hx).comp hF.continuousAt).continuousWithinAt
  · exact fun x hx => ((Complex.continuousAt_arg hx).comp hG.continuousAt).continuousWithinAt

variable {Y : Type} [TopologicalSpace Y]

/-- The cup product of the composites of two maps to the circle with a continuous map, on a
singular triangle, is the cup product of the two maps on the image triangle. -/
theorem circleCup_comp (f g : C(Y, Circle)) (p : C(X, Y)) (σ : C(stdSimplex ℝ (Fin 3), X)) :
    circleCup (f.comp p) (g.comp p) σ = circleCup f g (p.comp σ) :=
  rfl

/-- The image under a continuous map of an integer combination of singular simplices with
vanishing boundary has vanishing boundary. -/
theorem d_sum_smul_simplexChain_comp {n : ℕ} (p : C(X, Y)) {ι : Type} [Fintype ι]
    (σ : ι → C(stdSimplex ℝ (Fin (n + 2)), X)) (m : ι → ℤ)
    (hd : ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)).d (n + 1) n).hom
        (∑ i, m i • simplexChain (σ i)) = 0) :
    ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)).d (n + 1) n).hom
        (∑ i, m i • simplexChain (p.comp (σ i))) = 0 := by
  have h1 := congrArg (fun g => g.hom (∑ i, m i • simplexChain (σ i)))
    ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom p)).comm (n + 1) n)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h1
  rw [hd, map_zero, map_sum] at h1
  rw [← h1]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [map_zsmul, map_simplexChain]

/-- **Naturality of the cup functional.**  Let `Φ` be a linear functional on the second homology
of `Y` whose value on the class of a cycle is the sum of the cup products of `f` and `g` over
its triangles.  Then the value of `Φ` on the image under a continuous map `p : X → Y` of the
class of a cycle of `X` is the sum of the cup products of `f ∘ p` and `g ∘ p` over the
triangles of that cycle. -/
theorem circleCup_homology_map (p : C(X, Y)) (f g : C(Y, Circle))
    (Φ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y) →ₗ[ℤ] ℝ)
    (hΦ : ∀ (z : (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)).cycles 2)
      {ι : Type} [Fintype ι] (σ : ι → C(stdSimplex ℝ (Fin 3), Y)) (m : ι → ℤ),
      ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)).iCycles 2).hom z =
          ∑ i, m i • simplexChain (σ i) →
      Φ (((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)).homologyπ 2).hom z) =
          ∑ i, (m i : ℝ) * circleCup f g (σ i))
    (z : (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)).cycles 2)
    {ι : Type} [Fintype ι] (σ : ι → C(stdSimplex ℝ (Fin 3), X)) (m : ι → ℤ)
    (hz : ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)).iCycles 2).hom z =
        ∑ i, m i • simplexChain (σ i)) :
    Φ ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom p)).hom
        (((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)).homologyπ 2).hom z)) =
      ∑ i, (m i : ℝ) * circleCup (f.comp p) (g.comp p) (σ i) := by
  have h1 := congrArg (fun k => k.hom z) (HomologicalComplex.cyclesMap_i
    (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom p)) 2)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h1
  have h2 := congrArg (fun k => k.hom z) (HomologicalComplex.homologyπ_naturality
    (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom p)) 2)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h2
  have h3 : ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)).iCycles 2).hom
        ((HomologicalComplex.cyclesMap (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom p)) 2).hom z) =
      ∑ i, m i • simplexChain (p.comp (σ i)) := by
    rw [h1, hz, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, map_simplexChain]
  have h4 := hΦ _ (fun i => p.comp (σ i)) m h3
  exact Eq.trans (congrArg Φ h2) h4

end AlgebraicTopology
