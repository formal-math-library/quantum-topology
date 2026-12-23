/-
The class of a loop in singular homology and the Hurewicz homomorphism.
-/
import Canon.Skein.Surface.SimpleDiagram
import Canon.Lemmas.SingularHomology.CirclePower

/-!
# The homology class of a loop

* `loopClass_int_eq_hurewicz`: the singular class of a loop is the Hurewicz image of the path
  that runs once along it.
* `circleHomologyOneEquiv_loopClass_id`: the identity loop of the circle has class `1`, so it
  generates the first homology of the circle.
-/

open CategoryTheory Topology

noncomputable section

/-- The simplex of a loop is the simplex of the path that runs once along it. -/
theorem loopSimplex_eq_pathSimplex {X : Type} [TopologicalSpace X] (γ : C(Circle, X)) :
    loopSimplex γ = Hurewicz.pathSimplex ((Circle.loop 0 1).map γ.continuous) := by
  rw [Hurewicz.pathSimplex, Hurewicz.mapSimplex, loopSimplex]
  refine congrArg ((TopCat.of X).toSSetObjEquiv (Opposite.op (SimplexCategory.mk 1))).symm ?_
  ext z
  simp [loopPath]
  change γ (Circle.exp _) = γ (Circle.exp _)
  congr 2
  simp only [Int.cast_one, one_mul, zero_add]
  rw [mul_comm]
  rfl

/-- The class of a loop, seen in the chains modulo boundaries, is that of its simplex. -/
theorem homologyι_loopClass {X : Type} [TopologicalSpace X] (γ : C(Circle, X)) :
    ((Hurewicz.chains X (ModuleCat.of ℤ ℤ)).homologyι 1).hom (loopClass ℤ γ) =
    ((Hurewicz.chains X (ModuleCat.of ℤ ℤ)).pOpcycles 1).hom
        (((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (R := ModuleCat.of ℤ ℤ) 
          (loopSimplex γ)).hom (1 : ℤ)) := by
  rw [loopClass, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, Category.assoc,
    HomologicalComplex.homology_π_ι, HomologicalComplex.liftCycles_i_assoc]
  rfl

/-- The class of a loop is the Hurewicz image of the path that runs once along it. -/
theorem loopClass_int_eq_hurewicz {X : Type} [TopologicalSpace X] (γ : C(Circle, X)) :
    loopClass ℤ γ = Hurewicz.loopClass
      (A₀ := ModuleCat.of ℤ ℤ) (LinearEquiv.refl ℤ ℤ) (γ (Circle.exp 0))
      (Additive.ofMul (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk ((Circle.loop 0 1).map γ.continuous)))) := by
  have hi : Function.Injective ((Hurewicz.chains X (ModuleCat.of ℤ ℤ)).homologyι 1).hom :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  have h2 := Hurewicz.homologyι_loopClass_mk (X := X) (A₀ := ModuleCat.of ℤ ℤ)
    (LinearEquiv.refl ℤ ℤ) ((Circle.loop 0 1).map γ.continuous)
  apply hi
  rw [homologyι_loopClass, loopSimplex_eq_pathSimplex]
  exact h2.symm

/-- The identity loop of the circle corresponds to `1` in the first homology of the circle. -/
theorem circleHomologyOneEquiv_loopClass_id :
    Hurewicz.circleHomologyOneEquiv (A₀ := ModuleCat.of ℤ ℤ) (LinearEquiv.refl ℤ ℤ)
      (loopClass ℤ (ContinuousMap.id Circle)) = 1 := by
  rw [loopClass_int_eq_hurewicz]
  exact (Hurewicz.circleHomologyOneEquiv_loop (A₀ := ModuleCat.of ℤ ℤ) (LinearEquiv.refl ℤ ℤ) 0
    1).trans Int.cast_one

/-- The class of the identity loop of the circle is not zero. -/
theorem loopClass_id_circle_ne_zero : loopClass ℤ (ContinuousMap.id Circle) ≠ 0 := by
  intro h
  have h1 := circleHomologyOneEquiv_loopClass_id
  rw [h, map_zero] at h1
  exact one_ne_zero h1.symm

/-- A subgroup with the class of the identity loop is the whole first homology of the circle. -/
theorem eq_top_of_loopClass_id_circle_mem
    {H : AddSubgroup (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of Circle))}
    (h : loopClass ℤ (ContinuousMap.id Circle) ∈ H) : H = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  set e := Hurewicz.circleHomologyOneEquiv (A₀ := ModuleCat.of ℤ ℤ) (LinearEquiv.refl ℤ ℤ)
  have hx : x = e x • loopClass ℤ (ContinuousMap.id Circle) := by
    apply e.injective
    rw [map_zsmul, circleHomologyOneEquiv_loopClass_id, smul_eq_mul, mul_one]
  rw [hx]
  exact H.zsmul_mem h (e x)
