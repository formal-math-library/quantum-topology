/-
The class of a point in zeroth singular homology.
-/
import Canon.Lemmas.SingularHomology.CycleClass
import Canon.Lemmas.SingularHomology.ChainModule
import Canon.Lemmas.SingularHomology.Augmentation

/-!
# Classes of points in zeroth singular homology

Every point `x` of a space `X` has a class `AlgebraicTopology.pointClass R x` in the zeroth
singular homology `H_0(X; R)`, the class of the singular `0`-simplex at `x`.

## Main results

* `AlgebraicTopology.homologyMap_pointClass`: a continuous map `f` sends the class of `x` to the
  class of `f x`.
* `AlgebraicTopology.exists_linearMap_pointClass`: a function on `X` with values in a module
  that is constant on path components extends to a linear map on `H_0(X; R)`; in particular
  there is an augmentation, with value `1` on every point
  (`AlgebraicTopology.exists_linearMap_pointClass_eq_one`).
* `AlgebraicTopology.pointClassBasis`: the classes of the points of a totally disconnected
  space form a basis of its zeroth homology.
-/

open CategoryTheory Limits Opposite Simplicial

universe u v

namespace AlgebraicTopology

variable (R : Type v) [CommRing R] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- The class in `H_0(X; R)` of a point `x` of `X`: the homology class of the singular
`0`-simplex with value `x`. -/
noncomputable def pointClass (x : X) : (singularChainComplexB R X).homology 0 :=
  cycleClass R (singularChainComplexB R X) 0
    (singularChainComplexB.ofSimplex R 0 (ContinuousMap.const _ x))

/-- The map induced on `H_0` by a continuous map `f` sends the class of a point `x` to the class
of `f x`. -/
theorem homologyMap_pointClass (f : C(X, Y)) (x : X) :
    (HomologicalComplex.homologyMap (singularChainMap R f) 0).hom (pointClass R x) =
      pointClass R (f x) := by
  unfold pointClass
  rw [homologyMap_cycleClass R (singularChainMap R f) 0 _ (isCycle_zero R _),
    singularChainComplexB.map_ofSimplex]
  rfl

/-- The linear map that sends a singular `0`-chain to its homology class. -/
noncomputable def zeroChainClass :
    (singularChainComplexB R X).X 0 →ₗ[R] (singularChainComplexB R X).homology 0 where
  toFun x := cycleClass R (singularChainComplexB R X) 0 x
  map_add' x y := cycleClass_add R 0 x y (isCycle_zero R x) (isCycle_zero R y)
  map_smul' r x := cycleClass_smul R 0 r x (isCycle_zero R x)

/-- Every class in `H_0` is the class of a `0`-chain. -/
theorem zeroChainClass_surjective :
    Function.Surjective (zeroChainClass R (X := X)) := fun z => by
  obtain ⟨x, -, hx⟩ := exists_cycleClass R 0 z
  exact ⟨x, hx⟩

/-- A singular `0`-simplex is the constant map at its value. -/
theorem zeroSimplex_eq_const (s : C(stdSimplex ℝ (Fin 1), X)) :
    s = ContinuousMap.const _ (s (stdSimplex.vertex 0)) := by
  ext x
  rw [Subsingleton.elim x (stdSimplex.vertex 0)]
  rfl

/-- The chain of a singular `0`-simplex `σ` has the class of the point `σ(v₀)`. -/
theorem zeroChainClass_singularSimplexChain
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋0⦌) :
    zeroChainClass R (singularSimplexChain R σ) =
      pointClass R (TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋0⦌) σ (stdSimplex.vertex 0)) := by
  have h : singularSimplexChain R σ = singularChainComplexB.ofSimplex R 0
      (TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋0⦌) σ) := by
    unfold singularSimplexChain singularChainComplexB.ofSimplex
    rw [Equiv.symm_apply_apply]
  rw [h, zeroSimplex_eq_const (TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋0⦌) σ)]
  rfl

/-- Two linear maps on `H_0(X; R)` which agree on the classes of all points are equal. -/
theorem linearMap_ext_pointClass {M : Type*} [AddCommGroup M] [Module R M]
    {f g : (singularChainComplexB R X).homology 0 →ₗ[R] M}
    (h : ∀ x : X, f (pointClass R x) = g (pointClass R x)) : f = g := by
  have key : f ∘ₗ zeroChainClass R (X := X) = g ∘ₗ zeroChainClass R (X := X) := by
    refine singularChain_linearMap_ext R fun σ => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, zeroChainClass_singularSimplexChain]
    exact h _
  ext z
  obtain ⟨x, rfl⟩ := zeroChainClass_surjective R z
  exact congrArg (fun k => k x) key

/-- A singular chain of one simplex in the form `singularSimplexChain` is the chain
`singularChainComplexB.ofSimplex` of the corresponding continuous map. -/
theorem singularSimplexChain_eq_ofSimplex {n : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    singularSimplexChain R σ = singularChainComplexB.ofSimplex R n
      (TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋n⦌) σ) := by
  unfold singularSimplexChain singularChainComplexB.ofSimplex
  rw [Equiv.symm_apply_apply]

/-- The linear extension to singular `0`-chains of a function `w` on the points of `X` with
values in a module: the chain of a `0`-simplex at `x` is sent to `w x`. -/
noncomputable def zeroChainFunctional {M : Type*} [AddCommGroup M] [Module R M] (w : X → M) :
    (singularChainComplexB R X).X 0 →ₗ[R] M :=
  (Finsupp.linearCombination R (fun σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋0⦌ =>
      w (TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋0⦌) σ (stdSimplex.vertex 0)))) ∘ₗ
      (singularChainLinearEquivFinsupp R X 0).toLinearMap

/-- The value of `zeroChainFunctional` on the chain of a singular `0`-simplex. -/
theorem zeroChainFunctional_ofSimplex {M : Type*} [AddCommGroup M] [Module R M] (w : X → M)
    (s : C(stdSimplex ℝ (Fin 1), X)) :
    zeroChainFunctional R w (singularChainComplexB.ofSimplex R 0 s) =
      w (s (stdSimplex.vertex 0)) := by
  have h1 : singularChainComplexB.ofSimplex R 0 s = singularSimplexChain R
      ((TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋0⦌)).symm s) := rfl
  rw [h1]
  unfold zeroChainFunctional
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe,
    singularChainLinearEquivFinsupp_singularSimplexChain, Finsupp.linearCombination_single,
    one_smul, Equiv.apply_symm_apply]

/-- The linear extension of a function that is constant on path components vanishes on the
boundary of every singular `1`-simplex. -/
theorem zeroChainFunctional_d {M : Type*} [AddCommGroup M] [Module R M] (w : X → M)
    (hw : ∀ x y, Joined x y → w x = w y) (σ : C(stdSimplex ℝ (Fin 2), X)) :
    zeroChainFunctional R w (((singularChainComplexB R X).d 1 0).hom
      (singularChainComplexB.ofSimplex R 1 σ)) = 0 := by
  have hj : w (σ (stdFace 0 (stdSimplex.vertex 0))) = w (σ (stdFace 1 (stdSimplex.vertex 0))) :=
    hw _ _ ((PathConnectedSpace.joined _ _).map σ.continuous)
  rw [singularChainComplexB.d_ofSimplex, map_sum, Fin.sum_univ_two, map_zsmul, map_zsmul,
    zeroChainFunctional_ofSimplex, zeroChainFunctional_ofSimplex, ContinuousMap.comp_apply,
    ContinuousMap.comp_apply, hj]
  simp

/-- The linear extension of a function that is constant on path components vanishes on
boundaries. -/
theorem d_comp_zeroChainFunctional {M : Type (max u v)} [AddCommGroup M] [Module R M]
    (w : X → M) (hw : ∀ x y, Joined x y → w x = w y) :
    (singularChainComplexB R X).d 1 0 ≫ ModuleCat.ofHom (zeroChainFunctional R w) = 0 := by
  apply ModuleCat.hom_ext
  refine singularChain_linearMap_ext R
    (f := zeroChainFunctional R w ∘ₗ ((singularChainComplexB R X).d 1 0).hom) (g := 0) fun σ => ?_
  rw [singularSimplexChain_eq_ofSimplex]
  exact zeroChainFunctional_d R w hw _

/-- The map on `H_0(X; R)` induced by the linear extension of a function `w` that is constant
on path components takes the value `w x` on the class of the point `x`. -/
theorem homologyDesc_pointClass {M : Type (max u v)} [AddCommGroup M] [Module R M]
    (w : X → M) (hw : ∀ x y, Joined x y → w x = w y) (x : X) :
    (homologyDesc R 0 (ModuleCat.ofHom (zeroChainFunctional R w))
      (d_comp_zeroChainFunctional R w hw)).hom (pointClass R x) = w x := by
  have h1 := homologyDesc_cycleClass R 0 (ModuleCat.ofHom (zeroChainFunctional R w))
    (d_comp_zeroChainFunctional R w hw)
    (singularChainComplexB.ofSimplex R 0 (ContinuousMap.const _ x)) (isCycle_zero R _)
  have h2 := zeroChainFunctional_ofSimplex R w (ContinuousMap.const _ x)
  exact h1.trans h2

/-- A function `w` on `X` with values in an `R`-module which is constant on the path components
of `X` extends to `H_0(X; R)`: there is a linear map whose value on the class of every point
`x` is `w x`. -/
theorem exists_linearMap_pointClass {M : Type (max u v)} [AddCommGroup M] [Module R M]
    (w : X → M) (hw : ∀ x y, Joined x y → w x = w y) :
    ∃ Φ : (singularChainComplexB R X).homology 0 →ₗ[R] M, ∀ x, Φ (pointClass R x) = w x :=
  ⟨_, homologyDesc_pointClass R w hw⟩

/-- The augmentation of `H_0(X; R)`: there is a linear map to the ring `R` (in the universe of
the homology) whose value on the class of every point is `1`. -/
theorem exists_linearMap_pointClass_eq_one :
    ∃ ε : (singularChainComplexB R X).homology 0 →ₗ[R] R, ∀ x : X, ε (pointClass R x) = 1 := by
  obtain ⟨Φ, hΦ⟩ := exists_linearMap_pointClass R (X := X) (M := ULift.{u} R)
    (fun _ => ULift.up 1) (fun _ _ _ => rfl)
  refine ⟨(ULift.moduleEquiv : ULift.{u} R ≃ₗ[R] R).toLinearMap ∘ₗ Φ, fun x => ?_⟩
  rw [LinearMap.comp_apply, hΦ]
  rfl

section TotallyDisconnected

variable (X) [TotallyDisconnectedSpace X]

/-- The linear map from `H_0(X; R)` of a totally disconnected space `X` to the finitely
supported functions on `X` that sends the class of a point `x` to the function with the single
value `1` at `x`. -/
theorem exists_linearMap_pointClass_single :
    ∃ Φ : (singularChainComplexB R X).homology 0 →ₗ[R] (X →₀ R),
      ∀ x, Φ (pointClass R x) = Finsupp.single x 1 :=
  exists_linearMap_pointClass R (fun x => Finsupp.single x (1 : R))
    (fun _ _ h => congrArg (fun z => Finsupp.single z (1 : R))
      (Joined.eq_of_totallyDisconnectedSpace h))

/-- The classes of the points of a totally disconnected space `X` form a basis of
`H_0(X; R)`. -/
noncomputable def pointClassBasis : Module.Basis X R ((singularChainComplexB R X).homology 0) :=
  Module.Basis.ofRepr
    (LinearEquiv.ofLinearMap (exists_linearMap_pointClass_single R X).choose
      (Finsupp.linearCombination R (pointClass R (X := X)))
      (Finsupp.lhom_ext' fun x => LinearMap.ext_ring (by
        simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Finsupp.linearCombination_single,
          one_smul, LinearMap.id_apply]
        exact (exists_linearMap_pointClass_single R X).choose_spec x))
      (linearMap_ext_pointClass R fun x => by
        rw [LinearMap.comp_apply, (exists_linearMap_pointClass_single R X).choose_spec x,
          Finsupp.linearCombination_single, one_smul, LinearMap.id_apply]))

/-- The basis vectors of `pointClassBasis` are the classes of the points. -/
theorem pointClassBasis_apply (x : X) : pointClassBasis R X x = pointClass R x := by
  unfold pointClassBasis
  rw [Module.Basis.coe_ofRepr]
  simp

end TotallyDisconnected

end AlgebraicTopology
