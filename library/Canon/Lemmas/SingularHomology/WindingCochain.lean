/-
The integral winding cochain of a map to the circle, and characters of the first homology.
-/
import Canon.Lemmas.EulerStructure.CellPath
import Canon.Lemmas.SingularHomology.ChainFunctional
import Canon.Lemmas.SingularHomology.PointChains
import Canon.Lemmas.Torsion.Bridge
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-!
# The winding cochain of a map to the circle

For a continuous map `f` of a space to the circle `ℝ / ℤ` and the representatives `L` in `[0, 1)`
of its values, every singular 1-simplex has a winding number: the difference at its end points of
a lift of `f` to the line less that of `L`.  It is an integer, it extends linearly to chains and
it vanishes on boundaries.  A chain inside a set on which `f` has a continuous lift `θ` has as
winding number the value on its boundary of the difference of `θ` and `L`.

## Main results

* `AlgebraicTopology.exists_windingCochain`: the cochain.
* `AlgebraicTopology.exists_monoidHom_homology_of_cochain`: a cochain with integral values that
  vanishes on boundaries, and an element `a` of a commutative group, give the character of the
  first homology with the values `a ^ k`.
-/

open CategoryTheory Set Topology

namespace AlgebraicTopology

variable {X : Type} [TopologicalSpace X]

/-- Two continuous lifts of one map of a preconnected space to the circle differ by a constant. -/
theorem lift_sub_eq_of_coe_eq {W : Type*} [TopologicalSpace W] [PreconnectedSpace W]
    {θ θ' : W → ℝ} (hθ : Continuous θ) (hθ' : Continuous θ')
    (h : ∀ s, (θ s : UnitAddCircle) = θ' s) (a b : W) : θ' a - θ a = θ' b - θ b := by
  choose k hk using fun s => AddCircle.coe_eq_zero_iff (1 : ℝ) |>.1
    (show ((θ' s - θ s : ℝ) : UnitAddCircle) = 0 by rw [AddCircle.coe_sub, h, sub_self])
  have hc : Continuous k := by
    rw [Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff]
    have : ((↑) : ℤ → ℝ) ∘ k = fun s => θ' s - θ s :=
      funext fun s => by rw [Function.comp_apply, ← hk s, zsmul_eq_mul, mul_one]
    rw [this]
    exact hθ'.sub hθ
  rw [← hk a, ← hk b, PreconnectedSpace.constant inferInstance hc]

/-- Every singular simplex followed by a map to the circle lifts to the line. -/
theorem exists_lift_simplex {n : ℕ} (f : C(X, UnitAddCircle))
    (σ : C(stdSimplex ℝ (Fin (n + 1)), X)) :
    ∃ θ : C(stdSimplex ℝ (Fin (n + 1)), ℝ), ∀ s, (θ s : UnitAddCircle) = f (σ s) := by
  have : ContractibleSpace (stdSimplex ℝ (Fin (n + 1))) :=
    (convex_stdSimplex ℝ (Fin (n + 1))).contractibleSpace ⟨_, single_mem_stdSimplex ℝ 0⟩
  have : LocallyPathConnectedSpace (stdSimplex ℝ (Fin (n + 1))) :=
    (convex_stdSimplex ℝ (Fin (n + 1))).locallyPathConnectedSpace
  obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (f (σ (stdSimplex.vertex 0)))
  obtain ⟨θ, ⟨-, hθ⟩, -⟩ := (AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).isCoveringMap
    |>.existsUnique_continuousMap_lifts (f.comp σ) (stdSimplex.vertex 0) t ht
  exact ⟨θ, congrFun hθ⟩

/-- **The winding cochain.**  A map to the circle has an integral linear map on the singular
1-chains which vanishes on boundaries and whose value on a chain inside a set with a continuous
lift `θ` is the value on the boundary of the chain of every linear map that sends a point to the
difference of `θ` and the representative in `[0, 1)`. -/
theorem exists_windingCochain (f : C(X, UnitAddCircle)) :
    ∃ P : (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)).X 1 →ₗ[ℤ] ℤ,
      (∀ w, P (((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)).d 2 1).hom w) = 0) ∧
      ∀ (U : Set X) (θ : C(U, ℝ)), (∀ y : U, (θ y : UnitAddCircle) = f y) →
        ∀ (ζ : (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of U)).X 1)
          (Λ : (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)).X 0 →ₗ[ℤ] ℝ),
          (∀ y : U, Λ (simplexChain (ContinuousMap.const (stdSimplex ℝ (Fin 1)) (y : X))) =
            θ y - (AddCircle.equivIco (1 : ℝ) 0 (f y) : ℝ)) →
          (P (((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
              (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom
                (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)))).f 1).hom ζ) : ℝ) =
            Λ (((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
              (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)).d 1 0).hom
                (((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
                  (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom
                    (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)))).f 1).hom ζ)) := by
  let L : X → ℝ := fun x => (AddCircle.equivIco (1 : ℝ) 0 (f x) : ℝ)
  have hL : ∀ x, (L x : UnitAddCircle) = f x := fun x => AddCircle.coe_equivIco
  choose ℓ hℓ using fun σ : C(stdSimplex ℝ (Fin 2), X) => exists_lift_simplex f σ
  choose k hk using fun σ : C(stdSimplex ℝ (Fin 2), X) =>
    AddCircle.coe_eq_zero_iff (1 : ℝ) |>.1 (show (((ℓ σ (stdSimplex.vertex 1) -
      L (σ (stdSimplex.vertex 1))) - (ℓ σ (stdSimplex.vertex 0) -
      L (σ (stdSimplex.vertex 0))) : ℝ) : UnitAddCircle) = 0 by
      simp only [AddCircle.coe_sub, hℓ, hL, sub_self])
  obtain ⟨P, hP⟩ := exists_linearMap_simplexChain_of_addCommGroup (X := X) (n := 1) (M := ℤ) k
  have hconn : PreconnectedSpace (stdSimplex ℝ (Fin 2)) :=
    Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin 2)).isPreconnected
  -- the winding number of a simplex is computed with any lift
  have hPlift : ∀ (σ : C(stdSimplex ℝ (Fin 2), X)) (g : C(stdSimplex ℝ (Fin 2), ℝ)),
      (∀ s, (g s : UnitAddCircle) = f (σ s)) → (P (simplexChain σ) : ℝ) =
        (g (stdSimplex.vertex 1) - L (σ (stdSimplex.vertex 1))) -
          (g (stdSimplex.vertex 0) - L (σ (stdSimplex.vertex 0))) := by
    intro σ g hg
    have h := lift_sub_eq_of_coe_eq (ℓ σ).continuous g.continuous
      (fun s => (hℓ σ s).trans (hg s).symm) (stdSimplex.vertex 1) (stdSimplex.vertex 0)
    have h2 := hk σ
    rw [zsmul_eq_mul, mul_one] at h2
    rw [hP, h2]
    linarith
  refine ⟨P, fun w => ?_, fun U θ hθ ζ Λ hΛ => ?_⟩
  · suffices h : P ∘ₗ ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)).d 2 1).hom = 0 from
      LinearMap.congr_fun h w
    refine simplexChain_linearMap_ext fun τ => ?_
    obtain ⟨g, hg⟩ := exists_lift_simplex f τ
    have key := fun i : Fin 3 => hPlift (τ.comp (stdFace i)) (g.comp (stdFace i)) fun s => hg _
    have hv : ∀ (i : Fin 3) (m : Fin 2),
        stdFace i (stdSimplex.vertex m) = stdSimplex.vertex (i.succAbove m) := fun i m =>
      stdSimplex.map_vertex _ _
    simp only [ContinuousMap.comp_apply, hv] at key
    apply Int.cast_injective (α := ℝ)
    rw [LinearMap.comp_apply, d_simplexChain, map_sum, Fin.sum_univ_three, LinearMap.zero_apply]
    simp only [map_zsmul, zsmul_eq_mul]
    push_cast
    rw [key, key, key, show (0 : Fin 3).succAbove 0 = 1 by decide,
      show (0 : Fin 3).succAbove 1 = 2 by decide, show (1 : Fin 3).succAbove 0 = 0 by decide,
      show (1 : Fin 3).succAbove 1 = 2 by decide, show (2 : Fin 3).succAbove 0 = 0 by decide,
      show (2 : Fin 3).succAbove 1 = 1 by decide]
    simp
  · let ι := ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom
        (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)))).f 1).hom
    suffices h : (Int.castAddHom ℝ).toIntLinearMap ∘ₗ P ∘ₗ ι = Λ ∘ₗ
        ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)).d 1 0).hom ∘ₗ ι from
      LinearMap.congr_fun h ζ
    refine simplexChain_linearMap_ext fun τ => ?_
    simp only [LinearMap.comp_apply, AddMonoidHom.coe_toIntLinearMap, Int.coe_castAddHom, ι,
      map_simplexChain, d_simplexChain_one, map_sub]
    rw [hPlift _ (θ.comp τ) fun s => hθ _]
    exact congrArg₂ (· - ·) (hΛ (τ _)).symm (hΛ (τ _)).symm

/-- **The character of an integral cochain that vanishes on boundaries**: the class of a cycle is
sent to the power of `a` of the value of the cochain on the cycle. -/
theorem exists_monoidHom_homology_of_cochain {A : Type*} [CommGroup A] (a : A)
    (P : (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)).X 1 →ₗ[ℤ] ℤ)
    (hP : ∀ w, P (((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)).d 2 1).hom w) = 0) :
    ∃ φ : Multiplicative (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)) →* A,
      ∀ z, φ (Multiplicative.ofAdd (((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)).homologyπ 1).hom z)) =
          a ^ P (((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)).iCycles 1).hom z) := by
  let K := ((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)
  let s := Function.surjInv (Torsion.homologyπ_surjective K 1)
  have hwell : ∀ z, P ((K.iCycles 1).hom (s ((K.homologyπ 1).hom z))) =
      P ((K.iCycles 1).hom z) := by
    intro z
    obtain ⟨w, hw⟩ := (Torsion.homologyπ_eq_zero_iff K 1
      (s ((K.homologyπ 1).hom z) - z)).1 (by
      rw [map_sub, Function.surjInv_eq (Torsion.homologyπ_surjective K 1), sub_self])
    rw [← sub_eq_zero, ← map_sub, ← map_sub, ← hw]
    exact hP w
  refine ⟨{ toFun := fun h => a ^ P ((K.iCycles 1).hom (s h.toAdd))
            map_one' := ?_
            map_mul' := fun g h => ?_ }, fun z => congrArg (a ^ ·) (hwell z)⟩
  · show a ^ P ((K.iCycles 1).hom (s 0)) = 1
    rw [← map_zero (K.homologyπ 1).hom, hwell, map_zero, map_zero, zpow_zero]
  · show a ^ P ((K.iCycles 1).hom (s (Multiplicative.toAdd g + Multiplicative.toAdd h))) = _ * _
    have h1 := hwell (s (Multiplicative.toAdd g) + s (Multiplicative.toAdd h))
    rw [map_add, Function.surjInv_eq (Torsion.homologyπ_surjective K 1),
      Function.surjInv_eq (Torsion.homologyπ_surjective K 1), map_add, map_add] at h1
    exact (congrArg (a ^ ·) h1).trans (zpow_add a _ _)

end AlgebraicTopology
