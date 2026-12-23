/-
Functoriality of the cohomology ring.
-/
import Canon.AlgebraicTopology.CohomologyRing
import Canon.Lemmas.SingularCohomology.SphereFactor

/-!
# Pullback of cohomology rings

A continuous map `f : X → Y` induces a homomorphism of algebras `H^*(Y; R) → H^*(X; R)`, the
degreewise pullback of classes, because cup products are natural and the unit class pulls back to
the unit class.  The pullback is typed on the direct sums that carry
`AlgebraicTopology.singularCohomologyRing`.

## Main definitions and results

* `AlgebraicTopology.singularCohomologyRingMap`: the pullback.
* `AlgebraicTopology.singularCohomologyRingMap_bijective`: it is bijective for a homotopy
  equivalence.
* `AlgebraicTopology.commute_of_even`: a homogeneous element of even degree is central.
-/

universe u w

open DirectSum

namespace AlgebraicTopology

variable (R : Type w) [CommRing R] {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z]

/-- The pullback of cohomology rings along a continuous map. -/
noncomputable def singularCohomologyRingMap (f : C(X, Y)) :
    (⨁ n, singularCohomologyB R Y R n) →ₐ[R] ⨁ n, singularCohomologyB R X R n :=
  DirectSum.toAlgebra R (fun n => singularCohomologyB R Y R n)
    (fun n => (DirectSum.lof R ℕ (fun k => singularCohomologyB R X R k) n).comp
      (singularCohomologyB.map R R n f))
    (by rfl)
    (fun {i j} a b => by
      show DirectSum.of (fun k => singularCohomologyB R X R k) (i + j)
          (singularCohomologyB.map R R (i + j) f (cupProductB (LinearMap.mul R R) a b)) = _
      rw [singularCohomologyB.map_cupProductB]
      exact (DirectSum.of_mul_of _ _).symm)

/-- The pullback of a homogeneous element. -/
theorem singularCohomologyRingMap_of (f : C(X, Y)) (n : ℕ) (a : singularCohomologyB R Y R n) :
    singularCohomologyRingMap R f (DirectSum.of (fun k => singularCohomologyB R Y R k) n a) =
      DirectSum.of (fun k => singularCohomologyB R X R k) n
        (singularCohomologyB.map R R n f a) :=
  DirectSum.toAddMonoid_of
    (fun k => ((DirectSum.lof R ℕ (fun j => singularCohomologyB R X R j) k).comp
      (singularCohomologyB.map R R k f)).toAddMonoidHom) n a

/-- The pullback along the identity is the identity. -/
theorem singularCohomologyRingMap_id :
    singularCohomologyRingMap R (ContinuousMap.id X) = AlgHom.id R _ :=
  DirectSum.algHom_ext R _ fun n a => by
    rw [singularCohomologyRingMap_of, singularCohomologyB.map_id]
    rfl

/-- The pullback along a composite is the composite of the pullbacks. -/
theorem singularCohomologyRingMap_comp (g : C(Y, Z)) (f : C(X, Y)) :
    singularCohomologyRingMap R (g.comp f) =
      (singularCohomologyRingMap R f).comp (singularCohomologyRingMap R g) :=
  DirectSum.algHom_ext R (fun k => singularCohomologyB R Z R k) fun n a => by
    refine (singularCohomologyRingMap_of R (g.comp f) n a).trans ?_
    refine Eq.trans ?_ (congrArg (singularCohomologyRingMap R f)
      (singularCohomologyRingMap_of R g n a)).symm
    refine Eq.trans ?_ (singularCohomologyRingMap_of R f n _).symm
    rw [singularCohomologyB.map_map]

/-- Pulling back twice is pulling back along the composite. -/
theorem singularCohomologyRingMap_map (g : C(Y, Z)) (f : C(X, Y))
    (a : ⨁ n, singularCohomologyB R Z R n) :
    singularCohomologyRingMap R f (singularCohomologyRingMap R g a) =
      singularCohomologyRingMap R (g.comp f) a := by
  rw [singularCohomologyRingMap_comp]
  rfl

/-- Homotopic maps induce the same homomorphism. -/
theorem singularCohomologyRingMap_eq_of_homotopic {f g : C(X, Y)} (h : f.Homotopic g) :
    singularCohomologyRingMap R f = singularCohomologyRingMap R g :=
  DirectSum.algHom_ext R _ fun n a => by
    rw [singularCohomologyRingMap_of, singularCohomologyRingMap_of,
      singularCohomologyB.map_apply_eq_of_homotopic n h]

/-- A homotopy equivalence induces a bijection of cohomology rings. -/
theorem singularCohomologyRingMap_bijective (e : ContinuousMap.HomotopyEquiv X Y) :
    Function.Bijective (singularCohomologyRingMap R e.toFun) := by
  refine ⟨Function.LeftInverse.injective (g := singularCohomologyRingMap R e.invFun) fun a => ?_,
    Function.RightInverse.surjective (g := singularCohomologyRingMap R e.invFun) fun a => ?_⟩
  · rw [singularCohomologyRingMap_map,
      singularCohomologyRingMap_eq_of_homotopic R e.right_inv, singularCohomologyRingMap_id]
    rfl
  · rw [singularCohomologyRingMap_map,
      singularCohomologyRingMap_eq_of_homotopic R e.left_inv, singularCohomologyRingMap_id]
    rfl

/-- A homogeneous element of even degree commutes with every homogeneous element. -/
theorem of_mul_of_comm_of_even {n : ℕ} (hn : Even n) (a : singularCohomologyB R X R n) {m : ℕ}
    (c : singularCohomologyB R X R m) :
    DirectSum.of (fun k => singularCohomologyB R X R k) n a *
        DirectSum.of (fun k => singularCohomologyB R X R k) m c =
      DirectSum.of (fun k => singularCohomologyB R X R k) m c *
        DirectSum.of (fun k => singularCohomologyB R X R k) n a := by
  have hf : (LinearMap.mul R R).flip = LinearMap.mul R R := by
    refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
    simp
  have key := gradedMonoid_mk_cupProductB_comm (LinearMap.mul R R) a c
  rw [(hn.mul_right m).neg_one_pow, one_smul, hf] at key
  exact (DirectSum.of_mul_of _ _).trans
    ((DirectSum.of_eq_of_gradedMonoid_eq key).trans (DirectSum.of_mul_of _ _).symm)

/-- A homogeneous element of even degree is central in the cohomology ring. -/
theorem commute_of_even {n : ℕ} (hn : Even n) (a : singularCohomologyB R X R n)
    (b : ⨁ k, singularCohomologyB R X R k) :
    Commute (DirectSum.of (fun k => singularCohomologyB R X R k) n a) b := by
  induction b using DirectSum.induction_on with
  | zero => exact Commute.zero_right _
  | of m c => exact of_mul_of_comm_of_even R hn a c
  | add x y hx hy => exact hx.add_right hy

end AlgebraicTopology
