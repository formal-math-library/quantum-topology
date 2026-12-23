import Canon.Other.Proofs.Lemmas.Knot.TorusLoops
import Canon.Other.Proofs.Lemmas.Manifold.Torus.SelfMap
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

/-!
# Classes on the torus and homotopic maps

The fundamental group of the torus on its straight loops, and the isomorphism of fundamental
groups between the images of two homotopic maps.
-/

noncomputable section

open Topology CategoryTheory

namespace Canon

/-- Homotopic maps induce homomorphisms that agree after an isomorphism of the target groups. -/
theorem exists_mulEquiv_of_homotopic {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {F G : C(X, Y)} (h : F.Homotopic G) {x : X} {y z : Y} (hF : F x = y) (hG : G x = z) :
    ∃ p : Path y z, ∀ g, FundamentalGroup.fundamentalGroupMulEquivOfPath p
      (FundamentalGroup.mapOfEq F hF g) = FundamentalGroup.mapOfEq G hG g := by
  obtain ⟨H⟩ := h
  subst hF hG
  refine ⟨H.evalAt x, fun g => ?_⟩
  rw [show FundamentalGroup.mapOfEq F rfl g = FundamentalGroup.map F x g from
      (FundamentalGroup.mapOfEq_apply _ _ _).trans (Path.Homotopic.Quotient.cast_rfl_rfl _),
    show FundamentalGroup.mapOfEq G rfl g = FundamentalGroup.map G x g from
      (FundamentalGroup.mapOfEq_apply _ _ _).trans (Path.Homotopic.Quotient.cast_rfl_rfl _)]
  induction g using Quotient.inductionOn with | _ q
  have h : (show FundamentalGroupoid.mk (F x) ⟶ FundamentalGroupoid.mk (F x) from
      ⟦q.map (map_continuous F)⟧) ≫ ⟦H.evalAt x⟧ =
        ⟦H.evalAt x⟧ ≫ (show FundamentalGroupoid.mk (G x) ⟶ FundamentalGroupoid.mk (G x) from
          ⟦q.map (map_continuous G)⟧) :=
    Quotient.sound (Path.Homotopic.map_trans_evalAt H q)
  exact (Iso.inv_comp_eq ((Groupoid.isoEquivHom (FundamentalGroupoid.mk (F x))
    (FundamentalGroupoid.mk (G x))).symm ⟦H.evalAt x⟧)).2 h

/-- The class of the loop `z ↦ (z ^ q, z ^ p)` on the torus. -/
def torusBaseClass (p q : ℤ) : FundamentalGroup Torus 1 :=
  FundamentalGroup.mapOfEq (torusCurve p q) (by simp [torusCurve, Prod.ext_iff])
    (FundamentalGroup.fromPath ⟦circlePath⟧)

theorem torusBaseClass_mul (a b a' b' : ℤ) :
    torusBaseClass a b * torusBaseClass a' b' = torusBaseClass (a + a') (b + b') := by
  have h := torusLoop_mul (ContinuousMap.id Torus) 1 a b a' b' fun a b => by
    simp [torusCurve, Prod.ext_iff]
  have e : ∀ a b : ℤ, (ContinuousMap.id Torus).comp
      ((ContinuousMap.mk ((1 : Torus) * ·) (continuous_const_mul 1)).comp (torusCurve a b)) =
        torusCurve a b := fun a b => ContinuousMap.ext fun z => one_mul _
  simp only [e] at h
  exact h

theorem torusBaseClass_zero : torusBaseClass 0 0 = 1 :=
  mul_left_cancel (a := torusBaseClass 0 0) (by simpa using torusBaseClass_mul 0 0 0 0)

theorem torusBaseClass_neg (a b : ℤ) : torusBaseClass (-a) (-b) = (torusBaseClass a b)⁻¹ :=
  eq_inv_of_mul_eq_one_left
    ((torusBaseClass_mul ..).trans (by rw [neg_add_cancel, neg_add_cancel, torusBaseClass_zero]))

/-- A power of a straight loop of the torus is the straight loop of the multiples. -/
theorem torusBaseClass_zpow (p q n : ℤ) :
    torusBaseClass p q ^ n = torusBaseClass (n * p) (n * q) := by
  induction n with
  | zero => simp [torusBaseClass_zero]
  | succ n ih => rw [zpow_add_one, ih, torusBaseClass_mul]; congr 1 <;> ring
  | pred n ih => rw [zpow_sub_one, ih, ← torusBaseClass_neg, torusBaseClass_mul]; congr 1 <;> ring

theorem mapOfEq_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : C(Y, Z)) (g : C(X, Y)) {x : X} {y : Y} {z : Z} (hg : g x = y)
    (hf : f y = z) (h : (f.comp g) x = z) (a : FundamentalGroup X x) :
    FundamentalGroup.mapOfEq f hf (FundamentalGroup.mapOfEq g hg a) =
      FundamentalGroup.mapOfEq (f.comp g) h a := by
  subst hg hf
  simp only [FundamentalGroup.mapOfEq_apply]
  induction a using Quotient.inductionOn with | _ q
  rfl

theorem mapOfEq_congr {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X, Y)} (e : f = g) {x : X} {y : Y} (hf : f x = y) (hg : g x = y)
    (a : FundamentalGroup X x) :
    FundamentalGroup.mapOfEq f hf a = FundamentalGroup.mapOfEq g hg a := by
  subst e; rfl

theorem torusMatrixMap_one (a b c d : ℤ) : torusMatrixMap a b c d 1 = 1 := by
  simp [torusMatrixMap, torusCharacter, Prod.ext_iff]

/-- A matrix map takes straight loops to straight loops. -/
theorem mapOfEq_torusMatrixMap (a b c d p q : ℤ) :
    FundamentalGroup.mapOfEq (torusMatrixMap a b c d) (torusMatrixMap_one a b c d)
        (torusBaseClass p q) = torusBaseClass (c * q + d * p) (a * q + b * p) := by
  refine (mapOfEq_comp _ _ _ _ (by simp [torusCurve, torusMatrixMap, torusCharacter,
    Prod.ext_iff]) _).trans (mapOfEq_congr (ContinuousMap.ext fun z => ?_) _ _ _)
  simp [torusCurve, torusMatrixMap, torusCharacter, ← zpow_mul, ← zpow_add, mul_comm p,
    mul_comm q]

theorem mapOfEq_torusBaseClass {Y : Type*} [TopologicalSpace Y] (F : C(Torus, Y))
    (γ : C(Circle, Y)) (p q : ℤ) (h : ∀ z, F (torusCurve p q z) = γ z) (hy : F 1 = γ 1) :
    FundamentalGroup.mapOfEq F hy (torusBaseClass p q) = curveClass γ :=
  ((mapOfEq_comp _ _ _ _ (h 1) _).trans (mapOfEq_congr (ContinuousMap.ext h) _ rfl _)).trans
    ((FundamentalGroup.mapOfEq_apply _ _ _).trans (Path.Homotopic.Quotient.cast_rfl_rfl _))

end Canon
