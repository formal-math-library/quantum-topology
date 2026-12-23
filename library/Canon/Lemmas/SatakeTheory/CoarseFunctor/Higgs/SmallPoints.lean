import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.MovingPoint
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.Velocity

/-!
# Flows for a time of square zero

A derivation has a flow for a time `e` of square zero, and a tangent vector `v` of a group gives the
point `1 + e v`.  The flow of a point of the group differs from the point by the velocity.

## Main definitions

* `SatakeTheory.CoarseFunctor.flowFor`: the flow of a derivation for a time of square zero.
* `SatakeTheory.CoarseFunctor.smallPoint`: the point `1 + e v`.

## Main results

* `SatakeTheory.CoarseFunctor.flowFor_mul`: a moving frame and a constant one.
* `SatakeTheory.CoarseFunctor.DiscCover.toThick_comp_loop`: loops on a disc that moves.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open HopfAlgebra LanglandsStatement

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- The velocity is linear in the derivation. -/
theorem velocity_smul {R : Type*} [CommRing R] [Algebra k R] (a : R) (D : Derivation k R R)
    (g : Points k H R) : velocity (a • D) g = a • velocity D g := by
  have h₁ : (scaleAlgHom k a).comp (flowAlgHom D) = flowAlgHom (a • D) :=
    AlgHom.ext fun x ↦ TrivSqZeroExt.ext (by simp [scaleAlgHom]) (by simp [scaleAlgHom])
  have h₂ : (scaleAlgHom k a).comp (inlAlgHom k R) = inlAlgHom k R :=
    AlgHom.ext fun x ↦ TrivSqZeroExt.ext (by simp [scaleAlgHom]) (by simp [scaleAlgHom])
  exact tangentPoint_injective (by rw [tangentPoint_smul, tangentPoint_velocity,
    tangentPoint_velocity, map_mul, map_inv, pointsMap_pointsMap, pointsMap_pointsMap, h₁, h₂])

variable {A B R : CommAlgCat.{u} k} (c : A ⟶ B) {e : B} (he : e * e = 0) (D : Derivation k A A)

/-- The flow of a derivation for the time `e` of square zero. -/
def flowFor : A ⟶ B := CommAlgCat.ofHom (flowAlgHom D) ≫ dualLift c e he

theorem flowFor_apply (x : A) : (flowFor c he D).hom x = c.hom x + c.hom (D x) * e :=
  (dualLift_apply c e he (flowAlgHom D x)).trans (by rw [fst_flowAlgHom, snd_flowAlgHom])

/-- The point `1 + e v` of a group. -/
def smallPoint (v : tangentSpace k H A) : Points k H B :=
  pointsMap k H (dualLift c e he).hom (tangentPoint v)

theorem toAlgHom_smallPoint (v : tangentSpace k H A) (x : H) : (smallPoint c he v).toAlgHom x =
    algebraMap k B (Coalgebra.counit x) + c.hom (v.1 x) * e := by
  rw [smallPoint, Points.toAlgHom_pointsMap, toAlgHom_tangentPoint]
  refine (dualLift_apply _ _ he (tangentAlgHom v x)).trans ?_
  rw [fst_tangentAlgHom, snd_tangentAlgHom]
  exact congrArg (· + _) (c.hom.commutes _)

/-- The point is `1` where `e` vanishes. -/
theorem pointsMap_smallPoint {A' : CommAlgCat.{u} k} {q : B ⟶ A'} (hq : q.hom e = 0)
    (v : tangentSpace k H A) : pointsMap k H q.hom (smallPoint c he v) = 1 :=
  Points.toAlgHom_injective (AlgHom.ext fun x ↦
    (congrArg q.hom (toAlgHom_smallPoint c he v x)).trans (by
      rw [map_add, map_mul, hq, mul_zero, add_zero, Points.toAlgHom_one_apply]
      exact q.hom.commutes _))

/-- **A moving frame differs from a constant one** by a small point. -/
theorem flowFor_mul (g : Points k H A) (v : tangentSpace k H A) :
    pointsMap k H (flowFor c he D).hom g * smallPoint (flowFor c he D) he
        (tangentAdjoint g⁻¹ (v - velocity D g)) =
      smallPoint c he v * pointsMap k H c.hom g := by
  have h (w : tangentSpace k H A) : smallPoint (flowFor c he D) he w = smallPoint c he w := by
    refine Points.toAlgHom_injective (AlgHom.ext fun x ↦ ?_)
    rw [toAlgHom_smallPoint, toAlgHom_smallPoint, flowFor_apply, add_mul, mul_assoc, he, mul_zero,
      add_zero]
  have h₁ : pointsMap k H (flowFor c he D).hom g = pointsMap k H (dualLift c e he).hom
      (tangentPoint (velocity D g) * pointsMap k H (inlAlgHom k A) g) := by
    rw [tangentPoint_velocity, inv_mul_cancel_right, pointsMap_pointsMap]
    rfl
  have h₂ : pointsMap k H c.hom g = pointsMap k H (dualLift c e he).hom
      (pointsMap k H (inlAlgHom k A) g) := by
    rw [pointsMap_pointsMap]
    exact congrArg (fun f : A ⟶ B ↦ pointsMap k H f.hom g) (dualι_dualLift c e he).symm
  have h₃ : tangentPoint v = tangentPoint (velocity D g) * tangentPoint (v - velocity D g) :=
    (congrArg tangentPoint (add_sub_cancel (velocity D g) v).symm).trans (tangentPoint_add _ _)
  have h₄ : tangentPoint (velocity D g) * pointsMap k H (inlAlgHom k A) g *
      tangentPoint (tangentAdjoint g⁻¹ (v - velocity D g)) =
        tangentPoint v * pointsMap k H (inlAlgHom k A) g := by
    rw [h₃, tangentPoint_tangentAdjoint, map_inv, inv_inv]
    simp only [mul_assoc, mul_inv_cancel_left]
  rw [h, h₁, h₂]
  exact (map_mul _ _ _).symm.trans ((congrArg _ h₄).trans (map_mul _ _ _))

/-- The loop `1 + ε v` in terms of functions. -/
theorem tangentLoop_eq_groupPoint (r : R ⟶ A) {q : dual R ⟶ B} (hq : q.hom DualNumber.eps = e)
    (hr : r ≫ c = dualι R ≫ q) {T : Over (Spec (CommRingCat.of k))} {w : T ⟶ testScheme B}
    {u : T ⟶ testScheme A} (hu : u = w ≫ testHom c) {t : T ⟶ testScheme (dual R)}
    (ht : t = w ≫ testHom q) (h : u ≫ testHom r = t ≫ testHom (dualι R)) (v : tangentSpace k H A) :
    tangentLoop r u t h v = w ≫ groupPoint (smallPoint c he v) := by
  have h₁ : dualMap r ≫ dualLift c e he = q := by
    refine dual_hom_ext ?_ ?_
    · rw [dualι_dualMap_assoc, dualι_dualLift, hr]
    · exact ((congrArg (dualLift c e he).hom (dualMap_eps r)).trans
        (dualLift_eps c e he)).trans hq.symm
  have h₂ : dualPoint r u t h = w ≫ testHom (dualLift c e he) := by
    refine dualPoint_hom_ext r ?_ ?_
    · rw [dualPoint_dualι, hu, Category.assoc, ← Functor.map_comp, ← op_comp, dualι_dualLift]
    · rw [dualPoint_dualMap, ht, Category.assoc, ← Functor.map_comp, ← op_comp, h₁]
  rw [tangentLoop, h₂, Category.assoc]
  exact congrArg (w ≫ ·) (testHom_groupPoint _ _)

/-- The loop `1 + ε v` on a disc that moves. -/
theorem DiscCover.toThick_comp_loop {X : Over (Spec (CommRingCat.of k))}
    {C : DiscCover (X ⊗ testScheme R)} {C' : DiscCover (X ⊗ testScheme (dual R))}
    (φ : Hom (X ◁ testHom (dualι R)) C' C) (r : R ⟶ A) {u : C.punctured ⟶ testScheme A}
    (hu : u ≫ testHom r = C.puncι ≫ snd X (testScheme R)) {q : dual R ⟶ B}
    (hq : q.hom DualNumber.eps = e) (hr : r ≫ c = dualι R ≫ q) {w : C'.punctured ⟶ testScheme B}
    (hφ : φ.punctured ≫ u = w ≫ testHom c)
    (hw : w ≫ testHom q = C'.puncι ≫ snd X (testScheme (dual R))) (v : tangentSpace k H A) :
    φ.toThick.punctured ≫ loop r u hu v = w ≫ groupPoint (smallPoint c he v) := by
  refine (comp_tangentLoop _ _ _ _ _ v rfl rfl).trans
    (tangentLoop_eq_groupPoint c he r hq hr ?_ ?_ _ v)
  · rw [← hφ, ← Category.assoc, Hom.lift_punctured_fst]
  · rw [hw, Hom.punctured_comp_puncι_assoc, whiskerLeft_snd, testHom]
    simp

/-- Flows are compatible with maps of algebras. -/
theorem comp_flowFor {A₁ B₁ : CommAlgCat.{u} k} {c₁ : A₁ ⟶ B₁} {e₁ : B₁} {he₁ : e₁ * e₁ = 0}
    {D₁ : Derivation k A₁ A₁} {i : A ⟶ A₁} {j : B ⟶ B₁} (h : i ≫ c₁ = c ≫ j) (h' : j.hom e = e₁)
    (hD : ∀ x, D₁ (i.hom x) = i.hom (D x)) : i ≫ flowFor c₁ he₁ D₁ = flowFor c he D ≫ j := by
  have hi (x : A) : c₁.hom (i.hom x) = j.hom (c.hom x) := congrArg (fun f ↦ f.hom x) h
  refine CommAlgCat.hom_ext (AlgHom.ext fun x ↦ (flowFor_apply c₁ he₁ D₁ (i.hom x)).trans
    (Eq.trans ?_ (congrArg j.hom (flowFor_apply c he D x)).symm))
  rw [hD, hi, hi, ← h', map_add, map_mul]

/-- The flow ends at the identity where the time vanishes. -/
theorem flowFor_comp_eq {q : B ⟶ A} (hc : c ≫ q = 𝟙 A) (hq : q.hom e = 0) :
    flowFor c he D ≫ q = 𝟙 A := by
  have h (x : A) : q.hom (c.hom x) = x := congrArg (fun f ↦ f.hom x) hc
  refine CommAlgCat.hom_ext (AlgHom.ext fun x ↦ (congrArg q.hom (flowFor_apply c he D x)).trans ?_)
  rw [map_add, map_mul, hq, mul_zero, add_zero, h]
  rfl

end SatakeTheory.CoarseFunctor
