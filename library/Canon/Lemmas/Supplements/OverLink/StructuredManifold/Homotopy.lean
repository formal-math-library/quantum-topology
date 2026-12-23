/-
Manifolds with homotopic maps from their tangent bundle are equivalent.
-/
import Canon.Lemmas.FurtherTheory.LinkManifold.SpacesHomotopy
import Canon.Lemmas.Supplements.OverLink.TangentLift.Comparison

/-!
# Manifolds with homotopic maps from their tangent bundle

Two manifolds with a map from their tangent bundle to `V × ℝ^n` are equivalent if they differ by a
homotopy of the maps of points.

## Main results

* `Supplements.TangentLift.Lift.joined_ofHomotopy_reverse`: homotopies are invertible.
* `Supplements.TangentLift.Lift.exists_joined`: manifolds up to homotopy and isomorphism.
-/

open CategoryTheory Topology FactorizationHomology FurtherTheory.OverLink
open scoped NNReal unitInterval

noncomputable section

namespace Supplements.TangentLift.Lift

variable {V : Type} [TopologicalSpace V] {n : ℕ}

section

variable {P : Piece n} (A : C(P.pts, GLn n)) {g g' : C(P.pts, V)}

/-- A homotopy of the maps of points. -/
def ofHomotopy (j : (⟨⟨P.pts⟩, g⟩ : LCOver V) ⟶ ⟨⟨P.pts⟩, g'⟩) (hj : LCOver.Hom.map j = .id _) :
    (⟨P, g, A⟩ : Lift n V) ⟶ ⟨P, g', A⟩ :=
  ⟨(j, ⟨1, fun _ => rfl⟩), by
    have h : bundleMap (M := (⟨P, g, A⟩ : Lift n V)) (N := ⟨P, g', A⟩) (j, ⟨1, fun _ => rfl⟩) =
        𝟙 (tangentBundle P) := Prod.ext hj (ContinuousMap.ext fun p => by
      change (A (LCOver.Hom.map j p))⁻¹ * 1 * A p = 1
      rw [hj, mul_one]
      exact inv_mul_cancel (A p))
    exact h ▸ isTangentMap_id P⟩

/-- The homotopy followed by the reversed one is joined to the identity. -/
theorem joined_ofHomotopy_reverse (j : (⟨⟨P.pts⟩, g⟩ : LCOver V) ⟶ ⟨⟨P.pts⟩, g'⟩)
    (hj : LCOver.Hom.map j = .id _) :
    Joined (ofHomotopy A j hj ≫ ofHomotopy A (LCOver.reverse j hj) rfl) (𝟙 _) :=
  Joined.symm ⟨⟨⟨fun s => ofHomotopy A (LCOver.back j s) rfl,
    Continuous.subtype_mk ((LCOver.continuous_back j).prodMk continuous_const) _⟩,
      Subtype.ext (Prod.ext (LCOver.back_zero j) rfl), Subtype.ext (Prod.ext (LCOver.back_one j hj)
        (Subtype.ext (ContinuousMap.ext fun _ => (mul_one 1).symm)))⟩⟩

end

/-- A homotopy of the maps of points of a manifold, with an isomorphism at its beginning, gives an
equivalence at its end. -/
theorem exists_joined {P : Piece n} {A : C(P.pts, GLn n)} {g g' : C(P.pts, V)} {Y : Lift n V}
    (i : (⟨P, g, A⟩ : Lift n V) ≅ Y) (j : (⟨⟨P.pts⟩, g⟩ : LCOver V) ⟶ ⟨⟨P.pts⟩, g'⟩)
    (hj : LCOver.Hom.map j = .id _) :
    ∃ (f : (⟨P, g', A⟩ : Lift n V) ⟶ Y) (f' : Y ⟶ ⟨P, g', A⟩),
      Joined (f ≫ f') (𝟙 _) ∧ Joined (f' ≫ f) (𝟙 _) := by
  refine ⟨ofHomotopy A (LCOver.reverse j hj) rfl ≫ i.hom, i.inv ≫ ofHomotopy A j hj, ?_, ?_⟩
  · have h := joined_ofHomotopy_reverse A (LCOver.reverse j hj) rfl
    rw [Category.assoc, i.hom_inv_id_assoc]
    convert h
    exact Subtype.ext (Prod.ext (LCOver.reverse_reverse j hj).symm rfl)
  · have h := (joined_ofHomotopy_reverse A j hj).map (f := fun k => i.inv ≫ k ≫ i.hom)
      ((continuous_comp _ _ _).comp (continuous_const.prodMk
        ((continuous_comp _ _ _).comp (continuous_id.prodMk continuous_const))))
    simpa using h

end Supplements.TangentLift.Lift
