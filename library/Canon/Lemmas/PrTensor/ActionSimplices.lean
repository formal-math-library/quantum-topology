import Canon.FactorizationHomology.MarkedSurface

/-!
# The simplices that carry an action

Let simplices of the ∞-operad of locally presentable linear categories be made of the functors of a
right action, of any composites and of any isomorphisms with these. They carry the action exactly if
their homotopies compose to its associator and to the inverse of its unitor.

## Main results

* `PrTensor.PrOp.carriesRightAction_iff`
* `PrTensor.PrOp.isTensorBeside_triangle_iff`
-/

universe w

open CategoryTheory MonoidalCategory

noncomputable section

namespace PrTensor.PrOp

open Fam

variable {k : Type w} [CommRing k] {A M : Pr.{w, w, w+1} k} [MonoidalCategory A.carrier]
  (hA : IsCocontinuousMultilinear k (uncurry₂ (curriedTensor A.carrier)))

/-- The third edge of a triangle and its isomorphism are determined by the triangle. -/
theorem triangle_eq_iff {X Y Z : Fam.{w} k} {f : X ⟶ Y} {g : Y ⟶ Z} {h h' : X ⟶ Z}
    {a : h ⟶ f ≫ g} {b : h' ⟶ f ≫ g} :
    triangle f g a = triangle f g b ↔ ∃ e : h = h', a = eqToHom e ≫ b := by
  refine ⟨fun H => ?_, ?_⟩
  · obtain rfl : h = h' := edge_injective
      ((δ_one_triangle f g a).symm.trans ((congrArg _ H).trans (δ_one_triangle f g b)))
    exact ⟨rfl, (triangle_injective f g H).trans (Category.id_comp b).symm⟩
  · rintro ⟨rfl, rfl⟩
    rw [eqToHom_refl, Category.id_comp]

/-- **Simplices on the functors of an action** carry it exactly if their homotopies compose to the
associator and to the inverse of the unitor. -/
theorem carriesRightAction_iff [MonoidalRightAction A.carrier M.carrier]
    (hM : IsCocontinuousMultilinear k
      (uncurry₂ (MonoidalRightAction.curriedAction A.carrier M.carrier).flip))
    {g g' : triple M A A ⟶ Fam.single M} {u : Fam.single M ⟶ Fam.single M}
    (a : g ⟶ actionTensorHom A M hA ≫ actionHom A M hM)
    (b : g' ⟶ actionLeftHom A M hM ≫ actionHom A M hM)
    (c : u ⟶ actionUnitHom A M ≫ actionHom A M hM) (p : g ⟶ g') (q : 𝟙 (Fam.single M) ⟶ u) :
    CarriesRightAction A M (triangle (actionTensorHom A M hA) (actionHom A M hM) a)
        (triangle (actionLeftHom A M hM) (actionHom A M hM) b) (homotopy p)
        (triangle (actionUnitHom A M) (actionHom A M hM) c) (homotopy q) ↔
      p ≫ b = a ≫ actionAssocCell A M hA hM ∧ q ≫ c = Groupoid.inv (actionUnitCell A M hM) := by
  refine ⟨?_, fun ⟨hp, hq⟩ =>
    ⟨hA, hM, ⟨_, a, rfl, _, b, p, rfl, rfl, hp⟩, _, c, q, rfl, rfl, hq⟩⟩
  rintro ⟨_, _, ⟨h, a', ha, hT⟩, hU⟩
  obtain ⟨rfl, rfl⟩ := triangle_eq_iff.1 ha
  rw [eqToHom_refl, Category.id_comp]
  exact ⟨IsCompositeCell.unique ⟨_, b, p, rfl, rfl, rfl⟩ hT,
    IsCompositeCell.unique ⟨_, c, q, rfl, rfl, rfl⟩ hU⟩

/-- **Simplices on the tensor product beside a member** say that it is that of `A` exactly if their
homotopies are identities, so that forgetting the member commutes strictly with it. -/
theorem isTensorBeside_triangle_iff {h h' : triple M A A ⟶ Fam.single A}
    (a : h ⟶ actionTensorHom A M hA ≫ Hom.proj (pair M A) 1)
    (b : h' ⟶ Hom.tripleSndThd M A A ≫ tensorHom A hA) :
    IsTensorBeside A M (triangle (actionTensorHom A M hA) (Hom.proj (pair M A) 1) a)
        (triangle (Hom.tripleSndThd M A A) (tensorHom A hA) b) ↔
      (∃ e, a = eqToHom e) ∧ ∃ e, b = eqToHom e := by
  constructor
  · rintro ⟨_, ha, hb⟩
    obtain ⟨rfl, ha⟩ := triangle_eq_iff.1 ha
    obtain ⟨rfl, hb⟩ := triangle_eq_iff.1 hb
    exact ⟨⟨rfl, ha.trans (Category.comp_id _)⟩, rfl, hb.trans (Category.comp_id _)⟩
  · rintro ⟨⟨rfl, rfl⟩, rfl, rfl⟩
    exact ⟨hA, rfl, rfl⟩

end PrTensor.PrOp
