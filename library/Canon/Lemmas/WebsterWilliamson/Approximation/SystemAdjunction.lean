import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.SystemMaps
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.Adjunction

/-!
# Adjoint functors on projective systems

Let a left adjoint commute with equivalences, such as the inverse image of sheaves with that under
the Frobenius automorphism. Then so does the right adjoint, and the two functors are adjoint on the
projective systems of objects with an isomorphism with their image under the equivalence.

## Main definitions

* `WebsterWilliamson.Weil.adjointConj`: the right adjoint commutes with the equivalences.
* `WebsterWilliamson.Weil.mapSystemAdjunction`: the adjunction of projective systems.
-/

open CategoryTheory Functor FurtherNotions.WebsterWilliamson StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson.Weil

variable {C D : Type*} [Category* C] [Category* D] {P : C ⥤ C} {Q : D ⥤ D} [P.IsEquivalence]
  [Q.IsEquivalence] {G : C ⥤ D} {H : D ⥤ C} (adj : G ⊣ H) (α : G ⋙ Q ≅ P ⋙ G)

/-- The right adjoint of a functor that commutes with equivalences commutes with them. -/
def adjointConj : H ⋙ P ≅ Q ⋙ H :=
  asIso (mateEquiv adj adj (.mk _ _ _ _ α.inv)).natTrans

/-- An adjunction of functors that commute with equivalences gives an adjunction of projective
systems. -/
def mapSystemAdjunction : mapSystem G α ⊣ mapSystem H (adjointConj adj α) where
  unit := mapSystemUnit adj.unit fun X ↦ unitSquare_hom_app α adj adj X
  counit :=
    { app V := ObjectProperty.homMk ⟨whiskerLeft V.obj.a adj.counit, NatTrans.ext (funext fun n ↦ by
        let Z := V.obj.a.obj n
        have h₁ : G.map ((adjointConj adj α).hom.app Z) ≫ adj.counit.app (Q.obj Z) =
            α.inv.app (H.obj Z) ≫ Q.map (adj.counit.app Z) :=
          mateEquiv_counit adj adj (.mk _ _ _ _ α.inv) Z
        have h₂ : G.map (H.map (V.obj.str.app n)) ≫ adj.counit.app Z =
            adj.counit.app (Q.obj Z) ≫ V.obj.str.app n := adj.counit.naturality (V.obj.str.app n)
        change Q.map (adj.counit.app Z) ≫ V.obj.str.app n = (α.hom.app (H.obj Z) ≫
          G.map ((adjointConj adj α).hom.app Z ≫ H.map (V.obj.str.app n))) ≫ adj.counit.app Z
        rw [G.map_comp, Category.assoc, Category.assoc, h₂, reassoc_of% h₁,
          Iso.hom_inv_id_app_assoc])⟩
      naturality V W f := ObjectProperty.hom_ext _ (Endofunctor.Algebra.Hom.ext (NatTrans.ext
        (funext fun n ↦ adj.counit.naturality (f.hom.f.app n)))) }
  left_triangle_components V := ObjectProperty.hom_ext _ (Endofunctor.Algebra.Hom.ext (NatTrans.ext
    (funext fun n ↦ adj.left_triangle_components (V.obj.a.obj n))))
  right_triangle_components V := ObjectProperty.hom_ext _ (Endofunctor.Algebra.Hom.ext (NatTrans.ext
    (funext fun n ↦ adj.right_triangle_components (V.obj.a.obj n))))

end WebsterWilliamson.Weil
