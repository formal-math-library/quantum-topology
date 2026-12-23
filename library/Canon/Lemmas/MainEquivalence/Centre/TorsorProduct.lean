import Canon.Lemmas.SatakeTheory.Tori.Orbit.Modification.HeckeProduct
import Canon.MainEquivalence.TorsorTwist

/-!
# Products of bundles with a torsor on the curve

A torsor of a group `F` on `X` gives, by fibre products, a map from the stack of `G`-bundles on `X`
to that of bundles of `G × F`.  The projection to `G` gives the bundle back.

## Main definitions

* `SatakeTheory.MainEquivalence.bunProd`: the map to bundles of `G × F`.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_hom_bunProd_fst`: the projection to `G`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  AlgebraicGeometry.SchemeTorsor ClassicalLanglands LanglandsTheory.BunPicard SatakeTheory.Tori

namespace SatakeTheory.MainEquivalence

variable {k : CommRingCat.{u}} {X F G : Over (Spec k)} [GrpObj F] [GrpObj G]
  (ξ : SchemeTorsor F X)

/-- The products of bundles with a torsor on `X`, on points. -/
def prodFunctor : BunPoint X G ⥤ BunPoint X (G ⊗ F) where
  obj A := ⟨A.algebra, A.torsor.prod (ξ.pullback (fst X _))⟩
  map m := ⟨m.map, prodMapOver m.torsor (pullbackFstMap ξ _)⟩
  map_id A := BunPoint.Hom.ext rfl (congrArg MapOver.hom (by
    have h : X ◁ (algSpec k).map (𝟙 A.algebra).op = 𝟙 _ := by simp
    exact (congrArg (fun n => prodMapOver (.idMap A.torsor h) n) (pullbackFstMap_id ξ h)).trans
      (prodMapOver_idMap h)))
  map_comp m n := BunPoint.Hom.ext rfl (congrArg MapOver.hom (by
    have w : X ◁ (algSpec k).map n.map.op ≫ X ◁ (algSpec k).map m.map.op =
      X ◁ (algSpec k).map (m.map ≫ n.map).op := by simp
    exact (congrArg (fun t => prodMapOver (n.torsor.compOver m.torsor w) t)
      (pullbackFstMap_comp ξ w)).trans (prodMapOver_compOver _ _ _ _ w)))

/-- **The product of bundles** with a torsor on `X`. -/
def bunProd : (bunStack X G).toBasedCategory ⥤ᵇ (bunStack X (G ⊗ F)).toBasedCategory where
  toFunctor := prodFunctor ξ
  w := rfl

variable [IsAffineHom G.hom] [Flat G.hom] [LocallyOfFinitePresentation G.hom]

/-- **The projection to `G`** gives the bundle back. -/
theorem nonempty_hom_bunProd_fst : Nonempty (BasedFunctor.id (bunStack X G).toBasedCategory ⟶
    (bunProd ξ).comp (bunStackMap X (fst G F))) := by
  have hid : ∀ A : BunPoint X G, X ◁ (algSpec k).map (𝟙 A.algebra).op = 𝟙 _ := fun A => by simp
  choose θ hθ using fun A : BunPoint X G => exists_mapOver_of_equivariant (fst G F) (hid A)
    (A.torsor.prodFst (ξ.pullback (fst X _))) rfl (A.torsor.act_prodFst (ξ.pullback (fst X _)))
  have hnat : ∀ {A C : BunPoint X G} (m : A ⟶ C), m ≫ (⟨𝟙 C.algebra, θ C⟩ : C ⟶
      (inducedFunctor X (fst G F)).obj ((prodFunctor ξ).obj C)) =
        (⟨𝟙 A.algebra, θ A⟩ : A ⟶ (inducedFunctor X (fst G F)).obj ((prodFunctor ξ).obj A)) ≫
          (inducedFunctor X (fst G F)).map ((prodFunctor ξ).map m) := fun {A C} m => by
    have h : (θ C).compOver m.torsor (f' := X ◁ (algSpec k).map m.map.op)
          (by rw [hid, Category.id_comp]) =
        (inducedMapOver (fst G F) (prodMapOver m.torsor (pullbackFstMap ξ _))).compOver (θ A)
          (by rw [hid, Category.comp_id]) := by
      refine compOver_eq_of_induced (fst G F) _ _ ?_
      rw [reassoc_of% hθ C, toInducedAlong_inducedMapOver_assoc, hθ A]
      exact (prodMapOver_hom_fst _ _).symm
    exact BunPoint.Hom.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
      (congrArg MapOver.hom h)
  exact ⟨{ app := fun A => ⟨𝟙 A.algebra, θ A⟩
           naturality := fun A C m => hnat m
           isHomLift' := fun A => isHomLift_id_of_map_eq (bunStack X G) _ rfl rfl rfl }⟩

end SatakeTheory.MainEquivalence

end
