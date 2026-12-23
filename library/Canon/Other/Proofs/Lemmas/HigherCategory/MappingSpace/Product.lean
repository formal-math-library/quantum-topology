import Canon.Other.Proofs.Lemmas.HigherCategory.Diagram.Product
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Postcomp
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.Product

/-!
# Mapping spaces into products

Mapping spaces into a product are products of mapping spaces, so composition with a finite product
of maps is a weak equivalence when composition with each is. A map of injectively fibrant diagrams
along which composition out of both is a weak equivalence is a levelwise weak equivalence.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits

universe u

namespace Canon.mapSpace

variable {J : Type} [SmallCategory J]

/-- The components of a family of maps into a product. -/
noncomputable abbrev toPi {ι : Type} (W : J ⥤ SSet.{u}) (F : ι → J ⥤ SSet.{u}) :
    mapSpace W (∏ᶜ F) ⟶ ∏ᶜ fun β ↦ mapSpace W (F β) :=
  Pi.lift fun β ↦ postcomp W (Pi.π F β)

/-- A map into a product of diagrams is the family of its components. -/
theorem isIso_toPi {ι : Type} (W : J ⥤ SSet.{u}) (F : ι → J ⥤ SSet.{u}) : IsIso (toPi W F) := by
  let Q := fun β ↦ mapSpace W (F β)
  let inv' : ∏ᶜ Q ⟶ mapSpace W (∏ᶜ F) :=
    { app := fun l ↦ ↾fun x ↦ Pi.lift fun β ↦ (Pi.π Q β).app l x
      naturality := fun l l' f ↦ ConcreteCategory.hom_ext _ _ fun x ↦ Pi.hom_ext _ _ fun β ↦
        (Pi.lift_π _ _).trans ((NatTrans.naturality_apply (Pi.π Q β) f x).trans
          ((congrArg (Functor.whiskerLeft W
            ((tensoringRight SSet.{u}).map (SSet.stdSimplex.map f.unop)) ≫ ·)
            (Pi.lift_π (fun β ↦ (Pi.π Q β).app l x) β).symm).trans (Category.assoc _ _ _).symm)) }
  refine ⟨inv', SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun φ ↦
    Pi.hom_ext _ _ fun β ↦ ?_, Pi.hom_ext _ _ fun β ↦ ?_⟩
  · refine (Pi.lift_π (fun β ↦ (Pi.π Q β).app l ((toPi W F).app l φ)) β).trans ?_
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (Pi.lift_π (fun β ↦ postcomp W (Pi.π F β)) β) l) φ
  · rw [Category.assoc, Pi.lift_π, Category.id_comp]
    exact SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun x ↦
      Pi.lift_π (fun β ↦ (Pi.π Q β).app l x) β

/-- Composition with a finite product of maps is a weak equivalence when composition with each
is. -/
theorem isWeakEquivalence_postcomp_piMap {ι : Type} [Finite ι] (W : J ⥤ SSet.{u})
    {F G : ι → J ⥤ SSet.{u}} (η : ∀ β, F β ⟶ G β)
    (h : ∀ β, IsWeakEquivalence (postcomp W (η β))) :
    IsWeakEquivalence (postcomp W (Limits.Pi.map η)) := by
  have := isIso_toPi W F
  have := isIso_toPi W G
  refine (IsWeakEquivalence.comp_iff_left (IsWeakEquivalence.of_isIso (toPi W G))).1 ?_
  have e : postcomp W (Limits.Pi.map η) ≫ toPi W G =
      toPi W F ≫ Limits.Pi.map fun β ↦ postcomp W (η β) :=
    Pi.hom_ext _ _ fun β ↦ by
      rw [Category.assoc, Category.assoc, Pi.lift_π, Limits.Pi.map_π, Pi.lift_π_assoc,
        ← postcomp_comp, Limits.Pi.map_π, postcomp_comp]
  rw [e]
  exact (IsWeakEquivalence.of_isIso _).comp (isWeakEquivalence_piMap _ h)

/-- A map of injectively fibrant diagrams with weakly invertible composition on maps out of its
source and out of its target is a levelwise weak equivalence. -/
theorem isLevelwiseWeakEquivalence_of_postcomp {X Y : J ⥤ SSet.{u}} (f : X ⟶ Y)
    (hX : IsInjectivelyFibrant X) (hY : IsInjectivelyFibrant Y)
    (hfX : IsWeakEquivalence (postcomp X f)) (hfY : IsWeakEquivalence (postcomp Y f)) :
    IsLevelwiseWeakEquivalence f := by
  have := kanComplex (X := X) hX
  have := kanComplex (X := X) hY
  have := kanComplex (X := Y) hX
  have := kanComplex (X := Y) hY
  have hp : ∀ {W : J ⥤ SSet.{u}} (u : W ⟶ X),
      (postcomp W f).app _ (ofHom u) = ofHom (u ≫ f) := fun u ↦
    NatTrans.ext (funext fun j ↦ Category.assoc _ _ _)
  obtain ⟨c, hc⟩ := hfY.bijective_mapπ₀.2 (SSet.π₀.mk (ofHom (𝟙 Y)))
  obtain ⟨φ, rfl⟩ := c.mk_surjective
  obtain ⟨g, rfl⟩ := ofHom_surjective φ
  rw [SSet.mapπ₀_mk, hp] at hc
  have hfg : SSet.π₀.mk (ofHom (f ≫ g)) = SSet.π₀.mk (ofHom (𝟙 X)) := by
    refine hfX.bijective_mapπ₀.1 ?_
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, hp, hp, Category.id_comp, Category.assoc]
    have := congrArg (SSet.mapπ₀ (precomp f Y)) hc
    rwa [SSet.mapπ₀_mk, SSet.mapπ₀_mk, precomp_ofHom, precomp_ofHom, Category.comp_id] at this
  exact fun j ↦ IsWeakEquivalence.of_isHomotopic (g := g.app j)
    (isHomotopic_app_of_π₀_eq hX hfg j) (isHomotopic_app_of_π₀_eq hY hc j)

end Canon.mapSpace
