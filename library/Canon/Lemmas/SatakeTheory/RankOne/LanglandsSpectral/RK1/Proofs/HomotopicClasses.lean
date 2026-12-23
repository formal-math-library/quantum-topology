import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.BaseChange.Proofs.LocallyProduct
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Rigidity.Proofs.PrestackClasses

/-!
# Classes over the point and homotopic maps

Maps of prestacks with a homotopy over the base, such as the maps of de Rham prestacks of
isomorphic maps of prestacks in groupoids, pull classes over the point back alike: they factor
through the prestack of paths, whose two ends undo the constant paths.

See more: Lurie, *Higher topos theory*, A.2.2.

## Main results

* `LanglandsSpectral.RK1.pointClassPullback_comp`: composites;
* `LanglandsSpectral.RK1.pointClassPullback_eq_of_homotopy`: homotopic maps;
* `LanglandsSpectral.RK1.pointClassPullback_eq_of_iso`: isomorphic maps of prestacks in groupoids.
-/

universe u

open CategoryTheory CategoryTheory.Limits SSet Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory InfinityCat InfinityFoundations DerivedGeometry DerivedGeometry.Prestack
  SatakeTheory.RankOne.DerivedGeometry.Prestack

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.RK1

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] {W V Z : Prestack k}
  {L : hoFunctor.obj (QCoh (Prestack.point k) : SSet.{u + 1})}

/-- The pullback of a class over the point. -/
abbrev pointClassPullback (f : W ⟶ V) (e : unitSheaf V ⟶ (hoPullback (toPoint V)).obj L) :
    unitSheaf W ⟶ (hoPullback (toPoint W)).obj L :=
  pullClass (toPoint_ext (f ≫ toPoint V) (toPoint W)) e

/-- Equal functors have equal values on morphisms, up to the identifications of the values. -/
theorem map_congr_eqToHom {C D : Type*} [Category* C] [Category* D] {F G : C ⥤ D} (h : F = G)
    {X Y : C} (f : X ⟶ Y) {A B : D} (a : A = F.obj X) (b : F.obj Y = B) :
    eqToHom a ≫ F.map f ≫ eqToHom b =
      eqToHom (a.trans (congrArg (·.obj X) h)) ≫ G.map f ≫
        eqToHom ((congrArg (·.obj Y) h).symm.trans b) := by
  subst h; rfl

/-- **Pullback of classes along a composite.** -/
theorem pointClassPullback_comp (f : W ⟶ V) (g : V ⟶ Z)
    (e : unitSheaf Z ⟶ (hoPullback (toPoint Z)).obj L) :
    pointClassPullback f (pointClassPullback g e) = pointClassPullback (f ≫ g) e := by
  simp only [pointClassPullback, pullClass, Functor.map_comp, eqToHom_map, Category.assoc,
    eqToHom_trans, eqToHom_trans_assoc]
  exact (map_congr_eqToHom (hoPullback_comp f g).symm e _ _).trans rfl

/-- Pullback along an identity keeps classes. -/
theorem pointClassPullback_id (e : unitSheaf V ⟶ (hoPullback (toPoint V)).obj L) :
    pointClassPullback (𝟙 V) e = e := by
  have h : hoPullback (𝟙 V) = 𝟭 _ :=
    (congrArg (fun F => (hoFunctor.map F).toFunctor) (underlyingPullback_id V)).trans
      (congrArg Cat.Hom.toFunctor (hoFunctor.map_id _))
  refine (map_congr_eqToHom h e _ _).trans ?_
  simp

/-- Pullback along an equivalence is injective on classes. -/
theorem pointClassPullback_injective (f : W ⟶ V)
    (hf : InfinityCat.IsEquivalence (underlyingPullback f)) :
    Function.Injective (pointClassPullback (L := L) f) := by
  intro a b h
  have : (hoPullback f).IsEquivalence := isEquivalence_hoFunctor_map hf
  exact (hoPullback f).map_injective ((cancel_mono _).1 ((cancel_epi _).1 h))

/-- **Homotopic maps pull classes back alike.** -/
theorem pointClassPullback_eq_of_homotopy {f g : W ⟶ V} (h : W.points ⊗ Δ[1] ⟶ V.points)
    (h₀ : SSet.ι₀ ≫ h = Hom.points f) (h₁ : SSet.ι₁ ≫ h = Hom.points g)
    (hh : h ≫ V.proj = fst _ _ ≫ W.proj) (e : unitSheaf V ⟶ (hoPullback (toPoint V)).obj L) :
    pointClassPullback f e = pointClassPullback g e := by
  have := quasicategory_dgAlgebra k
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily (k := k)
  let γ : W.points ⟶ SSet.VerticalPath V.obj.hom := SSet.VerticalPath.curry _ h hh
  obtain ⟨φ, hφ₁, hφ₂, -⟩ := fibreProduct.exists_liftLeft (𝟙 V) (𝟙 V)
    (Hom.points f) (Hom.points g) γ
    ((Hom.points_proj f).trans (Hom.points_proj g).symm)
    ((SSet.VerticalPath.comp_source _ _).trans
      ((congrArg (SSet.ι₀ ≫ ·) (SSet.VerticalPath.whiskerRight_curry_ev _ _ _)).trans
        (h₀.trans (Category.comp_id _).symm)))
    ((SSet.VerticalPath.comp_target _ _).trans
      ((congrArg (SSet.ι₁ ≫ ·) (SSet.VerticalPath.whiskerRight_curry_ev _ _ _)).trans
        (h₁.trans (Category.comp_id _).symm)))
  have hw : φ ≫ (Prestack.fibreProduct (𝟙 V) (𝟙 V)).proj = W.proj := by
    rw [show (Prestack.fibreProduct (𝟙 V) (𝟙 V)).proj = (fibreProduct.fst (𝟙 V) (𝟙 V)).hom.left ≫
      V.proj
      from (Over.w (fibreProduct.fst (𝟙 V) (𝟙 V)).hom).symm, ← Category.assoc, hφ₁]
    exact Hom.points_proj f
  let p : W ⟶ Prestack.fibreProduct (𝟙 V) (𝟙 V) := ObjectProperty.homMk (Over.homMk φ hw)
  have hf : p ≫ pathReplacement.proj (𝟙 V) = f :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext hφ₁)
  have hg : p ≫ fibreProduct.snd (𝟙 V) (𝟙 V) = g :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext hφ₂)
  have hends : pointClassPullback (pathReplacement.proj (𝟙 V)) e =
      pointClassPullback (fibreProduct.snd (𝟙 V) (𝟙 V)) e := by
    refine pointClassPullback_injective (pathReplacement.incl (𝟙 V))
      (pathReplacement.isEquivalence_underlyingPullback_incl (𝟙 V)) ?_
    rw [pointClassPullback_comp, pointClassPullback_comp, pathReplacement.incl_proj,
      pathReplacement.incl_snd]
  rw [← hf, ← hg, ← pointClassPullback_comp, ← pointClassPullback_comp, hends]

/-- **Isomorphic maps of prestacks in groupoids pull classes back alike.** -/
theorem pointClassPullback_eq_of_iso {X Y : ClassicalPrestack k}
    {F G : X.toBasedCategory ⥤ᵇ Y.toBasedCategory} (α : F ⟶ G)
    (e : unitSheaf Y.deRham ⟶ (hoPullback (toPoint Y.deRham)).obj L) :
    pointClassPullback (ClassicalPrestack.deRhamMap F) e =
      pointClassPullback (ClassicalPrestack.deRhamMap G) e :=
  pointClassPullback_eq_of_homotopy (ClassicalPrestack.deRhamHomotopy α)
    (ClassicalPrestack.ι₀_deRhamHomotopy α) (ClassicalPrestack.ι₁_deRhamHomotopy α)
    (ClassicalPrestack.deRhamHomotopy_proj α) e

end SatakeTheory.RankOne.LanglandsSpectral.RK1

end
