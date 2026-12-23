import Canon.Lemmas.CategoryTheory.FiberedCategory.SegalActionFamily
import Canon.Lemmas.InfinityCat.ArrowLifting
import Canon.Lemmas.InfinityCat.BarExistence.ElementsMap
import Canon.Lemmas.InfinityCat.Descent.TransportUniversal
import Canon.Lemmas.InfinityCat.FamilyTriangles
import Canon.Lemmas.InfinityCat.RelativeAdjoint.LinearOfMates
import Canon.Lemmas.Supplements.PresentableMorita.Duals.ModulePoints
import Canon.Lemmas.Quasicategory.ChainColimit

/-!
# Actions on families of modules

The objects of an algebra act on the objects of a family of modules.  They keep the parameter of the
family and the coCartesian arrows along it.

## Main results

* `Supplements.IsPointRestriction.parameter_obj`
* `Supplements.IsPointRestriction.isParameterArrow_map`
-/

universe v v₁ u u₁

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat InfinityCat.HomotopyAction CategoryTheory.SegalAction
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace InfinityCat

/-- A family of coCartesian arrows keeps coCartesian edges. -/
theorem IsCoCartesianArrows.isCoCartesianEdge_app {X S K : SSet.{u}} [Quasicategory S] {q : X ⟶ S}
    (hq : InnerFibration q) {h : K ⊗ Δ[1] ⟶ X} (hc : IsCoCartesianArrows q h) (e : K _⦋1⦌)
    (he : IsCoCartesianEdge q ((ι₀ ≫ h).app _ e)) : IsCoCartesianEdge q ((ι₁ ≫ h).app _ e) := by
  let l : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X :=
    lift (snd _ _ ≫ SSet.yonedaEquiv.symm e) (fst _ _) ≫ h
  have h₁ (i : Fin 2) : SSet.yonedaEquiv
      (lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 Δ[1]) ≫ l) =
        (lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ h).app _ e := by
    have : lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 Δ[1]) ≫ l =
        SSet.yonedaEquiv.symm e ≫ lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ h := by
      rw [← Category.assoc, ← Category.assoc, comp_lift, comp_lift, lift_snd_assoc, lift_fst,
        Category.id_comp, Category.comp_id, comp_const]
    rw [this, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  have h₂ (i : Fin 2) : IsCoCartesianEdge q (SSet.yonedaEquiv
      (lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ l)) := by
    have : lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ l =
        lift (SSet.const ((SSet.yonedaEquiv.symm e).app _ (stdSimplex.obj₀Equiv.symm i)))
          (𝟙 Δ[1]) ≫ h := by
      rw [← Category.assoc, comp_lift, lift_snd_assoc, lift_fst, const_comp]
    rw [this]
    exact hc _
  exact h₁ 1 ▸ isCoCartesianEdge_square hq l ((h₁ 0).symm ▸ he) (h₂ 0) (h₂ 1)

/-- An arrow is determined by its edge in the nerve. -/
theorem eq_of_mk₁_eq {D : Type u} [Category.{v} D] {a b : D} {f g : a ⟶ b}
    (h : ComposableArrows.mk₁ f = ComposableArrows.mk₁ g) : f = g :=
  (Arrow.mk_inj _ _).1 (ComposableArrows.arrowEquiv.symm.injective h)

/-- The edge of the image of an arrow. -/
theorem mk₁_comp {C : Type u₁} [Category.{v₁} C] {D : Type u} [Category.{v} D] {a b : C}
    (f : a ⟶ b) (G : C ⥤ D) : ComposableArrows.mk₁ f ⋙ G = ComposableArrows.mk₁ (G.map f) :=
  ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

end InfinityCat

namespace Supplements

/-- The base of a family of modules, as a category. -/
abbrev FamilyBase : Type 1 := (DeltaN.{1} 1)ᵒᵖ × ULift.{1} (Fin 2)

/-- The base of a family of modules is the nerve of a category. -/
def familyBaseIso : NDelta.{1} 1 ⊗ Δ[1] ≅ nerve FamilyBase :=
  whiskerLeftIso _ (stdSimplex.isoNerve.{1} 1) ≪≫
    { hom := { app := fun _ => ↾fun x => Functor.prod' x.1 x.2, naturality := fun _ _ _ => rfl }
      inv :=
        { app := fun _ => ↾fun x =>
            (x ⋙ CategoryTheory.Prod.fst _ _, x ⋙ CategoryTheory.Prod.snd _ _)
          naturality := fun _ _ _ => rfl }
      hom_inv_id := rfl
      inv_hom_id := rfl }

variable {S : PrLModel} {F : PresheafFunctor S.proj S.toPrL}
  {N₀ : NDelta.over.{1} (fun _ : Fin 1 => ⦋1⦌) ⟶ CatInftyTimes.{0}}
  {Φ : NDelta.over.{1} DeltaN.two ⊗ Δ[1] ⟶ S.V}

/-- The objects of the modules, over a category. -/
abbrev modulePointsBase (Φ : NDelta.over.{1} DeltaN.two ⊗ Δ[1] ⟶ S.V) :
    modulePoints Φ ⟶ nerve FamilyBase :=
  modulePointsProj Φ ≫ familyBaseIso.hom

/-- The parameter of an object of the modules. -/
abbrev parameterFunctor (Φ : NDelta.over.{1} DeltaN.two ⊗ Δ[1] ⟶ S.V) :
    ((truncation 2).obj (modulePoints Φ)).HomotopyCategory ⥤ ULift.{1} (Fin 2) :=
  indexFunctor (modulePointsProj Φ ≫ snd _ _ ≫ (stdSimplex.isoNerve.{1} 1).hom)

/-- The objects of the modules form a coCartesian fibration. -/
theorem isCoCartesianFibration_modulePointsProj : IsCoCartesianFibration (modulePointsProj Φ) :=
  (isCoCartesianFibration_catElementsProj S.categories).of_isPullback
    (IsPullback.of_hasPullback _ _)

/-- The category is another name for the base. -/
theorem isPullback_modulePointsBase :
    IsPullback (𝟙 _) (modulePointsBase Φ) (modulePointsProj Φ) familyBaseIso.inv :=
  IsPullback.of_horiz_isIso ⟨by
    rw [Category.id_comp, Category.assoc, Iso.hom_inv_id, Category.comp_id]⟩

/-- They form a coCartesian fibration over the category too. -/
theorem isCoCartesianFibration_modulePointsBase : IsCoCartesianFibration (modulePointsBase Φ) :=
  isCoCartesianFibration_modulePointsProj.of_isPullback isPullback_modulePointsBase

/-- The coCartesian edges over the base and over the category agree. -/
theorem isCoCartesianEdge_modulePointsBase_iff (e : (modulePoints Φ) _⦋1⦌) :
    IsCoCartesianEdge (modulePointsBase Φ) e ↔ IsCoCartesianEdge (modulePointsProj Φ) e :=
  (Straightening.isCoCartesianEdge_app_iff_of_isPullback isCoCartesianFibration_modulePointsProj
    isPullback_modulePointsBase e).symm

/-- The objects of the modules form an infinity-category. -/
instance : Quasicategory (modulePoints Φ) :=
  have := (isCoCartesianFibration_modulePointsBase (Φ := Φ)).1
  quasicategory_of_innerFibration (modulePointsBase Φ)

namespace IsPointRestriction

variable {r : modulePoints Φ ⟶ algebraPoints F N₀} {ρ : modulePoints Φ ⊗ Δ[1] ⟶ S.total}
  (hR : IsPointRestriction F N₀ Φ r ρ)
include hR

/-- The restriction to the algebra keeps coCartesian edges. -/
theorem isCoCartesianEdge_app {e : (modulePoints Φ) _⦋1⦌}
    (he : IsCoCartesianEdge (modulePointsProj Φ) e) :
    IsCoCartesianEdge (algebraPointsProj F N₀) (r.app _ e) := by
  have hw := isCoCartesianFibration_catElementsProj S.categories
  have := S.isSymmetricMonoidal.isCoCartesianFibration.1
  have : Quasicategory NFin.{1} := inferInstanceAs (Quasicategory (nerve FinPtd.{1}))
  have : Quasicategory S.V := quasicategory_of_innerFibration S.proj
  refine .of_isPullback (IsPullback.of_hasPullback S.totalProj (algebraValues F N₀)) ?_
  have h := IsCoCartesianArrows.isCoCartesianEdge_app hw.1 hR.isCoCartesianEdge e (by
    rw [hR.ι₀_comp]
    exact (Straightening.isCoCartesianEdge_app_iff_of_isPullback hw
      (IsPullback.of_hasPullback _ _) e).2 he)
  rw [hR.ι₁_comp] at h
  exact h

/-- The functor to the base of the family, by its components. -/
theorem indexFunctor_modulePointsBase : indexFunctor (modulePointsBase Φ) =
    (toBaseHo r ⋙ baseFunctor (algebraPointsProj F N₀)).prod' (parameterFunctor Φ) := by
  rw [toBaseHo_comp_baseFunctor, hR.comp_proj]
  refine HomotopyCategory.functor_ext (fun _ => rfl) fun x y e => ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  refine (indexFunctor_map (modulePointsBase Φ) (Edge.ofTruncated e)).trans
    (CategoryTheory.Prod.hom_ext ?_ ?_)
  · refine Eq.trans ?_ (indexFunctor_map (D := (DeltaN.{1} 1)ᵒᵖ) (modulePointsProj Φ ≫ fst _ _)
      (Edge.ofTruncated e)).symm
    exact eq_of_mk₁_eq ((mk₁_comp _ (CategoryTheory.Prod.fst _ _)).symm.trans
      ((congrArg (fun t : ComposableArrows FamilyBase 1 => t ⋙ CategoryTheory.Prod.fst _ _)
        (mk₁_arrowBelow (modulePointsBase Φ) (Edge.ofTruncated e))).trans (mk₁_arrowBelow
          (D := (DeltaN.{1} 1)ᵒᵖ) (modulePointsProj Φ ≫ fst _ _) (Edge.ofTruncated e)).symm))
  · exact Subsingleton.elim _ _

end IsPointRestriction

/-- An edge is coCartesian if and only if its class is. -/
theorem isCocart_homMk_iff {D : Type u} [Category.{v} D] {X : SSet.{max u v}} [Quasicategory X]
    {p : X ⟶ nerve D} (hp : IsCoCartesianFibration p) {a b : X _⦋0⦌} (e : Edge a b) :
    (indexFunctor p).IsCocart (HomotopyCategory.homMk e.toTruncated) ↔
      IsCoCartesianEdge p e.edge := by
  refine ⟨fun h => ?_, fun h => .of_isStronglyCocartesian
    (h.isStronglyCocartesian_homMk (arrowBelow p e) (mk₁_arrowBelow p e).symm)⟩
  have : (indexFunctor p).IsStronglyCocartesian _ (HomotopyCategory.homMk e.toTruncated) := h
  exact SegalFibration.isCoCartesianEdge_of_isStronglyCocartesian hp e
    ((indexFunctor p).map (HomotopyCategory.homMk e.toTruncated))

/-- The arrows of the objects acted on that are coCartesian along the parameter of the family. -/
def IsParameterArrow {r : modulePoints Φ ⟶ algebraPoints F N₀}
    {c d : ((truncation 2).obj
      (tensoredUnderlying (algebraPointsProj F N₀) r : SSet.{1})).HomotopyCategory}
    (f : c ⟶ d) : Prop :=
  ∃ e : Edge (X := (tensoredUnderlying (algebraPointsProj F N₀) r : SSet.{1})) c.as.as d.as.as,
    (HomotopyCategory.homMk e.toTruncated : c ⟶ d) = f ∧ IsCoCartesianEdge (modulePointsProj Φ)
      ((tensoredUnderlying (algebraPointsProj F N₀) r).ι.app _ e.edge)

namespace IsPointRestriction

variable {r : modulePoints Φ ⟶ algebraPoints F N₀} {ρ : modulePoints Φ ⊗ Δ[1] ⟶ S.total}
  (hR : IsPointRestriction F N₀ Φ r ρ)
include hR

/-- Arrows to the base of the family lift. -/
theorem hasCocartesianLifts : ((toBaseHo r ⋙ baseFunctor (algebraPointsProj F N₀)).prod'
    (parameterFunctor Φ)).HasCocartesianLifts := by
  have h := isCoCartesianFibration_modulePointsBase (Φ := Φ)
  have := h.1
  exact hR.indexFunctor_modulePointsBase ▸ hasCocartesianLifts_indexFunctor _ h

/-- The restriction to the algebra keeps coCartesian arrows. -/
theorem isCocart_map {a b : ((truncation 2).obj (modulePoints Φ)).HomotopyCategory} (φ : a ⟶ b)
    (h : ((toBaseHo r ⋙ baseFunctor (algebraPointsProj F N₀)).prod'
      (parameterFunctor Φ)).IsCocart φ) :
    (baseFunctor (algebraPointsProj F N₀)).IsCocart ((toBaseHo r).map φ) := by
  have hp : IsCoCartesianFibration (algebraPointsProj F N₀) :=
    (isCoCartesianFibration_catElementsProj S.categories).of_isPullback
      (IsPullback.of_hasPullback _ _)
  have := hp.quasicategory_nDelta
  rw [← hR.indexFunctor_modulePointsBase] at h
  obtain ⟨a, rfl⟩ := HomotopyCategory.mk_surjective a
  obtain ⟨b, rfl⟩ := HomotopyCategory.mk_surjective b
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq φ
  have h' := (isCoCartesianEdge_modulePointsBase_iff _).1
    ((isCocart_homMk_iff isCoCartesianFibration_modulePointsBase e).1 h)
  exact (isCocart_homMk_iff (D := (DeltaN.{1} 1)ᵒᵖ) hp (e.map r)).2 (hR.isCoCartesianEdge_app h')

/-- The objects of the modules are fibred over the simplices. -/
theorem innerFibration_comp_algebraPointsProj : InnerFibration (r ≫ algebraPointsProj F N₀) := by
  have := ChainColimit.quasicategory_stdSimplex.{1} 1
  rw [hR.comp_proj]
  exact ⟨innerFibrations.comp_mem _ _ (isCoCartesianFibration_modulePointsProj (Φ := Φ)).1.mem
    (innerFibration_fst (NDelta.{1} 1) Δ[1]).mem⟩

/-- The arrows along the parameter are those with a coCartesian image. -/
theorem isParameterArrow_iff {c d : ((truncation 2).obj
      (tensoredUnderlying (algebraPointsProj F N₀) r : SSet.{1})).HomotopyCategory} (f : c ⟶ d) :
    IsParameterArrow f ↔ ((toBaseHo r ⋙ baseFunctor (algebraPointsProj F N₀)).prod'
      (parameterFunctor Φ)).IsCocart
        ((toBaseHo (tensoredUnderlying (algebraPointsProj F N₀) r).ι).map f) := by
  have hc := isCoCartesianFibration_modulePointsBase (Φ := Φ)
  rw [← hR.indexFunctor_modulePointsBase]
  obtain ⟨c, rfl⟩ := HomotopyCategory.mk_surjective c
  obtain ⟨d, rfl⟩ := HomotopyCategory.mk_surjective d
  have key (e : Edge (X := (tensoredUnderlying (algebraPointsProj F N₀) r : SSet.{1}))
      c d) : (indexFunctor (modulePointsBase Φ)).IsCocart
        ((toBaseHo (tensoredUnderlying (algebraPointsProj F N₀) r).ι).map
          (HomotopyCategory.homMk e.toTruncated)) ↔ IsCoCartesianEdge (modulePointsProj Φ)
            ((tensoredUnderlying (algebraPointsProj F N₀) r).ι.app _ e.edge) :=
    (isCocart_homMk_iff hc (e.map (tensoredUnderlying (algebraPointsProj F N₀) r).ι)).trans
      (isCoCartesianEdge_modulePointsBase_iff _)
  constructor
  · rintro ⟨e, rfl, he⟩
    exact (key e).2 he
  · intro h
    have := innerFibration_comp_algebraPointsProj hR
    have : Quasicategory (tensoredUnderlying (algebraPointsProj F N₀) r : SSet.{1}) :=
      quasicategory_fibre (r ≫ algebraPointsProj F N₀) _
    obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq f
    exact ⟨e, he, (key e).1 (he ▸ h)⟩

variable (hT : IsTensored (baseFunctor (algebraPointsProj F N₀)) (toBaseHo r) (ordinal 0)
    IsLastVertex)
  (W : Word (baseFunctor (algebraPointsProj F N₀)) (ordinal 0) IsLastVertex)
  {T : ((truncation 2).obj
      (tensoredUnderlying (algebraPointsProj F N₀) r : SSet.{1})).HomotopyCategory ⥤
    ((truncation 2).obj
      (tensoredUnderlying (algebraPointsProj F N₀) r : SSet.{1})).HomotopyCategory}
  (i : fibreHo (algebraPointsProj F N₀) r 0 ⋙ act hT W ≅ T ⋙ fibreHo (algebraPointsProj F N₀) r 0)

include i in
/-- **The action keeps the coCartesian arrows** along the parameter of the family. -/
theorem isParameterArrow_map {c d} {f : c ⟶ d} (hf : IsParameterArrow f) :
    IsParameterArrow (T.map f) := by
  rw [hR.isParameterArrow_iff] at hf ⊢
  have h := hT.isCocart_valueMap hR.hasCocartesianLifts W hR.isCocart_map
    ((fibreHo (algebraPointsProj F N₀) r 0).map f) hf
  have e := congrArg Functor.Fiber.fiberInclusion.map (NatIso.naturality_1 i f)
  rw [Functor.map_comp, Functor.map_comp] at e
  have h' := (Functor.IsCocart.of_isIso (Functor.Fiber.fiberInclusion.map (i.inv.app c))).comp
    (h.comp (.of_isIso (Functor.Fiber.fiberInclusion.map (i.hom.app d))))
  exact e ▸ h'

include i in
/-- **The action keeps the parameter** of the family. -/
theorem parameter_obj (c) :
    (toBaseHo ((tensoredUnderlying (algebraPointsProj F N₀) r).ι ≫ modulePointsProj Φ ≫
      snd _ _)).obj (T.obj c) =
    (toBaseHo ((tensoredUnderlying (algebraPointsProj F N₀) r).ι ≫ modulePointsProj Φ ≫
      snd _ _)).obj c := by
  obtain ⟨j⟩ := hT.nonempty_parameter_iso hR.hasCocartesianLifts W
    ((fibreHo (algebraPointsProj F N₀) r 0).obj c)
  have j' := (parameterFunctor Φ).mapIso (Functor.Fiber.fiberInclusion.mapIso (i.app c))
  have h := nerveEquiv.injective (j ≪≫ j').to_eq
  have hi := ((stdSimplex.isoNerve.{1} 1).app (op ⦋0⦌)).toEquiv.injective h
  exact (congrArg (fun x : (Δ[1] : SSet.{1}) _⦋0⦌ =>
    HomotopyCategory.mk (V := (truncation 2).obj Δ[1]) x) hi).symm

end IsPointRestriction

end Supplements

end
