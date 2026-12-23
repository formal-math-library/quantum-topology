import Canon.CobordismLurie.AnyUniverse.Proofs.Reflect.Gamma
import Canon.Lemmas.HigherCat.Proofs.TwoMorphismMaps
import Canon.Lemmas.Supplements.CobordismAction.Proofs.LiftInvariance
import Canon.Lemmas.Supplements.CobordismAction.Proofs.LiftedDiagrams
import Canon.Lemmas.Supplements.CobordismAction.Proofs.LiftedEndomorphisms
import Canon.Lemmas.Supplements.CobordismAction.Proofs.LiftedNerve
import Canon.Lemmas.Supplements.CobordismAction.Proofs.SmallFamilies

/-!
# Small spaces of objects come from small targets

Let `π` be a map of symmetric monoidal (∞,3)-categories with duals in a larger universe, and let a
small space be equivalent to a union of components of the objects of its source.  If the
2-endomorphisms over the identities are equivalent to a small family, the space and this family come
from a map of small symmetric monoidal (∞,3)-categories with duals.

## Main results

* `Supplements.twoEndomorphismFamilies.isWeakEquivalence_postcomp`: equivalent maps have
  equivalent 2-endomorphisms.
* `Supplements.exists_small_objects`
-/

open CategoryTheory Simplicial Opposite HigherCat CobordismLurie CobordismLurie.AnyUniverse

universe u

noncomputable section

namespace Supplements

section Square

variable {E D E' D' : NUpleSimplicialSpace.{u} 3} {p : E ⟶ D} {p' : E' ⟶ D'} (e : E ⟶ E')
  (d : D ⟶ D') (h : p ≫ d = e ≫ p')

/-- Equivalent maps have equivalent 2-endomorphisms. -/
theorem twoEndomorphismFamilies.isWeakEquivalence_postcomp (hE : ∀ k, SSet.KanComplex (E.obj k))
    (hD : ∀ k, SSet.KanComplex (D.obj k)) (hE' : ∀ k, SSet.KanComplex (E'.obj k))
    (hD' : ∀ k, SSet.KanComplex (D'.obj k)) (he : ∀ k, IsWeakEquivalence (e.app k))
    (hd : ∀ k, IsWeakEquivalence (d.app k)) (x : E.core.Elements)
    (k : (Fin 3 → SimplexCategory)ᵒᵖ) : IsWeakEquivalence (((postcomp e d h).app x).app k) :=
  isWeakEquivalence_liftSpace_postcomp hE hD hE' hD' he hd h _ _ (postcomp_familyCells e (x, k))

/-- An equivalence from the 2-endomorphisms of objects of `E'` gives one for objects of `E` with the
same 2-endomorphisms. -/
theorem exists_familyEquivalence_of_square {X : SSet.{u}} {J : Type} [SmallCategory J]
    (l : J ⥤ X.Elements) (s : X ⟶ E.core) (hs : ∀ j k, IsWeakEquivalence
      (((twoEndomorphismFamilies.postcomp e d h).app ((CategoryOfElements.map s).obj
        (l.obj j))).app k)) {M : J ⥤ NUpleSimplicialSpace.{u} 3}
    (hM : ∃ b : l ⋙ CategoryOfElements.map (s ≫ e.app (op (zeroIndex 3))) ⋙
      twoEndomorphismFamilies p' ⟶ M, ∀ j k, IsWeakEquivalence ((b.app j).app k)) :
    ∃ b : l ⋙ CategoryOfElements.map s ⋙ twoEndomorphismFamilies p ⟶ M,
      ∀ j k, IsWeakEquivalence ((b.app j).app k) := by
  obtain ⟨b, hb⟩ := hM
  exact ⟨Functor.whiskerLeft (l ⋙ CategoryOfElements.map s)
    (twoEndomorphismFamilies.postcomp e d h) ≫ b, fun j k ↦ (hs j k).comp (hb j k)⟩

end Square

/-- A map that is an equivalence onto path components in a larger universe is one. -/
theorem isWeakEquivalence_toMetComponents_of_lift {X Y : SSet.{0}} {f : X ⟶ Y}
    (h : IsWeakEquivalence (toMetComponents (liftSSet.map.{u} f))) :
    IsWeakEquivalence (toMetComponents f) := by
  have e : liftSSet.map.{u} (toMetComponents f) ≫ liftSSet.map.{u} (componentsSubcomplex Y _).ι =
      liftSSet.map.{u} f :=
    ((SSet.uliftFunctor.{u, 0}).map_comp _ _).symm.trans
      (congrArg (SSet.uliftFunctor.{u, 0}).map (toMetComponents_ι f))
  rw [← e] at h
  refine isWeakEquivalence_of_uliftFunctor_map.{u} ((isWeakEquivalence_toMetComponents_comp_mono_iff
    (fun c ↦ ?_) (IsComponentwiseMono.uliftFunctor_map
      (isComponentwiseMono_componentsSubcomplex _))).1 h)
  obtain ⟨⟨y⟩, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨c, hc⟩ := surjective_mapπ₀_toMetComponents f (SSet.π₀.mk y)
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
  rw [SSet.mapπ₀_mk] at hc
  refine ⟨SSet.π₀.mk (ULift.up x), (SSet.mapπ₀_mk _ _).trans ?_⟩
  let L : SSet.{u} := liftSSet (componentsSubcomplex Y (Set.range (SSet.mapπ₀ f)))
  exact congrArg (SSet.π₀.lift (fun y ↦ SSet.π₀.mk (X := L) (ULift.up y)) fun _ _ e ↦
    SSet.π₀.sound (SSet.Edge.mk (X := L) (ULift.up e.edge) (congrArg ULift.up e.src_eq)
      (congrArg ULift.up e.tgt_eq))) hc

/-- Lifting to a larger universe commutes with uncurrying. -/
def uncurryLift {J : Type} [SmallCategory J] (T : J ⥤ NUpleSimplicialSpace.{0} 3) :
    Functor.uncurry.obj T ⋙ SSet.uliftFunctor.{u, 0} ≅ Functor.uncurry.obj (T ⋙ liftUple.{u}) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ rfl

/-- The main case of `exists_small_objects`: the map is given as one diagram. -/
theorem exists_small_objects_of_diagram {P : MapIndex 3 ⥤ SSet.{u}}
    (hE : IsSymmetricMonoidalComplete ((mapEnd 0).obj P))
    (hD : IsSymmetricMonoidalComplete ((mapEnd 1).obj P)) (hdE : HasDuals ((mapEnd 0).obj P))
    (hdD : HasDuals ((mapEnd 1).obj P)) {X : SSet.{0}}
    (s : liftSSet.{u} X ⟶ (((mapEnd 0).obj P).obj (1 : ℕ)).core)
    (hs : IsWeakEquivalence (toMetComponents s))
    (T : X.Elements ⥤ NUpleSimplicialSpace.{0} 3) {M : X.Elements ⥤ NUpleSimplicialSpace.{u} 3}
    (a : T ⋙ liftUple ⟶ M) (ha : ∀ x k, IsWeakEquivalence ((a.app x).app k))
    (hM : ∃ b : liftElements X ⋙ CategoryOfElements.map s ⋙ twoEndomorphismFamilies
      ((mapArrow P).app (1 : ℕ)) ⟶ M, ∀ x k, IsWeakEquivalence ((b.app x).app k)) :
    ∃ (Z W : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3) (ρ : Z ⟶ W)
      (g : liftGamma.{u} Z ⟶ (mapEnd 0).obj P) (v : X ⟶ (Z.obj (1 : ℕ)).core),
      IsSymmetricMonoidalComplete Z ∧ IsSymmetricMonoidalComplete W ∧ HasDuals Z ∧ HasDuals W ∧
      liftSSet.map.{u} v ≫ coreMap g = s ∧ IsWeakEquivalence (toMetComponents v) ∧
      AreEquivalent (Functor.uncurry.obj T) (Functor.uncurry.obj
        (CategoryOfElements.map v ⋙ twoEndomorphismFamilies (ρ.app (1 : ℕ)))) := by
  have hP : ∀ d, SSet.KanComplex (P.obj d) := by
    rintro ⟨i, m, k⟩
    match i with
    | 0 => exact (hE.2 m).2.1 k.unop
    | 1 => exact (hD.2 m).2.1 k.unop
  -- the 2-endomorphisms are small up to equivalence
  have hT : ∀ (x : (liftSSet.{u} X).Elements) k, ∃ (L : SSet.{u}) (f : L ⟶ ((CategoryOfElements.map
      s ⋙ twoEndomorphismFamilies ((mapArrow P).app (1 : ℕ))).obj x).obj k),
        (∀ m, Small.{0} (L.obj m)) ∧ IsWeakEquivalence f := by
    obtain ⟨b, hb⟩ := hM
    obtain ⟨c, hc⟩ := exists_isWeakEquivalence_component_of_cospan
      (F := Functor.uncurry.obj (T ⋙ liftUple.{u})) (G := Functor.uncurry.obj (liftElements X ⋙
        CategoryOfElements.map s ⋙ twoEndomorphismFamilies ((mapArrow P).app (1 : ℕ))))
      (fun d ↦ kanComplex_liftSpace _ (fun k ↦ hP (0, ((1 : ℕ), k)))
        (fun k ↦ hP (1, ((1 : ℕ), k))) _) (Functor.uncurry.map a) (Functor.uncurry.map b)
      (fun d ↦ ha d.1 d.2) (fun d ↦ hb d.1 d.2)
    exact fun x k ↦ ⟨_, coherentNat.component c (⟨x.1, x.2.down⟩, k),
      fun m ↦ inferInstanceAs (Small.{0} (ULift _)), hc _⟩
  -- a small subdiagram
  obtain ⟨Y, s, hYs, hY, rfl, hw, hpost⟩ := exists_small_subDiagram hP (X := liftSSet.{u} X)
    (fun m ↦ inferInstanceAs (Small.{0} (ULift _))) s hs hT
  replace hM := exists_familyEquivalence_of_square _ _ _ (liftElements X) s
    (fun x k ↦ hpost ((liftElements X).obj x) k) hM
  have hcE : IsSymmetricMonoidalComplete ((mapEnd 0).obj Y.diagram) :=
    (hY.slice 0).isSymmetricMonoidalComplete_curry hE
  have hcD : IsSymmetricMonoidalComplete ((mapEnd 1).obj Y.diagram) :=
    (hY.slice 1).isSymmetricMonoidalComplete_curry hD
  -- it is the lift of a small map
  obtain ⟨Z, ⟨iZ⟩, hZ, hdZ⟩ := exists_target_iso_liftGamma ((mapEnd 0).obj Y.diagram)
    (fun m k l ↦ hYs ((0, (m, k)), l)) hcE
  obtain ⟨W, ⟨iW⟩, hW, hdW⟩ := exists_target_iso_liftGamma ((mapEnd 1).obj Y.diagram)
    (fun m k l ↦ hYs ((1, (m, k)), l)) hcD
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Z ⟶ W, (Functor.whiskerRight ρ liftUple : liftGamma.{u} Z ⟶ liftGamma W) ≫
      iW.hom = iZ.hom ≫ mapArrow Y.diagram := by
    obtain ⟨ρ, hρ⟩ := (liftGammaFullyFaithful.{u} (n := 3)).map_surjective
      (iZ.hom ≫ mapArrow Y.diagram ≫ iW.inv)
    exact ⟨ρ, (Iso.eq_comp_inv iW).1 (hρ.trans (Category.assoc _ _ _).symm)⟩
  obtain ⟨v, rfl⟩ : ∃ v : X ⟶ (Z.obj (1 : ℕ)).core, liftSSet.map.{u} v ≫ coreMap iZ.hom = s := by
    obtain ⟨v, hv⟩ := uliftFunctorFullyFaithful.{u}.map_surjective (s ≫ coreMap iZ.inv)
    refine ⟨v, (congrArg (· ≫ coreMap iZ.hom) hv).trans ((Category.assoc _ _ _).trans
      (Eq.trans (congrArg (s ≫ ·) ?_) (Category.comp_id s)))⟩
    exact congr_app (congr_app iZ.inv_hom_id (1 : ℕ)) (op (zeroIndex 3))
  have hK {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 3} (h : IsSymmetricMonoidalComplete C) (k) :
      SSet.KanComplex ((C.obj (1 : ℕ)).obj k) := (h.2 _).2.1 k.unop
  have hlZ : IsSymmetricMonoidalComplete (liftGamma.{u} Z) :=
    isSymmetricMonoidalComplete_liftGamma_iff.2 hZ
  obtain ⟨b, hb⟩ := exists_familyEquivalence_of_square _ _ (congr_app hρ (1 : ℕ)) (liftElements X)
    (liftSSet.map.{u} v) (fun x k ↦ twoEndomorphismFamilies.isWeakEquivalence_postcomp _ _ _
      (hK hlZ) (hK (isSymmetricMonoidalComplete_liftGamma_iff.2 hW)) (hK hcE) (hK hcD)
      (fun k ↦ isWeakEquivalence_of_isIso ((iZ.app (1 : ℕ)).app k).hom)
      (fun k ↦ isWeakEquivalence_of_isIso ((iW.app (1 : ℕ)).app k).hom) _ k) hM
  refine ⟨Z, W, ρ, iZ.hom ≫ (mapEnd 0).map Y.incl, v, hZ, hW, hdZ ((hY.slice 0).hasDuals_curry hdE),
    hdW ((hY.slice 1).hasDuals_curry hdD), (Category.assoc _ _ _).symm,
    isWeakEquivalence_toMetComponents_of_lift ?_, ?_⟩
  · have := hK hlZ (op (zeroIndex 3))
    have := hK hcE (op (zeroIndex 3))
    exact (DetectsPaths.of_iso ((iZ.app (1 : ℕ)).app
      (op (zeroIndex 3)))).isWeakEquivalence_toMetComponents hw
  · let G := CategoryOfElements.map v ⋙ twoEndomorphismFamilies (ρ.app (1 : ℕ))
    let i : G ⋙ liftUple.{u} ≅ liftElements X ⋙ CategoryOfElements.map (liftSSet.map.{u} v) ⋙
        twoEndomorphismFamilies (liftUple.{u}.map (ρ.app (1 : ℕ))) :=
      Functor.isoWhiskerLeft (CategoryOfElements.map v) (twoEndomorphismFamiliesUliftIso _)
    refine AreEquivalent.of_lift (fun d ↦ kanComplex_liftSpace _ (fun k ↦ (hZ.2 _).2.1 k.unop)
      (fun k ↦ (hW.2 _).2.1 k.unop) _) ((uncurryLift T).hom ≫ Functor.uncurry.map a)
      ((uncurryLift G).hom ≫ Functor.uncurry.map (i.hom ≫ b)) (fun d ↦ ?_) fun d ↦ ?_
    · exact (isWeakEquivalence_id _).comp (ha d.1 d.2)
    · exact (isWeakEquivalence_id _).comp ((isWeakEquivalence_of_isIso
        ((i.app d.1).app d.2).hom).comp (hb d.1 d.2))

/-- **A small space of objects comes from small targets.** Let `π` be a map of symmetric monoidal
(∞,3)-categories with duals in a larger universe, and `s` an equivalence from a small space onto a
union of components of the objects of its source. If the 2-endomorphisms over the identities of the
objects in `s` are equivalent to the lift of a small family `T`, then `s` factors through a space of
objects, with 2-endomorphisms `T`, of a map of small symmetric monoidal (∞,3)-categories with
duals. -/
theorem exists_small_objects {E D : SegalGamma ⥤ NUpleSimplicialSpace.{u} 3}
    (hE : IsSymmetricMonoidalComplete E) (hD : IsSymmetricMonoidalComplete D) (hdE : HasDuals E)
    (hdD : HasDuals D) (π : E ⟶ D) {X : SSet.{0}} (s : liftSSet.{u} X ⟶ (E.obj (1 : ℕ)).core)
    (hs : IsComponentEquivalence s) (T : X.Elements ⥤ NUpleSimplicialSpace.{0} 3)
    {M : X.Elements ⥤ NUpleSimplicialSpace.{u} 3} (a : T ⋙ liftUple ⟶ M)
    (ha : ∀ x k, IsWeakEquivalence ((a.app x).app k))
    (b : liftElements X ⋙ CategoryOfElements.map s ⋙ twoEndomorphismFamilies (π.app (1 : ℕ)) ⟶ M)
    (hb : ∀ x k, IsWeakEquivalence ((b.app x).app k)) :
    ∃ (Z W : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3) (ρ : Z ⟶ W) (g : liftGamma.{u} Z ⟶ E)
      (v : X ⟶ (Z.obj (1 : ℕ)).core),
      IsSymmetricMonoidalComplete Z ∧ IsSymmetricMonoidalComplete W ∧ HasDuals Z ∧ HasDuals W ∧
      liftSSet.map.{u} v ≫ coreMap g = s ∧ IsComponentEquivalence v ∧
      AreEquivalent (Functor.uncurry.obj T) (Functor.uncurry.obj
        (CategoryOfElements.map v ⋙ twoEndomorphismFamilies (ρ.app (1 : ℕ)))) := by
  let eE := mapDiagram.sourceIso π
  let eD := mapDiagram.targetIso π
  have hE' := isSymmetricMonoidalComplete_of_iso eE.symm hE
  have hD' := isSymmetricMonoidalComplete_of_iso eD.symm hD
  obtain ⟨s, rfl⟩ : ∃ s' : liftSSet.{u} X ⟶ (((mapEnd 0).obj (mapDiagram π)).obj (1 : ℕ)).core,
      s' ≫ coreMap eE.hom = s := by
    refine ⟨s ≫ coreMap eE.inv, (Category.assoc _ _ _).trans (Eq.trans (congrArg (s ≫ ·) ?_)
      (Category.comp_id s))⟩
    exact congr_app (congr_app eE.inv_hom_id (1 : ℕ)) (op (zeroIndex 3))
  have hK {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 3} (h : IsSymmetricMonoidalComplete C) (k) :
      SSet.KanComplex ((C.obj (1 : ℕ)).obj k) := (h.2 _).2.1 k.unop
  have := hK hE (op (zeroIndex 3))
  have := hK hE' (op (zeroIndex 3))
  obtain ⟨Z, W, ρ, g, v, hZ, hW, hdZ, hdW, rfl, hv, h⟩ := exists_small_objects_of_diagram hE' hD'
    (hasDuals_of_iso eE.symm hdE) (hasDuals_of_iso eD.symm hdD) s
    ((DetectsPaths.of_iso ((eE.app (1 : ℕ)).app
      (op (zeroIndex 3)))).isWeakEquivalence_toMetComponents
        (isComponentEquivalence_iff_toMetComponents.1 hs)) T a ha
    (exists_familyEquivalence_of_square _ _ (congr_app (mapArrow_mapDiagram π) (1 : ℕ))
      (liftElements X) s (fun x k ↦ twoEndomorphismFamilies.isWeakEquivalence_postcomp _ _ _
        (hK hE') (hK hD') (hK hE) (hK hD)
        (fun k ↦ isWeakEquivalence_of_isIso ((eE.app (1 : ℕ)).app k).hom)
        (fun k ↦ isWeakEquivalence_of_isIso ((eD.app (1 : ℕ)).app k).hom) _ k) ⟨b, hb⟩)
  exact ⟨Z, W, ρ, g ≫ eE.hom, v, hZ, hW, hdZ, hdW, (Category.assoc _ _ _).symm,
    isComponentEquivalence_iff_toMetComponents.2 hv, h⟩

end Supplements

end
