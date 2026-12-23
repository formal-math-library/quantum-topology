import Canon.Lemmas.HigherCat.DiagramCospan
import Canon.Lemmas.Supplements.CobordismAction.Proofs.LiftedNerve
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.Adjointable

/-!
# The parts with adjointable 2-morphisms of weakly equivalent diagrams

Weakly equivalent diagrams of 3-uple simplicial spaces have weakly equivalent parts of cells all of
whose 2-morphisms are adjointable.

## Main definition

* `Supplements.componentsDiagram M S h`: the path components `S` of a diagram of spaces.

## Main results

* `Supplements.areWeaklyEquivalent_componentsDiagram`
* `Supplements.areWeaklyEquivalent_of_adjointableCells`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat SSet
open CobordismProgram (AreWeaklyEquivalent)

noncomputable section

namespace Supplements

section Components

variable {D : Type*} [Category* D] {F M : D ⥤ SSet.{u}}

/-- Path components of a diagram of spaces that its maps keep, as a diagram. -/
def componentsDiagram (M : D ⥤ SSet.{u}) (S : ∀ x, Set (π₀ (M.obj x)))
    (h : ∀ ⦃x y⦄ (f : x ⟶ y), ∀ c ∈ S x, mapπ₀ (M.map f) c ∈ S y) : D ⥤ SSet.{u} where
  obj x := componentsSubcomplex (M.obj x) (S x)
  map f := componentsMap (M.map f) _ _ (h f)
  map_id x := (cancel_mono (componentsSubcomplex (M.obj x) _).ι).1
    (congrArg ((componentsSubcomplex (M.obj x) _).ι ≫ ·) (M.map_id x))
  map_comp {x _ z} f g := (cancel_mono (componentsSubcomplex (M.obj z) _).ι).1
    (congrArg ((componentsSubcomplex (M.obj x) _).ι ≫ ·) (M.map_comp f g))

/-- Natural equivalences onto path components are natural weak equivalences to these. -/
theorem areWeaklyEquivalent_componentsDiagram {S : ∀ x, Set (π₀ (M.obj x))}
    (h : ∀ ⦃x y⦄ (f : x ⟶ y), ∀ c ∈ S x, mapπ₀ (M.map f) c ∈ S y) (τ : F ⟶ M)
    (hτ : ∀ x, IsComponentEquivalence (τ.app x)) (hS : ∀ x, Set.range (mapπ₀ (τ.app x)) = S x) :
    AreWeaklyEquivalent F (componentsDiagram M S h) := by
  obtain rfl : (fun x => Set.range (mapπ₀ (τ.app x))) = S := funext hS
  exact .rel _ _ ⟨{ app x := toMetComponents (τ.app x)
                    naturality _ _ f := (cancel_mono (componentsSubcomplex (M.obj _) _).ι).1
                      (τ.naturality f) },
    fun x => isComponentEquivalence_iff_toMetComponents.1 (hτ x)⟩

end Components

section Adjointable

variable {J : Type*} [Category* J] {F F' G G' : J ⥤ NUpleSimplicialSpace.{u} 3}

/-- The values of a map to a diagram in two variables. -/
def curriedValue {M : J × (Fin 3 → SimplexCategory)ᵒᵖ ⥤ SSet.{u}} (a : Functor.uncurry.obj F ⟶ M)
    (x : J) : F.obj x ⟶ (Functor.curry.obj M).obj x :=
  (Functor.currying.unitIso.hom.app F ≫ Functor.curry.map a).app x

/-- An equivalence onto the cells with adjointable 2-morphisms stays one after a weak equivalence of
Kan complexes. -/
theorem range_comp_eq_adjointableCells {M : J × (Fin 3 → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
    (hF : ∀ x K, SSet.KanComplex ((F.obj x).obj K)) (hM : ∀ x, SSet.KanComplex (M.obj x))
    (a : Functor.uncurry.obj F ⟶ M) (ha : ∀ x, HigherCat.IsWeakEquivalence (a.app x)) (f : F' ⟶ F)
    (hf : ∀ x K, Set.range (mapπ₀ ((f.app x).app K)) = adjointableCells (F.obj x) K) (x) :
    Set.range (mapπ₀ ((Functor.uncurry.map f ≫ a).app x)) =
      adjointableCells ((Functor.curry.obj M).obj x.1) x.2 := by
  obtain ⟨x, K⟩ := x
  have key := fun c => mem_adjointableCells_iff_of_isWeakEquivalence (c := c) (K := K)
    (curriedValue a x) (hF x) (fun K => hM (x, K)) fun K => ha (x, K)
  ext c
  obtain ⟨c, rfl⟩ := (ha (x, K)).bijective_mapπ₀.2 c
  refine Iff.trans ?_ (key c).symm
  rw [← hf]
  constructor
  · rintro ⟨d, hd⟩
    exact ⟨d, (ha (x, K)).bijective_mapπ₀.1 ((mapπ₀_comp_apply _ _ d).symm.trans hd)⟩
  · rintro ⟨d, rfl⟩
    exact ⟨d, mapπ₀_comp_apply _ _ d⟩

/-- **The parts with adjointable 2-morphisms of weakly equivalent diagrams are weakly
equivalent.** -/
theorem areWeaklyEquivalent_of_adjointableCells
    (hF : ∀ x K, SSet.KanComplex ((F.obj x).obj K)) (hG : ∀ x K, SSet.KanComplex ((G.obj x).obj K))
    (h : AreWeaklyEquivalent (Functor.uncurry.obj F) (Functor.uncurry.obj G)) (f : F' ⟶ F)
    (g : G' ⟶ G) (hf : ∀ x K, IsComponentEquivalence ((f.app x).app K))
    (hg : ∀ x K, IsComponentEquivalence ((g.app x).app K))
    (rf : ∀ x K, Set.range (mapπ₀ ((f.app x).app K)) = adjointableCells (F.obj x) K)
    (rg : ∀ x K, Set.range (mapπ₀ ((g.app x).app K)) = adjointableCells (G.obj x) K) :
    AreWeaklyEquivalent (Functor.uncurry.obj F') (Functor.uncurry.obj G') := by
  obtain ⟨M, a, b, ha, hb⟩ := h.exists_cospan
  let η : M ⟶ M ⋙ SSet.toTop ⋙ TopCat.toSSet := Functor.whiskerLeft M sSetTopAdj.unit
  have hη (x) : HigherCat.IsWeakEquivalence (η.app x) :=
    CobordismProgram.Realization.isWeakEquivalence_sSetTopAdj_unit (M.obj x)
  have hM (x) : SSet.KanComplex ((M ⋙ SSet.toTop ⋙ TopCat.toSSet).obj x) :=
    inferInstanceAs (SSet.KanComplex (TopCat.toSSet.obj (SSet.toTop.obj (M.obj x))))
  have ha' (x) : HigherCat.IsWeakEquivalence ((a ≫ η).app x) := (ha x).comp (hη x)
  have hb' (x) : HigherCat.IsWeakEquivalence ((b ≫ η).app x) := (hb x).comp (hη x)
  have hr := range_comp_eq_adjointableCells hF hM (a ≫ η) ha' f rf
  have hs := range_comp_eq_adjointableCells hG hM (b ≫ η) hb' g rg
  have hS ⦃x y : J × (Fin 3 → SimplexCategory)ᵒᵖ⦄ (t : x ⟶ y) : ∀ c ∈ adjointableCells
      ((Functor.curry.obj (M ⋙ SSet.toTop ⋙ TopCat.toSSet)).obj x.1) x.2,
        mapπ₀ ((M ⋙ SSet.toTop ⋙ TopCat.toSSet).map t) c ∈ adjointableCells
          ((Functor.curry.obj (M ⋙ SSet.toTop ⋙ TopCat.toSSet)).obj y.1) y.2 := by
    intro c hc
    rw [← hr] at hc ⊢
    obtain ⟨d, rfl⟩ := hc
    refine ⟨mapπ₀ ((Functor.uncurry.obj F').map t) d, ?_⟩
    rw [← mapπ₀_comp_apply, NatTrans.naturality, mapπ₀_comp_apply]
  have hc {X Y Z : SSet.{u}} {k : X ⟶ Y} {l : Y ⟶ Z} (hk : IsComponentEquivalence k)
      (hl : HigherCat.IsWeakEquivalence l) : IsComponentEquivalence (k ≫ l) :=
    (IsComponentEquivalence.comp_iff (isComponentEquivalence_iff_toMetComponents.2
      hl.toMetComponents)).2 hk
  exact (areWeaklyEquivalent_componentsDiagram hS _ (fun x => hc (hf x.1 x.2) (ha' x)) hr).trans
    _ _ _ (areWeaklyEquivalent_componentsDiagram hS _ (fun x => hc (hg x.1 x.2) (hb' x)) hs).symm

end Adjointable

end Supplements
