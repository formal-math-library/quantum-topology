import Canon.InfinityCat.CatInfty
import Canon.Lemmas.AdditionalLemmas.SegalCompletion.Completion
import Canon.Lemmas.InfinityCat.UliftEquivalenceOver
import Canon.Lemmas.Supplements.MoritaObjects.LastDirection

/-!
# The spaces of chains of a diagram of infinity-categories

The simplices of an infinity-category and their invertible transformations form a simplicial space,
its classifying diagram. So a diagram of infinity-categories indexed by two simplices gives a 3-uple
simplicial space. In a larger universe the spaces stay the same.

## Main definitions

* `Supplements.chainsFunctor`: the classifying diagrams, as a functor.
* `Supplements.strictChains Φ`: the 3-uple simplicial spaces of a diagram `Φ`.
* `Supplements.liftCategories`, `Supplements.liftChains`: the passage to a larger universe.
* `Supplements.lastRows Φ`, `Supplements.lastRowsIso Φ`: the simplicial spaces that 3-uple ones
  consist of.
-/

universe v u w t

open CategoryTheory MonoidalCategory Simplicial Opposite
open HigherCat InfinityCat
open AdditionalLemmas.InfinityTwo (homValue homValue_ext homValue_pre homValue_naturality)

noncomputable section

namespace Supplements

/-- The chains of invertible transformations of simplices of an infinity-category. -/
def chainsFunctor : CatObj.{u} ⥤ SimplexCategoryᵒᵖ ⥤ SSet.{u} :=
  { obj := CatObj.carrier, map := fun f => f } ⋙ AdditionalLemmas.SegalCompletion.classifyingFunctor

section Lift

/-- A simplex of a standard simplex in another universe. -/
def sameSimplex {k : SimplexCategory} {d : SimplexCategoryᵒᵖ}
    (x : (SSet.stdSimplex.{v}.obj k).obj d) : (SSet.stdSimplex.{u}.obj k).obj d :=
  SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv x)

/-- The families of simplices in a larger universe. -/
def liftHomIso (k : SimplexCategory) (X : SSet.{u}) :
    SSet.uliftFunctor.{v}.obj ((ihom (SSet.stdSimplex.{u}.obj k)).obj X) ≅
      (ihom (SSet.stdSimplex.{max u v}.obj k)).obj (SSet.uliftFunctor.{v}.obj X) :=
  NatIso.ofComponents (fun q => Equiv.toIso
    { toFun := fun σ =>
        ({ app := fun d f => ↾fun x => ULift.up (homValue σ.down f (sameSimplex.{max u v, u} x))
           naturality := fun g f => by
            ext x
            exact congrArg ULift.up
              (homValue_naturality σ.down g f (sameSimplex.{max u v, u} x)) } :
          (SSet.stdSimplex.{max u v}.obj k).HomObj (SSet.uliftFunctor.{v}.obj X)
            (coyoneda.obj (op q)))
      invFun := fun τ => ULift.up
        ({ app := fun d f => ↾fun x => (homValue τ f (sameSimplex.{u, max u v} x)).down
           naturality := fun g f => by
            ext x
            exact congrArg ULift.down (homValue_naturality τ g f (sameSimplex.{u, max u v} x)) } :
          (SSet.stdSimplex.{u}.obj k).HomObj X (coyoneda.obj (op q)))
      left_inv := fun σ => rfl
      right_inv := fun τ => rfl })
    fun g => rfl

/-- An isomorphism from a simplicial set in a larger universe keeps the core. -/
theorem mem_core_iff_of_liftIso {X : SSet.{u}} {Y : SSet.{max u v}}
    (e : SSet.uliftFunctor.{v}.obj X ≅ Y) {q : SimplexCategoryᵒᵖ} (x : X.obj q) :
    x ∈ (core X).obj q ↔ e.hom.app q ⟨x⟩ ∈ (core Y).obj q := by
  have hX : x ∈ (core X).obj q ↔
      (⟨x⟩ : (SSet.uliftFunctor.{v}.obj X).obj q) ∈ (core (SSet.uliftFunctor.{v}.obj X)).obj q :=
    forall_congr' fun e => ⟨SSet.Ulift.isInvertibleEdge_edgeUp,
      SSet.Ulift.isInvertibleEdge_of_edgeUp (f := SSet.Edge.mk' (X.map e.op x))⟩
  refine hX.trans ⟨fun h => ((coreMap e.hom).app q ⟨_, h⟩).2, fun h => ?_⟩
  have h' : e.inv.app q (e.hom.app q ⟨x⟩) ∈ _ := ((coreMap e.inv).app q ⟨_, h⟩).2
  rwa [show e.inv.app q (e.hom.app q ⟨x⟩) = ⟨x⟩ from
    ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id q) ⟨x⟩] at h'

/-- The classifying diagram in a larger universe. -/
def liftChainsIso (X : SSet.{u}) : classifyingDiagram X ⋙ SSet.uliftFunctor.{v} ≅
    classifyingDiagram (SSet.uliftFunctor.{v}.obj X) :=
  NatIso.ofComponents (fun k => SSet.Ulift.subcomplexIso (liftHomIso k.unop X) _ _ fun _ x =>
      mem_core_iff_of_liftIso _ x)
    fun g => SSet.hom_ext fun q => ConcreteCategory.hom_ext _ _ fun x => Subtype.ext
      (homValue_ext fun d f c => by
        refine (congrArg ULift.up.{v, u} (homValue_pre.{u}
          (SSet.stdSimplex.{u}.map g.unop) x.down.1 f (sameSimplex.{max u v, u} c))).trans ?_
        exact (homValue_pre (SSet.stdSimplex.map g.unop)
          ((liftHomIso.{v} _ X).hom.app q ⟨x.down.1⟩) f c).symm)

/-- An infinity-category in a larger universe. -/
def liftCategories : CatObj.{u} ⥤ CatObj.{max u v} where
  obj X := (⟨SSet.uliftFunctor.{v}.obj X.carrier, inferInstance⟩ : SSet.QCat.{max u v})
  map f := SSet.uliftFunctor.{v}.map f
  map_id X := SSet.uliftFunctor.{v}.map_id X.carrier
  map_comp f g := SSet.uliftFunctor.{v}.map_comp f g

/-- The chains in a larger universe. -/
def liftChains : chainsFunctor.{u} ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{v} ≅
    liftCategories.{v} ⋙ chainsFunctor :=
  NatIso.ofComponents (fun X => liftChainsIso X.carrier) fun _ =>
    NatTrans.ext (funext fun _ => SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ =>
      Subtype.ext (homValue_ext fun _ _ _ => rfl))

end Lift

variable {A : Type w} [Category.{t} A]

variable (A) in
/-- The last entry of a multi-index, behind the others. -/
def lastSplit : A × (Fin 3 → SimplexCategory)ᵒᵖ ⥤
    (A × (Fin 2 → SimplexCategory)ᵒᵖ) × SimplexCategoryᵒᵖ :=
  Functor.prod' ((𝟭 _).prod (initFunctor 2).op)
    (CategoryTheory.Prod.snd _ _ ⋙ (Pi.eval (fun _ : Fin 3 => SimplexCategory) 2).op)

/-- The spaces of chains of the values of a diagram of infinity-categories. -/
def strictChains (Φ : A ⥤ (Fin 2 → SimplexCategory)ᵒᵖ ⥤ CatObj.{u}) :
    A ⥤ NUpleSimplicialSpace.{u} 3 :=
  Functor.curry.obj
    (lastSplit A ⋙ Functor.uncurry.obj (Functor.uncurry.obj Φ ⋙ chainsFunctor))

/-- The simplicial spaces in the last direction of 3-uple simplicial spaces. -/
def lastRows (Φ : A ⥤ NUpleSimplicialSpace.{u} 3) :
    A × (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SimplexCategoryᵒᵖ ⥤ SSet.{u} :=
  Functor.uncurry.obj (Φ ⋙ splitThird ⋙ flipFunctor _ _ _)

/-- They give the 3-uple simplicial spaces back. -/
def lastRowsIso (Φ : A ⥤ NUpleSimplicialSpace.{u} 3) :
    Functor.uncurry.obj Φ ≅ lastSplit A ⋙ Functor.uncurry.obj (lastRows Φ) :=
  NatIso.ofComponents (fun x => (splitJoinThird.symm.app (Φ.obj x.1)).app x.2) fun {x y} f => by
    have h : (lastSplit A ⋙ Functor.uncurry.obj (lastRows Φ)).map f =
        (joinThird.map (splitThird.map (Φ.map f.1))).app x.2 ≫
          (joinThird.obj (splitThird.obj (Φ.obj y.1))).map f.2 := by
      refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
      exact ((splitThird.obj (Φ.obj y.1)).map (f.2.unop 2).op).naturality
        ((initFunctor 2).map f.2.unop).op
    have h₁ := NatTrans.congr_app (splitJoinThird.inv.naturality (Φ.map f.1)) x.2
    have h₂ := (splitJoinThird.inv.app (Φ.obj y.1)).naturality f.2
    refine (Category.assoc _ _ _).trans ((congrArg ((Φ.map f.1).app x.2 ≫ ·) h₂).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans ?_)
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h.symm)

/-- In its last direction a 3-uple simplicial space is a complete Segal space, if it satisfies the
completeness condition there. -/
theorem isCompleteSegalSpace_lastRows {Φ : A ⥤ NUpleSimplicialSpace.{u} 3}
    (h : ∀ a, SatisfiesCSS (Φ.obj a) 2) (x : A × (Fin 2 → SimplexCategory)ᵒᵖ) :
    IsCompleteSegalSpace ((lastRows Φ).obj x) := by
  have e : HigherCat.sliceFunctor 2 (zeroAfter 2 (appendEntry.obj (⦋0⦌, x.2.unop))) =
      (𝟭 _).prod' ((Functor.const _).obj x.2.unop) ⋙ appendEntry :=
    Functor.pi_ext _ _ fun j => by fin_cases j <;> rfl
  have key := h x.1 (appendEntry.obj (⦋0⦌, x.2.unop))
  rw [NUpleSimplicialSpace.slice, e] at key
  exact key

end Supplements

end
