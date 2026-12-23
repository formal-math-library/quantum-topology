import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedHom.HomFunctor
import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedHom.HomologyMap
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.ExtComplex

/-!
# Maps between restrictions of complexes of sheaves

The maps between the restrictions of two complexes of sheaves to an object of a site are the maps
from the restriction of the first, extended by zero, to the second. So the complex `Hom(K, L)` of
the sheaves of maps is the complex of maps for a family of exact functors, naturally in `K` and `L`.

## Main definitions

* `WebsterWilliamson.homFunctorIso`: the isomorphism of these functors of two complexes.
-/

open CategoryTheory Limits Opposite CochainComplex.HomComplex DerivedCategory

noncomputable section

namespace WebsterWilliamson

/-- Functors to complexes of presheaves of modules with isomorphic sections are isomorphic. -/
def presheafComplexIso {D C : Type*} [Category* D] [Category* C] {R : Type*} [Ring R]
    {H H' : D ⥤ CochainComplex (Cᵒᵖ ⥤ ModuleCat.{0} R) ℤ}
    (e : ∀ K n X, ((H.obj K).X n).obj X ≃ₗ[R] ((H'.obj K).X n).obj X)
    (he : ∀ K n {X Y} (f : X ⟶ Y) x,
      e K n Y (((H.obj K).X n).map f x) = ((H'.obj K).X n).map f (e K n X x))
    (hd : ∀ K n m X x, ((H'.obj K).d n m).app X (e K n X x) = e K m X (((H.obj K).d n m).app X x))
    (hf : ∀ {K K'} (f : K ⟶ K') n X x,
      e K' n X (((H.map f).f n).app X x) = ((H'.map f).f n).app X (e K n X x)) : H ≅ H' :=
  NatIso.ofComponents (fun K ↦ HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ NatIso.ofComponents (fun X ↦ (e K n X).toModuleIso)
      fun f ↦ ModuleCat.hom_ext (LinearMap.ext (he K n f))) fun n m _ ↦
        NatTrans.ext (funext fun X ↦ ModuleCat.hom_ext (LinearMap.ext (hd K n m X))))
    fun f ↦ HomologicalComplex.hom_ext _ _ fun n ↦ NatTrans.ext (funext fun X ↦
      ModuleCat.hom_ext (LinearMap.ext (hf f n X)))

variable {C : Type 1} [Category.{0} C] [EssentiallySmall.{0} C] {J : GrothendieckTopology C}
  {R : Type} [CommRing R]

variable {K K' L L' : CochainComplex (Sheaf J (ModuleCat.{0} R)) ℤ} {n : ℤ}

theorem cochainEquiv_cochainMap (f : K' ⟶ K) (g : L ⟶ L') (X : C)
    (z : Cochain ((extendedComplex J R X).obj K) L n) :
    cochainEquiv X (cochainMap R ((extendedComplex J R X).map f) g n z) =
      cochainMap R (restrictedMap f X) (restrictedMap g X) n (cochainEquiv X z) := by
  ext p q h : 1
  refine Eq.trans ?_ (cochainMap_v R _ _ _ p q h).symm
  exact (congrArg (restrictedMapsEquiv X (K'.X p) (L'.X q)) (cochainMap_v R _ _ _ p q h)).trans
    ((restrictedMapsEquiv_map_comp (f.f p) _).trans
      (congrArg (_ ≫ ·) (restrictedMapsEquiv_comp (z.v p q h) (g.f q))))

theorem sectionEquiv_homPresheafMap (f : K' ⟶ K) (g : L ⟶ L') (X : Cᵒᵖ)
    (x : ((homPresheaf K L).X n).obj X) :
    sectionEquiv X (((homPresheafMap f g).f n).app X x) =
      cochainMap R ((extendedComplex J R X.unop).map f) g n (sectionEquiv X x) := by
  refine (cochainEquiv X.unop).injective (((cochainEquiv X.unop).apply_symm_apply _).trans
    (((Shrink.linearEquiv R _).apply_symm_apply _).trans (Eq.symm ?_)))
  exact (cochainEquiv_cochainMap f g X.unop _).trans (congrArg (cochainMap R _ _ n)
    ((cochainEquiv X.unop).apply_symm_apply _))

/-- The sections of the complexes of maps between the restrictions and of maps from the restriction
of the first complex, extended by zero. -/
def homPresheafSection (X : Cᵒᵖ) : ((homPresheaf K L).X n).obj X ≃ₗ[R]
    ((mapsComplex R (extendedRestriction J R) K L).X n).obj X :=
  (sectionEquiv X).trans (mapsCochain X).symm

theorem mapsCochain_homPresheafSection (X : Cᵒᵖ) (x : ((homPresheaf K L).X n).obj X) :
    mapsCochain X (homPresheafSection X x) = sectionEquiv X x :=
  (mapsCochain X).apply_symm_apply _

theorem homPresheafSection_map {X Y : Cᵒᵖ} (f : X ⟶ Y) (x : ((homPresheaf K L).X n).obj X) :
    homPresheafSection Y (((homPresheaf K L).X n).map f x) =
      ((mapsComplex R (extendedRestriction J R) K L).X n).map f (homPresheafSection X x) := by
  refine (mapsCochain Y).injective ((mapsCochain_homPresheafSection Y _).trans
    ((sectionEquiv_map f x).trans (Eq.symm ((mapsCochain_map f _).trans ?_))))
  exact (congrArg (cochainMap R _ _ n) (mapsCochain_homPresheafSection X x)).trans
    (cochainMap_id_right R _ _)

theorem homPresheafSection_d (X : Cᵒᵖ) (m : ℤ) (x : ((homPresheaf K L).X n).obj X) :
    ((mapsComplex R (extendedRestriction J R) K L).d n m).app X (homPresheafSection X x) =
      homPresheafSection X (((homPresheaf K L).d n m).app X x) := by
  refine (mapsCochain X).injective ((mapsCochain_d X _).trans
    (Eq.trans ?_ (mapsCochain_homPresheafSection X _).symm))
  exact (congrArg (δ n m) (mapsCochain_homPresheafSection X x)).trans (sectionEquiv_d X x).symm

theorem homPresheafSection_homPresheafMap (f : K' ⟶ K) (g : L ⟶ L') (X : Cᵒᵖ)
    (x : ((homPresheaf K L).X n).obj X) :
    homPresheafSection X (((homPresheafMap f g).f n).app X x) =
      ((mapsComplexMap R (extendedRestriction J R) f g).f n).app X (homPresheafSection X x) := by
  refine (mapsCochain X).injective ((mapsCochain_homPresheafSection X _).trans
    ((sectionEquiv_homPresheafMap f g X x).trans (Eq.symm ?_)))
  exact (mapsCochain_mapsComplexMap f g X _).trans
    (congrArg (cochainMap R _ _ n) (mapsCochain_homPresheafSection X x))

variable (J R) in
/-- The maps between the restrictions of complexes are the maps from the restriction of the first,
extended by zero. -/
def homFunctorIso : homFunctor J R ⋙ (sheafToPresheaf J _).mapHomologicalComplex _ ≅
    mapsFunctor R (extendedRestriction J R) :=
  presheafComplexIso (fun _ _ X ↦ homPresheafSection X)
    (fun _ _ _ _ f x ↦ homPresheafSection_map f x) (fun _ _ m X x ↦ homPresheafSection_d X m x)
      fun f _ X x ↦ homPresheafSection_homPresheafMap f.1.unop f.2 X x

end WebsterWilliamson
