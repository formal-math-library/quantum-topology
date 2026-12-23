import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedHom.CochainMap
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.HomComplex

/-!
# The complex of the sheaves of maps as a functor

The complex `Hom(K, L)` of the sheaves of maps between two complexes of sheaves is a functor of `K`
and `L`. Maps `K' ⟶ K` and `L ⟶ L'` send a family of maps from `K` to `L` to the compositions.

## Main definitions

* `WebsterWilliamson.homFunctor J R`: the functor of two complexes with the complex `Hom(K, L)` as
  value.
-/

open CategoryTheory Opposite CochainComplex.HomComplex

noncomputable section

namespace WebsterWilliamson

variable {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {R : Type} [CommRing R]
  {K K' L L' : CochainComplex (Sheaf J (ModuleCat.{0} R)) ℤ}

/-- The restriction of a map of complexes of sheaves to an object of a site. -/
abbrev restrictedMap (f : K ⟶ K') (X : C) : restrictedComplex K X ⟶ restrictedComplex K' X :=
  ((sheafToPresheaf J _ ⋙
    (Functor.whiskeringLeft _ _ _).obj (Over.forget X).op).mapHomologicalComplex _).map f

theorem cochainMap_restrictCochain (f : K' ⟶ K) (g : L ⟶ L') {X Y : C} (a : X ⟶ Y) {n : ℤ}
    (z : Cochain (restrictedComplex K Y) (restrictedComplex L Y) n) :
    cochainMap R (restrictedMap f X) (restrictedMap g X) n (restrictCochain a z) =
      restrictCochain a (cochainMap R (restrictedMap f Y) (restrictedMap g Y) n z) := by
  ext p q h : 1
  refine (cochainMap_v R _ _ _ p q h).trans (Eq.trans ?_ (congrArg
    (Functor.whiskerLeft (Over.map a).op)
      (cochainMap_v R (restrictedMap f Y) (restrictedMap g Y) z p q h).symm))
  rfl

variable [EssentiallySmall.{0} C]

/-- The map of the complexes of the presheaves of maps that two maps of complexes define. -/
def homPresheafMap (f : K' ⟶ K) (g : L ⟶ L') : homPresheaf K L ⟶ homPresheaf K' L' where
  f n :=
    { app X := ModuleCat.ofHom ((Shrink.linearEquiv R _).symm.toLinearMap ∘ₗ
        cochainMap R (restrictedMap f X.unop) (restrictedMap g X.unop) n ∘ₗ
          (Shrink.linearEquiv R _).toLinearMap)
      naturality X Y a := by
        dsimp only [homPresheaf]
        ext z
        simp [cochainMap_restrictCochain] }
  comm' n m _ := by
    dsimp only [homPresheaf]
    ext X z
    simp [cochainMap_δ]

/-- The map of the complexes of the sheaves of maps that two maps of complexes define. It sends the
sections, the families of maps from `K` to `L`, to the compositions. -/
def homComplexMap (f : K' ⟶ K) (g : L ⟶ L') : homComplex K L ⟶ homComplex K' L' where
  f n := ⟨(homPresheafMap f g).f n⟩
  comm' n m h := Sheaf.hom_ext ((homPresheafMap f g).comm' n m h)

variable (J R) in
/-- The complex `Hom(K, L)` of the sheaves of maps, as a functor of the complexes `K` and `L`. -/
def homFunctor : (CochainComplex (Sheaf J (ModuleCat.{0} R)) ℤ)ᵒᵖ ×
      CochainComplex (Sheaf J (ModuleCat.{0} R)) ℤ ⥤
    CochainComplex (Sheaf J (ModuleCat.{0} R)) ℤ where
  obj P := homComplex P.1.unop P.2
  map f := homComplexMap f.1.unop f.2
  map_id P := by
    ext n : 2
    dsimp only [homComplexMap, homPresheafMap, homComplex, homPresheaf]
    ext X z
    simp [cochainMap_id]
  map_comp f g := by
    ext n : 2
    dsimp only [homComplexMap, homPresheafMap, homComplex, homPresheaf]
    ext X z
    simp [cochainMap_comp]

end WebsterWilliamson
