import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedHom.CochainMap
import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedHom.CocycleMaps
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.Family

/-!
# Complexes of presheaves of maps

Let `E X` be additive functors that depend on an object `X` of a category. For two complexes `K` and
`L`, the complexes of the maps from `E X K` to `L` form a complex of presheaves.

## Main definitions

* `WebsterWilliamson.mapsComplex`: the complex of presheaves of maps.
-/

open CategoryTheory Limits Opposite CochainComplex.HomComplex DerivedCategory

noncomputable section

namespace WebsterWilliamson

variable {C : Type*} [Category* C] {A : Type*} [Category* A] [Abelian A] (R : Type*) [CommRing R]
  [Linear R A] [LocallySmall.{0} A] (E : C ⥤ A ⥤ A) [∀ X, (E.obj X).Additive]

instance {K L : CochainComplex A ℤ} {n : ℤ} : Small.{0} (Cochain K L n) :=
  inferInstanceAs (Small.{0} (∀ T : Triplet n, K.X T.p ⟶ L.X T.q))

/-- The functors `E X` on complexes. -/
abbrev complexFamily : C ⥤ CochainComplex A ℤ ⥤ CochainComplex A ℤ where
  obj X := (E.obj X).mapHomologicalComplex _
  map f := NatTrans.mapHomologicalComplex (E.map f) _

/-- The complex of the presheaves of the maps from `E X K` to `L`. -/
def mapsComplex (K L : CochainComplex A ℤ) : CochainComplex (Cᵒᵖ ⥤ ModuleCat.{0} R) ℤ where
  X n :=
    { obj X := .of R (Shrink.{0} (Cochain (((complexFamily E).obj X.unop).obj K) L n))
      map f := ModuleCat.ofHom ((Shrink.linearEquiv R _).symm.toLinearMap ∘ₗ
        cochainMap R (((complexFamily E).map f.unop).app K) (𝟙 L) n ∘ₗ
          (Shrink.linearEquiv R _).toLinearMap)
      map_id X := by
        ext z
        simp [cochainMap_id]
      map_comp f g := by
        ext z
        simp [← cochainMap_comp] }
  d n m :=
    { app X := ModuleCat.ofHom ((Shrink.linearEquiv R _).symm.toLinearMap ∘ₗ δ_hom R _ _ n m ∘ₗ
        (Shrink.linearEquiv R _).toLinearMap)
      naturality X Y f := by
        ext z
        simp [cochainMap_δ] }
  shape n m h := by
    ext X z
    simp [δ_shape n m h]
  d_comp_d' n m k _ _ := by
    ext X z
    simp [δ_δ]

variable {K K' L L' : CochainComplex A ℤ}

/-- The map of complexes of presheaves of maps that maps of complexes define. -/
def mapsComplexMap (a : K' ⟶ K) (b : L ⟶ L') : mapsComplex R E K L ⟶ mapsComplex R E K' L' where
  f n :=
    { app X := ModuleCat.ofHom ((Shrink.linearEquiv R _).symm.toLinearMap ∘ₗ
        cochainMap R (((complexFamily E).obj X.unop).map a) b n ∘ₗ
          (Shrink.linearEquiv R _).toLinearMap)
      naturality X Y f := by
        dsimp only [mapsComplex]
        ext z
        simp [← cochainMap_comp] }
  comm' n m _ := by
    dsimp only [mapsComplex]
    ext X z
    simp [cochainMap_δ]

/-- The complexes of presheaves of maps, as a functor of two complexes. -/
def mapsFunctor : (CochainComplex A ℤ)ᵒᵖ × CochainComplex A ℤ ⥤
    CochainComplex (Cᵒᵖ ⥤ ModuleCat.{0} R) ℤ where
  obj P := mapsComplex R E P.1.unop P.2
  map f := mapsComplexMap R E f.1.unop f.2
  map_id P := by
    ext n : 2
    dsimp only [mapsComplexMap, mapsComplex]
    ext X z
    simp [cochainMap_id]
  map_comp f g := by
    ext n : 2
    dsimp only [mapsComplexMap, mapsComplex]
    ext X z
    simp [cochainMap_comp]

section

variable {R E} {n m : ℤ}

/-- The sections of the complex of presheaves of maps are cochains. -/
def mapsCochain (X : Cᵒᵖ) : ((mapsComplex R E K L).X n).obj X ≃ₗ[R]
    Cochain (((complexFamily E).obj X.unop).obj K) L n :=
  Shrink.linearEquiv R _

theorem mapsCochain_map {X Y : Cᵒᵖ} (f : X ⟶ Y) (x : ((mapsComplex R E K L).X n).obj X) :
    mapsCochain Y (((mapsComplex R E K L).X n).map f x) =
      cochainMap R (((complexFamily E).map f.unop).app K) (𝟙 L) n (mapsCochain X x) :=
  (Shrink.linearEquiv R _).apply_symm_apply _

theorem mapsCochain_d (X : Cᵒᵖ) (x : ((mapsComplex R E K L).X n).obj X) :
    mapsCochain X (((mapsComplex R E K L).d n m).app X x) = δ n m (mapsCochain X x) :=
  (Shrink.linearEquiv R _).apply_symm_apply _

theorem mapsCochain_mapsComplexMap (a : K' ⟶ K) (b : L ⟶ L') (X : Cᵒᵖ)
    (x : ((mapsComplex R E K L).X n).obj X) :
    mapsCochain X (((mapsComplexMap R E a b).f n).app X x) =
      cochainMap R (((complexFamily E).obj X.unop).map a) b n (mapsCochain X x) :=
  (Shrink.linearEquiv R _).apply_symm_apply _

end

end WebsterWilliamson
