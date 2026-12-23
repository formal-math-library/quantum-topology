import Canon.DerivedGeometry.ClassifyingMap
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.CofreeTwist
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.Origin

/-!
# The modules at the trivial torsors of a restricted representation

Along a homomorphism `G' ⟶ G` of affine group schemes the trivial torsors of `G'` map to those of
`G`.  The modules of a complex of representations of `G` at the images are naturally isomorphic to
those of its restriction to `G'`, both being extensions of scalars of one complex.

## Main definitions

* `SatakeTheory.torsorsAlong π`: the map of trivial torsors.
* `SatakeTheory.restrictExtensions π`: the isomorphism of the modules.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry DerivedGeometry.ComoduleTuple DerivedGeometry.ComoduleComplex
  DerivedGeometry.TrivialTorsors
open scoped TensorProduct

namespace SatakeTheory

variable {k : Type u} [Field k] {H H' : Type u} [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H']

section Extension

variable (M : ComoduleComplex k H) (N : ComoduleComplex k H') {S : CommAlgCat.{u} k}

/-- The extension of scalars of a linear map between complexes of representations of two groups
that keeps degrees and commutes with the differentials. -/
def extensionAlong (L : M.toComod.carrier →ₗ[k] N.toComod.carrier)
    (hL : ∀ {n : ℤ} {x : M.toComod.carrier}, x ∈ M.deg n → L x ∈ N.deg n)
    (hd : ∀ x, L (M.diff x) = N.diff (L x)) : M.extension S ⟶ N.extension S :=
  (M.model.baseChange (unitMap S)).lift (N := N.extension S)
    (fun i => N.toExtension S (L (M.adaptedBasis i)))
    (fun i => N.toExtension_mem S (hL (M.adaptedBasis_mem i))) fun i => by
      refine (N.toExtension_diff S _).symm.trans ((congrArg (N.toExtension S) (hd _)).symm.trans
        ((M.linearCombination_toExtension (N.toExtension S ∘ₗ L) _).symm.trans ?_))
      exact congrArg (Finsupp.linearCombination S fun i => N.toExtension S (L (M.adaptedBasis i)))
        (M.toExtension_eq S _)

variable {M N}

/-- Its values on the complex. -/
theorem extensionAlong_toExtension (L : M.toComod.carrier →ₗ[k] N.toComod.carrier)
    (hL : ∀ {n : ℤ} {x : M.toComod.carrier}, x ∈ M.deg n → L x ∈ N.deg n)
    (hd : ∀ x, L (M.diff x) = N.diff (L x)) (x : M.toComod.carrier) :
    (extensionAlong M N (S := S) L hL hd).toLinearMap (M.toExtension S x) =
      N.toExtension S (L x) :=
  M.linearCombination_toExtension (N.toExtension S ∘ₗ L) x

end Extension

variable (π : H →ₐc[k] H')

/-- The trivial torsors along a homomorphism of groups. -/
@[reducible] def torsorsAlong : TrivialTorsors k H' ⥤ TrivialTorsors k H :=
  (classifyingFunctor π).toFunctor

section Restriction

variable (M : ComoduleComplex k H) (S : CommAlgCat.{u} k)

/-- The extension of scalars of a complex, onto that of its restriction. -/
def toRestriction : M.extension S ⟶ (M.restrict π).extension S :=
  extensionAlong M (M.restrict π) LinearMap.id id fun _ => rfl

/-- The extension of scalars of a restriction, onto that of the complex. -/
def ofRestriction : (M.restrict π).extension S ⟶ M.extension S :=
  extensionAlong (M.restrict π) M LinearMap.id id fun _ => rfl

variable {M S}

theorem toRestriction_toExtension (x : M.toComod.carrier) :
    (toRestriction π M S).toLinearMap (M.toExtension S x) = (M.restrict π).toExtension S x :=
  extensionAlong_toExtension (M := M) (N := M.restrict π) LinearMap.id id (fun _ => rfl) x

theorem ofRestriction_toExtension (x : M.toComod.carrier) :
    (ofRestriction π M S).toLinearMap ((M.restrict π).toExtension S x) = M.toExtension S x :=
  extensionAlong_toExtension (M := M.restrict π) (N := M) LinearMap.id id (fun _ => rfl) x

/-- A point acts on a restriction through its image. -/
theorem toRestriction_twist (g : H' →ₐ[k] S) (x : M.toComod.carrier) :
    (toRestriction π M S).toLinearMap (M.twist (g.comp (π : H →ₐ[k] H')) x) =
      (M.restrict π).twist g x := by
  have key : (toRestriction π M S).toLinearMap.toAddMonoidHom.comp
      (M.evalTensor (g.comp (π : H →ₐ[k] H'))).toAddMonoidHom =
        ((M.restrict π).evalTensor g).toAddMonoidHom.comp
          ((π : H →ₗ[k] H').lTensor M.toComod.carrier).toAddMonoidHom :=
    AddMonoidHom.ext fun t => TensorProduct.induction_on t
      ((map_zero _).trans (map_zero _).symm)
      (fun y h => (map_smul_of_hom (toRestriction π M S) (g (π h)) (M.toExtension S y)).trans
        (by rw [toRestriction_toExtension]; rfl))
      fun _ _ h₁ h₂ => (map_add _ _ _).trans ((congrArg₂ (· + ·) h₁ h₂).trans (map_add _ _ _).symm)
  exact DFunLike.congr_fun key _

end Restriction

section Tuples

variable (a : TrivialTorsors k H') (X : ComoduleTuple k H)

/-- The modules of a tuple at the image of a torsor, onto those of its restriction. -/
def toRestrictedTuple :
    extensionObj ((torsorsAlong π).obj a) X ⟶
      extensionObj a ((ComoduleTuple.restrict π).obj X) where
  algHom := 𝟙 _
  indexHom := 𝟙 _
  maps j := MultilinearMap.ofSemilinear (𝟙 (CommDGAlgCat.ofAlgebra k a.base).obj)
    (fun i => (X.obj i).extension a.base) j (ModuleTuple.fibre_id j)
    (((X.obj j).restrict π).extension a.base)
    (toRestriction π (X.obj j) a.base).toLinearMap.toAddMonoidHom
    (toRestriction π (X.obj j) a.base).map_mem (map_smul_of_hom (toRestriction π (X.obj j) a.base))
    (toRestriction π (X.obj j) a.base).map_d

/-- The modules of a restriction at a torsor, onto those of the tuple at the image. -/
def ofRestrictedTuple :
    extensionObj a ((ComoduleTuple.restrict π).obj X) ⟶
      extensionObj ((torsorsAlong π).obj a) X where
  algHom := 𝟙 _
  indexHom := 𝟙 _
  maps j := MultilinearMap.ofSemilinear (𝟙 (CommDGAlgCat.ofAlgebra k a.base).obj)
    (fun i => ((X.obj i).restrict π).extension a.base) j (ModuleTuple.fibre_id j)
    ((X.obj j).extension a.base)
    (ofRestriction π (X.obj j) a.base).toLinearMap.toAddMonoidHom
    (ofRestriction π (X.obj j) a.base).map_mem (map_smul_of_hom (ofRestriction π (X.obj j) a.base))
    (ofRestriction π (X.obj j) a.base).map_d

variable {a X}

/-- A map after the map to the modules of the restriction, on elements `1 ⊗ x`. -/
theorem toRestrictedTuple_comp_maps {Z : ModuleTuple.{u} k}
    (g : extensionObj a ((ComoduleTuple.restrict π).obj X) ⟶ Z) (j : Fin Z.index.card)
    (x : ∀ i, (X.obj i).toDGModule.Homog) :
    ((toRestrictedTuple π a X ≫ g).maps j).toFun (extensionTuple a.base x) =
      (g.maps j).toFun (extensionTuple (M := fun i => (X.obj i).restrict π) a.base x) :=
  ModuleTuple.comp_maps_of_id (X := extensionObj ((torsorsAlong π).obj a) X)
    (A := CommDGAlgCat.ofAlgebra k a.base) (N := fun i => ((X.obj i).restrict π).extension a.base)
    (f := toRestrictedTuple π a X) rfl g j _
    (extensionTuple (M := fun i => (X.obj i).restrict π) a.base x) (fun _ => rfl)
    fun i => (toRestriction_toExtension π (x i).val).symm

/-- A map after the map from the modules of the restriction, on elements `1 ⊗ x`. -/
theorem ofRestrictedTuple_comp_maps {Z : ModuleTuple.{u} k}
    (g : extensionObj ((torsorsAlong π).obj a) X ⟶ Z) (j : Fin Z.index.card)
    (x : ∀ i, (X.obj i).toDGModule.Homog) :
    ((ofRestrictedTuple π a X ≫ g).maps j).toFun
        (extensionTuple (M := fun i => (X.obj i).restrict π) a.base x) =
      (g.maps j).toFun (extensionTuple a.base x) :=
  ModuleTuple.comp_maps_of_id (X := extensionObj a ((ComoduleTuple.restrict π).obj X))
    (A := CommDGAlgCat.ofAlgebra k a.base) (N := fun i => (X.obj i).extension a.base)
    (f := ofRestrictedTuple π a X) rfl g j _ (extensionTuple a.base x) (fun _ => rfl)
    fun i => (ofRestriction_toExtension π (x i).val).symm

variable (a X)

/-- The modules of a tuple at the image of a torsor are those of its restriction. -/
def restrictedTupleIso :
    extensionObj ((torsorsAlong π).obj a) X ≅
      extensionObj a ((ComoduleTuple.restrict π).obj X) where
  hom := toRestrictedTuple π a X
  inv := ofRestrictedTuple π a X
  hom_inv_id := extensionObj_hom_ext (Category.comp_id _) (Category.comp_id _) fun j x =>
    (toRestrictedTuple_comp_maps π (ofRestrictedTuple π a X) j x).trans
      (ofRestriction_toExtension π (x j).val)
  inv_hom_id := extensionObj_hom_ext (X := (ComoduleTuple.restrict π).obj X)
    (Category.comp_id _) (Category.comp_id _) fun j x =>
    (ofRestrictedTuple_comp_maps π (toRestrictedTuple π a X) j x).trans
      (toRestriction_toExtension π (x j).val)

end Tuples

/-- The maps onto the modules of the restrictions are natural. -/
theorem extensionMap_toRestrictedTuple {a a' : TrivialTorsors k H'} {X X' : ComoduleTuple k H}
    (f : a ⟶ a') (g : X ⟶ X') :
    extensionMap ((torsorsAlong π).map f) g ≫ toRestrictedTuple π a' X' =
      toRestrictedTuple π a X ≫ extensionMap f ((ComoduleTuple.restrict π).map g) := by
  refine extensionObj_hom_ext ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm) fun j x => ?_
  refine (ModuleTuple.maps_comp_of_id (X := extensionObj ((torsorsAlong π).obj a') X')
    (A := CommDGAlgCat.ofAlgebra k a'.base)
    (N := fun i => ((X'.obj i).restrict π).extension a'.base) (f := toRestrictedTuple π a' X') rfl
    (fun i => (toRestriction π (X'.obj i) a'.base).toLinearMap) (fun _ _ => rfl)
    (extensionMap ((torsorsAlong π).map f) g) j _).trans ?_
  refine (congrArg (toRestriction π (X'.obj j) a'.base).toLinearMap
    (twistMap_apply _ _ _ x)).trans ((toRestriction_twist π (pointHom f) _).trans ?_)
  exact ((toRestrictedTuple_comp_maps π (extensionMap f ((ComoduleTuple.restrict π).map g))
    j x).trans (twistMap_apply (M := fun i => (X.obj i).restrict π) _ _ _ x)).symm

/-- **The modules of a restriction at the trivial torsors.** -/
def restrictExtensions :
    (torsorsAlong π).prod (𝟭 (ComoduleTuple k H)) ⋙ twistedBaseChange k H ≅
      (𝟭 (TrivialTorsors k H')).prod (ComoduleTuple.restrict π) ⋙ twistedBaseChange k H' :=
  NatIso.ofComponents (fun c => restrictedTupleIso π c.1 c.2) fun f =>
    extensionMap_toRestrictedTuple π f.1 f.2

end SatakeTheory

end
