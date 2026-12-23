import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.Maps

/-!
# Sheaves of maps and adjoint functors

Let `G` be a functor that commutes with functors `F X` that depend on an object `X` of a site. If
the maps from the objects `G K` to `L` are the maps from `K` to `L'`, then the sheaf of the maps
from the objects `F X (G K)` to `L` is the sheaf of the maps from the objects `F X K` to `L'`. This
applies to functors `G` with a right adjoint, such as shifts, and to fully faithful functors.

## Main definitions

* `WebsterWilliamson.mapsSheafIso`: the isomorphism of sheaves of maps.
* `WebsterWilliamson.mapsSheafShift`: the isomorphism for shifts.
-/

open CategoryTheory Limits Opposite

noncomputable section

namespace WebsterWilliamson

variable {R : Type} [CommRing R] {D D' : Type*} [Category* D] [Category* D'] [Preadditive D]
  [Preadditive D'] [Linear R D] [Linear R D'] [LocallySmall.{0} D] [LocallySmall.{0} D']
  {G : D' ⥤ D} {L : D} {L' : D'}

/-- A natural isomorphism of the modules of the maps from the values of a functor. -/
def mapsToIso (φ : ∀ K : D', (G.obj K ⟶ L) ≃ₗ[R] (K ⟶ L'))
    (h : ∀ {K K' : D'} (f : K ⟶ K') (x : G.obj K' ⟶ L), φ K (G.map f ≫ x) = f ≫ φ K' x) :
    G.op ⋙ (mapsTo R).obj L ≅ (mapsTo R).obj L' :=
  have key (K : D') (x : G.obj K ⟶ L) :
      ((mapsToEquiv R).symm.trans (φ K)).trans (mapsToEquiv R) (mapsToEquiv R x) =
        mapsToEquiv R (φ K x) :=
    congrArg (fun y ↦ mapsToEquiv R (φ K y)) ((mapsToEquiv R).symm_apply_apply x)
  NatIso.ofComponents
    (fun K ↦ (((mapsToEquiv R).symm.trans (φ K.unop)).trans (mapsToEquiv R)).toModuleIso)
    fun {K K'} f ↦ mapsTo_ext R fun x ↦ by
      refine (congrArg (((mapsToEquiv R).symm.trans (φ K'.unop)).trans (mapsToEquiv R))
        (map_mapsToEquiv (G.map f.unop) x)).trans ?_
      refine (key _ _).trans (Eq.trans ?_ (congrArg (((mapsTo R).obj L').map f) (key _ x).symm))
      rw [h]
      exact (map_mapsToEquiv f.unop _).symm

variable (R G L') in
/-- A fully faithful functor does not change the modules of maps. -/
def mapsToFullyFaithful [G.Full] [G.Faithful] [G.Additive] [G.Linear R] :
    G.op ⋙ (mapsTo R).obj (G.obj L') ≅ (mapsTo R).obj L' :=
  let e (K : D') : (K ⟶ L') ≃ₗ[R] (G.obj K ⟶ G.obj L') :=
    .ofBijective (G.mapLinearMap R) ⟨G.map_injective, G.map_surjective⟩
  mapsToIso (fun K ↦ (e K).symm) fun {K K'} f ↦ (e K').surjective.forall.2 fun x ↦ by
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_eq]
    exact (G.map_comp f x).symm

variable {C : Type 1} [Category.{0} C] [EssentiallySmall.{0} C] (J : GrothendieckTopology C)

/-- The sheaves of the maps from the values of a functor that commutes with functors `F X`. -/
def mapsSheafIso {F : C ⥤ D ⥤ D} {F' : C ⥤ D' ⥤ D'}
    (e : G ⋙ F.flip ≅ F'.flip ⋙ (Functor.whiskeringRight C D' D).obj G)
    (θ : G.op ⋙ (mapsTo R).obj L ≅ (mapsTo R).obj L') :
    G.op ⋙ (mapsSheaf J R F).obj L ≅ (mapsSheaf J R F').obj L' :=
  Functor.isoWhiskerRight (NatIso.op e).symm (Functor.opHom _ _ ⋙
      (Functor.whiskeringRight _ _ _).obj ((mapsTo R).obj L) ⋙ presheafToSheaf J _) ≪≫
    Functor.isoWhiskerLeft (F'.flip.op ⋙ Functor.opHom _ _) (Functor.isoWhiskerRight
      ((Functor.whiskeringRight _ _ _).mapIso θ) (presheafToSheaf J _))

variable [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [∀ n : ℤ, (shiftFunctor D n).Linear R] (F : C ⥤ D ⥤ D) [∀ X, (F.obj X).CommShift ℤ]
  [∀ {X Y} (f : X ⟶ Y), NatTrans.CommShift (F.map f) ℤ]

variable (L) in
/-- The sheaves of the maps from the shifts of complexes. -/
def mapsSheafShift {a b : ℤ} (h : a + b = 0) :
    (shiftFunctor D a).op ⋙ (mapsSheaf J R F).obj L ≅ (mapsSheaf J R F).obj (L⟦b⟧) :=
  let adj : shiftFunctor D a ⊣ shiftFunctor D b := (shiftEquiv' D a b h).toAdjunction
  mapsSheafIso J (NatIso.ofComponents (fun K ↦ NatIso.ofComponents
    (fun X ↦ ((F.obj X).commShiftIso a).app K) fun f ↦ (NatTrans.shift_app_comm (F.map f) a K).symm)
      fun f ↦ NatTrans.ext (funext fun X ↦ ((F.obj X).commShiftIso a).hom.naturality f))
    (mapsToIso (linearHomEquiv adj R · L) fun f x ↦ adj.homEquiv_naturality_left f x)

end WebsterWilliamson
