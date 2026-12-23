import Canon.Lemmas.StatementNotions.WebsterWilliamson.FunctorExact
import Canon.StatementNotions.WebsterWilliamson.WeightsSystem.SheafMaps
import Mathlib.CategoryTheory.Triangulated.Yoneda

/-!
# Sheaves of maps

Let `F X` be functors that depend on an object `X` of a site. The sheaf of the maps from the objects
`F X K` to `L` is additive and linear in `K`, and exact on distinguished triangles.

## Main definitions and results

* `WebsterWilliamson.mapsToEquiv`: the maps, as elements of the module of maps.
* `WebsterWilliamson.mapsSection`: the section of the sheaf of maps that a map defines.
* `WebsterWilliamson.exact_mapsSheaf`: the exact sequences.
-/

open CategoryTheory Limits Opposite Pretriangulated

noncomputable section

namespace WebsterWilliamson

section

variable {A B : Type*} [Category* A] [Category* B] [Preadditive A] [Preadditive B] {F : A ⥤ B}
  {G : B ⥤ A} (adj : F ⊣ G)

/-- The bijection between the maps of an adjunction of linear functors is linear. -/
def linearHomEquiv (R : Type*) [Semiring R] [Linear R A] [Linear R B] [G.Additive] [G.Linear R]
    (X : A) (Y : B) :
    (F.obj X ⟶ Y) ≃ₗ[R] (X ⟶ G.obj Y) where
  __ := adj.homEquiv X Y
  map_add' _ _ := by simp [adj.homEquiv_unit]
  map_smul' _ _ := by simp [adj.homEquiv_unit]

include adj in
theorem linear_leftAdjoint {R : Type*} [Semiring R] [Linear R A] [Linear R B] [F.Additive]
    [G.Linear R] : F.Linear R where
  map_smul f r := (adj.homEquiv _ _).injective (by
    rw [adj.homEquiv_unit, adj.homEquiv_unit, G.map_smul, Linear.comp_smul]
    exact (adj.unit_naturality (r • f)).trans ((Linear.smul_comp ..).trans
      (congrArg (r • ·) (adj.unit_naturality f).symm)))

end

variable (R : Type) [CommRing R] {D : Type*} [Category* D] [Preadditive D] [Linear R D]
  [LocallySmall.{0} D]

section

variable {K K' L : D}

/-- A map, as an element of the module of maps. -/
def mapsToEquiv : (K ⟶ L) ≃ₗ[R] ((mapsTo R).obj L).obj (op K) :=
  (Shrink.linearEquiv R _).symm

variable {R} in
theorem map_mapsToEquiv (f : K ⟶ K') (x : K' ⟶ L) :
    ((mapsTo R).obj L).map f.op (mapsToEquiv R x) = mapsToEquiv R (f ≫ x) :=
  congrArg (mapsToEquiv R) (congrArg (f ≫ ·) ((Shrink.linearEquiv R _).apply_symm_apply x))

theorem mapsTo_ext {M : ModuleCat.{0} R} {f g : ((mapsTo R).obj L).obj (op K) ⟶ M}
    (h : ∀ x : K ⟶ L, f (mapsToEquiv R x) = g (mapsToEquiv R x)) : f = g :=
  ModuleCat.hom_ext (LinearMap.ext ((mapsToEquiv R).surjective.forall.2 h))

variable (L)

instance : ((mapsTo R).obj L).Additive where
  map_add {_ _ f g} := mapsTo_ext R fun x ↦ by
    refine (map_mapsToEquiv (f.unop + g.unop) x).trans ?_
    rw [Preadditive.add_comp, map_add, ← map_mapsToEquiv, ← map_mapsToEquiv]
    rfl

theorem mapsTo_map_smul (r : R) (f : K ⟶ K') :
    ((mapsTo R).obj L).map (r • f).op = r • ((mapsTo R).obj L).map f.op := mapsTo_ext R fun x ↦ by
  rw [map_mapsToEquiv, Linear.smul_comp, map_smul, ← map_mapsToEquiv]
  rfl

end

variable {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C) (F : C ⥤ D ⥤ D) (L : D)

theorem mapsPresheaf_map_app {K K' : Dᵒᵖ} (f : K ⟶ K') (X : Cᵒᵖ) :
    (((mapsPresheaf R F).obj L).map f).app X =
      ((mapsTo R).obj L).map ((F.obj X.unop).map f.unop).op :=
  rfl

instance [∀ X, (F.obj X).Additive] : ((mapsPresheaf R F).obj L).Additive where
  map_add {_ _ f g} := NatTrans.ext (funext fun X ↦ by
    rw [NatTrans.app_add, mapsPresheaf_map_app, mapsPresheaf_map_app, mapsPresheaf_map_app,
      unop_add, Functor.map_add, op_add, Functor.map_add]
    rfl)

theorem mapsPresheaf_map_smul [∀ X, (F.obj X).Linear R] {K K' : D} (r : R) (f : K ⟶ K') :
    ((mapsPresheaf R F).obj L).map (r • f).op = r • ((mapsPresheaf R F).obj L).map f.op :=
  NatTrans.ext (funext fun X ↦ by
    rw [NatTrans.app_smul, mapsPresheaf_map_app, mapsPresheaf_map_app, Quiver.Hom.unop_op,
      Functor.map_smul, mapsTo_map_smul, Quiver.Hom.unop_op]
    rfl)

variable [EssentiallySmall.{0} C]

instance : (sheafToPresheaf J (ModuleCat.{0} R)).Linear R where

instance : (presheafToSheaf J (ModuleCat.{0} R)).Linear R :=
  linear_leftAdjoint (sheafificationAdjunction J _)

instance [∀ X, (F.obj X).Additive] : ((mapsSheaf J R F).obj L).Additive :=
  inferInstanceAs ((mapsPresheaf R F).obj L ⋙ presheafToSheaf J _).Additive

theorem mapsSheaf_map_smul [∀ X, (F.obj X).Linear R] {K K' : D} (r : R) (f : K ⟶ K') :
    ((mapsSheaf J R F).obj L).map (r • f).op = r • ((mapsSheaf J R F).obj L).map f.op :=
  (congrArg (presheafToSheaf J _).map (mapsPresheaf_map_smul R F L r f)).trans
    ((presheafToSheaf J (ModuleCat.{0} R)).map_smul r (((mapsPresheaf R F).obj L).map f.op))

section

variable {L} {K K' : D} {X Y : C}

/-- The section of the sheaf of maps that a map defines. -/
def mapsSection (x : (F.obj X).obj K ⟶ L) : (((mapsSheaf J R F).obj L).obj (op K)).obj.obj (op X) :=
  (toSheafify J (((mapsPresheaf R F).obj L).obj (op K))).app (op X) (mapsToEquiv R x)

theorem map_mapsSection (f : Y ⟶ X) (x : (F.obj X).obj K ⟶ L) :
    (((mapsSheaf J R F).obj L).obj (op K)).obj.map f.op (mapsSection R J F x) =
      mapsSection R J F ((F.map f).app K ≫ x) := by
  refine (ConcreteCategory.congr_hom ((toSheafify J
    (((mapsPresheaf R F).obj L).obj (op K))).naturality f.op) (mapsToEquiv R x)).symm.trans ?_
  exact congrArg ((toSheafify J (((mapsPresheaf R F).obj L).obj (op K))).app (op Y))
    (map_mapsToEquiv ((F.map f).app K) x)

theorem map_app_mapsSection (f : K ⟶ K') (x : (F.obj X).obj K' ⟶ L) :
    (((mapsSheaf J R F).obj L).map f.op).hom.app (op X) (mapsSection R J F x) =
      mapsSection R J F ((F.obj X).map f ≫ x) := by
  refine (ConcreteCategory.congr_hom (congr_app (toSheafify_naturality J
    (((mapsPresheaf R F).obj L).map f.op)) (op X)) (mapsToEquiv R x)).symm.trans ?_
  exact congrArg ((toSheafify J (((mapsPresheaf R F).obj L).obj (op K))).app (op X))
    (map_mapsToEquiv ((F.obj X).map f) x)

end

section Triangulated

variable [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] [∀ X, (F.obj X).CommShift ℤ] [∀ X, (F.obj X).IsTriangulated]

/-- The sheaves of maps form an exact sequence on a distinguished triangle. -/
theorem exact_mapsSheaf {T : Triangle D} (hT : T ∈ distTriang D) :
    ((shortComplexOfDistTriangle T hT).op.map ((mapsSheaf J R F).obj L)).Exact := by
  have : ((shortComplexOfDistTriangle T hT).op.map ((mapsPresheaf R F).obj L)).Exact := by
    refine exact_of_evaluation fun X ↦ (ShortComplex.moduleCat_exact_iff _).2 fun x hx ↦ ?_
    obtain ⟨x, rfl⟩ := (mapsToEquiv R).surjective x
    obtain ⟨y, hy⟩ := Triangle.yoneda_exact₂ _ ((F.obj X.unop).map_distinguished _ hT) x
      ((mapsToEquiv R).map_eq_zero_iff.1
        ((map_mapsToEquiv (R := R) ((F.obj X.unop).map T.mor₁) x).symm.trans hx))
    exact ⟨mapsToEquiv R y, (map_mapsToEquiv ((F.obj X.unop).map T.mor₂) y).trans
      (congrArg _ hy.symm)⟩
  exact this.map (presheafToSheaf J (ModuleCat.{0} R))

instance : ((mapsSheaf J R F).obj L).rightOp.IsHomological where
  exact _ hT := (exact_mapsSheaf R J F L hT).op

end Triangulated

end WebsterWilliamson
