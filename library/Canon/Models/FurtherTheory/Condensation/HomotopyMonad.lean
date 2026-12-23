import Canon.CategoryTheory.Idempotents.Condensation
import Canon.CategoryTheory.Idempotents.Condensation.Sanity
import Canon.HigherCat.HomotopyTwoCategory.Sanity
import Canon.HigherFusion.Condensation.Condenses

/-!
# A condensation as one in the homotopy 2-category

In a 2-fold Segal space a condensation of `x` onto `y` gives one in the homotopy 2-category: its
composite arrow is isomorphic to the composite `g ≫ f` there, and the condensation of that arrow
onto the identity is a retraction in the category of arrows from `y` to itself.  So the identity
of `y` is a retract of `g ≫ f`, and `f ≫ g` is a condensation monad in the homotopy 2-category.

## Main results

* `FurtherTheory.Condensation.exists_retract_componentCat`
* `FurtherTheory.Condensation.exists_condensationMonad`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace HigherFusion

namespace FurtherTheory.Condensation

/-- A 1-uple simplicial space seen as the one of its simplicial space. -/
noncomputable def toZeroSlice (W : NUpleSimplicialSpace.{u} 1) :
    W ⟶ ofSimplicial.obj W.zeroSlice where
  app K := W.map (Quiver.Hom.op (X := (consFunctor 0).obj (K.unop 0, zeroIndex 0)) (Y := K.unop)
    fun i => Fin.cases (𝟙 _) (fun j => j.elim0) i)
  naturality K L f := by
    refine (W.map_comp _ _).symm.trans (Eq.trans ?_ (W.map_comp _ _))
    refine congrArg W.map (Quiver.Hom.unop_inj (funext fun i => ?_))
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    exact (Category.id_comp (f.unop 0)).trans (Category.comp_id (f.unop 0)).symm

/-- The map does not change objects. -/
theorem objMap_toZeroSlice {W : NUpleSimplicialSpace.{u} 1} (x : W.Obj) :
    objMap (toZeroSlice W) x = W.objZero x :=
  congrArg (fun q => (W.map (Quiver.Hom.op q)).app (op ⦋0⦌) x) (hom_zeroIndex_ext _ _)

/-- The object of the homotopy category of the simplicial space of a 1-uple simplicial space. -/
theorem hoCat_map_toZeroSlice_obj {W : NUpleSimplicialSpace.{u} 1} (x : W.Obj) :
    (hoCat.map (toZeroSlice W)).obj (hoCat.mk x) =
      hoCat.mk (X := ofSimplicial.obj W.zeroSlice) (W.objZero x) :=
  congrArg hoCat.mk (objMap_toZeroSlice x)

/-- A retraction between equal objects. -/
def retractOfEq {C : Type*} [Category C] {a a' b b' : C} (ha : a = a') (hb : b = b')
    (r : Retract a b) : Retract a' b' where
  i := eqToHom ha.symm ≫ r.i ≫ eqToHom hb
  r := eqToHom hb.symm ≫ r.r ≫ eqToHom ha
  retract := by
    subst ha hb
    simp

/-- A retraction onto an object gives one onto an isomorphic object. -/
def retractAlong {C : Type*} [Category C] {a b b' : C} (r : Retract a b) (e : b ≅ b') :
    Retract a b' where
  i := r.i ≫ e.hom
  r := e.inv ≫ r.r

/-- A condensation in a category is a retraction in its category of components. -/
theorem exists_retract_componentCat {W : NUpleSimplicialSpace.{u} 1} {h z : W.Obj}
    (c : HigherFusion.Condensation W h z) :
    Nonempty (Retract (C := ComponentCat W) z h) := by
  let t : (W.compSpace z h z).Obj := c.1
  let p : SSet.Edge (X := (W.homSpace z z).obj (op (zeroIndex 0)))
      (objMap (W.compComposite z h z) t) (W.idHom z) := c.2
  have e : hoCat.homMk (objMap (W.compFirst z h z) t) ≫
      hoCat.homMk (objMap (W.compSecond z h z) t) = 𝟙 (hoCat.mk z) :=
    (hoCat.homMk_comp t).trans ((hoCat.homMk_eq_of_isEquivalentObj
      (isEquivalentObj_of_nonempty_edge (W.homSpace z z) ⟨p⟩)).trans (hoCat.homMk_idHom z))
  let d : Retract (hoCat.mk z) (hoCat.mk h) := ⟨_, _, e⟩
  let d' : Retract (C := hoCat (ofSimplicial.obj W.zeroSlice))
      (hoCat.mk (W.objZero z)) (hoCat.mk (W.objZero h)) :=
    retractOfEq (hoCat_map_toZeroSlice_obj z) (hoCat_map_toZeroSlice_obj h)
      (d.map (hoCat.map (toZeroSlice W)))
  exact ⟨{ i := InducedCategory.homMk d'.i, r := InducedCategory.homMk d'.r,
           retract := InducedCategory.hom_ext d'.retract }⟩

variable {n : ℕ}

/-- A witness `y ⟶ x ⟶ y` whose composite has the identity of `y` as a retract gives a
condensation in the homotopy 2-category, so a condensation monad on `x`. -/
theorem exists_monad_of_witness {X : NUpleSimplicialSpace.{u} (n + 2)} (hX : IsNFoldSegal X)
    {x y : X.Obj} (t : (X.compSpace y x y).Obj)
    (r : Retract (C := ComponentCat (X.homSpace y y)) (X.idHom y)
      (objMap (X.compComposite y x y) t)) :
    letI := homotopyTwoCategory X hX
    ∀ (f : x ⟶ y) (g : y ⟶ x), objMap (X.compSecond y x y) t = f →
      objMap (X.compFirst y x y) t = g →
        Nonempty (Retract (𝟙 y) (g ≫ f)) ∧ ∃ P : Bicategory.CondensationMonad (f ≫ g),
          P.comul ≫ Bicategory.whiskerRight P.comul (f ≫ g) ≫
              (Bicategory.associator (f ≫ g) (f ≫ g) (f ≫ g)).hom =
            P.comul ≫ Bicategory.whiskerLeft (f ≫ g) P.comul := by
  let := homotopyTwoCategory X hX
  intro f g hf hg
  obtain ⟨e⟩ := HomotopyTwoCategorySanity.nonempty_witness_iso hX y x y g f
    (objMap (X.compComposite y x y) t) t hg hf rfl
  have hid : (𝟙 y : y ⟶ y) = X.idHom y := HomotopyTwoCategorySanity.id_eq_idHom hX y
  let d : Bicategory.Condensation x y :=
    { f := f
      g := g
      retract := retractOfEq hid.symm rfl (retractAlong r e) }
  obtain ⟨P, -⟩ := Bicategory.CondensationSanity.exists_condensationMonad_of_condensation d
  exact ⟨⟨d.retract⟩, P, Bicategory.CondensationSanity.comul_coassoc P⟩

/-- The condensation inside a condensation exhibits the identity as a retract of the composite. -/
theorem nonempty_retract_composite {X : NUpleSimplicialSpace.{u} 2} {x y : X.Obj}
    (c : HigherFusion.Condensation X x y) :
    Nonempty (Retract (C := ComponentCat (n := 0) (X.homSpace (n := 0 + 1) y y))
      (X.idHom (n := 0 + 1) y) (objMap (X.compComposite (n := 0 + 1) y x y) c.1)) :=
  exists_retract_componentCat (W := X.homSpace (n := 1) y y) (h := c.composite)
    (z := X.idHom (n := 1) y) c.inner

/-- **A condensation gives a condensation monad in the homotopy 2-category**: the composite of its
projection with its inclusion has an associative multiplication and a coassociative
comultiplication with the two Frobenius laws, whose composite is the identity. -/
theorem exists_condensationMonad {X : NUpleSimplicialSpace.{u} 2} (hX : IsNFoldSegal X)
    {x y : X.Obj} (c : HigherFusion.Condensation X x y) :
    letI := homotopyTwoCategory (n := 0) X hX
    ∀ (f : x ⟶ y) (g : y ⟶ x), c.projection = f → c.inclusion = g →
      Nonempty (Retract (𝟙 y) (g ≫ f)) ∧ ∃ P : Bicategory.CondensationMonad (f ≫ g),
        P.comul ≫ Bicategory.whiskerRight P.comul (f ≫ g) ≫
            (Bicategory.associator (f ≫ g) (f ≫ g) (f ≫ g)).hom =
          P.comul ≫ Bicategory.whiskerLeft (f ≫ g) P.comul :=
  fun f g hf hg =>
    exists_monad_of_witness (n := 0) hX c.1 (nonempty_retract_composite c).some f g hf hg

end FurtherTheory.Condensation
