import Canon.Lemmas.SatakeTheory.GroundLinear.SemifreeOverField
import Canon.Lemmas.SatakeTheory.GroundLinear.TupleMaps
import Canon.SatakeTheory.ActionTuple

/-!
# The action of an algebra on a tuple of complexes

An element of `A` multiplies the complexes of `A`-modules in a tuple and leaves the complexes of
`k`-modules as they are.  These are maps of tuples over the identity of the positions, and the maps
of the operator category are those that commute with them.

## Main definitions and results

* `SatakeTheory.ActionTuple.scaleTuple b X`: the action on a tuple;
* `SatakeTheory.ActionTuple.isActionMap_iff`.
-/

universe u

open CategoryTheory InfinityCat DerivedGeometry DerivedGeometry.Koszul

namespace SatakeTheory

variable {k : Type u} [CommRing k] {A : Type u} [Ring A] [Algebra k A]

/-- Multiplication by an element of `A` on a complex of `A`-modules, as a map of complexes of
`k`-modules. -/
noncomputable def totalScale (b : A) (K : ChainComplex (ModuleCat.{u} A) ℤ) :
    total k K ⟶ total k K :=
  dgModuleHom
    (AddMonoidHom.mk' (ActionEntry.scalar b (.inr K))
      fun x y => smul_add b (show DirectSum ℤ fun n => K.X n from x) y)
    (fun r x => by
      show b • (algebraMap k A r • (show DirectSum ℤ fun n => K.X n from x)) =
        algebraMap k A r • b • (show DirectSum ℤ fun n => K.X n from x)
      rw [smul_smul, smul_smul, Algebra.commutes])
    (fun hx => ActionEntry.scalar_mem b (.inr K) hx)
    (fun x => ((totalDifferential K).map_smul b x).symm)

namespace ActionEntry

/-- The action of an element of `A` on a member of a tuple, as a map of complexes of `k`-modules. -/
noncomputable def scaleHom (b : A) (e : ActionEntry k A) : e.toDGModule ⟶ e.toDGModule :=
  match e with
  | .inl V => 𝟙 V.toDGModule
  | .inr K => totalScale b K

lemma scaleHom_apply (b : A) (e : ActionEntry k A) (x : e.toDGModule.carrier) :
    (scaleHom b e).toLinearMap x = scalar b e x := by
  match e with
  | .inl _ => rfl
  | .inr _ => rfl

lemma applyHomog_scaleHom (b : A) {e : ActionEntry k A} (x : e.toDGModule.Homog) :
    applyHomog (scaleHom b e) x = scale b x :=
  DGModule.Homog.ext rfl (scaleHom_apply b e x.val)

lemma scale_of_left (b : A) {e : ActionEntry k A} (h : e.isRight = false)
    (x : e.toDGModule.Homog) : scale b x = x := by
  match e with
  | .inl _ => rfl
  | .inr _ => exact absurd h (by simp)

lemma scalar_one (e : ActionEntry k A) (x : e.toDGModule.carrier) : scalar 1 e x = x := by
  match e with
  | .inl _ => rfl
  | .inr K => exact one_smul A (show DirectSum ℤ fun n => K.X n from x)

lemma scalar_mul (b c : A) (e : ActionEntry k A) (x : e.toDGModule.carrier) :
    scalar (b * c) e x = scalar b e (scalar c e x) := by
  match e with
  | .inl _ => rfl
  | .inr K => exact mul_smul b c (show DirectSum ℤ fun n => K.X n from x)

lemma scalar_add (b c : A) {e : ActionEntry k A} (h : e.isRight) (x : e.toDGModule.carrier) :
    scalar (b + c) e x = scalar b e x + scalar c e x := by
  match e with
  | .inl _ => exact absurd h (by simp)
  | .inr K => exact add_smul b c (show DirectSum ℤ fun n => K.X n from x)

end ActionEntry

namespace ActionTuple

/-- The action of an element of `A` on a tuple. -/
noncomputable def scaleTuple (b : A) (X : ActionTuple k A) : X.toModuleTuple ⟶ X.toModuleTuple :=
  familyHom fun a => ActionEntry.scaleHom b (X.obj a)

variable {X Y Z : ActionTuple k A}

lemma scaleTuple_comp_maps (b : A) {Z : ModuleTuple.{u} k} (F : X.toModuleTuple ⟶ Z)
    (j : Fin Z.index.card) (x : ∀ a, ((X.obj a).toDGModule).Homog) :
    ((scaleTuple b X ≫ F).maps j).toFun x =
      (F.maps j).toFun fun a => ActionEntry.scale b (x a) :=
  (familyHom_comp_maps _ F j x).trans
    (congrArg (F.maps j).toFun (funext fun a => ActionEntry.applyHomog_scaleHom b (x a)))

lemma comp_scaleTuple_maps (b : A) {W : ModuleTuple.{u} k} (F : W ⟶ Y.toModuleTuple)
    (j : Fin Y.index.card) (x : ∀ a, (W.obj a).Homog) :
    ((F ≫ scaleTuple b Y).maps j).toFun x =
      ActionEntry.scalar b (Y.obj j) ((F.maps j).toFun x) :=
  (comp_familyHom_maps F _ j x).trans (ActionEntry.scaleHom_apply b (Y.obj j) _)

/-- The maps of the operator category are the multilinear maps with the right number of complexes
of `A`-modules that commute with the action of `A`. -/
lemma isActionMap_iff (F : X.toModuleTuple ⟶ Y.toModuleTuple) :
    IsActionMap F ↔
      (∀ j, ∑ a ∈ fibre F.indexHom j, (X.obj a).isRight.toNat = (Y.obj j).isRight.toNat) ∧
        ∀ b : A, scaleTuple b X ≫ F = F ≫ scaleTuple b Y := by
  refine ⟨fun h => ⟨fun j => (h j).1, fun b => ModuleTuple.Hom.ext
    ((Category.id_comp _).trans (Category.comp_id _).symm)
    ((Category.id_comp _).trans (Category.comp_id _).symm) fun j x => ?_⟩,
    fun h j => ⟨h.1 j, fun b x => ?_⟩⟩
  · exact (scaleTuple_comp_maps b F j x).trans
      (((h j).2 b x).trans (comp_scaleTuple_maps b F j x).symm)
  · exact (scaleTuple_comp_maps b F j x).symm.trans
      ((congrArg (fun G : X.toModuleTuple ⟶ Y.toModuleTuple => (G.maps j).toFun x) (h.2 b)).trans
        (comp_scaleTuple_maps b F j x))

end ActionTuple

end SatakeTheory
