import Canon.Lemmas.MainEquivalence.DegreeParts.SymmetricObjects
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Fusion.Proofs.BaseChangeHomotopy

/-!
# Actions on readings of a family

Let a family over a category `S` be read over a category `D` over `S`, and let a group act on `D`
over `S` such that the reading at a moved object is the moved reading.  An object of the homotopy
category of the family on which the group acts then has a reading on which it acts: its image under
the functor of readings.

## Main definitions and results

* `SatakeTheory.MainEquivalence.moveBase`: objects over moved bases.
* `SatakeTheory.MainEquivalence.ActedObject.lift`: objects of the family with an action.
* `SatakeTheory.MainEquivalence.moveBase_reading`: readings at moved objects.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite InfinityCat
open CategoryTheory.Functor (BaseChange)
open InfinityCat.SegalFibration (mapHo mapHo_comp)
open SatakeTheory.CoarseFunctor

noncomputable section

namespace SatakeTheory.MainEquivalence

section Move

variable {D D' D'' S 𝒳 : Type*} [Category* D] [Category* D'] [Category* D''] [Category* S]
  [Category* 𝒳] {κ : D ⥤ S} {κ' : D' ⥤ S} {κ'' : D'' ⥤ S} (Q : 𝒳 ⥤ S)

/-- **Objects over moved bases.** -/
def moveBase (F : D' ⥤ D) (hF : F ⋙ κ = κ') : BaseChange κ' Q ⥤ BaseChange κ Q :=
  BaseChange.lift κ Q (BaseChange.toBase κ' Q ⋙ F) (BaseChange.toTotal κ' Q) fun f => by
    subst hF
    exact f.isHomLift

/-- Moves compose. -/
theorem moveBase_comp {F : D' ⥤ D} {hF : F ⋙ κ = κ'} {F' : D'' ⥤ D'} {hF' : F' ⋙ κ' = κ''}
    {G : D'' ⥤ D} {hG : G ⋙ κ = κ''} (h : F' ⋙ F = G) :
    moveBase Q F' hF' ⋙ moveBase Q F hF = moveBase Q G hG := by
  subst h
  rfl

/-- Identifications of objects over moved bases. -/
theorem base_eqToHom {x y : BaseChange κ Q} (h : x = y) :
    (eqToHom h).base = eqToHom (congrArg BaseChange.base h) := by
  subst h
  rfl

/-- Identifications of objects over moved bases do not change the objects. -/
theorem total_eqToHom {x y : BaseChange κ Q} (h : x = y) :
    (eqToHom h).total = eqToHom (congrArg BaseChange.total h) := by
  subst h
  rfl

variable {H : Type*} [Group H] {T : H → D ⥤ D} (hκ : ∀ σ, T σ ⋙ κ = κ)
  {hT : ∀ σ τ, T τ ⋙ T σ = T (σ * τ)}

/-- **An object with an action over one of the base.** -/
def ActedObject.lift (d : ActedObject T hT) {c : 𝒳} (hc : Q.obj c = κ.obj d.obj) (b : H → (c ≅ c))
    (hb : ∀ σ, Q.IsHomLift (κ.map (d.move σ).hom) (b σ).hom)
    (hmul : ∀ σ τ, (b (σ * τ)).hom = (b σ).hom ≫ (b τ).hom) :
    ActedObject (fun σ => moveBase Q (T σ) (hκ σ)) fun σ τ => moveBase_comp Q (hT σ τ) where
  obj := ⟨d.obj, c, hc⟩
  move σ :=
    { hom := ⟨(d.move σ).hom, (b σ).hom, hb σ⟩
      inv := ⟨(d.move σ).inv, (b σ).inv, by
        have : Q.IsHomLift (κ.mapIso (d.move σ)).hom (b σ).hom := hb σ
        exact IsHomLift.inv_lift_inv Q (κ.mapIso (d.move σ)) (b σ)⟩
      hom_inv_id := BaseChange.Hom.ext (d.move σ).hom_inv_id (b σ).hom_inv_id
      inv_hom_id := BaseChange.Hom.ext (d.move σ).inv_hom_id (b σ).inv_hom_id }
  move_mul σ τ := by
    have e : (moveBase Q (T τ) (hκ τ) ⋙ moveBase Q (T σ) (hκ σ)).obj ⟨d.obj, c, hc⟩ =
        (moveBase Q (T (σ * τ)) (hκ _)).obj ⟨d.obj, c, hc⟩ :=
      Functor.congr_obj (moveBase_comp Q (hT σ τ)) _
    refine BaseChange.Hom.ext ((d.move_mul σ τ).trans ?_) ((hmul σ τ).trans ?_)
    · exact congrArg (fun g => (d.move σ).hom ≫ (T σ).map (d.move τ).hom ≫ g)
        (base_eqToHom Q e).symm
    · exact congrArg ((b σ).hom ≫ ·) ((Category.comp_id _).symm.trans
        (congrArg ((b τ).hom ≫ ·) (total_eqToHom Q e).symm))

end Move

variable {D D' S : Type u} [Category.{0} D] [Category.{0} D'] [Category.{0} S] {X T T' : SSet.{u}}
  {κ : D ⥤ S} {κ' : D' ⥤ S} {p : X ⟶ nerve S} (hp : IsCoCartesianFibration p)

/-- **Readings of objects over moved bases.** -/
theorem moveBase_reading {F : D' ⥤ D} (hF : F ⋙ κ = κ') {R : pullback (nerveMap κ) p ⟶ T}
    {R' : pullback (nerveMap κ') p ⟶ T'} {t : T' ⟶ T}
    (h : pullback.lift (pullback.fst _ _ ≫ nerveMap F) (pullback.snd (nerveMap κ') p) (by
      subst hF
      exact (Category.assoc _ _ _).trans pullback.condition) ≫ R = R' ≫ t) :
    moveBase (indexFunctor p) F hF ⋙ baseChangeHo κ hp ⋙ mapHo R =
      (baseChangeHo κ' hp ⋙ mapHo R') ⋙ mapHo t := by
  subst hF
  let m : pullback (nerveMap (F ⋙ κ)) p ⟶ pullback (nerveMap κ) p :=
    pullback.lift (pullback.fst _ _ ≫ nerveMap F) (pullback.snd _ _)
      ((Category.assoc _ _ _).trans pullback.condition)
  have hm : moveBase (indexFunctor p) F rfl ⋙ baseChangeHo κ hp =
      baseChangeHo (F ⋙ κ) hp ⋙ mapHo m := by
    refine comp_baseChangeHo _ hp ?_ ?_
    · refine Eq.trans ?_ (congrArg (baseChangeHo _ hp ⋙ ·)
        ((SegalFibration.mapHo_comp_indexFunctor _ _).trans ((congrArg indexFunctor
          (pullback.lift_fst _ _ _)).trans (indexFunctor_comp_nerveMap _ _)))).symm
      exact congrArg (· ⋙ F) (baseChangeHo_comp_index _ hp).symm
    · refine Eq.trans ?_ (congrArg (baseChangeHo _ hp ⋙ ·) ((mapHo_comp _ _).symm.trans
        (congrArg mapHo (pullback.lift_snd _ _ _)))).symm
      exact (baseChangeHo_comp_mapHo _ hp).symm
  rw [← Functor.assoc, hm, Functor.assoc, ← mapHo_comp, h, mapHo_comp]
  rfl

end SatakeTheory.MainEquivalence

end
