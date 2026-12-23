import Canon.Bridge.Proofs.DerivedGeometry.BaseChange.AffineSource
import Canon.Lemmas.InfinityCat.UnitVertexObject
import Canon.Lemmas.LanglandsSpectral.RK1.Rigidity.AdditiveClasses
import Canon.Lemmas.LanglandsSpectral.RK1.Rigidity.KeptArrows
import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.DerivedGeometry.IndProper.PointExt

/-!
# Additive classes of degree two on a prestack

A class of degree two on `Y` over a base `S` is a map from the unit to the pullback of a double
suspension of the unit of `S`.  If its pullbacks along `m, p, q : W ⟶ Y` satisfy `m = p + q`, the
high classes of `Y` vanish, the endomorphisms of the unit of `W` come from `S`, where non-zero
maps to shifts of the unit split and natural numbers are invertible, and the square of `p` and `q`
keeps a universal arrow out of the unit of `Y`, then the class is zero.

## Main results

* `LanglandsSpectral.pullClass`: pullback of classes.
* `LanglandsSpectral.eq_zero_of_pullClass_add`: the vanishing.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated SSet Simplicial
  MonoidalCategory Opposite InfinityCat InfinityFoundations DerivedGeometry DerivedGeometry.Prestack
  SatakeTheory.RankOne.DerivedGeometry.Prestack InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral

open _root_.LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k] {S Y W : Prestack k}

/-- The unit of the sheaves on a prestack, in the homotopy category. -/
abbrev unitSheaf (Z : Prestack k) : hoFunctor.obj (QCoh Z : SSet.{u + 1}) :=
  hoObj (structureSheaf Z)

/-- Pullback of sheaves on homotopy categories. -/
abbrev hoPullback {A B : Prestack k} (f : A ⟶ B) :
    hoFunctor.obj (QCoh B : SSet.{u + 1}) ⥤ hoFunctor.obj (QCoh A : SSet.{u + 1}) :=
  (hoFunctor.map (underlyingPullback f)).toFunctor

/-- Pullback takes the unit to the unit. -/
theorem hoPullback_obj_unitSheaf (f : W ⟶ Y) :
    (hoPullback f).obj (unitSheaf Y) = unitSheaf W :=
  congrArg hoObj (underlyingPullback_app_structureSheaf f)

/-- Pullback along a composite, on homotopy categories. -/
theorem hoPullback_comp {A B C : Prestack k} (f : A ⟶ B) (g : B ⟶ C) :
    hoPullback (f ≫ g) = hoPullback g ⋙ hoPullback f :=
  sheafPullback_comp f g

/-- Pullback takes the pullback of an object of the base to the pullback of that object. -/
theorem hoPullback_obj_base {f : W ⟶ Y} {tY : Y ⟶ S} {tW : W ⟶ S} (h : f ≫ tY = tW)
    (L : hoFunctor.obj (QCoh S : SSet.{u + 1})) :
    (hoPullback f).obj ((hoPullback tY).obj L) = (hoPullback tW).obj L := by
  rw [← h, hoPullback_comp]
  rfl

/-- The pullback along a map over the base of a class with values in an object of the base. -/
def pullClass {f : W ⟶ Y} {tY : Y ⟶ S} {tW : W ⟶ S} (h : f ≫ tY = tW)
    {L : hoFunctor.obj (QCoh S : SSet.{u + 1})} (e : unitSheaf Y ⟶ (hoPullback tY).obj L) :
    unitSheaf W ⟶ (hoPullback tW).obj L :=
  eqToHom (hoPullback_obj_unitSheaf f).symm ≫ (hoPullback f).map e ≫
    eqToHom (hoPullback_obj_base h L)

/-- **An additive class of degree two is zero.** -/
theorem eq_zero_of_pullClass_add {m p q : W ⟶ Y} {tY : Y ⟶ S} {tW : W ⟶ S} (hm : m ≫ tY = tW)
    (hp : p ≫ tY = tW) (hq : q ≫ tY = tW) :
    letI := hoPreadditive (isStableCategory_qcoh (k := k) S)
    letI := hoPreadditive (isStableCategory_qcoh (k := k) W)
    letI := hoPreadditive (isStableCategory_qcoh (k := k) Y)
    letI := suspensionHasShift (isStableCategory_qcoh (k := k) S)
    ∀ {L : hoFunctor.obj (QCoh S : SSet.{u + 1})} (_ : L ≅ (unitSheaf S)⟦(2 : ℤ)⟧)
      (e : unitSheaf Y ⟶ (hoPullback tY).obj L),
      pullClass hm e = pullClass hp e + pullClass hq e →
      (∀ N : ℕ, N ≠ 0 → IsIso (N • 𝟙 (unitSheaf S))) →
      (∀ w : unitSheaf W ≅ unitSheaf W, ∃ s : unitSheaf S ≅ unitSheaf S,
        eqToHom (hoPullback_obj_unitSheaf tW).symm ≫ (hoPullback tW).map s.hom ≫
          eqToHom (hoPullback_obj_unitSheaf tW) = w.hom) →
      (∃ n : ℕ, ∀ x : unitSheaf Y ⟶ (hoPullback tY).obj ((unitSheaf S)⟦(2 * n : ℤ)⟧), x = 0) →
      (∀ (n : ℤ) (v : hoFunctor.obj (QCoh S : SSet.{u + 1})) (y : v ⟶ (unitSheaf S)⟦n⟧),
        y ≠ 0 → IsSplitEpi y) →
      (∃ (v : hoFunctor.obj (QCoh S : SSet.{u + 1})) (η : unitSheaf Y ⟶ (hoPullback tY).obj v),
        (hoPullback tY).IsUniversalArrowTo η ∧ (hoPullback q).IsUniversalArrowTo
          ((hoPullback p).map η ≫
            eqToHom ((hoPullback_obj_base hp v).trans (hoPullback_obj_base hq v).symm))) →
      e = 0 := by
  intro L i e hadd hN hend hnil hsplit hkept
  have := quasicategory_dgAlgebra k
  have hfam := isCoCartesianFamily_moduleFamilyProj k
  have hst := fun Z : Prestack k => isStableCategory_qcoh Z
  have := fun Z => (hst Z).quasicategory
  let _ : ∀ Z : Prestack k, HasShift (hoFunctor.obj (QCoh Z : SSet.{u + 1})) ℤ :=
    fun Z => suspensionHasShift (hst Z)
  let _ : ∀ Z : Prestack k, Preadditive (hoFunctor.obj (QCoh Z : SSet.{u + 1})) :=
    fun Z => hoPreadditive (hst Z)
  have : ∀ Z : Prestack k, HasZeroObject (hoFunctor.obj (QCoh Z : SSet.{u + 1})) :=
    fun Z => hasZeroObject_hoFunctor (hst Z).exists_zero
  have : ∀ (Z : Prestack k) (n : ℤ),
      (shiftFunctor (hoFunctor.obj (QCoh Z : SSet.{u + 1})) n).Additive :=
    fun Z => additive_shiftFunctor_hoFunctor (hst Z)
  let φ := fun Z : Prestack k => suspensionShiftIso (hst Z)
  let _ : ∀ Z : Prestack k, Pretriangulated (hoFunctor.obj (QCoh Z : SSet.{u + 1})) :=
    fun Z => cofiberPretriangulated (hst Z) (φ Z)
  have key : ∀ {A B : Prestack k} (f : A ⟶ B), ∃ h : (hoPullback f).CommShift ℤ,
      @Functor.IsTriangulated _ _ _ _ _ _ (hoPullback f) h _ _ _ _ _ _ _ _ := fun {A B} f =>
    exists_isTriangulated_of_preservesSmallColimits.{u, u + 1}
      (C := (QCoh B : SSet.{u + 1})) (D := (QCoh A : SSet.{u + 1})) (F := underlyingPullback f)
      (preservesSmallColimits_underlyingPullback_field f) (hst A).exists_zero (φ B) (φ A)
      (hst B).exists_zero
      (hasColimitsOfShape_of_isCocomplete (isCocomplete_qcoh B) fun _ => inferInstance)
      (fun _ => Iff.rfl) fun _ => Iff.rfl
  obtain ⟨_, _⟩ := key tY
  obtain ⟨_, _⟩ := key tW
  obtain ⟨_, _⟩ := key p
  obtain ⟨_, _⟩ := key q
  -- the shifts of the unit as pullbacks from the base
  let uT : ∀ {Z : Prestack k} (t : Z ⟶ S) [(hoPullback t).CommShift ℤ] (n : ℤ),
      (hoPullback t).obj ((unitSheaf S)⟦n⟧) ≅ (unitSheaf Z)⟦n⟧ := fun t _ n =>
    ((hoPullback t).commShiftIso n).app _ ≪≫
      (shiftFunctor _ n).mapIso (eqToIso (hoPullback_obj_unitSheaf t))
  let hsq : ∀ {f : W ⟶ Y} (_ : f ≫ tY = tW) (v : hoFunctor.obj (QCoh S : SSet.{u + 1})),
      (hoPullback f).obj ((hoPullback tY).obj v) ≅ (hoPullback tW).obj v := fun h v =>
    eqToIso (hoPullback_obj_base h v)
  obtain ⟨v, η, hη, hηq⟩ := hkept
  have hcomp : ∀ {f : W ⟶ Y}, f ≫ tY = tW →
      hoPullback tY ⋙ hoPullback f = hoPullback tW := fun h => by
    rw [← hoPullback_comp, h]
  have happ : ∀ {A B : hoFunctor.obj (QCoh S : SSet.{u + 1}) ⥤
      hoFunctor.obj (QCoh W : SSet.{u + 1})} (h : A = B) (a : _), (eqToIso h).hom.app a =
        eqToHom (congrArg (fun F => F.obj a) h) := fun h a => eqToHom_app h a
  have happ' : ∀ {A B : hoFunctor.obj (QCoh S : SSet.{u + 1}) ⥤
      hoFunctor.obj (QCoh W : SSet.{u + 1})} (h : A = B) (a : _), (eqToIso h).inv.app a =
        eqToHom (congrArg (fun F => F.obj a) h.symm) := fun h a => eqToHom_app h.symm a
  have hk : (hoPullback q).IsUniversalArrowTo ((hoPullback p).map η ≫
      (eqToIso (hcomp hp)).hom.app v ≫ (eqToIso (hcomp hq)).inv.app v) := by
    rw [happ, happ', eqToHom_trans]
    exact hηq
  have hdet : ∀ (n : ℕ) (x : unitSheaf Y ⟶ (unitSheaf Y)⟦(2 * n : ℤ)⟧), x ≠ 0 →
      ∀ (τ : (hoPullback p).obj ((unitSheaf Y)⟦(2 * n : ℤ)⟧) ≅
          (hoPullback q).obj ((unitSheaf Y)⟦(2 * n : ℤ)⟧))
        (Z : hoFunctor.obj (QCoh Y : SSet.{u + 1})) (g : (unitSheaf Y)⟦(2 * n : ℤ)⟧ ⟶ Z),
        (hoPullback p).map x ≫ τ.hom ≫ (hoPullback q).map g = 0 → g = 0 := fun n x hx τ Z g hg =>
    eq_zero_of_kept_universal_shift (hoPullback tY) (hoPullback tW) (hoPullback p)
      (hoPullback q) (eqToIso (hcomp hp)) (eqToIso (hcomp hq))
      (eqToIso (hoPullback_obj_unitSheaf tY)) (eqToIso (hoPullback_obj_unitSheaf tW))
      hend (hsplit (2 * n)) hη hk x hx τ g hg
  refine eq_zero_of_additive_class
    (C := qcohMonoidal hfam Y) (D := qcohMonoidal hfam W) (f := Prestack.pullback m) (f₁ :=
      Prestack.pullback p)
    (f₂ := Prestack.pullback q) (isSymMonFunctor_pullback hfam m) (isSymMonFunctor_pullback hfam p)
    (isSymMonFunctor_pullback hfam q) (φ Y) (fun _ => Iff.rfl) (φ W) (fun _ => Iff.rfl)
    (hst Y).exists_zero (hst W).exists_zero (isCocomplete_qcoh Y) (isCocomplete_qcoh W)
    (fun _ hT => preservesColimitsInEachVariable_qcoh_of_field hfam Y hT)
    (fun _ hT => preservesColimitsInEachVariable_qcoh_of_field hfam W hT)
    (preservesSmallColimits_underlyingPullback_field m)
    (preservesSmallColimits_underlyingPullback_field p)
    (preservesSmallColimits_underlyingPullback_field q)
    ((isUnitVertex_structureSheaf Y).isUnitObject (isSymmetricMonoidal_qcohProj hfam Y))
    ((isUnitVertex_structureSheaf W).isUnitObject (isSymmetricMonoidal_qcohProj hfam W))
    ((hoPullback tY).mapIso i ≪≫ uT tY 2) ((hoPullback tW).mapIso i ≪≫ uT tW 2) e
    (eqToIso (hoPullback_obj_unitSheaf m).symm) (eqToIso (hoPullback_obj_unitSheaf p).symm)
    (eqToIso (hoPullback_obj_unitSheaf q).symm) (hsq hm L) (hsq hp L) (hsq hq L) hadd
    (fun N h0 => ?_) ?_ (fun n x hx τ Z g hg => ?_)
  · have := hN N h0
    have h : eqToHom (hoPullback_obj_unitSheaf tW).symm ≫
        (hoPullback tW).map (N • 𝟙 (unitSheaf S)) ≫
        eqToHom (hoPullback_obj_unitSheaf tW) = N • 𝟙 (unitSheaf W) := by
      rw [(hoPullback tW).map_nsmul, (hoPullback tW).map_id]
      simp
    exact h ▸ (inferInstance : IsIso (eqToHom (hoPullback_obj_unitSheaf tW).symm ≫
      (hoPullback tW).map (N • 𝟙 (unitSheaf S)) ≫ eqToHom (hoPullback_obj_unitSheaf tW)))
  · obtain ⟨n, hn⟩ := hnil
    exact ⟨n, ⟨fun a b => (cancel_mono (uT tY (2 * n)).inv).1 ((hn _).trans (hn _).symm)⟩⟩
  · exact hdet n x hx τ Z g hg

end SatakeTheory.RankOne.LanglandsSpectral
