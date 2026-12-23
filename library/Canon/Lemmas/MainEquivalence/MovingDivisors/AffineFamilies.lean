import Canon.Lemmas.ClassicalLanglands.BunUnipotent.Algebras
import Canon.Lemmas.MainEquivalence.LineImages.Graphs
import Canon.Lemmas.MainEquivalence.LineImages.TowerCoordinates
import Canon.Lemmas.MainEquivalence.MovingDivisors.ForgottenRoots

/-!
# Families of points of affine spaces

A map from a prestack to a family of affine spaces is a map to its base with elements of the
algebras of the points.  Over an affine scheme such a family is the affine scheme of a free
extension of algebras.

## Main definitions and results

* `SatakeTheory.MainEquivalence.familyCoord`: the elements that belong to a map.
* `SatakeTheory.MainEquivalence.exists_affineTower_lift`: maps with given elements.
* `SatakeTheory.MainEquivalence.exists_vertical`: isomorphisms of maps at a point.
* `SatakeTheory.MainEquivalence.exists_toFreeExtension`: the points of a free extension.
-/

noncomputable section

universe u

open CategoryTheory Opposite DerivedGeometry DerivedGeometry.ClassicalPrestack
open SatakeTheory.OneLabel (based_ext)
open BunUnipotent (IsFreeExtension)

namespace SatakeTheory.MainEquivalence

/-- Functors to elements are given by elements. -/
theorem exists_elements_functor {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {p : D ⥤ E} {p' : C ⥤ E} (Φ : E ⥤ Type*) (G : C ⥤ D) (h : G ⋙ p = p')
    (c : (p' ⋙ Φ).sections) : ∃ F : C ⥤ (p ⋙ Φ).Elements, F ⋙ CategoryOfElements.π _ = G ∧
      ∀ x, F.obj x = ⟨G.obj x, Φ.map (eqToHom (Functor.congr_obj h x).symm) (c.1 x)⟩ := by
  subst h
  exact ⟨{ obj x := ⟨G.obj x, c.1 x⟩, map f := ⟨G.map f, c.2 f⟩,
           map_id x := Subtype.ext (G.map_id x), map_comp f g := Subtype.ext (G.map_comp f g) },
    rfl, fun x => congrArg (Sigma.mk (G.obj x)) (Functor.map_id_apply Φ _ _).symm⟩

variable {k : Type u} [CommRing k] {X Y : ClassicalPrestack k} {S B : CommAlgCat.{u} k}

/-- The structure of an algebra over the base after a map of points. -/
theorem fromBase_comp (G : Y.toBasedCategory ⥤ᵇ X.toBasedCategory)
    (q : X.toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory) (y : Y.obj) :
    fromBase (G.comp q) y = fromBase q (G.obj y) ≫ eqToHom (G.w_obj y) :=
  valueAt_comp G q y

/-- The same for maps between values of a map of points. -/
theorem fromBase_comp_hom (G : Y.toBasedCategory ⥤ᵇ X.toBasedCategory)
    (q : X.toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory) {y y' : Y.obj}
    (m : G.obj y ⟶ G.obj y') : fromBase (G.comp q) y ≫ eqToHom (G.w_obj y).symm ≫ X.p.map m ≫
      eqToHom (G.w_obj y') = fromBase (G.comp q) y' := by
  rw [fromBase_comp, fromBase_comp, ← fromBase_comp_map q m]
  simp

/-- Maps to an affine scheme are determined by maps of algebras. -/
theorem ext_of_fromBase {q q' : X.toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory}
    (h : ∀ a, fromBase q a = fromBase q' a) : q = q' :=
  ext_of_valueAt h

/-- Compatible maps of algebras give a map to an affine scheme. -/
theorem exists_fromBase_eq (f : ∀ a : X.obj, S ⟶ X.p.obj a)
    (hf : ∀ {a b : X.obj} (m : a ⟶ b), f a ≫ X.p.map m = f b) :
    ∃ q : X.toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory, ∀ a, fromBase q a = f a :=
  ⟨toFunctor (F := coyoneda.obj (op S)) f hf, valueAt_toFunctor (F := coyoneda.obj (op S)) f hf⟩

/-- The coordinates of a point are those of its image and one more. -/
theorem eqToHom_affineTowerCoord {d : ℕ} {a : (affineTower X (d + 1)).obj}
    {b : (affineTower X d).obj} {s : (affineTower X d).p.obj b} (h : a = ⟨b, s⟩)
    {R : CommAlgCat.{u} k} (hR : (affineTower X (d + 1)).p.obj a = R)
    (hR' : (affineTower X d).p.obj b = R) :
    (∀ t : Fin d, (eqToHom hR).hom (affineTowerCoord X (d + 1) a t.castSucc) =
        (eqToHom hR').hom (affineTowerCoord X d b t)) ∧
      (eqToHom hR).hom (affineTowerCoord X (d + 1) a (Fin.last d)) = (eqToHom hR').hom s := by
  subst h hR
  refine ⟨fun t => ?_, ?_⟩
  · simp only [affineTowerCoord, Fin.snoc_castSucc]
    rfl
  · simp only [affineTowerCoord, Fin.snoc_last]
    rfl

/-- **Families of points with elements of their algebras.** -/
theorem exists_affineTower_lift (g : Y.toBasedCategory ⥤ᵇ X.toBasedCategory) {d : ℕ}
    (c : Fin d → (Y.p ⋙ forget (CommAlgCat.{u} k)).sections) :
    ∃ l : Y.toBasedCategory ⥤ᵇ (affineTower X d).toBasedCategory, l.comp (affineTowerProj X d) = g ∧
      ∀ y t, (eqToHom (l.w_obj y)).hom (affineTowerCoord X d (l.obj y) t) = (c t).1 y := by
  induction d with
  | zero => exact ⟨g, rfl, fun y t => t.elim0⟩
  | succ d ih =>
    obtain ⟨l, hl, hc⟩ := ih fun t => c t.castSucc
    obtain ⟨F, hF, hF'⟩ := exists_elements_functor (forget (CommAlgCat.{u} k)) l.toFunctor l.w
      (c (Fin.last d))
    let l' : Y.toBasedCategory ⥤ᵇ (affineTower X (d + 1)).toBasedCategory :=
      ⟨F, (congrArg (· ⋙ (affineTower X d).p) hF).trans l.w⟩
    have h : l'.comp (timesFunctorProj (affineTower X d) _) = l := based_ext hF
    refine ⟨l', (congrArg (fun f => f.comp (affineTowerProj X d)) h).trans hl, fun y => ?_⟩
    obtain ⟨h₁, h₂⟩ := eqToHom_affineTowerCoord (hF' y) (l'.w_obj y) (l.w_obj y)
    refine Fin.lastCases (h₂.trans ?_) fun t => (h₁ t).trans (hc y t)
    exact (congrArg (fun φ => φ.hom ((c (Fin.last d)).1 y))
      (eqToHom_trans (l.w_obj y).symm (l.w_obj y)) :)

/-- The elements that belong to the values of a family. -/
def familyCoord {d : ℕ} (F : Y.toBasedCategory ⥤ᵇ (affineTower X d).toBasedCategory) (y : Y.obj)
    (t : Fin d) : Y.p.obj y :=
  (eqToHom (F.w_obj y)).hom (affineTowerCoord X d (F.obj y) t)

/-- The elements are natural. -/
theorem map_familyCoord {d : ℕ} (F : Y.toBasedCategory ⥤ᵇ (affineTower X d).toBasedCategory)
    {y y' : Y.obj} (f : y ⟶ y') (t : Fin d) :
    (Y.p.map f).hom (familyCoord F y t) = familyCoord F y' t := by
  have h := Functor.congr_hom F.w f
  have h' : eqToHom (F.w_obj y) ≫ Y.p.map f =
      (affineTower X d).p.map (F.map f) ≫ eqToHom (F.w_obj y') := by
    rw [show (affineTower X d).p.map (F.map f) = _ from h]
    simp
  refine (congrArg (fun φ => φ.hom (affineTowerCoord X d (F.obj y) t)) h' :).trans ?_
  exact congrArg (eqToHom (F.w_obj y')).hom (map_affineTowerCoord (F.map f) t)

/-- The elements of a composite. -/
theorem familyCoord_comp {d : ℕ} {Z : ClassicalPrestack k}
    (G : Z.toBasedCategory ⥤ᵇ Y.toBasedCategory)
    (F : Y.toBasedCategory ⥤ᵇ (affineTower X d).toBasedCategory) (z : Z.obj) (t : Fin d) :
    familyCoord (G.comp F) z t = (eqToHom (G.w_obj z)).hom (familyCoord F (G.obj z) t) :=
  (congrArg (fun φ => φ.hom (affineTowerCoord X d (F.obj (G.obj z)) t))
    (eqToHom_trans (F.w_obj (G.obj z)) (G.w_obj z)) :).symm

/-- Maps of the base do not change the elements. -/
theorem familyCoord_affineTowerMap (f : X.toBasedCategory ⥤ᵇ Y.toBasedCategory) {d : ℕ}
    (a : (affineTower X d).obj) (t : Fin d) :
    familyCoord (affineTowerMap f d) a t = affineTowerCoord X d a t := by
  induction d with
  | zero => exact t.elim0
  | succ d ih =>
    obtain ⟨h₁, h₂⟩ := eqToHom_affineTowerCoord (a := (affineTowerMap f (d + 1)).obj a) rfl
      ((affineTowerMap f (d + 1)).w_obj a) ((affineTowerMap f d).w_obj a.1)
    refine Fin.lastCases (h₂.trans ?_) (fun t => (h₁ t).trans ((ih a.1 t).trans ?_)) t
    · simp only [affineTowerCoord, Fin.snoc_last]
      have h := eqToHom_app (affineTowerMap f d).w.symm a.1
      refine (congrArg (fun φ => (eqToHom ((affineTowerMap f d).w_obj a.1)).hom (φ.hom a.2))
        h :).trans ?_
      exact (congrArg (fun φ => φ.hom a.2) (eqToHom_trans ((affineTowerMap f d).w_obj a.1).symm
        ((affineTowerMap f d).w_obj a.1)) :)
    · simp only [affineTowerCoord, Fin.snoc_castSucc]

/-- The elements of composites with maps of the base. -/
theorem familyCoord_comp_affineTowerMap {d : ℕ} {Z : ClassicalPrestack k}
    (G : Z.toBasedCategory ⥤ᵇ (affineTower X d).toBasedCategory)
    (f : X.toBasedCategory ⥤ᵇ Y.toBasedCategory) (z : Z.obj) (t : Fin d) :
    familyCoord (G.comp (affineTowerMap f d)) z t = familyCoord G z t :=
  (familyCoord_comp _ _ _ _).trans (congrArg _ (familyCoord_affineTowerMap f _ t))

/-- **Maps between the values of two families** at a point. -/
theorem exists_vertical {d : ℕ} {F F' : Y.toBasedCategory ⥤ᵇ (affineTower X d).toBasedCategory}
    {y : Y.obj} (g : (F.comp (affineTowerProj X d)).obj y ⟶ (F'.comp (affineTowerProj X d)).obj y)
    (hg : X.p.IsHomLift (𝟙 (Y.p.obj y)) g) (h : ∀ t, familyCoord F y t = familyCoord F' y t) :
    ∃ m : F.obj y ⟶ F'.obj y, (affineTower X d).p.IsHomLift (𝟙 (Y.p.obj y)) m := by
  have e := (F.w_obj y).trans (F'.w_obj y).symm
  obtain ⟨f, -, hf⟩ := exists_affineTower_hom (y := F.obj y) (y' := F'.obj y) (eqToHom e) g
    (IsHomLift.of_fac' X.p _ _ ((affineTowerProj X d).w_obj _) ((affineTowerProj X d).w_obj _)
      ((@IsHomLift.fac' _ _ _ _ X.p _ _ _ _ (𝟙 (Y.p.obj y)) g hg).trans (by simp; rfl))) fun t => by
      have h' := congrArg (eqToHom (F'.w_obj y).symm).hom (h t)
      refine (congrArg (fun φ => φ.hom (affineTowerCoord X d (F.obj y) t))
        (eqToHom_trans (F.w_obj y) (F'.w_obj y).symm) :).symm.trans (h'.trans ?_)
      exact (congrArg (fun φ => φ.hom (affineTowerCoord X d (F'.obj y) t))
        (eqToHom_trans (F'.w_obj y) (F'.w_obj y).symm) :)
  exact ⟨f, IsHomLift.of_fac' _ _ _ (F.w_obj y) (F'.w_obj y) (by simp [hf])⟩

/-- **The points of a free extension** are those of a family of affine spaces. -/
theorem exists_toFreeExtension {j : S ⟶ B} {d : ℕ} {x : Fin d → B} (hx : IsFreeExtension j x)
    (q : X.toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory) :
    ∃ θ : (affineTower X d).toBasedCategory ⥤ᵇ (affineBase B).toBasedCategory,
      ∀ a, j ≫ fromBase θ a = fromBase ((affineTowerProj X d).comp q) a ∧
        ∀ t, (fromBase θ a).hom (x t) = affineTowerCoord X d a t := by
  choose h hh hu using fun a => hx _ (fromBase ((affineTowerProj X d).comp q) a)
    (affineTowerCoord X d a)
  obtain ⟨θ, hθ⟩ := exists_fromBase_eq h fun {a b} m => hu b _ ⟨(Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (hh a).1).trans (fromBase_comp_map _ m)), fun t =>
      (congrArg ((affineTower X d).p.map m).hom ((hh a).2 t)).trans (map_affineTowerCoord m t)⟩
  exact ⟨θ, fun a => hθ a ▸ hh a⟩

/-- A point of an affine scheme is given by its map of algebras. -/
theorem obj_eq_fromBase (q : X.toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory) (a : X.obj) :
    q.obj a = ⟨X.p.obj a, fromBase q a⟩ := by
  have key {u : (affineBase S).obj} {R : CommAlgCat.{u} k} (h : (affineBase S).p.obj u = R) :
      u = ⟨R, u.2 ≫ eqToHom h⟩ := by
    subst h
    exact congrArg (Sigma.mk u.1) (Category.comp_id _).symm
  exact key (q.w_obj a)

/-- Maps of algebras under `B` are maps of points of the affine scheme of `B`. -/
def affineHom {R R' : CommAlgCat.{u} k} {f : B ⟶ R} {g : B ⟶ R'} (φ : R ⟶ R') (h : f ≫ φ = g) :
    @Quiver.Hom (affineBase B).obj _ ⟨R, f⟩ ⟨R', g⟩ :=
  ⟨φ, h⟩

/-- Maps between the points of an affine scheme of a family. -/
theorem exists_hom_affineBase (q : X.toBasedCategory ⥤ᵇ (affineBase B).toBasedCategory)
    {a a' : X.obj} {φ : X.p.obj a ⟶ X.p.obj a'} (h : fromBase q a ≫ φ = fromBase q a') :
    ∃ g : q.obj a ⟶ q.obj a', (affineBase B).p.IsHomLift φ g := by
  rw [obj_eq_fromBase q a, obj_eq_fromBase q a']
  exact ⟨affineHom φ h, IsHomLift.map (affineBase B).p (affineHom φ h)⟩

/-- Maps of points of an affine scheme are determined by the maps of algebras. -/
instance faithful_affineBase (S : CommAlgCat.{u} k) : (affineBase S).p.Faithful :=
  inferInstanceAs (CategoryOfElements.π _).Faithful

/-- Maps of points of a family of affine spaces are determined by the maps of algebras. -/
instance faithful_affineTower [X.p.Faithful] (d : ℕ) : (affineTower X d).p.Faithful :=
  (show (affineTowerProj X d).toFunctor ⋙ X.p = (affineTower X d).p from (affineTowerProj X d).w) ▸
    inferInstance

/-- Points of a family of affine spaces with given elements. -/
theorem exists_affineTower_of_fromBase (q : X.toBasedCategory ⥤ᵇ (affineBase B).toBasedCategory)
    (a : X.obj) {d : ℕ} (c : Fin d → X.p.obj a) : ∃ (e : (affineTower (affineBase B) d).obj)
      (he : (affineTower (affineBase B) d).p.obj e = X.p.obj a),
      fromBase (affineTowerProj (affineBase B) d) e ≫ eqToHom he = fromBase q a ∧
        ∀ t, (eqToHom he).hom (affineTowerCoord (affineBase B) d e t) = c t := by
  obtain ⟨e, he, h, hc⟩ :=
    exists_affineTower (X := affineBase B) (d := d) ⟨X.p.obj a, fromBase q a⟩ c
  have key {u u' : (affineBase B).obj} (h : u = u') {R : CommAlgCat.{u} k}
      (hu : (affineBase B).p.obj u = R) (hu' : (affineBase B).p.obj u' = R) :
      fromBase (BasedFunctor.id _) u ≫ eqToHom hu =
        fromBase (BasedFunctor.id _) u' ≫ eqToHom hu' := by
    subst h
    rfl
  have h₁ := key h (((affineTowerProj (affineBase B) d).w_obj e).trans he) rfl
  have h₂ := fromBase_comp (affineTowerProj (affineBase B) d) (BasedFunctor.id _) e
  refine ⟨e, he, (congrArg (· ≫ eqToHom he) h₂).trans ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (eqToHom_trans _ _)).trans (h₁.trans ?_))), hc⟩
  exact (Category.comp_id _).trans (Category.comp_id _)

/-- The structure over the base is given by maps from the universal point. -/
theorem fromBase_eq (q : X.toBasedCategory ⥤ᵇ (affineBase B).toBasedCategory) {a : X.obj}
    (f : basePoint B ⟶ q.obj a) {φ : B ⟶ X.p.obj a} (hf : (affineBase B).p.IsHomLift φ f) :
    fromBase q a = φ := by
  have h := @IsHomLift.fac' _ _ _ _ (affineBase B).p _ _ _ _ φ f hf
  have key {a b c : CommAlgCat.{u} k} (h : a = a) (φ : a ⟶ b) (h' : b = c) (h'' : c = b) :
      (eqToHom h ≫ φ ≫ eqToHom h') ≫ eqToHom h'' = φ := by simp
  exact (fromBase_comp q (BasedFunctor.id _) a).trans ((congrArg (· ≫ eqToHom (q.w_obj a))
    ((fromBase_comp_map (BasedFunctor.id (affineBase B).toBasedCategory) f).symm.trans
      ((Category.id_comp _).trans h))).trans (key _ _ _ _))

/-- Maps from the universal point. -/
theorem exists_hom_basePoint (q : X.toBasedCategory ⥤ᵇ (affineBase B).toBasedCategory) (a : X.obj) :
    ∃ f : basePoint B ⟶ q.obj a, (affineBase B).p.IsHomLift (fromBase q a) f := by
  rw [obj_eq_fromBase q a]
  exact ⟨affineHom _ (Category.id_comp _), IsHomLift.map (affineBase B).p (affineHom _ _)⟩

/-- The map of algebras of a map of affine schemes. -/
def affineMap (f : (affineBase B).toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory) : S ⟶ B :=
  fromBase f (basePoint B)

/-- The structure over the base of the points of an affine scheme. -/
theorem fromBase_comp_affine (q : X.toBasedCategory ⥤ᵇ (affineBase B).toBasedCategory)
    (f : (affineBase B).toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory) (a : X.obj) :
    fromBase (q.comp f) a = affineMap f ≫ fromBase q a := by
  let m : basePoint B ⟶ q.obj a := affineHom (q.obj a).2 (Category.id_comp _)
  rw [fromBase_comp]
  exact (congrArg (· ≫ _) (fromBase_comp_map f m).symm).trans (Category.assoc _ _ _)

end SatakeTheory.MainEquivalence

end
