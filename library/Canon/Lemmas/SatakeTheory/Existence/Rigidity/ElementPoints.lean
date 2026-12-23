import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ElementsPrestack
import Canon.Lemmas.SatakeTheory.Existence.ElementFamilies

/-!
# Elements of a functor as points of an affine scheme

Let `F` be a functor on the points of a prestack in groupoids whose elements are the points of an
affine scheme `Spec A`.  If the elements of `F` at the point of the prestack under a point of
`Spec A` are the points over it of an affine scheme `Spec B`, then the families of `m + 1` elements
are the points of the fibre power of `Spec B` over `Spec A`.

## Main definitions and results

* `SatakeTheory.exists_classifying`: an inverse over the algebras of an equivalence from points to
  elements;
* `SatakeTheory.powerElements`, `SatakeTheory.isEquivalence_powerElements`: the families of elements.
-/

noncomputable section

universe u

open CategoryTheory Opposite DerivedGeometry

namespace SatakeTheory

section Classifying

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k}

variable {E : X.obj ⥤ Type (u + 1)} {P : CommAlgCat.{u} k ⥤ Type u} (T : P.Elements ⥤ E.Elements)
  (hw : (T ⋙ CategoryOfElements.π E) ⋙ X.p = CategoryOfElements.π P)

include hw

private theorem obj_point (y : P.Elements) : X.p.obj (T.obj y).1 = y.1 := Functor.congr_obj hw y

theorem map_point {y z : P.Elements} (g : y ⟶ z) : X.p.map (T.map g).1 =
    eqToHom (obj_point T hw y) ≫ g.1 ≫ eqToHom (obj_point T hw z).symm :=
  Functor.congr_hom hw g

/-- Up to isomorphism over its algebra, every element is the image of a point. -/
theorem exists_point_iso [T.EssSurj] (e : E.Elements) : ∃ (y : P.obj (X.p.obj e.1))
    (i : T.obj ⟨X.p.obj e.1, y⟩ ≅ e), X.p.map i.hom.1 = eqToHom (obj_point T hw _) := by
  let β := T.objPreimage e
  let r : (T.obj β).1 ≅ e.1 := (CategoryOfElements.π E).mapIso (T.objObjPreimageIso e)
  let g : β.1 ≅ X.p.obj e.1 := eqToIso (obj_point T hw β).symm ≪≫ X.p.mapIso r
  let γ : β ≅ ⟨X.p.obj e.1, P.map g.hom β.2⟩ := CategoryOfElements.isoMk _ _ g rfl
  refine ⟨_, (T.mapIso γ).symm ≪≫ T.objObjPreimageIso e, ?_⟩
  refine (X.p.map_comp (T.map γ.inv).1 r.hom).trans
    ((congrArg (· ≫ X.p.map r.hom) (map_point T hw γ.inv)).trans ?_)
  change (eqToHom _ ≫ (X.p.map r.inv ≫ eqToHom (obj_point T hw β)) ≫ eqToHom _) ≫
    X.p.map r.hom = _
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    Iso.map_inv_hom_id, Category.comp_id]

/-- An equivalence of the points of a functor with elements has a strict inverse over the
algebras. -/
theorem exists_classifying [T.IsEquivalence] : ∃ Φ : E.Elements ⥤ P.Elements,
    Φ ⋙ CategoryOfElements.π P = CategoryOfElements.π E ⋙ X.p ∧ T ⋙ Φ = 𝟭 _ ∧ Φ.Full ∧
      Φ.Faithful := by
  choose y i hi using exists_point_iso T hw
  let Y (e : E.Elements) : P.Elements := ⟨X.p.obj e.1, y e⟩
  have hi' (e : E.Elements) : X.p.map (i e).inv.1 = eqToHom (obj_point T hw (Y e)).symm := by
    have h : X.p.map (i e).hom.1 ≫ X.p.map (i e).inv.1 = 𝟙 _ :=
      (X.p.map_comp _ _).symm.trans ((congrArg (fun t => X.p.map t.1) (i e).hom_inv_id).trans
        (X.p.map_id _))
    rw [hi e] at h
    exact (cancel_epi _).1 (h.trans (by rw [eqToHom_trans, eqToHom_refl]))
  have h {e e' : E.Elements} (g : Y e ⟶ Y e') (f : e ⟶ e')
      (hf : T.map g = (i e).hom ≫ f ≫ (i e').inv) : g.1 = X.p.map f.1 := by
    have h := (map_point T hw g).symm.trans ((congrArg (fun t => X.p.map t.1) hf).trans
      ((X.p.map_comp (i e).hom.1 (f.1 ≫ (i e').inv.1)).trans (congrArg₂ (· ≫ ·) (hi e)
        ((X.p.map_comp f.1 (i e').inv.1).trans (congrArg (X.p.map f.1 ≫ ·) (hi' e'))))))
    exact (cancel_mono _).1 ((cancel_epi _).1 h)
  let G {e e' : E.Elements} (f : e ⟶ e') : Y e ⟶ Y e' :=
    T.preimage ((i e).hom ≫ f ≫ (i e').inv)
  have hG {e e' : E.Elements} (f : e ⟶ e') : (G f).1 = X.p.map f.1 := h _ f (T.map_preimage _)
  let Φ : E.Elements ⥤ P.Elements :=
    { obj := Y
      map {e e'} f := CategoryOfElements.homMk _ _ (X.p.map f.1) (hG f ▸ (G f).2)
      map_id e := CategoryOfElements.ext _ _ _ (X.p.map_id _)
      map_comp f g := CategoryOfElements.ext _ _ _ (X.p.map_comp _ _) }
  have hΦ {e e' : E.Elements} (f : e ⟶ e') : Φ.map f = G f :=
    CategoryOfElements.ext _ _ _ (hG f).symm
  refine ⟨Φ, rfl, ?_, ⟨fun {e e'} g => ?_⟩, ⟨fun {e e'} f f' hf => ?_⟩⟩
  · have hobj (z : P.Elements) : Φ.obj (T.obj z) = z := by
      let t : Y (T.obj z) ⟶ z := T.preimage (i (T.obj z)).hom
      have ht : t.1 = eqToHom (obj_point T hw z) := by
        have h := (map_point T hw t).symm.trans ((congrArg (fun t => X.p.map t.1)
          (T.map_preimage (i (T.obj z)).hom)).trans (hi _))
        rw [← cancel_mono (eqToHom (obj_point T hw z).symm),
          ← cancel_epi (eqToHom (obj_point T hw (Y (T.obj z)))), eqToHom_trans, eqToHom_refl]
        exact h.trans (Category.comp_id _).symm
      exact Functor.Elements.ext _ _ (obj_point T hw z) (ht ▸ t.2)
    refine CategoryTheory.Functor.ext hobj fun z w g => (CategoryOfElements.π P).map_injective ?_
    rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
    exact map_point T hw g
  · let f := (i e).inv ≫ T.map g ≫ (i e').hom
    refine ⟨f, CategoryOfElements.ext _ _ _ (h g f ?_).symm⟩
    simp [f]
  · have h' := hf
    rw [hΦ, hΦ] at h'
    have := congrArg T.map h'
    rw [T.map_preimage, T.map_preimage] at this
    simpa using this

end Classifying

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k} {F : X.obj ⥤ Type (u + 1)}
  {A B C : CommAlgCat.{u} k} {i : A ⟶ B}
  (T : (coyoneda.obj (op A)).Elements ⥤ F.Elements)
  (κ : ∀ z : (coyoneda.obj (op A)).Elements, F.obj (T.obj z).1 ≃ {β : B ⟶ z.1 // i ≫ β = z.2})
  (hκ : ∀ {z w : (coyoneda.obj (op A)).Elements} (g : z ⟶ w) (f : F.obj (T.obj z).1),
    (κ w (F.map (T.map g).1 f)).1 = (κ z f).1 ≫ g.1)
  {m : ℕ} {c₀ : A ⟶ C} {c : Fin m → (B ⟶ C)} (hc : ∀ j, i ≫ c j = c₀)

/-- The point of the chart under a point of a power. -/
abbrev basePoint (c₀ : A ⟶ C) : (coyoneda.obj (op C)).Elements ⥤ (coyoneda.obj (op A)).Elements :=
  CategoryOfElements.map (coyoneda.map c₀.op)

/-- The family of elements at a point of a power. -/
def powerFamily (y : (coyoneda.obj (op C)).Elements) :
    Fin (m + 1) → F.obj (T.obj ((basePoint c₀).obj y)).1 :=
  Fin.cons (T.obj ((basePoint c₀).obj y)).2 fun j =>
    (κ _).symm ⟨c j ≫ y.2, (Category.assoc _ _ _).symm.trans (congrArg (· ≫ y.2) (hc j))⟩

include hκ in
theorem map_powerFamily {y z : (coyoneda.obj (op C)).Elements} (g : y ⟶ z) (j : Fin (m + 1)) :
    F.map (T.map ((basePoint c₀).map g)).1 (powerFamily T κ hc y j) = powerFamily T κ hc z j := by
  refine Fin.cases ?_ (fun j => ?_) j
  · exact (T.map ((basePoint c₀).map g)).2
  · refine (κ _).injective (Subtype.ext ((hκ _ _).trans ?_))
    have h (y : (coyoneda.obj (op C)).Elements) :
        (κ _ (powerFamily T κ hc y j.succ)).1 = c j ≫ y.2 :=
      congrArg Subtype.val ((κ _).apply_symm_apply _)
    rw [h, h]
    exact (Category.assoc _ _ _).trans (congrArg (c j ≫ ·) g.2)

theorem powerFamily_succ (y : (coyoneda.obj (op C)).Elements) (j : Fin m) :
    (κ _ (powerFamily T κ hc y j.succ)).1 = c j ≫ y.2 :=
  congrArg Subtype.val ((κ _).apply_symm_apply _)

/-- The families of elements at the points of a power. -/
def powerElements :
    (coyoneda.obj (op C)).Elements ⥤ (elementFamilies F (Fin (m + 1))).Elements where
  obj y := ⟨(T.obj ((basePoint c₀).obj y)).1, powerFamily T κ hc y⟩
  map g := CategoryOfElements.homMk _ _ (T.map ((basePoint c₀).map g)).1
    (funext (map_powerFamily T κ hκ hc g))
  map_id y := CategoryOfElements.ext _ _ _
    (congrArg (fun t => t.1) (((basePoint c₀) ⋙ T).map_id y))
  map_comp f g := CategoryOfElements.ext _ _ _
    (congrArg (fun t => t.1) (((basePoint c₀) ⋙ T).map_comp f g))

theorem isEquivalence_powerElements [T.IsEquivalence]
    (hC : ∀ {R : CommAlgCat.{u} k} (s : A ⟶ R) (β : Fin m → (B ⟶ R)), (∀ j, i ≫ β j = s) →
      ∃! γ : C ⟶ R, c₀ ≫ γ = s ∧ ∀ j, c j ≫ γ = β j) :
    (powerElements T κ hκ hc).IsEquivalence where
  faithful := ⟨fun {y z} f g h => by
    have : (basePoint c₀).map f = (basePoint c₀).map g :=
      T.map_injective (CategoryOfElements.ext _ _ _ (congrArg (fun t => t.1) h))
    exact CategoryOfElements.ext _ _ _ (congrArg (fun t => t.1) this)⟩
  full := ⟨fun {y z} f => by
    let f₀ : T.obj ((basePoint c₀).obj y) ⟶ T.obj ((basePoint c₀).obj z) :=
      CategoryOfElements.homMk _ _ f.1 (congrFun f.2 0)
    let h := T.preimage f₀
    have hf : T.map h = f₀ := T.map_preimage f₀
    have hh : y.2 ≫ h.1 = z.2 := (hC (c₀ ≫ z.2) (fun j => c j ≫ z.2) fun j =>
        (Category.assoc _ _ _).symm.trans (congrArg (· ≫ z.2) (hc j))).unique
      ⟨(Category.assoc _ _ _).symm.trans h.2, fun j => ?_⟩ ⟨rfl, fun j => rfl⟩
    · exact ⟨CategoryOfElements.homMk _ _ h.1 hh, CategoryOfElements.ext _ _ _
        (congrArg (fun t => t.1) hf)⟩
    · have hj : F.map (T.map h).1 (powerFamily T κ hc y j.succ) = powerFamily T κ hc z j.succ :=
        (congrArg (fun t : T.obj _ ⟶ T.obj _ => F.map t.1 _) hf).trans (congrFun f.2 j.succ)
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ h.1)
        (powerFamily_succ T κ hc y j).symm).trans ((hκ h _).symm.trans
          ((congrArg (fun t => (κ _ t).1) hj).trans (powerFamily_succ T κ hc z j))))⟩
  essSurj := ⟨fun e => by
    let e₀ : F.Elements := ⟨e.1, e.2 0⟩
    obtain ⟨⟨R, s⟩, ⟨r⟩⟩ : ∃ z, Nonempty (T.obj z ≅ e₀) := ⟨_, ⟨T.objObjPreimageIso e₀⟩⟩
    let f (j : Fin m) := κ ⟨R, s⟩ (F.map r.inv.1 (e.2 j.succ))
    obtain ⟨γ, ⟨h₀, h⟩, -⟩ := hC s (fun j => (f j).1) fun j => (f j).2
    subst h₀
    refine ⟨⟨R, γ⟩, ⟨CategoryOfElements.isoMk _ _ ((CategoryOfElements.π F).mapIso r)
      (funext fun j => Fin.cases r.hom.2 (fun j => ?_) j)⟩⟩
    have hj : powerFamily T κ hc ⟨R, γ⟩ j.succ = F.map r.inv.1 (e.2 j.succ) :=
      (κ _).injective (Subtype.ext ((powerFamily_succ T κ hc ⟨R, γ⟩ j).trans (h j)))
    refine (congrArg (F.map r.hom.1) hj).trans ?_
    exact (Functor.map_comp_apply F r.inv.1 r.hom.1 _).symm.trans ((congrArg
      (fun t : e₀ ⟶ e₀ => F.map t.1 (e.2 j.succ)) r.inv_hom_id).trans (Functor.map_id_apply F _ _))⟩

end SatakeTheory

end
