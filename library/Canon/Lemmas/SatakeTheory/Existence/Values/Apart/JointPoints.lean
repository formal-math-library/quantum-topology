import Canon.Lemmas.DerivedGeometry.ClassicalDeRham.CentreAction
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.RestrictPoints

/-!
# Points given by families of images

Let a prestack in groupoids map to several others so that a morphism of its points over a map of
algebras is the same as a family of morphisms of their images over this map.  Then automorphisms of
the points of the other prestacks act on it, and properties of their points restrict it.

## Main definitions and results

* `SatakeTheory.IsJoint`: morphisms of points are families of morphisms of their images.
* `SatakeTheory.IsJoint.restrict`: the points whose images have a property.
* `SatakeTheory.jointCentre`: automorphisms of all points from those of the images.
-/

universe u v

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack

noncomputable section

namespace SatakeTheory

variable {k : Type u} [CommRing k] {Q P : ClassicalPrestack k}

section Image

variable (T : Q.toBasedCategory ⥤ᵇ P.toBasedCategory) {a b c : Q.obj}

/-- A map of the algebras of two points, between those of their images. -/
def imageMap (φ : Q.p.obj a ⟶ Q.p.obj b) : P.p.obj (T.obj a) ⟶ P.p.obj (T.obj b) :=
  eqToHom (T.w_obj a) ≫ φ ≫ eqToHom (T.w_obj b).symm

/-- The images of a morphism lie over its map of algebras. -/
theorem map_p_map (f : a ⟶ b) : P.p.map (T.map f) = imageMap T (Q.p.map f) :=
  CategoryTheory.Functor.congr_hom T.w f

@[simp]
theorem imageMap_id (a : Q.obj) : imageMap T (𝟙 (Q.p.obj a)) = 𝟙 _ := by
  simp [imageMap]

theorem imageMap_comp (φ : Q.p.obj a ⟶ Q.p.obj b) (ψ : Q.p.obj b ⟶ Q.p.obj c) :
    imageMap T (φ ≫ ψ) = imageMap T φ ≫ imageMap T ψ := by
  simp [imageMap]

/-- The image of a morphism that fixes the algebra. -/
theorem map_p_map_of_eq {f : a ⟶ b} {e : Q.p.obj a = Q.p.obj b} (h : Q.p.map f = eqToHom e) :
    P.p.map (T.map f) = eqToHom ((T.w_obj a).trans (e.trans (T.w_obj b).symm)) :=
  (map_p_map T f).trans (by simp [imageMap, h])

end Image

variable {ι : Type v} {P : ι → ClassicalPrestack k}

/-- **Morphisms of points are families of morphisms of their images** over one map of algebras. -/
def IsJoint (T : ∀ i, Q.toBasedCategory ⥤ᵇ (P i).toBasedCategory) : Prop :=
  ∀ ⦃a b : Q.obj⦄ (φ : Q.p.obj a ⟶ Q.p.obj b) (g : ∀ i, (T i).obj a ⟶ (T i).obj b),
    (∀ i, (P i).p.map (g i) = imageMap (T i) φ) → ∃! f : a ⟶ b, Q.p.map f = φ ∧
      ∀ i, (T i).map f = g i

variable (T : ∀ i, Q.toBasedCategory ⥤ᵇ (P i).toBasedCategory)

section Restrict

variable (L : ∀ i, ObjectProperty (P i).obj)

/-- All images of a point have the properties. -/
def jointProperty : ObjectProperty Q.obj := fun a => ∀ i, L i ((T i).obj a)

variable {L} (hL : ∀ i {a b : (P i).obj}, (a ⟶ b) → L i a → L i b)

include hL in
theorem jointProperty_of_hom {a b : Q.obj} (f : a ⟶ b) (h : jointProperty T L a) :
    jointProperty T L b := fun i => hL i ((T i).map f) (h i)

/-- The points all of whose images have the properties. -/
@[reducible] def jointPart : ClassicalPrestack k :=
  restrictPoints Q (jointProperty T L) (jointProperty_of_hom T hL)

/-- The images of these points. -/
@[reducible] def toPart (i : ι) :
    (jointPart T hL).toBasedCategory ⥤ᵇ (restrictPoints (P i) (L i) (hL i)).toBasedCategory :=
  restrictPointsLift ((restrictPointsι Q (jointProperty T L) (jointProperty_of_hom T hL)).comp
    (T i)) fun a => a.property i

variable {T}

/-- **Morphisms of the points with the properties** are families of morphisms of their images. -/
theorem IsJoint.restrict (hT : IsJoint T) : IsJoint (toPart T hL) := fun a b φ g hg => by
  obtain ⟨f, ⟨hf, hf'⟩, hu⟩ := hT (a := a.obj) (b := b.obj) φ (fun i => (g i).hom) hg
  exact ⟨ObjectProperty.homMk f, ⟨hf, fun i => (L i).hom_ext (hf' i)⟩, fun f' ⟨h, h'⟩ =>
    ObjectProperty.hom_ext _ (hu f'.hom ⟨h, fun i => congrArg (·.hom) (h' i)⟩)⟩

end Restrict

section Centre

variable {T} (hT : IsJoint T)

include hT in
theorem existsUnique_jointCentre (γ : ∀ i, (P i).baseCenter) (a : Q.obj) :
    ∃! f : a ⟶ a, Q.p.map f = 𝟙 _ ∧ ∀ i, (T i).map f = (γ i).1.app ((T i).obj a) :=
  hT (𝟙 _) _ fun i => ((γ i).2 _).trans (imageMap_id (T i) a).symm

/-- The automorphism of a point with given images. -/
def jointAut (γ : ∀ i, (P i).baseCenter) (a : Q.obj) : a ⟶ a :=
  (existsUnique_jointCentre hT γ a).choose

theorem map_p_jointAut (γ : ∀ i, (P i).baseCenter) (a : Q.obj) :
    Q.p.map (jointAut hT γ a) = 𝟙 _ :=
  (existsUnique_jointCentre hT γ a).choose_spec.1.1

theorem map_jointAut (γ : ∀ i, (P i).baseCenter) (a : Q.obj) (i : ι) :
    (T i).map (jointAut hT γ a) = (γ i).1.app ((T i).obj a) :=
  (existsUnique_jointCentre hT γ a).choose_spec.1.2 i

include hT in
/-- Morphisms with equal images are equal. -/
theorem IsJoint.hom_ext {a b : Q.obj} {f g : a ⟶ b} (h : Q.p.map f = Q.p.map g)
    (h' : ∀ i, (T i).map f = (T i).map g) : f = g :=
  (hT (Q.p.map g) (fun i => (T i).map g) fun i => map_p_map (T i) g).unique ⟨h, h'⟩
    ⟨rfl, fun _ => rfl⟩

/-- **Automorphisms of all points from those of their images.** -/
def jointCentre : (∀ i, (P i).baseCenter) →* Q.baseCenter where
  toFun γ := ⟨{ app := jointAut hT γ
                naturality := fun a b f => hT.hom_ext
                  ((Q.p.map_comp _ _).trans ((congrArg₂ (· ≫ ·) rfl (map_p_jointAut hT γ b)).trans
                    ((Category.comp_id _).trans ((Category.id_comp _).symm.trans
                      ((congrArg₂ (· ≫ ·) (map_p_jointAut hT γ a).symm rfl).trans
                        (Q.p.map_comp _ _).symm)))))
                  fun i => ((T i).map_comp _ _).trans
                    ((congrArg ((T i).map f ≫ ·) (map_jointAut hT γ b i)).trans
                      (((γ i).1.naturality ((T i).map f)).trans
                        ((congrArg (· ≫ (T i).map f) (map_jointAut hT γ a i).symm).trans
                          ((T i).map_comp _ _).symm))) },
    map_p_jointAut hT γ⟩
  map_one' := Subtype.ext (NatTrans.ext (funext fun a => hT.hom_ext
    ((map_p_jointAut hT 1 a).trans (Q.p.map_id a).symm) fun i =>
      (map_jointAut hT 1 a i).trans ((T i).map_id a).symm))
  map_mul' γ δ := Subtype.ext (NatTrans.ext (funext fun a => hT.hom_ext
    ((map_p_jointAut hT (γ * δ) a).trans ((Q.p.map_comp _ _).trans
      ((congrArg₂ (· ≫ ·) (map_p_jointAut hT δ a) (map_p_jointAut hT γ a)).trans
        (Category.comp_id _))).symm) fun i =>
      (map_jointAut hT (γ * δ) a i).trans (((T i).map_comp _ _).trans
        (congrArg₂ (· ≫ ·) (map_jointAut hT δ a i) (map_jointAut hT γ a i))).symm))

theorem map_jointCentre (γ : ∀ i, (P i).baseCenter) (a : Q.obj) (i : ι) :
    (T i).map ((jointCentre hT γ).1.app a) = (γ i).1.app ((T i).obj a) :=
  map_jointAut hT γ a i

end Centre

end SatakeTheory

end
