/-
Families concentrated in one degree.
-/
import Canon.Lemmas.TensorCat.GradedExtension.GlueTensor

/-!
# Families concentrated in one degree

* `TensorCat.GluingData.single g`: the bimodule category of degree `g` as the families
  concentrated in degree `g`.
* `TensorCat.GluingData.singleTensorIso`: the tensor product of two of them is the product.
-/

noncomputable section

namespace TensorCat

open CategoryTheory CategoryTheory.Limits

open scoped ZeroObject

universe w

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type w} [Group G]
  {M : G → FinBimodCat k C C}

namespace GluingData

instance (g : G) : HasZeroObject (M g).carrier :=
  Limits.hasZeroObject_of_hasFiniteBiproducts _

variable (Γ : GluingData M)

open scoped Classical in
/-- An object of degree `g` as a family. -/
def singleObj (g : G) (x : (M g).carrier) : Γ.Total :=
  ⟨fun j => if h : g = j then h ▸ x else 0⟩

/-- The value in degree `g` of an object of degree `g` as a family. -/
def singleObjIso (g : G) (x : (M g).carrier) : (Γ.singleObj g x).obj g ≅ x :=
  eqToIso (by simp [singleObj])

theorem isZero_singleObj {g j : G} (h : g ≠ j) (x : (M g).carrier) :
    IsZero ((Γ.singleObj g x).obj j) := by
  simp only [singleObj, dif_neg h]
  exact isZero_zero _

open scoped Classical in
/-- The inclusion of the category of degree `g` in the families. -/
def single (g : G) : (M g).carrier ⥤ Γ.Total where
  obj := Γ.singleObj g
  map {x y} f j :=
    if h : g = j then
      h.rec (motive := fun j _ => (Γ.singleObj g x).obj j ⟶ (Γ.singleObj g y).obj j)
        ((Γ.singleObjIso g x).hom ≫ f ≫ (Γ.singleObjIso g y).inv)
    else 0
  map_id x := hom_ext fun j => by
    by_cases h : g = j
    · subst h
      simp
    · exact (Γ.isZero_singleObj h x).eq_of_src _ _
  map_comp f f' := hom_ext fun j => by
    by_cases h : g = j
    · subst h
      simp
    · exact (Γ.isZero_singleObj h _).eq_of_src _ _

/-- The value in degree `g` of the family of an object of degree `g`. -/
def singleSelfIso (g : G) (x : (M g).carrier) : ((Γ.single g).obj x).obj g ≅ x :=
  Γ.singleObjIso g x

@[reassoc (attr := simp)]
theorem single_map_self (g : G) {x y : (M g).carrier} (f : x ⟶ y) :
    (Γ.single g).map f g = (Γ.singleSelfIso g x).hom ≫ f ≫ (Γ.singleSelfIso g y).inv := by
  simp [single]
  rfl

theorem isZero_single {g j : G} (h : g ≠ j) (x : (M g).carrier) :
    IsZero (((Γ.single g).obj x).obj j) :=
  Γ.isZero_singleObj h x

instance (g : G) : (Γ.single g).Faithful where
  map_injective {x y f f'} h := by
    have h' := congrFun h g
    simpa using h'

instance (g : G) : (Γ.single g).Full where
  map_surjective {x y} f := by
    refine ⟨(Γ.singleSelfIso g x).inv ≫ f g ≫ (Γ.singleSelfIso g y).hom, hom_ext fun j => ?_⟩
    by_cases h : g = j
    · subst h
      simp
    · exact (Γ.isZero_single h x).eq_of_src _ _

instance (g : G) : (Γ.single g).Additive where
  map_add {x y f f'} := hom_ext fun j => by
    by_cases h : g = j
    · subst h
      change (Γ.single g).map (f + f') g = (Γ.single g).map f g + (Γ.single g).map f' g
      simp
    · exact (Γ.isZero_single h x).eq_of_src _ _

instance (g : G) : (Γ.single g).Linear k where
  map_smul {x y} f c := hom_ext fun j => by
    by_cases h : g = j
    · subst h
      change (Γ.single g).map (c • f) g = c • (Γ.single g).map f g
      simp
    · exact (Γ.isZero_single h x).eq_of_src _ _

variable {Γ}

/-- The isomorphisms in each degree of an isomorphism of families. -/
@[simps]
def appIso {X Y : Γ.Total} (i : X ≅ Y) (m : G) : X.obj m ≅ Y.obj m where
  hom := i.hom m
  inv := i.inv m
  hom_inv_id := congrFun i.hom_inv_id m
  inv_hom_id := congrFun i.inv_hom_id m

/-- An isomorphism of families from isomorphisms in each degree. -/
@[simps]
def isoMk {X Y : Γ.Total} (i : ∀ m, X.obj m ≅ Y.obj m) : X ≅ Y where
  hom m := (i m).hom
  inv m := (i m).inv

open scoped Classical in
/-- A family that vanishes away from degree `g` is the family of its value there. -/
def isoSingle {X : Γ.Total} {g : G} (h0 : ∀ j, g ≠ j → IsZero (X.obj j)) {x : (M g).carrier}
    (i : x ≅ X.obj g) : (Γ.single g).obj x ≅ X :=
  isoMk fun j => if h : g = j then
      h.rec (motive := fun j _ => ((Γ.single g).obj x).obj j ≅ X.obj j)
        (Γ.singleSelfIso g x ≪≫ i)
    else (Γ.isZero_single h x).iso (h0 j h)

@[simp]
theorem isoSingle_hom_self {X : Γ.Total} {g : G} (h0 : ∀ j, g ≠ j → IsZero (X.obj j))
    {x : (M g).carrier} (i : x ≅ X.obj g) :
    (isoSingle h0 i).hom g = (Γ.singleSelfIso g x).hom ≫ i.hom := by
  simp [isoSingle]

/-- A product vanishes with its first factor. -/
theorem isZero_box_left {g h m : G} (p : g * h = m) {x : (M g).carrier} (hx : IsZero x)
    (y : (M h).carrier) : IsZero (Γ.box p x y) :=
  Functor.map_isZero ((Γ.prod p).functor.functor.flip.obj y) hx

/-- A product vanishes with its second factor. -/
theorem isZero_box_right {g h m : G} (p : g * h = m) (x : (M g).carrier) {y : (M h).carrier}
    (hy : IsZero y) : IsZero (Γ.box p x y) :=
  Functor.map_isZero ((Γ.prod p).functor.functor.obj x) hy

variable [Finite G]

/-- A tensor product vanishes in a degree where all its summands do. -/
theorem isZero_tensorObj {X Y : Γ.Total} {m : G}
    (h : ∀ p : Pairs m, IsZero (Γ.box p.2 (X.obj p.1.1) (Y.obj p.1.2))) :
    IsZero ((Γ.tensorObj X Y).obj m) :=
  (IsZero.iff_id_eq_zero _).2 (tensorObj_hom_ext fun {g h'} p => (h ⟨(g, h'), p⟩).eq_of_src _ _)

/-- An inclusion is an isomorphism when the other summands vanish. -/
theorem isIso_incl (X Y : Γ.Total) {g h m : G} (p : g * h = m)
    (h0 : ∀ q : Pairs m, q ≠ ⟨(g, h), p⟩ → IsZero (Γ.box q.2 (X.obj q.1.1) (Y.obj q.1.2))) :
    IsIso (Γ.incl X Y p) := by
  refine ⟨Γ.proj X Y ⟨(g, h), p⟩, incl_proj_self X Y p, tensorObj_hom_ext fun {a b} q => ?_⟩
  by_cases hq : (⟨(a, b), q⟩ : Pairs m) = ⟨(g, h), p⟩
  · obtain ⟨rfl, rfl⟩ : a = g ∧ b = h := Prod.ext_iff.1 (congrArg Subtype.val hq)
    simp
  · exact (h0 _ hq).eq_of_src _ _

/-- An inclusion is an isomorphism when the first factor is concentrated in its degree. -/
theorem isIso_incl_of_left (X Y : Γ.Total) {g h m : G} (p : g * h = m)
    (hX : ∀ j, g ≠ j → IsZero (X.obj j)) : IsIso (Γ.incl X Y p) := by
  refine isIso_incl X Y p fun ⟨(a, b), q⟩ hq => isZero_box_left q (hX a fun ha => hq ?_) _
  have hb : b = h := mul_left_cancel (a := g) (by rw [p]; exact ha ▸ q)
  exact Subtype.ext (Prod.ext ha.symm hb)

/-- An inclusion is an isomorphism when the second factor is concentrated in its degree. -/
theorem isIso_incl_of_right (X Y : Γ.Total) {g h m : G} (p : g * h = m)
    (hY : ∀ j, h ≠ j → IsZero (Y.obj j)) : IsIso (Γ.incl X Y p) := by
  refine isIso_incl X Y p fun ⟨(a, b), q⟩ hq => isZero_box_right q _ (hY b fun hb => hq ?_)
  have ha : a = g := mul_right_cancel (b := h) (by rw [p]; exact hb ▸ q)
  exact Subtype.ext (Prod.ext ha hb.symm)

instance (X : Γ.Total) {g h m : G} (p : g * h = m) (x : (M g).carrier) :
    IsIso (Γ.incl ((Γ.single g).obj x) X p) :=
  isIso_incl_of_left _ _ p fun _ hj => Γ.isZero_single hj x

instance (X : Γ.Total) {g h m : G} (p : g * h = m) (y : (M h).carrier) :
    IsIso (Γ.incl X ((Γ.single h).obj y) p) :=
  isIso_incl_of_right _ _ p fun _ hj => Γ.isZero_single hj y

variable (Γ) in
/-- The product of two objects is the tensor product of their families in its degree. -/
def singleTensorApp {g h m : G} (p : g * h = m) (x : (M g).carrier) (y : (M h).carrier) :
    Γ.box p x y ≅ (Γ.tensorObj ((Γ.single g).obj x) ((Γ.single h).obj y)).obj m where
  hom := Γ.boxMap p (Γ.singleSelfIso g x).inv (Γ.singleSelfIso h y).inv ≫
    Γ.incl ((Γ.single g).obj x) ((Γ.single h).obj y) p
  inv := inv (Γ.incl ((Γ.single g).obj x) ((Γ.single h).obj y) p) ≫
    Γ.boxMap p (Γ.singleSelfIso g x).hom (Γ.singleSelfIso h y).hom
  hom_inv_id := by simp
  inv_hom_id := by
    rw [Category.assoc, boxMap_comp_assoc, Iso.hom_inv_id, Iso.hom_inv_id]
    simp

variable (Γ) in
/-- The family of a product is the tensor product of the families. -/
def singleTensorIso {g h m : G} (p : g * h = m) (x : (M g).carrier) (y : (M h).carrier) :
    (Γ.single m).obj (Γ.box p x y) ≅ Γ.tensorObj ((Γ.single g).obj x) ((Γ.single h).obj y) :=
  isoSingle (fun j hj => isZero_tensorObj fun q => by
    by_cases hg : g = q.1.1
    · exact isZero_box_right q.2 _ (Γ.isZero_single (fun hh => hj (by
        rw [← p, hg, hh]; exact q.2)) y)
    · exact isZero_box_left q.2 (Γ.isZero_single hg x) _) (Γ.singleTensorApp p x y)

theorem singleTensorApp_naturality {g h m : G} (p : g * h = m) {x x' : (M g).carrier}
    {y y' : (M h).carrier} (f : x ⟶ x') (f' : y ⟶ y') :
    Γ.boxMap p f f' ≫ (Γ.singleTensorApp p x' y').hom =
      (Γ.singleTensorApp p x y).hom ≫
        Γ.tensorHom ((Γ.single g).map f) ((Γ.single h).map f') m := by
  simp [singleTensorApp]

theorem singleTensorIso_naturality {g h m : G} (p : g * h = m) {x x' : (M g).carrier}
    {y y' : (M h).carrier} (f : x ⟶ x') (f' : y ⟶ y') :
    (Γ.single m).map (Γ.boxMap p f f') ≫ (Γ.singleTensorIso p x' y').hom =
      (Γ.singleTensorIso p x y).hom ≫
        Γ.tensorHom ((Γ.single g).map f) ((Γ.single h).map f') :=
  hom_ext fun j => by
    by_cases hj : m = j
    · subst hj
      simp [singleTensorIso, singleTensorApp_naturality]
    · exact (Γ.isZero_single hj _).eq_of_src _ _

end GluingData

end TensorCat

end
