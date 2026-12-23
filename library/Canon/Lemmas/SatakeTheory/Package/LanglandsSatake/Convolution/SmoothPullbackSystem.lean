import Canon.LanglandsSatake.PullbackComparison
import Canon.Lemmas.LanglandsSatake.Convolution.GradedClasses
import Canon.Lemmas.LanglandsSatake.Convolution.SmoothSpaces
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.InverseImageIdentity
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.InverseImage.PullbackComposition

/-!
# Inverse images of D-modules along smooth maps form a system

Inverse images of D-modules along smooth maps of smooth spaces are exact, their composition
isomorphisms are associative, and so, tensoring with the transfer bimodule of an identity being
an equivalence, there is one comparison for identities compatible with composition.

## Main definitions

* `LanglandsSatake.smoothPullbackSystem`.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits DerivedGeometry ClassicalLanglands
  SatakePackage.ClassicalLanglands Opposite

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

/-- The D-modules on a smooth space. -/
abbrev SmoothSpace.Modules {k : Type u} [Field k] (P : SmoothSpace k) :=
  SheafOfModules.{u} (differentialOperatorSheaf P.toOver)

section Sheaves

/-! The two properties of abelian presheaves in the instance that the modules on a smooth space are
an abelian category. With these names the instance is the same term in the types of definitions
and of theorems, so that its spellings need not be compared. -/

variable {k : Type u} [Field k] (P : SmoothSpace k)

/-- Abelian presheaves on a smooth space have sheafifications. -/
theorem hasSheafify_smooth :
    HasSheafify (Opens.grothendieckTopology P.toOver.left) AddCommGrpCat.{u} :=
  inferInstance

/-- Local bijections of abelian presheaves on a smooth space become isomorphisms. -/
theorem wEqualsLocallyBijective_smooth :
    (Opens.grothendieckTopology P.toOver.left).WEqualsLocallyBijective AddCommGrpCat.{u} :=
  inferInstance

end Sheaves

section Raw

variable {k : Type u} [Field k] [CharZero k] {R Q P W : Over (Spec (CommRingCat.of k))}
  [Smooth Q.hom] [Smooth P.hom] [Smooth W.hom]

/-- The inverses of the composition isomorphisms are associative. -/
theorem transferPullbackCompIso_inv_assoc (r : R ⟶ Q) (s : Q ⟶ P) (t : P ⟶ W)
    (Z : SheafOfModules.{u} (differentialOperatorSheaf W)) :
    (transferPullbackCompIso (r ≫ s) t).inv.app Z ≫
        (transferPullbackCompIso r s).inv.app ((transferBimodule t).sheafTensorOnSheaves.obj Z) =
      (transferPullbackCongr (Category.assoc r s t)).hom.app Z ≫
        (transferPullbackCompIso r (s ≫ t)).inv.app Z ≫
          (transferBimodule r).sheafTensorOnSheaves.map
            ((transferPullbackCompIso s t).inv.app Z) := by
  let e₁ := (transferBimodule r).sheafTensorOnSheaves.mapIso
    ((transferPullbackCompIso s t).app Z) ≪≫ (transferPullbackCompIso r (s ≫ t)).app Z
  let e₂ := (transferPullbackCompIso r s).app ((transferBimodule t).sheafTensorOnSheaves.obj Z) ≪≫
    (transferPullbackCompIso (r ≫ s) t).app Z ≪≫ (transferPullbackCongr (Category.assoc r s t)).app
        Z
  have he : e₁ = e₂ := Iso.ext (transferPullbackCompIso_assoc r s t Z)
  have hi : e₁.inv = e₂.inv := congrArg Iso.inv he
  simp only [e₁, e₂, Iso.trans_inv, Functor.mapIso_inv, Iso.app_inv, Category.assoc] at hi
  exact ((transferPullbackCongr (Category.assoc r s t)).hom_inv_id_app_assoc Z _).symm.trans
    (congrArg ((transferPullbackCongr (Category.assoc r s t)).hom.app Z ≫ ·) hi.symm)

omit [Smooth Q.hom] [Smooth P.hom] [Smooth W.hom] [CharZero k] in
/-- Identities put into an equation of componentwise composites. -/
theorem id_app_comp_app_comp_map {A B C D : Type*} [Category* A] [Category* B] [Category* C]
    [Category* D] {T : A ⥤ B} {S : B ⥤ C} {R : C ⥤ D} {U V : A ⥤ D} {W₁ : B ⥤ D} {X₁ : A ⥤ C}
    (i : U ⟶ U) (a : U ⟶ T ⋙ W₁) (j : W₁ ⟶ W₁) (b : W₁ ⟶ S ⋙ R) (w : U ⟶ V) (c : V ⟶ X₁ ⋙ R)
    (l : X₁ ⟶ X₁) (d : X₁ ⟶ T ⋙ S) (Z : A) (hi : i = 𝟙 U) (hj : j = 𝟙 W₁) (hl : l = 𝟙 X₁)
    (h : a.app Z ≫ b.app (T.obj Z) = w.app Z ≫ c.app Z ≫ R.map (d.app Z)) :
    (i.app Z ≫ a.app Z) ≫ j.app (T.obj Z) ≫ b.app (T.obj Z) =
      (w.app Z ≫ c.app Z) ≫ R.map (l.app Z ≫ d.app Z) := by
  subst hi hj hl
  exact (congrArg₂ (· ≫ ·) (Category.id_comp (a.app Z))
    (Category.id_comp (b.app (T.obj Z)))).trans (h.trans ((Category.assoc _ _ _).symm.trans
      (congrArg (fun q => (w.app Z ≫ c.app Z) ≫ R.map q) (Category.id_comp (d.app Z)).symm)))

omit [CharZero k] [Smooth Q.hom] [Smooth P.hom] in
/-- The congruence along an equation of a map with itself is the identity. -/
theorem transferPullbackCongr_hom_self (f : Q ⟶ P) (e : f = f) :
    (transferPullbackCongr e).hom = 𝟙 _ := by
  rw [transferPullbackCongr_refl]
  rfl

/-- The associativity for named composites. -/
theorem transferPullbackCompIso_inv_assoc' (r : R ⟶ Q) (s : Q ⟶ P) (t : P ⟶ W) {rs : R ⟶ P}
    {st : Q ⟶ W} {rst : R ⟶ W} (e₁ : r ≫ s = rs) (e₂ : s ≫ t = st) (e₃ : rs ≫ t = rst)
    (e₄ : r ≫ st = rst) (Z : SheafOfModules.{u} (differentialOperatorSheaf W)) :
    ((transferPullbackCongr e₃.symm).hom.app Z ≫ (transferPullbackCompIso rs t).inv.app Z) ≫
        (transferPullbackCongr e₁.symm).hom.app ((transferBimodule t).sheafTensorOnSheaves.obj Z) ≫
          (transferPullbackCompIso r s).inv.app ((transferBimodule t).sheafTensorOnSheaves.obj Z) =
      ((transferPullbackCongr e₄.symm).hom.app Z ≫ (transferPullbackCompIso r st).inv.app Z) ≫
        (transferBimodule r).sheafTensorOnSheaves.map
          ((transferPullbackCongr e₂.symm).hom.app Z ≫
            (transferPullbackCompIso s t).inv.app Z) := by
  subst e₁ e₂ e₃
  exact id_app_comp_app_comp_map (transferPullbackCongr rfl).hom
    (transferPullbackCompIso (r ≫ s) t).inv (transferPullbackCongr rfl).hom
    (transferPullbackCompIso r s).inv (transferPullbackCongr (Category.assoc r s t)).hom
    (transferPullbackCompIso r (s ≫ t)).inv (transferPullbackCongr rfl).hom
    (transferPullbackCompIso s t).inv Z (transferPullbackCongr_hom_self _ _)
    (transferPullbackCongr_hom_self _ _) (transferPullbackCongr_hom_self _ _)
    (transferPullbackCompIso_inv_assoc r s t Z)

omit [Smooth Q.hom] in
/-- The congruence, followed by the inverse of the composition isomorphism, is an isomorphism. -/
theorem exists_transferPullbackCompareIso (g : Q ⟶ P) (f : P ⟶ W) {h : Q ⟶ W} (e : g ≫ f = h) :
    ∃ c : (transferBimodule h).sheafTensorOnSheaves ≅
        (transferBimodule f).sheafTensorOnSheaves ⋙ (transferBimodule g).sheafTensorOnSheaves,
      c.hom = (transferPullbackCongr e.symm).hom ≫ (transferPullbackCompIso g f).inv :=
  ⟨transferPullbackCongr e.symm ≪≫ (transferPullbackCompIso g f).symm, Iso.trans_hom _ _⟩

/-- The inverse image along a composite is the composite of the inverse images: the congruence
followed by the inverse of the composition isomorphism, through `Classical.choose` so that it is
not unfolded. -/
def transferPullbackCompareIso (g : Q ⟶ P) (f : P ⟶ W) {h : Q ⟶ W} (e : g ≫ f = h) :
    (transferBimodule h).sheafTensorOnSheaves ≅
      (transferBimodule f).sheafTensorOnSheaves ⋙ (transferBimodule g).sheafTensorOnSheaves :=
  (exists_transferPullbackCompareIso g f e).choose

omit [Smooth Q.hom] in
theorem transferPullbackCompareIso_hom (g : Q ⟶ P) (f : P ⟶ W) {h : Q ⟶ W} (e : g ≫ f = h) :
    (transferPullbackCompareIso g f e).hom =
      (transferPullbackCongr e.symm).hom ≫ (transferPullbackCompIso g f).inv := by
  exact (exists_transferPullbackCompareIso g f e).choose_spec

omit [Smooth Q.hom] [Smooth P.hom] [Smooth W.hom] [CharZero k] in
/-- Componentwise composites in the associativity. -/
theorem comp_app_comp_map {A B C D : Type*} [Category* A] [Category* B] [Category* C]
    [Category* D] {T : A ⥤ B} {S : B ⥤ C} {R : C ⥤ D} {U₁ U₂ V₁ : A ⥤ D} {W₁ W₂ : B ⥤ D}
    {X₁ X₂ : A ⥤ C} (a : U₁ ⟶ U₂) (b : U₂ ⟶ T ⋙ W₁) (c : W₁ ⟶ W₂) (d : W₂ ⟶ S ⋙ R)
    (e : U₁ ⟶ V₁) (f : V₁ ⟶ X₁ ⋙ R) (g : X₁ ⟶ X₂) (i : X₂ ⟶ T ⋙ S) (Z : A)
    (h : (a.app Z ≫ b.app Z) ≫ c.app (T.obj Z) ≫ d.app (T.obj Z) =
      (e.app Z ≫ f.app Z) ≫ R.map (g.app Z ≫ i.app Z)) :
    (a ≫ b).app Z ≫ (c ≫ d).app (T.obj Z) = (e ≫ f).app Z ≫ R.map ((g ≫ i).app Z) :=
  h

/-- The comparisons of composites are associative. -/
theorem transferPullbackCompareIso_assoc (r : R ⟶ Q) (s : Q ⟶ P) (t : P ⟶ W) {rs : R ⟶ P}
    {st : Q ⟶ W} {rst : R ⟶ W} (e₁ : r ≫ s = rs) (e₂ : s ≫ t = st) (e₃ : rs ≫ t = rst)
    (e₄ : r ≫ st = rst) (Z : SheafOfModules.{u} (differentialOperatorSheaf W)) :
    (transferPullbackCompareIso rs t e₃).hom.app Z ≫
        (transferPullbackCompareIso r s e₁).hom.app
            ((transferBimodule t).sheafTensorOnSheaves.obj Z) =
      (transferPullbackCompareIso r st e₄).hom.app Z ≫
        (transferBimodule r).sheafTensorOnSheaves.map
            ((transferPullbackCompareIso s t e₂).hom.app Z) := by
  rw [transferPullbackCompareIso_hom, transferPullbackCompareIso_hom,
    transferPullbackCompareIso_hom, transferPullbackCompareIso_hom]
  exact comp_app_comp_map (transferPullbackCongr e₃.symm).hom (transferPullbackCompIso rs t).inv
    (transferPullbackCongr e₁.symm).hom (transferPullbackCompIso r s).inv
    (transferPullbackCongr e₄.symm).hom (transferPullbackCompIso r st).inv
    (transferPullbackCongr e₂.symm).hom (transferPullbackCompIso s t).inv Z
        (transferPullbackCompIso_inv_assoc' r s t e₁ e₂ e₃ e₄ Z)

omit [Smooth Q.hom] [Smooth P.hom] [Smooth W.hom] [CharZero k] in
/-- The inverse image along an identity is an equivalence. -/
theorem isEquivalence_transferPullback_id (X : Over (Spec (CommRingCat.of k))) :
    (transferBimodule (𝟙 X)).sheafTensorOnSheaves.IsEquivalence :=
  Functor.isEquivalence_of_iso (sheafTensorTransferIdIso X).symm

end Raw

section Identity

variable {k : Type u} [Field k] [CharZero k] {P W : Over (Spec (CommRingCat.of k))}
  [Smooth P.hom] [Smooth W.hom]

attribute [local instance] isEquivalence_transferPullback_id

/-- The inverse of the comparison for an identity. -/
def transferPullbackIdHom (Z : SheafOfModules.{u} (differentialOperatorSheaf P)) :
    Z ⟶ (transferBimodule (𝟙 P)).sheafTensorOnSheaves.obj Z :=
  (transferBimodule (𝟙 P)).sheafTensorOnSheaves.preimage
    ((transferPullbackCompareIso (𝟙 P) (𝟙 P) (Category.id_comp _)).hom.app Z)

theorem map_transferPullbackIdHom (Z : SheafOfModules.{u} (differentialOperatorSheaf P)) :
    (transferBimodule (𝟙 P)).sheafTensorOnSheaves.map (transferPullbackIdHom Z) =
      (transferPullbackCompareIso (𝟙 P) (𝟙 P) (Category.id_comp _)).hom.app Z :=
  Functor.map_preimage _ _

theorem transferPullbackIdHom_naturality {Z Z' : SheafOfModules.{u} (differentialOperatorSheaf P)}
    (g : Z ⟶ Z') :
    g ≫ transferPullbackIdHom Z' =
      transferPullbackIdHom Z ≫ (transferBimodule (𝟙 P)).sheafTensorOnSheaves.map g := by
  apply (transferBimodule (𝟙 P)).sheafTensorOnSheaves.map_injective
  simp only [Functor.map_comp, map_transferPullbackIdHom]
  exact (transferPullbackCompareIso (𝟙 P) (𝟙 P) (Category.id_comp _)).hom.naturality g

theorem isIso_transferPullbackIdHom (Z : SheafOfModules.{u} (differentialOperatorSheaf P)) :
    IsIso (transferPullbackIdHom Z) := by
  have : IsIso ((transferBimodule (𝟙 P)).sheafTensorOnSheaves.map (transferPullbackIdHom Z)) := by
    rw [map_transferPullbackIdHom]
    infer_instance
  exact isIso_of_fully_faithful (transferBimodule (𝟙 P)).sheafTensorOnSheaves _

/-- **The comparison for an identity.** -/
def transferPullbackIdIso (P : Over (Spec (CommRingCat.of k))) [Smooth P.hom] :
    (transferBimodule (𝟙 P)).sheafTensorOnSheaves ≅ 𝟭 _ :=
  (NatIso.ofComponents
    (fun Z => @asIso _ _ _ _ (transferPullbackIdHom Z) (isIso_transferPullbackIdHom Z))
    fun g => transferPullbackIdHom_naturality g).symm

theorem transferPullbackIdHom_idIso (Z : SheafOfModules.{u} (differentialOperatorSheaf P)) :
    transferPullbackIdHom Z ≫ (transferPullbackIdIso P).hom.app Z = 𝟙 Z :=
  (@asIso _ _ _ _ (transferPullbackIdHom Z) (isIso_transferPullbackIdHom Z)).hom_inv_id

theorem transferPullbackIdHom_obj (Z : SheafOfModules.{u} (differentialOperatorSheaf P)) :
    transferPullbackIdHom ((transferBimodule (𝟙 P)).sheafTensorOnSheaves.obj Z) =
      (transferPullbackCompareIso (𝟙 P) (𝟙 P) (Category.id_comp _)).hom.app Z := by
  have := isIso_transferPullbackIdHom Z
  rw [← map_transferPullbackIdHom, ← cancel_epi (transferPullbackIdHom Z)]
  exact transferPullbackIdHom_naturality (transferPullbackIdHom Z)

omit [Smooth P.hom] in
/-- The right unit law. -/
theorem transferPullbackCompareIso_id_right (f : P ⟶ W)
    (Z : SheafOfModules.{u} (differentialOperatorSheaf W)) :
    (transferPullbackCompareIso f (𝟙 W) (Category.comp_id f)).hom.app Z =
      (transferBimodule f).sheafTensorOnSheaves.map (transferPullbackIdHom Z) := by
  have h := transferPullbackCompareIso_assoc f (𝟙 W) (𝟙 W) (Category.comp_id f)
    (Category.id_comp (𝟙 W)) (Category.comp_id f) (Category.comp_id f) Z
  rw [cancel_epi, ← transferPullbackIdHom_obj] at h
  have := isIso_transferPullbackIdHom Z
  rw [← cancel_mono ((transferBimodule f).sheafTensorOnSheaves.map
    ((transferBimodule (𝟙 W)).sheafTensorOnSheaves.map (transferPullbackIdHom Z)))]
  refine ((transferPullbackCompareIso f (𝟙 W) (Category.comp_id f)).hom.naturality
    (transferPullbackIdHom Z)).symm.trans ?_
  rw [h, ← Functor.map_comp, ← Functor.map_comp, transferPullbackIdHom_naturality]

/-- The left unit law. -/
theorem transferPullbackCompareIso_id_left (f : P ⟶ W)
    (Z : SheafOfModules.{u} (differentialOperatorSheaf W)) :
    (transferPullbackCompareIso (𝟙 P) f (Category.id_comp f)).hom.app Z =
      transferPullbackIdHom ((transferBimodule f).sheafTensorOnSheaves.obj Z) := by
  have h := transferPullbackCompareIso_assoc (𝟙 P) (𝟙 P) f (Category.id_comp (𝟙 P))
    (Category.id_comp f) (Category.id_comp f) (Category.id_comp f) Z
  rw [cancel_epi, ← map_transferPullbackIdHom] at h
  exact ((transferBimodule (𝟙 P)).sheafTensorOnSheaves.map_injective h).symm

omit [Smooth P.hom] [Smooth W.hom] [CharZero k] in
/-- A left unit law on components. -/
theorem app_comp_app_eq_eqToHom {A B : Type*} [Category* A] [Category* B] {F : A ⥤ B}
    {G : B ⥤ B} (a : F ⟶ F ⋙ G) (b : G ⟶ 𝟭 B) (Z : A) {i : F.obj Z ⟶ G.obj (F.obj Z)}
    (ha : a.app Z = i) (hb : i ≫ b.app (F.obj Z) = 𝟙 _) (q : F.obj Z = F.obj Z) :
    a.app Z ≫ b.app (F.obj Z) = eqToHom q := by
  subst ha
  exact hb

omit [Smooth P.hom] [Smooth W.hom] [CharZero k] in
/-- A right unit law on components. -/
theorem app_comp_map_eq_eqToHom {A B : Type*} [Category* A] [Category* B] {F : A ⥤ B}
    {G : A ⥤ A} (a : F ⟶ G ⋙ F) (b : G ⟶ 𝟭 A) (Z : A) {i : Z ⟶ G.obj Z}
    (ha : a.app Z = F.map i) (hb : i ≫ b.app Z = 𝟙 Z) (q : F.obj Z = F.obj Z) :
    a.app Z ≫ F.map (b.app Z) = eqToHom q := by
  refine (congrArg (· ≫ F.map (b.app Z)) ha).trans ?_
  refine (F.map_comp i (b.app Z)).symm.trans ?_
  rw [hb]
  exact (F.map_id Z).trans (eqToHom_refl _ q).symm

/-- The left unit law, for a map equal to the identity. -/
theorem transferPullbackCompareIso_idIso_left {i : P ⟶ P} (hi : 𝟙 P = i) (f : P ⟶ W)
    {h : P ⟶ W} (e : i ≫ f = h) (Z : SheafOfModules.{u} (differentialOperatorSheaf W))
    (q : (transferBimodule h).sheafTensorOnSheaves.obj Z =
      (transferBimodule f).sheafTensorOnSheaves.obj Z) :
    (transferPullbackCompareIso i f e).hom.app Z ≫
        ((transferPullbackCongr hi.symm).hom ≫ (transferPullbackIdIso P).hom).app
          ((transferBimodule f).sheafTensorOnSheaves.obj Z) = eqToHom q := by
  subst hi
  obtain rfl : h = f := e.symm.trans (Category.id_comp f)
  rw [transferPullbackCongr_refl, Iso.refl_hom, Category.id_comp]
  exact app_comp_app_eq_eqToHom (transferPullbackCompareIso (𝟙 P) h e).hom
    (transferPullbackIdIso P).hom Z (transferPullbackCompareIso_id_left h Z)
    (transferPullbackIdHom_idIso _) q

omit [Smooth P.hom] in
/-- The right unit law, for a map equal to the identity. -/
theorem transferPullbackCompareIso_idIso_right (f : P ⟶ W) {i : W ⟶ W} (hi : 𝟙 W = i)
    {h : P ⟶ W} (e : f ≫ i = h) (Z : SheafOfModules.{u} (differentialOperatorSheaf W))
    (q : (transferBimodule h).sheafTensorOnSheaves.obj Z =
      (transferBimodule f).sheafTensorOnSheaves.obj Z) :
    (transferPullbackCompareIso f i e).hom.app Z ≫ (transferBimodule f).sheafTensorOnSheaves.map
        (((transferPullbackCongr hi.symm).hom ≫ (transferPullbackIdIso W).hom).app Z) = eqToHom
            q := by
  subst hi
  obtain rfl : h = f := e.symm.trans (Category.comp_id f)
  rw [transferPullbackCongr_refl, Iso.refl_hom, Category.id_comp]
  exact app_comp_map_eq_eqToHom (transferPullbackCompareIso h (𝟙 W) e).hom
    (transferPullbackIdIso W).hom Z (transferPullbackCompareIso_id_right h Z)
    (transferPullbackIdHom_idIso Z) q

end Identity

open SmoothSpace

variable (k : Type u) [Field k] [CharZero k]

attribute [local instance 10000] hasSheafify_smooth wEqualsLocallyBijective_smooth in
/-- **Inverse images of D-modules along smooth maps.** -/
def smoothPullbackSystem : PullbackSystem (V := SmoothSpace k) SmoothSpace.Modules where
  pull f := (transferBimodule f.map).sheafTensorOnSheaves
  additive _ := inferInstance
  preservesFiniteLimits f := preservesFiniteLimits_pullback f
  preservesFiniteColimits f := preservesFiniteColimits_pullback f
  compMap g f _ e := (transferPullbackCompareIso g.map f.map (congrArg Hom.map e)).hom
  idMap P := (transferPullbackCongr (id_map P)).hom ≫ (transferPullbackIdIso P.toOver).hom
  compMap_assoc r s t _ _ _ e₁ e₂ e₃ e₄ Z :=
    transferPullbackCompareIso_assoc r.map s.map t.map (congrArg Hom.map e₁) (congrArg Hom.map e₂)
      (congrArg Hom.map e₃) (congrArg Hom.map e₄) Z
  idMap_left {P _} f {_} e Z :=
    transferPullbackCompareIso_idIso_left (id_map P).symm f.map (congrArg Hom.map e) Z _
  idMap_right {_ W} f {_} e Z :=
    transferPullbackCompareIso_idIso_right f.map (id_map W).symm (congrArg Hom.map e) Z _

/-- The comparison of the system takes `1 ⊗ m` to `1 ⊗ (1 ⊗ m)`. -/
theorem isPullbackComposition_compMap {Q P W : SmoothSpace k} (g : Q ⟶ P) (f : P ⟶ W)
    {h : Q ⟶ W} (e : g ≫ f = h) (Z : W.Modules) :
    IsPullbackComposition (congrArg Hom.map e) Z
      (((smoothPullbackSystem k).compMap g f h e).app Z) := by
  subst e
  intro U V m hU hU'
  dsimp only [smoothPullbackSystem]
  rw [transferPullbackCompareIso_hom, NatTrans.comp_app, transferPullbackCongr_refl, Iso.refl_hom,
    NatTrans.id_app, Category.id_comp]
  let μ := transferPullbackCompIso g.map f.map
  have key : (μ.hom.app Z).val.app (op U) (transferUnitOn g.map _ hU'
      (transferUnitOn f.map Z le_rfl m)) = transferUnitOn (g.map ≫ f.map) Z hU m :=
    (transferPullbackCompIso_hom_sheafTmul g.map f.map ⟨_, hU'⟩ ⟨V, le_rfl⟩
      (pullbackOperator g.map U) (pullbackOperator f.map (f.map.left ⁻¹ᵁ V)) m).trans
        (congrArg (fun z => sheafTmul (transferBimodule (g.map ≫ f.map)) (M := Z.val) ⟨V, hU⟩ z m)
          (composeOperators_pullbackOperator hU'))
  refine (congrArg ((μ.inv.app Z).val.app (op U)) key.symm).trans ?_
  exact congrArg (fun a => a.val.app (op U) (transferUnitOn g.map _ hU'
    (transferUnitOn f.map Z le_rfl m))) (μ.hom_inv_id_app Z)

end SatakePackage.LanglandsSatake
