/-
The finite bimodule categories of the proofs, their composites and their products are the official
ones.
-/
import Canon.Bridge.Proofs.TensorCat.TC.Composite
import Canon.Bridge.Proofs.TensorCat.TC.BimoduleProduct
import Canon.Lemmas.SharedLemmasB.BimoduleCells.FiniteComposites

/-!
# Finite bimodule categories: the regular one, composites and products

Finite tensor categories and finite bimodule categories are bundled twice, as
`Canon.FiniteTensorCat` and `Canon.FiniteBimoduleCat` in the proofs and as the official
`TensorCat.FinTensorCat` and `TensorCat.FinBimodCat`.  This file compares three notions over them.

* A finite tensor category as a bimodule category over itself is the same in both.
* A bimodule category presents a composite of two others in the one sense exactly when it does in
  the other, and also exactly when it is the official composite among all finitely cocomplete
  bimodule categories, whose factors stand in the opposite order.
* The products of bimodule categories along Deligne products of the tensor categories correspond
  one to one: the proofs use a functor of one variable on pairs, the official notion a functor of
  two variables.

## Main results

* `Published3.Links.FiniteBimodules.regularBimodule_eq`, `ofOther_regularBimodule`
* `Published3.Links.FiniteBimodules.isBimoduleComposite_iff`, `isBimoduleComposite_iff_composite`
* `Published3.Links.FiniteBimodules.externalProductEquiv`
-/

open CategoryTheory MonoidalCategory TensorCat
open scoped MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

universe w v u
variable {k : Type w} [Field k]

namespace Published3.Links.FiniteBimodules

/-- A finite bimodule category of the proofs as an official one. -/
abbrev bimodule {A B : Canon.FiniteTensorCat.{w, v, u} k}
    (M : Canon.FiniteBimoduleCat.{w, v, u} k A.carrier B.carrier) :
    FinBimodCat k (.ofOther A) (.ofOther B) :=
  FinBimodCat.ofOther (C := .ofOther A) (D := .ofOther B) M

/-! ### A finite tensor category as a bimodule category over itself -/

/-- The official bimodule category of a finite tensor category over itself is the one of the
proofs. -/
theorem regularBimodule_eq (C : FinTensorCat.{w, v, u} k) :
    (FinBimodCat.regular C).toOther = C.toOther.regularBimodule :=
  rfl

/-- The bimodule category of a finite tensor category over itself in the proofs is the official
one. -/
theorem ofOther_regularBimodule (S : Canon.FiniteTensorCat.{w, v, u} k) :
    bimodule S.regularBimodule = FinBimodCat.regular (.ofOther S) :=
  rfl

/-! ### Composites -/

section Composite

variable {S T U : Canon.FiniteTensorCat.{w, w, w + 1} k}
  (M : Canon.FiniteBimoduleCat.{w, w, w + 1} k S.carrier T.carrier)
  (N : Canon.FiniteBimoduleCat.{w, w, w + 1} k T.carrier U.carrier)
  (P : Canon.FiniteBimoduleCat.{w, w, w + 1} k S.carrier U.carrier)

/-- **Composites agree**: a finite bimodule category is a composite of two others in the proofs
exactly when it is an official composite of them. -/
theorem isBimoduleComposite_iff :
    Canon.IsBimoduleComposite k S.carrier T.carrier U.carrier M.carrier N.carrier P.carrier ↔
      Nonempty (FinBimodCat.Composite (bimodule M) (bimodule N) (bimodule P)) :=
  FinBimodCat.nonempty_composite_iff (M := bimodule M) (N := bimodule N) (P := bimodule P)

open HigherFusion in
/-- A finite bimodule category is a composite of two others in the proofs exactly when it is the
official composite of them among all finitely cocomplete bimodule categories. -/
theorem isBimoduleComposite_iff_composite :
    Canon.IsBimoduleComposite k S.carrier T.carrier U.carrier M.carrier N.carrier P.carrier ↔
      Nonempty (BimodCatC.Composite (finBimodToCatC (bimodule N)) (finBimodToCatC (bimodule M))
        (finBimodToCatC (bimodule P))) :=
  (isBimoduleComposite_iff M N P).trans
    (SharedLemmasB.FiniteComposites.compositeEquiv _ _ _).nonempty_congr

end Composite

/-! ### Products -/

section Deligne

variable {M : Type (w + 1)} [Category.{w} M] [Abelian M] [Linear k M]
  {N : Type (w + 1)} [Category.{w} N] [Abelian N] [Linear k N]
  {P : Type (w + 1)} [Category.{w} P] [Abelian P] [Linear k P] {T : M ⥤ N ⥤ P}

/-- The two universal properties of a Deligne product agree. -/
theorem isDeligneProduct_iff :
    Canon.IsDeligneProduct k T ↔ IsDeligneTensorProduct k T := by
  refine ⟨fun h => ?_, IsDeligneTensorProduct.toOther⟩
  have hT : IsRightExactBilinear k T := isRightExactBilinear_iff_other.2 h.isRightExactBilinear
  refine ⟨hT, ⟨inferInstance, rfl⟩, fun L _ _ _ => ?_⟩
  let Φ := postcompBilinear k L T hT
  have hb := fun G G' : (rightExactLinear k P L).FullSubcategory =>
    h.map_bijective L G.obj G'.obj (isRightExactLinear_iff_other.1 G.property)
      (isRightExactLinear_iff_other.1 G'.property)
  have : Φ.Faithful := ⟨fun {G G' a b} e => InducedCategory.hom_ext
    ((hb G G').1 (congrArg (fun q : Φ.obj G ⟶ Φ.obj G' => q.hom) e))⟩
  have : Φ.Full := ⟨fun {G G'} β => by
    obtain ⟨η, hη⟩ := (hb G G').2 β.hom
    exact ⟨⟨η⟩, InducedCategory.hom_ext hη⟩⟩
  have : Φ.EssSurj := ⟨fun F => by
    obtain ⟨G, hG, ⟨e⟩⟩ := h.exists_iso L F.obj (isRightExactBilinear_iff_other.1 F.property)
    exact ⟨⟨G, isRightExactLinear_iff_other.2 hG⟩,
      ⟨(rightExactBilinear k M N L).isoMk e⟩⟩⟩
  exact { }

end Deligne

variable {S S' Q T T' R : Canon.FiniteTensorCat.{w, w, w + 1} k}

/-- A Deligne product of finite tensor categories of the proofs as an official one. -/
def product (e : Canon.FiniteTensorCat.ExternalProduct S S' Q) :
    FinTensorCat.Product (.ofOther S) (.ofOther S') (.ofOther Q) where
  functor := e.box
  monoidal := e.monoidal
  isDeligneTensorProduct := isDeligneProduct_iff.1 e.isDeligneProduct


variable {eC : Canon.FiniteTensorCat.ExternalProduct S S' Q}
  {eD : Canon.FiniteTensorCat.ExternalProduct T T' R}
  {M : Canon.FiniteBimoduleCat.{w, w, w + 1} k S.carrier T.carrier}
  {M' : Canon.FiniteBimoduleCat.{w, w, w + 1} k S'.carrier T'.carrier}
  {N : Canon.FiniteBimoduleCat.{w, w, w + 1} k Q.carrier R.carrier}

/-- The two variables of a curried functor, moved one after the other. -/
theorem curry_map {M N P : Type*} [Category* M] [Category* N] [Category* P] (B : M × N ⥤ P)
    {m m' : M} {n n' : N} (f : m ⟶ m') (g : n ⟶ n') :
    ((Functor.curry.obj B).map f).app n ≫ ((Functor.curry.obj B).obj m').map g =
      B.map (Prod.mkHom f g) := by
  change B.map (Prod.mkHom f (𝟙 n)) ≫ B.map (Prod.mkHom (𝟙 m') g) = _
  rw [← B.map_comp]
  congr 1
  exact Prod.ext (Category.comp_id f) (Category.id_comp g)

/-- A product of bimodule categories of the proofs as an official one: the functor of pairs becomes
a functor of two variables. -/
def externalProduct (e : Canon.FiniteBimoduleCat.ExternalProduct eC eD M M' N) :
    FinBimodCat.ExternalProduct (bimodule M) (bimodule M') (product eC) (product eD)
      (bimodule N) where
  functor := Functor.curry.obj e.box
  isDeligneTensorProduct := isDeligneProduct_iff.1 e.isDeligneProduct
  leftIso a₁ a₂ m n := (e.leftIso (a₁, a₂) (m, n)).symm
  rightIso m n b₁ b₂ := (e.rightIso (m, n) (b₁, b₂)).symm
  leftIso_naturality {a₁ a₁' a₂ a₂' m m' n n'} f₁ f₂ g h := by
    rw [reassoc_of% (curry_map e.box (f₁ ⊙ₗₘ g) (f₂ ⊙ₗₘ h)), curry_map]
    change e.box.map (Prod.mkHom (f₁ ⊙ₗₘ g) (f₂ ⊙ₗₘ h)) ≫ (e.leftIso (a₁', a₂') (m', n')).inv =
      (e.leftIso (a₁, a₂) (m, n)).inv ≫
        (eC.box.map (Prod.mkHom f₁ f₂) ⊙ₗₘ e.box.map (Prod.mkHom g h))
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact (e.leftIso_naturality (Prod.mkHom f₁ f₂) (Prod.mkHom g h)).symm
  rightIso_naturality {m m' n n' b₁ b₁' b₂ b₂'} g h f₁ f₂ := by
    rw [reassoc_of% (curry_map e.box (g ⊙ᵣₘ f₁) (h ⊙ᵣₘ f₂)), curry_map]
    change e.box.map (Prod.mkHom (g ⊙ᵣₘ f₁) (h ⊙ᵣₘ f₂)) ≫ (e.rightIso (m', n') (b₁', b₂')).inv =
      (e.rightIso (m, n) (b₁, b₂)).inv ≫
        (e.box.map (Prod.mkHom g h) ⊙ᵣₘ eD.box.map (Prod.mkHom f₁ f₂))
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact (e.rightIso_naturality (Prod.mkHom g h) (Prod.mkHom f₁ f₂)).symm
  leftIso_associativity a₁ a₁' a₂ a₂' m n := by
    rw [reassoc_of% (curry_map e.box (αₗ a₁ a₁' m).hom (αₗ a₂ a₂' n).hom)]
    change e.box.map (Prod.mkHom (αₗ a₁ a₁' m).hom (αₗ a₂ a₂' n).hom) ≫
        (e.leftIso (a₁, a₂) (a₁' ⊙ₗ m, a₂' ⊙ₗ n)).inv ≫
          (eC.box.obj (a₁, a₂) ⊴ₗ (e.leftIso (a₁', a₂') (m, n)).inv) =
      (e.leftIso (a₁ ⊗ a₁', a₂ ⊗ a₂') (m, n)).inv ≫
        (δ eC.box (a₁, a₂) (a₁', a₂') ⊵ₗ e.box.obj (m, n)) ≫
          (αₗ (eC.box.obj (a₁, a₂)) (eC.box.obj (a₁', a₂')) (e.box.obj (m, n))).hom
    have h := (e.leftIso_assoc (a₁, a₂) (a₁', a₂') (m, n)) =≫
      ((e.leftIso (a₁, a₂) (a₁' ⊙ₗ m, a₂' ⊙ₗ n)).inv ≫
        (eC.box.obj (a₁, a₂) ⊴ₗ (e.leftIso (a₁', a₂') (m, n)).inv))
    simp only [Category.assoc, Iso.hom_inv_id_assoc, ← MonoidalLeftAction.actionHomRight_comp,
      Iso.hom_inv_id, MonoidalLeftAction.actionHomRight_id, Category.comp_id] at h
    rw [Iso.eq_inv_comp, ← cancel_epi (μ eC.box (a₁, a₂) (a₁', a₂') ⊵ₗ e.box.obj (m, n)),
      ← MonoidalLeftAction.comp_actionHomLeft_assoc, Functor.Monoidal.μ_δ,
      MonoidalLeftAction.id_actionHomLeft, Category.id_comp]
    exact h
  leftIso_unitality m n := by
    have h := e.leftIso_unit (m, n)
    rw [curry_map e.box (λₗ m).hom (λₗ n).hom]
    change (e.leftIso (𝟙_ S.carrier, 𝟙_ S'.carrier) (m, n)).inv ≫
        (η eC.box ⊵ₗ e.box.obj (m, n)) ≫ (λₗ (e.box.obj (m, n))).hom =
      e.box.map (Prod.mkHom (λₗ m).hom (λₗ n).hom)
    rw [Iso.inv_comp_eq, ← cancel_epi (ε eC.box ⊵ₗ e.box.obj (m, n)),
      ← MonoidalLeftAction.comp_actionHomLeft_assoc, Functor.Monoidal.ε_η,
      MonoidalLeftAction.id_actionHomLeft, Category.id_comp]
    exact h.symm
  rightIso_associativity m n b₁ b₁' b₂ b₂' := by
    rw [reassoc_of% (curry_map e.box (αᵣ m b₁ b₁').hom (αᵣ n b₂ b₂').hom)]
    change e.box.map (Prod.mkHom (αᵣ m b₁ b₁').hom (αᵣ n b₂ b₂').hom) ≫
        (e.rightIso (m ⊙ᵣ b₁, n ⊙ᵣ b₂) (b₁', b₂')).inv ≫
          ((e.rightIso (m, n) (b₁, b₂)).inv ⊵ᵣ eD.box.obj (b₁', b₂')) =
      (e.rightIso (m, n) (b₁ ⊗ b₁', b₂ ⊗ b₂')).inv ≫
        (e.box.obj (m, n) ⊴ᵣ δ eD.box (b₁, b₂) (b₁', b₂')) ≫
          (αᵣ (e.box.obj (m, n)) (eD.box.obj (b₁, b₂)) (eD.box.obj (b₁', b₂'))).hom
    have h := (e.rightIso_assoc (m, n) (b₁, b₂) (b₁', b₂')) =≫
      ((e.rightIso (m ⊙ᵣ b₁, n ⊙ᵣ b₂) (b₁', b₂')).inv ≫
        ((e.rightIso (m, n) (b₁, b₂)).inv ⊵ᵣ eD.box.obj (b₁', b₂')))
    simp only [Category.assoc, Iso.hom_inv_id_assoc, ← MonoidalRightAction.comp_actionHomLeft,
      Iso.hom_inv_id, MonoidalRightAction.id_actionHomLeft, Category.comp_id] at h
    rw [Iso.eq_inv_comp, ← cancel_epi (e.box.obj (m, n) ⊴ᵣ μ eD.box (b₁, b₂) (b₁', b₂')),
      ← MonoidalRightAction.actionHomRight_comp_assoc, Functor.Monoidal.μ_δ,
      MonoidalRightAction.actionHomRight_id, Category.id_comp]
    exact h
  rightIso_unitality m n := by
    have h := e.rightIso_unit (m, n)
    rw [curry_map e.box (ρᵣ m).hom (ρᵣ n).hom]
    change (e.rightIso (m, n) (𝟙_ T.carrier, 𝟙_ T'.carrier)).inv ≫
        (e.box.obj (m, n) ⊴ᵣ η eD.box) ≫ (ρᵣ (e.box.obj (m, n))).hom =
      e.box.map (Prod.mkHom (ρᵣ m).hom (ρᵣ n).hom)
    rw [Iso.inv_comp_eq, ← cancel_epi (e.box.obj (m, n) ⊴ᵣ ε eD.box),
      ← MonoidalRightAction.actionHomRight_comp_assoc, Functor.Monoidal.ε_η,
      MonoidalRightAction.actionHomRight_id, Category.id_comp]
    exact h.symm
  middle a₁ a₂ m n b₁ b₂ := by
    have h := (e.middle (a₁, a₂) (m, n) (b₁, b₂)) =≫
      ((e.leftIso (a₁, a₂) (m ⊙ᵣ b₁, n ⊙ᵣ b₂)).inv ≫
        (eC.box.obj (a₁, a₂) ⊴ₗ (e.rightIso (m, n) (b₁, b₂)).inv))
    simp only [Category.assoc, Iso.hom_inv_id_assoc, ← MonoidalLeftAction.actionHomRight_comp,
      Iso.hom_inv_id, MonoidalLeftAction.actionHomRight_id, Category.comp_id] at h
    refine (Category.assoc _ _ _).symm.trans
      ((curry_map e.box (Canon.BimoduleCategory.middle k a₁ m b₁).hom
        (Canon.BimoduleCategory.middle k a₂ n b₂).hom =≫ _).trans ?_)
    change e.box.map (Prod.mkHom (Canon.BimoduleCategory.middle k a₁ m b₁).hom
        (Canon.BimoduleCategory.middle k a₂ n b₂).hom) ≫
          (e.leftIso (a₁, a₂) (m ⊙ᵣ b₁, n ⊙ᵣ b₂)).inv ≫
            (eC.box.obj (a₁, a₂) ⊴ₗ (e.rightIso (m, n) (b₁, b₂)).inv) =
      (e.rightIso (a₁ ⊙ₗ m, a₂ ⊙ₗ n) (b₁, b₂)).inv ≫
        ((e.leftIso (a₁, a₂) (m, n)).inv ⊵ᵣ eD.box.obj (b₁, b₂)) ≫
          (Canon.BimoduleCategory.middle k (eC.box.obj (a₁, a₂)) (e.box.obj (m, n))
            (eD.box.obj (b₁, b₂))).hom
    rw [Iso.eq_inv_comp, ← cancel_epi ((e.leftIso (a₁, a₂) (m, n)).hom ⊵ᵣ eD.box.obj (b₁, b₂)),
      ← MonoidalRightAction.comp_actionHomLeft_assoc, Iso.hom_inv_id,
      MonoidalRightAction.id_actionHomLeft, Category.id_comp]
    exact h

/-- An official product of bimodule categories as one of the proofs. -/
def ofExternalProduct
    (E : FinBimodCat.ExternalProduct (bimodule M) (bimodule M') (product eC) (product eD)
      (bimodule N)) : Canon.FiniteBimoduleCat.ExternalProduct eC eD M M' N where
  box := E.toOther.box
  isDeligneProduct := E.toOther.isDeligneProduct
  leftIso := E.toOther.leftIso
  leftIso_naturality := E.toOther.leftIso_naturality
  leftIso_assoc := E.toOther.leftIso_assoc
  leftIso_unit := E.toOther.leftIso_unit
  rightIso := E.toOther.rightIso
  rightIso_naturality := E.toOther.rightIso_naturality
  rightIso_assoc := E.toOther.rightIso_assoc
  rightIso_unit := E.toOther.rightIso_unit
  middle := E.toOther.middle

/-- Products of bimodule categories of the proofs are equal when their functors and their structure
isomorphisms are. -/
theorem externalProduct_ext {e e' : Canon.FiniteBimoduleCat.ExternalProduct eC eD M M' N}
    (hb : e.box = e'.box)
    (hl : ∀ c m, (e.leftIso c m).hom = eqToHom (by rw [hb]) ≫ (e'.leftIso c m).hom ≫
      eqToHom (by rw [hb]))
    (hr : ∀ m d, (e.rightIso m d).hom = eqToHom (by rw [hb]) ≫ (e'.rightIso m d).hom ≫
      eqToHom (by rw [hb])) : e = e' := by
  obtain ⟨box, _, l, _, _, _, r, _, _, _, _⟩ := e
  obtain ⟨box', _, l', _, _, _, r', _, _, _, _⟩ := e'
  obtain rfl : box = box' := hb
  obtain rfl : l = l' := funext fun c => funext fun m => Iso.ext (by simpa using hl c m)
  obtain rfl : r = r' := funext fun m => funext fun d => Iso.ext (by simpa using hr m d)
  rfl

/-- The two passages between products of bimodule categories undo each other. -/
theorem ofExternalProduct_externalProduct
    (e : Canon.FiniteBimoduleCat.ExternalProduct eC eD M M' N) :
    ofExternalProduct (externalProduct e) = e :=
  externalProduct_ext (Functor.uncurry_obj_curry_obj e.box)
    (fun _ _ => (Category.id_comp _).symm.trans (congrArg (𝟙 _ ≫ ·) (Category.comp_id _).symm))
    (fun _ _ => (Category.id_comp _).symm.trans (congrArg (𝟙 _ ≫ ·) (Category.comp_id _).symm))

/-- Official products of bimodule categories are equal when their functors and their structure
isomorphisms are. -/
theorem official_ext {A₁ A₂ A B₁ B₂ B : FinTensorCat.{w, w, w + 1} k}
    {M : FinBimodCat k A₁ B₁} {N : FinBimodCat k A₂ B₂} {TA : FinTensorCat.Product A₁ A₂ A}
    {TB : FinTensorCat.Product B₁ B₂ B} {P : FinBimodCat k A B}
    {E E' : FinBimodCat.ExternalProduct M N TA TB P} (hb : E.functor = E'.functor)
    (hl : ∀ a₁ a₂ m n, (E.leftIso a₁ a₂ m n).hom = eqToHom (by rw [hb]) ≫
      (E'.leftIso a₁ a₂ m n).hom ≫ eqToHom (by rw [hb]))
    (hr : ∀ m n b₁ b₂, (E.rightIso m n b₁ b₂).hom = eqToHom (by rw [hb]) ≫
      (E'.rightIso m n b₁ b₂).hom ≫ eqToHom (by rw [hb])) : E = E' := by
  obtain ⟨F, _, l, r, _, _, _, _, _, _, _⟩ := E
  obtain ⟨F', _, l', r', _, _, _, _, _, _, _⟩ := E'
  obtain rfl : F = F' := hb
  obtain rfl : l = l' := funext fun a₁ => funext fun a₂ => funext fun m => funext fun n =>
    Iso.ext (by simpa using hl a₁ a₂ m n)
  obtain rfl : r = r' := funext fun m => funext fun n => funext fun b₁ => funext fun b₂ =>
    Iso.ext (by simpa using hr m n b₁ b₂)
  rfl

/-- **Products of bimodule categories agree**: the products of the proofs correspond one to one to
the official ones. -/
def externalProductEquiv :
    Canon.FiniteBimoduleCat.ExternalProduct eC eD M M' N ≃
      FinBimodCat.ExternalProduct (bimodule M) (bimodule M') (product eC) (product eD)
        (bimodule N) where
  toFun := externalProduct
  invFun := ofExternalProduct
  left_inv := ofExternalProduct_externalProduct
  right_inv E := official_ext (Functor.curry_obj_uncurry_obj E.functor)
    (fun _ _ _ _ => (Category.id_comp _).symm.trans
      (congrArg (𝟙 _ ≫ ·) (Category.comp_id _).symm))
    (fun _ _ _ _ => (Category.id_comp _).symm.trans
      (congrArg (𝟙 _ ≫ ·) (Category.comp_id _).symm))

end Published3.Links.FiniteBimodules
