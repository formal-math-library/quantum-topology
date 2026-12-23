/-
The categorical group of a 2-subgroup of the Brauer–Picard 2-group exists.
-/
import Canon.Lemmas.FurtherTheory.TensorCat.Picard.InducedClass
import Canon.Lemmas.TensorCat.Picard.PresentationUnique
import Canon.Lemmas.TensorCat.Picard.UnitCoherence

/-!
# Existence of the presented categorical group

The objects of a 2-subgroup `S` of the Brauer–Picard 2-group, with the classes of the equivalences
of `S` as morphisms, form a monoidal category under the product of `S`. Its unitors are those of
`C`, up to the identification of the unit of `S` with `C` that carries the square of the unit to
the multiplication of `C`; they belong to `S`, being associativity equivalences of `S`.

* `TensorCat.BimodClass.Truncation S`: this category.
* `TensorCat.BimodClass.exists_groupPresentation`: it is the categorical group of `S`.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory FinBimodCat EquivClassCat FurtherTheory.InducedClass

universe u t

section Unitors

variable {E : Type*} [Category* E] [MonoidalCategory E] {I M : E} {m : I ⊗ I ⟶ I} {u : I ⟶ 𝟙_ E}

/-- A multiplication `c` by `I` on the left, where `I` is the unit with its square `m`, differs
from the unitor by the inverse of its associativity constraint. -/
theorem associator_comp_leftUnit {c : I ⊗ M ⟶ M} {l a : M ⟶ M} [IsIso m] [IsIso c] [IsIso l]
    (hu : m ≫ u = (u ⊗ₘ u) ≫ (λ_ _).hom)
    (hl : c ≫ l = (u ⊗ₘ 𝟙 M) ≫ (λ_ M).hom)
    (ha : ((m ⊗ₘ 𝟙 M) ≫ c) ≫ a = (α_ I I M).hom ≫ (𝟙 I ⊗ₘ c) ≫ c) : a ≫ l = 𝟙 M := by
  have h₁ : ((m ⊗ₘ 𝟙 M) ≫ c) ≫ l = (((u ⊗ₘ u) ≫ (λ_ _).hom) ⊗ₘ 𝟙 M) ≫ (λ_ M).hom := by
    rw [Category.assoc, hl, ← hu]
    simp
  have h₂ : (𝟙 I ⊗ₘ c) ≫ c ≫ l ≫ l = (u ⊗ₘ ((u ⊗ₘ 𝟙 M) ≫ (λ_ M).hom)) ≫ (λ_ M).hom := by
    have h : c ≫ l ≫ l = (u ⊗ₘ l) ≫ (λ_ M).hom := by
      rw [← Category.assoc, hl]
      simp [MonoidalCategory.tensorHom_def]
    rw [h, tensorHom_comp_tensorHom_assoc, Category.id_comp, hl]
  rw [← cancel_mono l, ← cancel_epi ((m ⊗ₘ 𝟙 M) ≫ c), Category.id_comp, h₁, Category.assoc a,
    ← Category.assoc _ a, ha, Category.assoc, Category.assoc, h₂]
  simp [MonoidalCategory.tensorHom_def']

/-- A multiplication `c` by `I` on the right, where `I` is the unit with its square `m`, differs
from the unitor by its associativity constraint. -/
theorem associator_eq_rightUnit {c : M ⊗ I ⟶ M} {r a : M ⟶ M} [IsIso c] [IsIso r]
    (hu : m ≫ u = (u ⊗ₘ u) ≫ (λ_ _).hom)
    (hr : c ≫ r = (𝟙 M ⊗ₘ u) ≫ (ρ_ M).hom)
    (ha : ((c ⊗ₘ 𝟙 I) ≫ c) ≫ a = (α_ M I I).hom ≫ (𝟙 M ⊗ₘ m) ≫ c) : a = r := by
  have h₁ : (𝟙 M ⊗ₘ m) ≫ c ≫ r = (𝟙 M ⊗ₘ ((u ⊗ₘ u) ≫ (λ_ _).hom)) ≫ (ρ_ M).hom := by
    rw [hr, ← hu]
    simp
  have h₂ : (c ⊗ₘ 𝟙 I) ≫ c ≫ r ≫ r = (((𝟙 M ⊗ₘ u) ≫ (ρ_ M).hom) ⊗ₘ u) ≫ (ρ_ M).hom := by
    have h : c ≫ r ≫ r = (r ⊗ₘ u) ≫ (ρ_ M).hom := by
      rw [← Category.assoc, hr]
      simp [MonoidalCategory.tensorHom_def']
    rw [h, tensorHom_comp_tensorHom_assoc, Category.id_comp, hr]
  rw [← cancel_mono r, ← cancel_epi ((c ⊗ₘ 𝟙 I) ≫ c), ← Category.assoc _ a, ha, Category.assoc,
    Category.assoc, h₁, Category.assoc, h₂]
  simp [MonoidalCategory.tensorHom_def']

end Unitors

variable {k : Type u} [Field k] {C : FinTensorCat.{u, u, u + 1} k}

namespace EquivClassCat

variable {M M' N N' P P' K Q X Y : EquivClassCat C C}

/-- The class of the equivalence from the relative product to a composite. -/
def ofComposite (c : Composite M.as N.as P.as) : M ⊗ N ⟶ P :=
  (exists_induces (prod M N) c (𝟙 M) (𝟙 N)).choose

theorem induces_ofComposite (c : Composite M.as N.as P.as) :
    Induces (prod M N) c (𝟙 M) (𝟙 N) (ofComposite c) :=
  (exists_induces (prod M N) c (𝟙 M) (𝟙 N)).choose_spec

/-- A class between composites is induced by two classes exactly when it is their product. -/
theorem induces_iff {c : Composite M.as N.as P.as} {c' : Composite M'.as N'.as P'.as} {f : M ⟶ M'}
    {g : N ⟶ N'} {h : P ⟶ P'} :
    Induces c c' f g h ↔ ofComposite c ≫ h = (f ⊗ₘ g) ≫ ofComposite c' := by
  have key : ∀ {h' : P ⟶ P'}, Induces c c' f g h' →
      ofComposite c ≫ h' = (f ⊗ₘ g) ≫ ofComposite c' := fun hh =>
    ((induces_ofComposite c).comp hh).unique
      (Induces.comp (isInduced_rep_tensorHom f g) (induces_ofComposite c'))
      ((Category.id_comp _).trans (Category.comp_id _).symm)
      ((Category.id_comp _).trans (Category.comp_id _).symm)
  refine ⟨key, fun h₁ => ?_⟩
  obtain ⟨h', hh'⟩ := exists_induces c c' f g
  rwa [(cancel_epi (ofComposite c)).1 (h₁.trans (key hh').symm)]

/-- The associativity class of composites, in terms of the associator of the relative product. -/
theorem ofComposite_associator {cP : Composite M.as N.as P.as} {cX : Composite P.as K.as X.as}
    {cQ : Composite N.as K.as Q.as} {cY : Composite M.as Q.as Y.as} {a : X ⟶ Y}
    (ha : Composite.IsAssociator cP cX cQ cY (rep a)) :
    ((ofComposite cP ⊗ₘ 𝟙 K) ≫ ofComposite cX) ≫ a =
      (α_ M N K).hom ≫ (𝟙 M ⊗ₘ ofComposite cQ) ≫ ofComposite cY := by
  have hx := Induces.comp (isInduced_rep_tensorHom (ofComposite cP) (𝟙 K)) (induces_ofComposite cX)
  have hy := Induces.comp (isInduced_rep_tensorHom (𝟙 M) (ofComposite cQ)) (induces_ofComposite cY)
  rw [Category.comp_id, Category.comp_id] at hx hy
  exact comp_associator (isAssociator_rep_associator M N K) ha (induces_ofComposite cP) hx
    (induces_ofComposite cQ) hy

/-- Double composites have an associativity class. -/
theorem exists_associator (cP : Composite M.as N.as P.as) (cX : Composite P.as K.as X.as)
    (cQ : Composite N.as K.as Q.as) (cY : Composite M.as Q.as Y.as) :
    ∃ a : X ⟶ Y, Composite.IsAssociator cP cX cQ cY (rep a) := by
  obtain ⟨a, a', ha, ⟨η⟩, ⟨ε⟩⟩ := Composite.exists_isAssociator cP cX cQ cY
  have he : a.toFunctor.IsEquivalence :=
    Functor.IsEquivalence.mk' a'.toFunctor (toFunctorIso η).symm (toFunctorIso ε)
  obtain ⟨e⟩ := rep_homMk (M := X) (N := Y) a he
  exact ⟨homMk a he, IsAssociator.of_iso e.symm ha⟩

/-- A class to the action of the unit on the left is the unitor after a class to the unit. -/
theorem ofComposite_comp_leftUnit {c : Composite M.as N.as P.as} {f : M ⟶ 𝟙_ (EquivClassCat C C)}
    {h : P ⟶ N} (hh : Induces c (Composite.leftUnit N.as) f (𝟙 N) h) :
    ofComposite c ≫ h = (f ⊗ₘ 𝟙 N) ≫ (λ_ N).hom :=
  (induces_iff.1 hh).trans (congrArg _ ((induces_ofComposite _).unique (induces_leftUnitor N)
    rfl rfl))

/-- A class to the action of the unit on the right is the unitor after a class to the unit. -/
theorem ofComposite_comp_rightUnit {c : Composite M.as N.as P.as} {g : N ⟶ 𝟙_ (EquivClassCat C C)}
    {h : P ⟶ M} (hh : Induces c (Composite.rightUnit M.as) (𝟙 M) g h) :
    ofComposite c ≫ h = (𝟙 M ⊗ₘ g) ≫ (ρ_ M).hom :=
  (induces_iff.1 hh).trans (congrArg _ ((induces_ofComposite _).unique (induces_rightUnitor M)
    rfl rfl))

end EquivClassCat

namespace BimodClass

variable (S : BimodClass.{u, u, u + 1, t} k C)

/-- The objects of the 2-subgroup `S`, as the objects of its categorical group. -/
structure Truncation where
  /-- The underlying object. -/
  as : S.Obj

namespace Truncation

variable {S}

/-- The bimodule category of an object. -/
abbrev bimod (M : S.Truncation) : EquivClassCat C C :=
  ⟨S.toBimod M.as⟩

/-- A class of equivalences of `S`. -/
@[ext]
structure Hom (M N : S.Truncation) where
  /-- The class among all bimodule equivalences. -/
  cls : M.bimod ⟶ N.bimod
  /-- It belongs to `S`. -/
  isHom : S.IsHom (rep cls)

instance : Category S.Truncation where
  Hom := Hom
  id M := ⟨𝟙 M.bimod, S.isHom_of_iso (rep_id M.bimod).some.symm (S.isHom_id M.as)⟩
  comp f g := ⟨f.cls ≫ g.cls,
    S.isHom_of_iso (rep_comp f.cls g.cls).some.symm (S.isHom_comp f.isHom g.isHom)⟩
  id_comp f := Hom.ext (Category.id_comp f.cls)
  comp_id f := Hom.ext (Category.comp_id f.cls)
  assoc f g h := Hom.ext (Category.assoc f.cls g.cls h.cls)

variable (S) in
/-- The functor to all bimodule categories and classes of their equivalences. -/
def forget : S.Truncation ⥤ EquivClassCat C C where
  obj := bimod
  map := Hom.cls

instance : (forget S).Faithful where
  map_injective := Hom.ext

/-- The inverse of a class of `S` belongs to `S`. -/
theorem isHom_inv {M N : S.Truncation} (f : M ⟶ N) : S.IsHom (rep (inv f.cls)) := by
  obtain ⟨e⟩ := rep_comp f.cls (inv f.cls)
  obtain ⟨e'⟩ := rep_comp (inv f.cls) f.cls
  obtain ⟨i⟩ := rep_id M.bimod
  obtain ⟨i'⟩ := rep_id N.bimod
  exact S.isHom_inverse f.isHom
    (e.symm ≪≫ eqToIso (congrArg rep (IsIso.hom_inv_id f.cls)) ≪≫ i)
    (e'.symm ≪≫ eqToIso (congrArg rep (IsIso.inv_hom_id f.cls)) ≪≫ i')

instance : IsGroupoid S.Truncation where
  all_isIso f := ⟨⟨inv f.cls, isHom_inv f⟩, Hom.ext (IsIso.hom_inv_id f.cls),
    Hom.ext (IsIso.inv_hom_id f.cls)⟩

variable (M N L : S.Truncation)

/-- A chosen product of two objects. -/
def prodObj : S.Truncation :=
  ⟨(S.exists_isComposite M.as N.as).choose⟩

/-- The composite that exhibits it. -/
def prodComposite : Composite M.bimod.as N.bimod.as (prodObj M N).bimod.as :=
  (S.exists_isComposite M.as N.as).choose_spec.choose

theorem isComposite_prodComposite : S.IsComposite (prodComposite M N) :=
  (S.exists_isComposite M.as N.as).choose_spec.choose_spec

variable {M N} {M' N' : S.Truncation}

/-- Two morphisms induce one between the products. -/
theorem exists_tensorHom (f : M ⟶ M') (g : N ⟶ N') :
    ∃ h : prodObj M N ⟶ prodObj M' N',
      Induces (prodComposite M N) (prodComposite M' N') f.cls g.cls h.cls := by
  obtain ⟨h, hh⟩ := exists_induces (P := (prodObj M N).bimod) (P' := (prodObj M' N').bimod)
    (prodComposite M N) (prodComposite M' N') f.cls g.cls
  exact ⟨⟨h, S.isHom_of_isInduced (isComposite_prodComposite M N) (isComposite_prodComposite M' N')
    f.isHom g.isHom hh⟩, hh⟩

variable (M N)

/-- The associativity classes of the products belong to `S`. -/
theorem exists_associator :
    ∃ a : prodObj (prodObj M N) L ⟶ prodObj M (prodObj N L),
      Composite.IsAssociator (prodComposite M N) (prodComposite (prodObj M N) L)
        (prodComposite N L) (prodComposite M (prodObj N L)) (rep a.cls) := by
  obtain ⟨a, ha⟩ := EquivClassCat.exists_associator (X := (prodObj (prodObj M N) L).bimod)
    (Y := (prodObj M (prodObj N L)).bimod) (K := L.bimod) (P := (prodObj M N).bimod)
    (Q := (prodObj N L).bimod) (prodComposite M N)
    (prodComposite (prodObj M N) L) (prodComposite N L) (prodComposite M (prodObj N L))
  exact ⟨⟨a, S.isHom_of_isAssociator (isComposite_prodComposite _ _)
    (isComposite_prodComposite _ _) (isComposite_prodComposite _ _)
    (isComposite_prodComposite _ _) ha⟩, ha⟩

variable (S)

/-- The unit object. -/
def unitObj : S.Truncation :=
  ⟨S.unit⟩

/-- The product of the unit with itself. -/
def unitSquare : Composite (unitObj S).bimod.as (unitObj S).bimod.as (unitObj S).bimod.as :=
  (S.exists_leftUnit S.unit).choose

theorem isComposite_unitSquare : S.IsComposite (unitSquare S) :=
  (S.exists_leftUnit S.unit).choose_spec

/-- The unit is `C` by a class that carries its square to the multiplication of `C`. -/
theorem exists_unitClass :
    ∃ v : (unitObj S).bimod ⟶ 𝟙_ (EquivClassCat C C),
      ofComposite (P := (unitObj S).bimod) (unitSquare S) ≫ v = (v ⊗ₘ v) ≫ (λ_ _).hom := by
  obtain ⟨U, hU⟩ := S.unit_isEquivalent
  obtain ⟨V, hV, h⟩ := Composite.exists_unitor_equivalence (unitSquare S) (𝟙 _)
    (inferInstanceAs (𝟭 (S.toBimod S.unit).carrier).IsEquivalence) U hU
  have hV' : (𝟙 _ ≫ V).toFunctor.IsEquivalence :=
    @Functor.isEquivalence_trans _ _ _ _ _ _ (𝟭 _) V.toFunctor inferInstance hV
  have h' := IsInducedFunctor.of_iso (Bicategory.leftUnitor V) h
  exact ⟨homMk V hV, (induces_iff.1 (Induces.of_isInduced hV hV hV h')).trans (congrArg _
    ((induces_ofComposite _).unique (induces_leftUnitor (𝟙_ (EquivClassCat C C))) rfl rfl))⟩

/-- A chosen such class. -/
def unitClass : (unitObj S).bimod ⟶ 𝟙_ (EquivClassCat C C) :=
  (exists_unitClass S).choose

theorem ofComposite_unitSquare :
    ofComposite (P := (unitObj S).bimod) (unitSquare S) ≫ unitClass S =
      (unitClass S ⊗ₘ unitClass S) ≫ (λ_ _).hom :=
  (exists_unitClass S).choose_spec

variable {S}

/-- The left unitor belongs to `S`. -/
theorem exists_leftUnitor :
    ∃ l : prodObj (unitObj S) M ⟶ M,
      Induces (P' := M.bimod) (prodComposite (unitObj S) M) (Composite.leftUnit M.bimod.as)
        (unitClass S) (𝟙 M.bimod) l.cls := by
  obtain ⟨c, hc⟩ : ∃ c : Composite (unitObj S).bimod.as M.bimod.as M.bimod.as, S.IsComposite c :=
    S.exists_leftUnit M.as
  obtain ⟨i, hi⟩ := exists_induces (prodComposite (unitObj S) M) c (𝟙 (unitObj S).bimod) (𝟙 M.bimod)
  obtain ⟨l, hl⟩ := exists_induces c (P' := M.bimod) (Composite.leftUnit M.bimod.as) (unitClass S)
    (𝟙 M.bimod)
  obtain ⟨a, ha⟩ := EquivClassCat.exists_associator (P := (unitObj S).bimod) (unitSquare S) c c c
  let i' : prodObj (unitObj S) M ⟶ M := ⟨i, S.isHom_of_isInduced (isComposite_prodComposite _ _) hc
    (Hom.isHom (𝟙 (unitObj S))) (Hom.isHom (𝟙 M)) hi⟩
  let a' : M ⟶ M := ⟨a, S.isHom_of_isAssociator (isComposite_unitSquare S) hc hc hc ha⟩
  have hal : l = inv a := IsIso.eq_inv_of_hom_inv_id (associator_comp_leftUnit
    (ofComposite_unitSquare S) (ofComposite_comp_leftUnit hl) (ofComposite_associator ha))
  obtain ⟨j, hj⟩ := exists_induces (prodComposite (unitObj S) M) (P' := M.bimod)
    (Composite.leftUnit M.bimod.as) (unitClass S) (𝟙 M.bimod)
  have h : j = i ≫ inv a := hal ▸ hj.unique (hi.comp hl) (Category.id_comp _).symm
    (Category.id_comp _).symm
  exact ⟨⟨j, h ▸ Hom.isHom (i' ≫ ⟨inv a, isHom_inv a'⟩)⟩, hj⟩

/-- The right unitor belongs to `S`. -/
theorem exists_rightUnitor :
    ∃ r : prodObj M (unitObj S) ⟶ M,
      Induces (P' := M.bimod) (prodComposite M (unitObj S)) (Composite.rightUnit M.bimod.as)
        (𝟙 M.bimod) (unitClass S) r.cls := by
  obtain ⟨c, hc⟩ : ∃ c : Composite M.bimod.as (unitObj S).bimod.as M.bimod.as, S.IsComposite c :=
    S.exists_rightUnit M.as
  obtain ⟨i, hi⟩ := exists_induces (prodComposite M (unitObj S)) c (𝟙 M.bimod) (𝟙 (unitObj S).bimod)
  obtain ⟨r, hr⟩ := exists_induces c (P' := M.bimod) (Composite.rightUnit M.bimod.as) (𝟙 M.bimod)
    (unitClass S)
  obtain ⟨a, ha⟩ := EquivClassCat.exists_associator (Q := (unitObj S).bimod) c c (unitSquare S) c
  let i' : prodObj M (unitObj S) ⟶ M := ⟨i, S.isHom_of_isInduced (isComposite_prodComposite _ _) hc
    (Hom.isHom (𝟙 M)) (Hom.isHom (𝟙 (unitObj S))) hi⟩
  let a' : M ⟶ M := ⟨a, S.isHom_of_isAssociator hc hc (isComposite_unitSquare S) hc ha⟩
  have har : a = r := associator_eq_rightUnit (ofComposite_unitSquare S)
    (ofComposite_comp_rightUnit hr) (ofComposite_associator ha)
  obtain ⟨j, hj⟩ := exists_induces (prodComposite M (unitObj S)) (P' := M.bimod)
    (Composite.rightUnit M.bimod.as) (𝟙 M.bimod) (unitClass S)
  have h : j = i ≫ a := har ▸ hj.unique (hi.comp hr) (Category.id_comp _).symm
    (Category.id_comp _).symm
  exact ⟨⟨j, h ▸ Hom.isHom (i' ≫ a')⟩, hj⟩

instance : MonoidalCategoryStruct S.Truncation where
  tensorObj := prodObj
  whiskerLeft M _ _ g := (exists_tensorHom (𝟙 M) g).choose
  whiskerRight f N := (exists_tensorHom f (𝟙 N)).choose
  tensorHom f g := (exists_tensorHom f g).choose
  tensorUnit := unitObj S
  associator M N L := asIso (exists_associator M N L).choose
  leftUnitor M := asIso (exists_leftUnitor M).choose
  rightUnitor M := asIso (exists_rightUnitor M).choose

/-- The product of `S` satisfies the laws of a monoidal category, as it presents the relative
product of bimodule categories. -/
instance : MonoidalCategory S.Truncation :=
  monoidalCategoryOfExists (exists_monoidalCategory (forget S) prodComposite
    (fun f g => (exists_tensorHom f g).choose_spec) (fun _ _ _ _ => rfl) (fun _ _ => rfl)
    (fun M N L => (exists_associator M N L).choose_spec)
    (asIso (unitClass S) : (unitObj S).bimod ≅ 𝟙_ (EquivClassCat C C))
    (fun M => (exists_leftUnitor M).choose_spec) (fun M => (exists_rightUnitor M).choose_spec))

/-- A product of `S` is the tensor product, by a class of `S`. -/
theorem nonempty_iso_of_isComposite {M N L : S.Truncation}
    {c : Composite M.bimod.as N.bimod.as L.bimod.as} (hc : S.IsComposite c) :
    Nonempty (M ⊗ N ≅ L) := by
  obtain ⟨i, hi⟩ := exists_induces (prodComposite M N) c (𝟙 M.bimod) (𝟙 N.bimod)
  let i' : M ⊗ N ⟶ L := ⟨i, S.isHom_of_isInduced (isComposite_prodComposite _ _) hc
    (Hom.isHom (𝟙 M)) (Hom.isHom (𝟙 N)) hi⟩
  exact ⟨asIso i'⟩

instance : IsCategoricalGroup S.Truncation where
  all_isIso := IsGroupoid.all_isIso
  isUnit_skeleton x := by
    obtain ⟨M, rfl⟩ : ∃ M, toSkeleton M = x := _root_.Quotient.exists_rep x
    obtain ⟨N, c, c', hc, hc'⟩ := S.exists_inverse_obj M.as
    refine isUnit_iff_exists.2 ⟨toSkeleton ⟨N⟩, ?_, ?_⟩
    · rw [← Skeleton.toSkeleton_tensorObj, Skeleton.one_eq]
      exact _root_.Quotient.sound (nonempty_iso_of_isComposite (N := ⟨N⟩) (L := 𝟙_ _) hc)
    · rw [← Skeleton.toSkeleton_tensorObj, Skeleton.one_eq]
      exact _root_.Quotient.sound (nonempty_iso_of_isComposite (M := ⟨N⟩) (L := 𝟙_ _) hc')

end Truncation

/-- The objects of `S` with the classes of its equivalences are its categorical group. -/
def truncationPresentation : S.GroupPresentation S.Truncation where
  isCategoricalGroup := inferInstance
  obj := Truncation.as
  map f := rep f.cls
  map_isEquiv f := ⟨f.isHom, Class.rep_isEquivalence f.cls⟩
  map_id M := rep_id M.bimod
  map_comp f g := rep_comp f.cls g.cls
  map_injective h := Truncation.Hom.ext (EquivClassCat.hom_ext h)
  map_surjective {M N} F hF := by
    obtain ⟨e⟩ := rep_homMk (M := M.bimod) (N := N.bimod) F hF.2
    exact ⟨⟨homMk F hF.2, S.isHom_of_iso e.symm hF.1⟩, ⟨e⟩⟩
  exists_obj M := ⟨⟨M⟩, 𝟙 _, S.isHom_id M, inferInstanceAs (𝟭 _).IsEquivalence⟩
  exists_unit := ⟨𝟙 _, S.isHom_id _, inferInstanceAs (𝟭 _).IsEquivalence⟩
  tensor := Truncation.prodComposite
  tensor_isComposite := Truncation.isComposite_prodComposite
  map_tensor f g := (Truncation.exists_tensorHom f g).choose_spec
  map_associator M N L := (Truncation.exists_associator M N L).choose_spec
  exists_unitor := by
    obtain ⟨U, hU⟩ := S.unit_isEquivalent
    exact Composite.exists_unitor_equivalence
      (Truncation.prodComposite (Truncation.unitObj S) (Truncation.unitObj S)) _
      (Class.rep_isEquivalence _) U hU

/-- **Every 2-subgroup of the Brauer–Picard 2-group has a categorical group, unique up to monoidal
equivalence.** -/
theorem exists_groupPresentation :
    ∃ (P : Type t) (_ : Category.{u + 2} P) (_ : MonoidalCategory P),
      Nonempty (S.GroupPresentation P) ∧
        ∀ (P' : Type t) [Category.{u + 2} P'] [MonoidalCategory P'], S.GroupPresentation P' →
          ∃ e : P ≌ P', Nonempty e.functor.Monoidal :=
  ⟨S.Truncation, inferInstance, inferInstance, ⟨S.truncationPresentation⟩, fun _ _ _ pres' =>
    GroupPresentation.exists_monoidalEquivalence S.truncationPresentation pres'⟩

end BimodClass

end TensorCat
