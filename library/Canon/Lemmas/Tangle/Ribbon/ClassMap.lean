import Canon.Tangle.Category
import Canon.Lemmas.Tangle.Ribbon.Realisation
import Canon.Lemmas.Tangle.Ribbon.Stacking
import Canon.Lemmas.Tangle.Ribbon.StackingRelations
import Canon.Lemmas.Pivotal.CurlRibbon

/-!
# Class maps of the category of framed tangles

Let `cls` present a monoidal category structure on the sign words as the monoidal category of
framed tangles (`TangleB.FramedHom.IsClassMap`). Then the associators and the unitors are
equalities of words, the class map carries the composition and the tensor product of morphisms
to operations on classes for which every composite and every tensor product of classes is
their value, so that the relations between the classes of the elementary framed tangles
(`Canon.Lemmas.Tangle.Ribbon.StackingRelations`) hold between the morphisms. The relation used
here is the first Reidemeister move for framed tangles: the curl of the strand directed
downwards is the morphism whose class is the strand with one full turn of the framing, and the
curl with the opposite crossing is its inverse (`IsClassMap.rightPartialTrace_braiding`).

A class map is what a realisation of the presented ribbon category consists of; stacking and
juxtaposition of classes give one (`Stacking.realisation`).
-/

open CategoryTheory MonoidalCategory

namespace TangleB

namespace FramedHom

namespace IsClassMap

variable [Category.{0} (List Bool)] [MonoidalCategory (List Bool)]
  {cls : ∀ {v w : List Bool}, (v ⟶ w) → FramedHom v w}

/-- The tensor product of two words is their concatenation. -/
theorem tensorObj_eq (hcls : IsClassMap cls) (v w : List Bool) : v ⊗ w = v ++ w := hcls.1 v w

/-- The unit object is the empty word. -/
theorem tensorUnit_eq (hcls : IsClassMap cls) : 𝟙_ (List Bool) = [] := hcls.2.1

/-- Morphisms with the same class are equal. -/
theorem injective (hcls : IsClassMap cls) {v w : List Bool} {a b : v ⟶ w} (h : cls a = cls b) :
    a = b := (hcls.2.2.1 v w).1 h

/-- Every class is the class of a morphism. -/
theorem surjective (hcls : IsClassMap cls) {v w : List Bool} (f : FramedHom v w) :
    ∃ a : v ⟶ w, cls a = f := (hcls.2.2.1 v w).2 f

/-- The class of an identity morphism is the class of the vertical strands. -/
theorem isClassOf_id (hcls : IsClassMap cls) (v : List Bool) :
    (cls (𝟙 v)).IsClassOf (FramedTangleB.strands v) := hcls.2.2.2.1 v

/-- The class of a composite of morphisms is the one composite of their classes. -/
theorem isComp_iff (hcls : IsClassMap cls) {u v w : List Bool} (f : u ⟶ v) (g : v ⟶ w)
    (h : FramedHom u w) : (cls f).IsComp (cls g) h ↔ h = cls (f ≫ g) := hcls.2.2.2.2.1 f g h

/-- The class of a tensor product of morphisms is the one tensor product of their classes. -/
theorem isTensor_iff (hcls : IsClassMap cls) {u v w z : List Bool} (f : u ⟶ v) (g : w ⟶ z)
    (h : FramedHom (u ⊗ w) (v ⊗ z)) : (cls f).IsTensor (cls g) h ↔ h = cls (f ⊗ₘ g) :=
  hcls.2.2.2.2.2.1 f g h

/-- The class of an associator is the class of the vertical strands. -/
theorem isClassOf_associator (hcls : IsClassMap cls) (u v w : List Bool) :
    (cls (α_ u v w).hom).IsClassOf (FramedTangleB.strands (u ++ v ++ w)) :=
  hcls.2.2.2.2.2.2.1 u v w

/-- The class of a right unitor is the class of the vertical strands. -/
theorem isClassOf_rightUnitor (hcls : IsClassMap cls) (v : List Bool) :
    (cls (ρ_ v).hom).IsClassOf (FramedTangleB.strands v) := hcls.2.2.2.2.2.2.2.2 v

omit [MonoidalCategory (List Bool)] in
/-- The class of a morphism does not change when the morphism is carried along equalities of
its source and of its target. -/
theorem isClassOf_conj {X Y x y : List Bool} (px : x = X) (py : Y = y) (m : X ⟶ Y) {a c : ℕ}
    {T : FramedTangleB a c} (hm : (cls m).IsClassOf T) :
    (cls (eqToHom px ≫ m ≫ eqToHom py)).IsClassOf T := by
  subst px py
  simpa using hm

/-- A morphism whose class is a class of vertical strands is the identity, carried along an
equality of words. -/
theorem eq_eqToHom (hcls : IsClassMap cls) {X Y : List Bool} (m : X ⟶ Y) {W : List Bool}
    (hm : (cls m).IsClassOf (FramedTangleB.strands W)) : ∃ p : X = Y, m = eqToHom p := by
  obtain ⟨⟨hb, ht⟩, -⟩ := id hm
  have hX : W = X := (TangleB.strands_botWord W).symm.trans hb
  have hY : W = Y := (TangleB.strands_topWord W).symm.trans ht
  subst hX
  subst hY
  exact ⟨rfl, hcls.injective (hm.eq (hcls.isClassOf_id W))⟩

/-- An isomorphism whose class is a class of vertical strands is an equality of words. -/
theorem iso_eq_eqToHom (hcls : IsClassMap cls) {X Y : List Bool} (e : X ≅ Y) {W : List Bool}
    (he : (cls e.hom).IsClassOf (FramedTangleB.strands W)) :
    ∃ p : X = Y, e.hom = eqToHom p ∧ e.inv = eqToHom p.symm := by
  obtain ⟨p, hp⟩ := hcls.eq_eqToHom e.hom he
  refine ⟨p, hp, ?_⟩
  rw [← cancel_epi e.hom, Iso.hom_inv_id, hp, eqToHom_trans, eqToHom_refl]

/-- The composition and the tensor product of classes induced by a class map: there are
operations on classes that the class map carries the composition and the tensor product of
morphisms to, and every composite of two classes and every tensor product of two classes is
their value. -/
theorem exists_comp_tensor (hcls : IsClassMap cls) :
    ∃ (comp : ∀ {u v w : List Bool}, FramedHom u v → FramedHom v w → FramedHom u w)
      (tensor : ∀ {u v w z : List Bool}, FramedHom u v → FramedHom w z →
        FramedHom (u ++ w) (v ++ z)),
      (∀ {u v w : List Bool} (a : u ⟶ v) (b : v ⟶ w), comp (cls a) (cls b) = cls (a ≫ b)) ∧
      (∀ {u v w z : List Bool} (a : u ⟶ v) (b : w ⟶ z), tensor (cls a) (cls b) =
        cls (eqToHom (hcls.tensorObj_eq u w).symm ≫ (a ⊗ₘ b) ≫
          eqToHom (hcls.tensorObj_eq v z))) ∧
      (∀ {u v w : List Bool} (f : FramedHom u v) (g : FramedHom v w) (h : FramedHom u w),
        f.IsComp g h → h = comp f g) ∧
      ∀ {u v w z : List Bool} (f : FramedHom u v) (g : FramedHom w z)
        (h : FramedHom (u ++ w) (v ++ z)), f.IsTensor g h → h = tensor f g := by
  have hsurj : ∀ (u v : List Bool) (f : FramedHom u v), ∃ a : u ⟶ v, cls a = f :=
    fun u v f => hcls.surjective f
  choose inv hinv using hsurj
  have hinv' : ∀ {u v : List Bool} (a : u ⟶ v), inv u v (cls a) = a := fun a =>
    hcls.injective (hinv _ _ _)
  refine ⟨fun {u v w} f g => cls (inv u v f ≫ inv v w g),
    fun {u v w z} f g => cls (eqToHom (hcls.tensorObj_eq u w).symm ≫
      (inv u v f ⊗ₘ inv w z g) ≫ eqToHom (hcls.tensorObj_eq v z)), ?_, ?_, ?_, ?_⟩
  · intro u v w a b
    simp only [hinv']
  · intro u v w z a b
    simp only [hinv']
  · intro u v w f g h hc
    exact (hcls.isComp_iff (inv u v f) (inv v w g) h).1 (by rwa [hinv, hinv])
  · intro u v w z f g h ht
    -- the class `h`, as the class of a morphism between the tensor products
    have key : ∀ {x y x' y' : List Bool} (px : x' = x) (py : y = y') (m : x ⟶ y),
        f.IsTensor g (cls m) → f.IsTensor g (cls (eqToHom px ≫ m ≫ eqToHom py)) := by
      intro x y x' y' px py m hm
      subst px py
      simpa using hm
    have h1 := key (hcls.tensorObj_eq u w) (hcls.tensorObj_eq v z).symm (inv _ _ h)
      (by rwa [hinv])
    have h2 := (hcls.isTensor_iff (inv u v f) (inv w z g) _).1 (by rwa [hinv, hinv])
    have h3 := hcls.injective h2
    show h = cls (eqToHom (hcls.tensorObj_eq u w).symm ≫
      (inv u v f ⊗ₘ inv w z g) ≫ eqToHom (hcls.tensorObj_eq v z))
    rw [← h3]
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
      eqToHom_trans_assoc, Category.id_comp, hinv]

omit [MonoidalCategory (List Bool)] in
/-- An exact pairing carried along equalities of its two objects: the classes of its
coevaluation and of its evaluation do not change. -/
theorem exists_exactPairing_of_eq [MonoidalCategory (List Bool)] {X Y X' Y' : List Bool}
    (hX : X = X') (hY : Y = Y') [ExactPairing X Y] :
    ∃ Q : ExactPairing X' Y',
      (∀ {a c : ℕ} (T : FramedTangleB a c), (cls (η_ X Y)).IsClassOf T →
        (cls (@ExactPairing.coevaluation _ _ _ X' Y' Q)).IsClassOf T) ∧
      ∀ {a c : ℕ} (T : FramedTangleB a c), (cls (ε_ X Y)).IsClassOf T →
        (cls (@ExactPairing.evaluation _ _ _ X' Y' Q)).IsClassOf T := by
  subst hX hY
  exact ⟨inferInstance, fun _ h => h, fun _ h => h⟩

variable [BraidedCategory (List Bool)]

/-- The curl of the strand directed downwards, for a class map: let the words `[true]` and
`[false]` be in duality in both orders, with the cup of sign `true` as coevaluation of the first
pairing and the cap of sign `false` as evaluation of the second, and let the braiding of
`[true]` with itself have the class of the crossing `X₊`. Then the right curl of `[true]` is the
morphism whose class is the strand with one full turn of the framing, and the right curl for
the inverse braiding is its inverse. -/
theorem rightPartialTrace_braiding (hcls : IsClassMap cls)
    [ExactPairing ([true] : List Bool) [false]] [ExactPairing ([false] : List Bool) [true]]
    (hβ : (cls (β_ ([true] : List Bool) [true]).hom).IsClassOf
      (FramedTangleB.crossing true false false))
    (hη : (cls (η_ ([true] : List Bool) [false])).IsClassOf (FramedTangleB.cup true))
    (hε : (cls (ε_ ([false] : List Bool) [true])).IsClassOf (FramedTangleB.cap false))
    {θt : ([true] : List Bool) ⟶ [true]} (hθ : (cls θt).IsClassOf (FramedTangleB.twist 1)) :
    Pivotal.rightPartialTrace ([true] : List Bool) [false] (β_ [true] [true]).hom = θt ∧
      Pivotal.rightPartialTrace ([true] : List Bool) [false] (β_ [true] [true]).hom ≫
        Pivotal.rightPartialTrace ([true] : List Bool) [false] (β_ [true] [true]).inv =
          𝟙 [true] := by
  obtain ⟨comp, tensor, hc, ht, hcomp, htensor⟩ := hcls.exists_comp_tensor
  have ett : ([true] : List Bool) ⊗ [true] = [true, true] := hcls.tensorObj_eq [true] [true]
  have etf : ([true] : List Bool) ⊗ [false] = [true, false] := hcls.tensorObj_eq [true] [false]
  have eu : 𝟙_ (List Bool) = [] := hcls.tensorUnit_eq
  -- the elementary classes as classes of morphisms
  have hs : ∀ v : List Bool, strands v = cls (𝟙 v) := fun v =>
    (isClassOf_mk _ _).eq (hcls.isClassOf_id v)
  have hcup : cup true = cls (eqToHom eu.symm ≫ η_ ([true] : List Bool) [false] ≫ eqToHom etf) :=
    (isClassOf_mk _ _).eq (isClassOf_conj _ _ _ hη)
  have hcap : cap false = cls (eqToHom etf.symm ≫ ε_ ([false] : List Bool) [true] ≫ eqToHom eu) :=
    (isClassOf_mk _ _).eq (isClassOf_conj _ _ _ hε)
  have hX : crossing true true true =
      cls (eqToHom ett.symm ≫ (β_ ([true] : List Bool) [true]).hom ≫ eqToHom ett) :=
    (isClassOf_mk _ _).eq (isClassOf_conj _ _ _ hβ)
  have htw : twist = cls θt := (isClassOf_mk _ _).eq hθ
  -- the structural isomorphisms are equalities of words
  obtain ⟨pρ, hρ, hρ'⟩ := hcls.iso_eq_eqToHom (ρ_ ([true] : List Bool))
    (hcls.isClassOf_rightUnitor _)
  obtain ⟨pα, hα, hα'⟩ := hcls.iso_eq_eqToHom (α_ ([true] : List Bool) [true] [false])
    (hcls.isClassOf_associator _ _ _)
  -- a curl of classes is the class of the partial trace
  have key : ∀ g : ([true] : List Bool) ⊗ [true] ⟶ [true] ⊗ [true],
      comp (u := [true]) (v := [true, true, false]) (w := [true])
        (tensor (w := []) (z := [true, false]) (strands [true]) (cup true))
        (comp (v := [true, true, false])
          (tensor (cls (eqToHom ett.symm ≫ g ≫ eqToHom ett)) (strands [false]))
          (tensor (w := [true, false]) (z := []) (strands [true]) (cap false))) =
        cls (Pivotal.rightPartialTrace ([true] : List Bool) [false] g) := by
    intro g
    rw [hs, hs, hcup, hcap, ht, ht, ht, hc, hc]
    congr 1
    dsimp only [Pivotal.rightPartialTrace]
    rw [hρ, hρ', hα, hα']
    simp only [id_tensorHom, tensorHom_id, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight,
      whiskerLeft_eqToHom, eqToHom_whiskerRight, Category.assoc, eqToHom_trans,
      eqToHom_trans_assoc]
  -- the class of the inverse braiding is the class of the crossing `X₋`
  have hX' : crossing false true true =
      cls (eqToHom ett.symm ≫ (β_ ([true] : List Bool) [true]).inv ≫ eqToHom ett) := by
    obtain ⟨n, hn⟩ := hcls.surjective (crossing false true true)
    have e : comp (crossing true true true) (crossing false true true) = strands [true, true] :=
      crossing_inv_of_isComp hcomp true true true
    rw [hX, ← hn, hc, hs] at e
    have e' := hcls.injective e
    rw [← hn]
    congr 1
    calc n = (eqToHom ett.symm ≫ (β_ ([true] : List Bool) [true]).inv ≫ eqToHom ett) ≫
          (eqToHom ett.symm ≫ (β_ ([true] : List Bool) [true]).hom ≫ eqToHom ett) ≫ n := by
          simp
      _ = _ := by rw [e', Category.comp_id]
  have R1 : comp (u := [true]) (v := [true, true, false]) (w := [true])
      (tensor (w := []) (z := [true, false]) (strands [true]) (cup true))
      (comp (v := [true, true, false]) (tensor (crossing true true true) (strands [false]))
        (tensor (w := [true, false]) (z := []) (strands [true]) (cap false))) = twist :=
    curlR_eq_twist_of_isComp_isTensor hcomp htensor
  have R2 : comp
      (comp (u := [true]) (v := [true, true, false]) (w := [true])
        (tensor (w := []) (z := [true, false]) (strands [true]) (cup true))
        (comp (v := [true, true, false]) (tensor (crossing true true true) (strands [false]))
          (tensor (w := [true, false]) (z := []) (strands [true]) (cap false))))
      (comp (u := [true]) (v := [true, true, false]) (w := [true])
        (tensor (w := []) (z := [true, false]) (strands [true]) (cup true))
        (comp (v := [true, true, false]) (tensor (crossing false true true) (strands [false]))
          (tensor (w := [true, false]) (z := []) (strands [true]) (cap false)))) =
      strands [true] :=
    curlR_comp_curlR_of_isComp_isTensor hcomp htensor true true
  rw [hX, key, htw] at R1
  rw [hX, hX', key, key, hc, hs] at R2
  exact ⟨hcls.injective R1, hcls.injective R2⟩

end IsClassMap

/-- Stacking and juxtaposition of classes of framed tangles give a realisation of the presented
ribbon category as soon as the classes of its morphisms are pairwise different and exhaust the
classes of framed tangles. -/
noncomputable def Stacking.realisation (G : Stacking)
    (hbij : ∀ v w : RibbonCat, Function.Bijective (G.real : (v ⟶ w) → FramedHom v w)) :
    RibbonCat.Realisation where
  cls := G.real
  bijective := hbij
  cls_id v := ⟨_, G.real_id v⟩
  isComp_iff f g h := by
    rw [G.real_comp]
    exact G.isComp_iff _ _ _
  isTensor_iff f g h := by
    rw [G.real_tensorHom]
    exact G.isTensor_iff _ _ _
  cls_X s t := ⟨_, G.real_X_hom s t⟩
  cls_cup s := ⟨_, G.real_cup s⟩
  cls_cap s := ⟨_, G.real_cap s⟩
  cls_twistPt := ⟨_, G.real_twistPt⟩

end FramedHom

end TangleB
