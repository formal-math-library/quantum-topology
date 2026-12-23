/-
A proper condensation in finite semisimple categories.
-/
import Canon.Lemmas.Bicategory.FiniteSemisimpleCategories.DirectSum
import Canon.Lemmas.Bicategory.FiniteSemisimpleCategories.MarkedModels
import Canon.Lemmas.ShortProofs.WeakEquivalence.Condensation
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Two copies of the vector spaces are a condensate of one

In the strict 2-category on the two objects `Vec` and `Vec × Vec` of finite semisimple categories
the second object is a condensate of the first one but is not equivalent to it.  So the inclusion
of the object `Vec`, an equivalence on every category of 1-morphisms, reaches all objects up to
direct sums and condensations without reaching all of them up to equivalence.

* `ShortProofs.WeakEquivalence.TwoVec.generates_line`: `Vec` generates.
* `ShortProofs.WeakEquivalence.TwoVec.exists_condensation`: the condensation.
* `ShortProofs.WeakEquivalence.TwoVec.not_equivalent`: `Vec` and `Vec × Vec` differ.
* `ShortProofs.WeakEquivalence.TwoVec.exists_generates_not_equivalent`: the inclusion.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Bicategory
open CategoryTheory.FinSemisimpleLinCat HigherFusion

noncomputable section

namespace ShortProofs.WeakEquivalence.TwoVec

attribute [local instance] prodPreadditive prodLinear

/-- The bicategory of finite semisimple categories. -/
abbrev Cats : Type 2 := FinSemisimpleLinCat.{0, 0, 1} ℂ

/-- The objects of a full subcategory of `Cats`, one for each element of `J`. -/
structure Point {J : Type} (obj : J → Cats) : Type 1 where
  /-- The index. -/
  val : ULift.{1} J

variable {J : Type} {obj : J → Cats}

/-- The category of an index. -/
abbrev Point.cat (a : Point obj) : Cats := obj a.val.down

instance bicategory : Bicategory.{1, 1} (Point obj) where
  Hom a b := a.cat ⟶ b.cat
  id a := 𝟙 a.cat
  comp f g := f ≫ g
  homCategory a b := inferInstanceAs (Category (a.cat ⟶ b.cat))
  whiskerLeft f _ _ η := Bicategory.whiskerLeft (B := Cats) f η
  whiskerRight η h := Bicategory.whiskerRight (B := Cats) η h
  associator f g h := Bicategory.associator (B := Cats) f g h
  leftUnitor f := Bicategory.leftUnitor (B := Cats) f
  rightUnitor f := Bicategory.rightUnitor (B := Cats) f
  whiskerLeft_id _ _ := Bicategory.whiskerLeft_id (B := Cats) _ _
  whiskerLeft_comp _ _ _ _ _ _ := Bicategory.whiskerLeft_comp (B := Cats) _ _ _
  id_whiskerLeft _ := Bicategory.id_whiskerLeft (B := Cats) _
  comp_whiskerLeft _ _ _ _ _ := Bicategory.comp_whiskerLeft (B := Cats) _ _ _
  id_whiskerRight _ _ := Bicategory.id_whiskerRight (B := Cats) _ _
  comp_whiskerRight _ _ _ := Bicategory.comp_whiskerRight (B := Cats) _ _ _
  whiskerRight_id _ := Bicategory.whiskerRight_id (B := Cats) _
  whiskerRight_comp _ _ _ := Bicategory.whiskerRight_comp (B := Cats) _ _ _
  whisker_assoc _ _ _ _ _ := Bicategory.whisker_assoc (B := Cats) _ _ _
  whisker_exchange _ _ := Bicategory.whisker_exchange (B := Cats) _ _
  pentagon _ _ _ _ := Bicategory.pentagon (B := Cats) _ _ _ _
  triangle _ _ := Bicategory.triangle (B := Cats) _ _

instance strict : Bicategory.Strict (Point obj) where
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
  leftUnitor_eqToIso _ := Iso.ext (hom₂_ext fun _ => rfl)
  rightUnitor_eqToIso _ := Iso.ext (hom₂_ext fun _ => rfl)
  associator_eqToIso _ _ _ := Iso.ext (hom₂_ext fun _ => rfl)

instance homPreadditive (a b : Point obj) : Preadditive (a ⟶ b) :=
  inferInstanceAs (Preadditive (a.cat ⟶ b.cat))

instance homLinear (a b : Point obj) : Linear ℂ (a ⟶ b) :=
  inferInstanceAs (Linear ℂ (a.cat ⟶ b.cat))

instance locallyLinear : LocallyLinear ℂ (Point obj) where
  homFinite a b := (FinSemisimpleLinCat.locallyLinear ℂ).homFinite a.cat b.cat
  whiskerLeft_add f _ _ η θ :=
    (FinSemisimpleLinCat.locallyLinear ℂ).whiskerLeft_add f η θ
  whiskerLeft_smul f _ _ r η :=
    (FinSemisimpleLinCat.locallyLinear ℂ).whiskerLeft_smul f r η
  add_whiskerRight η θ h := (FinSemisimpleLinCat.locallyLinear ℂ).add_whiskerRight η θ h
  smul_whiskerRight r η h := (FinSemisimpleLinCat.locallyLinear ℂ).smul_whiskerRight r η h

variable (obj) in
/-- The strict linear 2-category on the given categories. -/
abbrev twoCat : LinearTwoCat.{0, 1} ℂ where
  Obj := Point obj

/-- The vector spaces. -/
abbrev Vec : Cats := vecObj ℂ

/-- The pairs of vector spaces. -/
abbrev Pair : Cats := FinSemisimpleLinCat.prod Vec Vec

/-- `Vec` at `false` and `Vec × Vec` at `true`. -/
abbrev both : Bool → Cats := fun b => bif b then Pair else Vec

/-- `Vec` alone. -/
abbrev alone : Unit → Cats := fun _ => Vec

/-- The object `Vec`. -/
abbrev line : twoCat both := ⟨⟨false⟩⟩

/-- The object `Vec × Vec`. -/
abbrev pair : twoCat both := ⟨⟨true⟩⟩

open ZeroObject in
/-- `Vec × Vec` is a condensate of sums of `Vec`. -/
theorem isCondensate_pair : (twoCat both).IsCondensate (fun _ : PUnit.{1} => line) pair := by
  let S : BinaryBicone (fst Vec Vec ≫ inl Vec Vec) (snd Vec Vec ≫ inr Vec Vec) :=
    idBicone Vec Vec
  refine ⟨2, fun _ => PUnit.unit, ![fst Vec Vec, snd Vec Vec], ![inl Vec Vec, inr Vec Vec],
    Fin.cases S.fst (Fin.cases S.snd fun i => i.elim0),
    Fin.cases S.inl (Fin.cases S.inr fun i => i.elim0), ?_⟩
  rw [Fin.sum_univ_two]
  have : HasZeroObject Vec.carrier := hasZeroObject_of_hasFiniteBiproducts _
  refine hom₂_ext fun (X : Vec.carrier × Vec.carrier) => Prod.ext ?_ ?_
  · change 𝟙 X.1 ≫ 𝟙 X.1 + (0 : X.1 ⟶ (0 : Vec.carrier)) ≫ (0 : (0 : Vec.carrier) ⟶ X.1) = 𝟙 X.1
    rw [Category.comp_id, comp_zero, add_zero]
  · change (0 : X.2 ⟶ (0 : Vec.carrier)) ≫ (0 : (0 : Vec.carrier) ⟶ X.2) + 𝟙 X.2 ≫ 𝟙 X.2 = 𝟙 X.2
    rw [Category.comp_id, comp_zero, zero_add]

/-- `Vec` generates. -/
theorem generates_line : (twoCat both).Generates (fun _ : PUnit.{1} => line) := by
  rintro ⟨⟨_ | _⟩⟩
  · exact ⟨1, fun _ => PUnit.unit, fun _ => 𝟙 line, fun _ => 𝟙 line, fun _ => (λ_ _).inv,
      fun _ => (λ_ _).hom, (Fin.sum_univ_one _).trans (Iso.inv_hom_id _)⟩
  · exact isCondensate_pair

/-- One pair of functors between `Vec × Vec` and `Vec` has the identity of `Vec × Vec` as a
retract of its composite. -/
theorem exists_condensation :
    ∃ (f : pair ⟶ line) (g : line ⟶ pair) (s : 𝟙 pair ⟶ f ≫ g) (r : f ≫ g ⟶ 𝟙 pair),
      s ≫ r = 𝟙 (𝟙 pair) :=
  have : HasFiniteBiproducts (pair ⟶ line) := hasFiniteBiproducts_hom Pair Vec
  have : HasFiniteBiproducts (line ⟶ pair) := hasFiniteBiproducts_hom Vec Pair
  isCondensate_const_iff.1 isCondensate_pair

/-- A vector space other than zero has a nonzero map from the line. -/
theorem exists_ne_zero_of_not_isZero {A : FGModuleCat.{0} ℂ} (hA : ¬ IsZero A) :
    ∃ a : FGModuleCat.of ℂ ℂ ⟶ A, a ≠ 0 := by
  obtain ⟨v, hv⟩ : ∃ v : A, v ≠ 0 := by
    by_contra! h
    exact hA ((IsZero.iff_id_eq_zero _).2 (by ext x; exact h x))
  refine ⟨FGModuleCat.ofHom (LinearMap.toSpanSingleton ℂ _ v), fun h => hv ?_⟩
  have h1 := congrArg (fun g : FGModuleCat.of ℂ ℂ ⟶ A => g.hom.hom (1 : ℂ)) h
  change LinearMap.toSpanSingleton ℂ _ v 1 = 0 at h1
  rwa [LinearMap.toSpanSingleton_apply, one_smul] at h1

/-- An idempotent endomorphism of the line that is not zero is the identity. -/
theorem eq_id_of_idempotent {u : FGModuleCat.of ℂ ℂ ⟶ FGModuleCat.of ℂ ℂ} (hu : u ≫ u = u)
    (h0 : u ≠ 0) : u = 𝟙 _ := by
  have := simple_fgModuleCat_self ℂ
  have := isIso_of_hom_simple h0
  rw [← cancel_epi u, Category.comp_id, hu]

open ZeroObject in
/-- No linear functor from vector spaces to pairs is an equivalence of categories. -/
theorem false_of_isEquivalence (g : Vec.carrier ⥤ Pair.carrier) [g.Additive] [g.IsEquivalence] :
    False := by
  have : HasZeroObject Vec.carrier := hasZeroObject_of_hasFiniteBiproducts _
  have hA : ∀ P : Pair.carrier, ¬ IsZero P → ∃ a : g.obj (vecPoint ℂ) ⟶ P, a ≠ 0 := fun P hP => by
    have hA : ¬ IsZero (g.objPreimage P) := fun h =>
      hP ((g.map_isZero h).of_iso (g.objObjPreimageIso P).symm)
    obtain ⟨a, ha⟩ : ∃ a : vecPoint ℂ ⟶ g.objPreimage P, a ≠ 0 := exists_ne_zero_of_not_isZero hA
    refine ⟨g.map a ≫ (g.objObjPreimageIso P).hom, fun h => ha (g.map_injective ?_)⟩
    rw [g.map_zero, ← cancel_mono (g.objObjPreimageIso P).hom, h, zero_comp]
  let u : g.obj (vecPoint ℂ) ⟶ g.obj (vecPoint ℂ) := ((𝟙 _, 0) : (_ ⟶ _) × (_ ⟶ _))
  have hu : u ≫ u = u := Prod.ext (Category.comp_id _) comp_zero
  by_cases he : g.preimage u = 0
  · have h1 : 𝟙 (g.obj (vecPoint ℂ)).1 = 0 :=
      congrArg Prod.fst ((g.map_preimage u).symm.trans (by rw [he, g.map_zero]) :)
    obtain ⟨a, ha⟩ := hA (vecPoint ℂ, (0 : Vec.carrier))
      fun h => not_isZero_vecPoint ℂ ((IsZero.iff_id_eq_zero _).2
        (congrArg Prod.fst ((IsZero.iff_id_eq_zero _).1 h) :))
    exact ha (Prod.ext (((IsZero.iff_id_eq_zero _).2 h1).eq_of_src _ _)
      ((isZero_zero _).eq_of_tgt _ _))
  · have h0 : g.preimage u ≫ g.preimage u = g.preimage u :=
      g.map_injective (by rw [g.map_comp, g.map_preimage, hu])
    have h1 : g.preimage u = 𝟙 _ := eq_id_of_idempotent h0 he
    have h2 : (0 : (g.obj (vecPoint ℂ)).2 ⟶ (g.obj (vecPoint ℂ)).2) = 𝟙 _ :=
      congrArg Prod.snd ((g.map_preimage u).symm.trans (by rw [h1, g.map_id]) :)
    obtain ⟨a, ha⟩ := hA ((0 : Vec.carrier), vecPoint ℂ)
      fun h => not_isZero_vecPoint ℂ ((IsZero.iff_id_eq_zero _).2
        (congrArg Prod.snd ((IsZero.iff_id_eq_zero _).1 h) :))
    exact ha (Prod.ext ((isZero_zero _).eq_of_tgt _ _)
      (((IsZero.iff_id_eq_zero _).2 h2.symm).eq_of_src _ _))

/-- `Vec × Vec` is not equivalent to `Vec`. -/
theorem not_equivalent (f : pair ⟶ line) (g : line ⟶ pair) (hfg : Nonempty (f ≫ g ≅ 𝟙 pair))
    (hgf : Nonempty (g ≫ f ≅ 𝟙 line)) : False := by
  obtain ⟨e⟩ := hfg
  obtain ⟨e'⟩ := hgf
  let g' : FinSemisimpleLinCat.Hom Vec Pair := g
  let f' : FinSemisimpleLinCat.Hom Pair Vec := f
  let E : Vec.carrier ≌ Pair.carrier := CategoryTheory.Equivalence.mk g'.functor f'.functor
    ⟨e'.inv, e'.hom, e'.inv_hom_id, e'.hom_inv_id⟩ ⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩
  have : E.functor.Additive := g'.additive
  exact false_of_isEquivalence E.functor

/-- The inclusion of `Vec` into the 2-category on `Vec` and `Vec × Vec`. -/
def inclusion : LinearTwoFun (twoCat alone) (twoCat both) (fun _ => line) where
  map _ _ := 𝟭 _
  linear _ _ := ⟨⟨rfl⟩, ⟨fun _ _ => rfl⟩⟩
  map_id _ := rfl
  map_comp _ _ := rfl
  map_whiskerLeft _ _ _ _ := by simp; rfl
  map_whiskerRight _ _ := by simp; rfl

/-- The inclusion is an equivalence on every category of 1-morphisms and its values generate, but
no value is equivalent to `Vec × Vec`. -/
theorem exists_generates_not_equivalent :
    (∀ x y, (inclusion.map x y).IsEquivalence) ∧
      (twoCat both).Generates (fun _ : twoCat alone => line) ∧
      ¬ ∃ (_ : twoCat alone) (f : pair ⟶ line) (g : line ⟶ pair),
        Nonempty (f ≫ g ≅ 𝟙 pair) ∧ Nonempty (g ≫ f ≅ 𝟙 line) :=
  ⟨fun x y => inferInstanceAs (𝟭 (x ⟶ y)).IsEquivalence, fun y => by
    obtain ⟨n, _, f, g, s, r, h⟩ := generates_line y
    exact ⟨n, fun _ => ⟨⟨()⟩⟩, f, g, s, r, h⟩, by
    rintro ⟨-, f, g, h, h'⟩
    exact not_equivalent f g h h'⟩

end ShortProofs.WeakEquivalence.TwoVec
