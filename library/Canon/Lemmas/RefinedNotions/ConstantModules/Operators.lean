/-
The category of operators of a symmetric monoidal category, over the pointed finite sets.
-/
import Canon.Lemmas.ComplementaryLemmas.OperatorNerve.SymmetricMonoidal
import Canon.Lemmas.ComplementaryLemmas.SymmetricCoherence.Standard
import Canon.Lemmas.InfinityCat.NFinOperad
import Canon.Lemmas.InfinityCat.RelativeLocalization.OperatorSegal
import Mathlib.CategoryTheory.Localization.Monoidal.Basic

/-!
# Tuples of objects of a symmetric monoidal category

The tuples of objects of a symmetric monoidal category form a category of operators.  A class of
morphisms that is closed under tensor products gives a stable class of maps of tuples.

## Main definitions

* `RefinedNotions.ConstantModules.singleTuple`: the objects as tuples with one member;
* `RefinedNotions.ConstantModules.positions`: the positions of the tuples;
* `RefinedNotions.ConstantModules.tupleClass`: the maps of tuples with components in a class.

## Main results

* `RefinedNotions.ConstantModules.isOperatorCategory_positions`: tuples form a category of operators;
* `RefinedNotions.ConstantModules.isStableVertical_tupleClass`: a monoidal class is kept by transport;
* `RefinedNotions.ConstantModules.tupleClass_of_componentHom`: the class is detected by the members.
-/

universe u

open CategoryTheory MonoidalCategory SymmetricOperators ComplementaryLemmas ComplementaryLemmas.OperatorNerve
open InfinityCat InfinityCat.Operators InfinityCat.RelativeLocalization

noncomputable section

namespace RefinedNotions.ConstantModules

variable {C : Type (u + 1)} [Category.{u} C] [MonoidalCategory C] [SymmetricCategory C]

section Families

variable {n : ℕ} {X Y Z : Fin n → C}

/-- A family of morphisms as a map of tuples. -/
def tupleMap (h : ∀ i, X i ⟶ Y i) : (⟨n, X⟩ : SymmetricOperators C) ⟶ ⟨n, Y⟩ :=
  ⟨𝟙 _, fun j => fibreTensorIdHom X j ≫ h j⟩

/-- The composite with a family of morphisms is taken componentwise. -/
theorem comp_tupleMap {x : SymmetricOperators C} (f : x ⟶ ⟨n, X⟩) (h : ∀ i, X i ⟶ Y i) :
    f ≫ tupleMap h = ⟨f.base, fun j => f.comp j ≫ h j⟩ := by
  have h1 := congrFun (eq_of_heq (Hom.ext_iff.1 (Category.comp_id f)).2)
  exact Hom.ext rfl (heq_of_eq (funext fun k => ((Category.assoc _ _ _).trans
    (congrArg _ (Category.assoc _ _ _))).symm.trans (congrArg (· ≫ h k) (h1 k))))

/-- Families of morphisms are composed componentwise. -/
theorem tupleMap_comp (h : ∀ i, X i ⟶ Y i) (h' : ∀ i, Y i ⟶ Z i) :
    tupleMap h ≫ tupleMap h' = tupleMap fun i => h i ≫ h' i :=
  (comp_tupleMap _ _).trans
    (Hom.ext rfl (heq_of_eq (funext fun _ => Category.assoc _ _ _)))

/-- The family of identities is the identity. -/
theorem tupleMap_id : tupleMap (fun i => 𝟙 (X i)) = 𝟙 (⟨n, X⟩ : SymmetricOperators C) :=
  Hom.ext rfl (heq_of_eq (funext fun _ => Category.comp_id _))

end Families

variable (C)

/-- The objects of a symmetric monoidal category, as tuples with one member. -/
def singleTuple : C ⥤ SymmetricOperators C where
  obj X := SymmetricCoherence.single X
  map f := SymmetricCoherence.singleMap f
  map_id _ := tupleMap_id
  map_comp f g := (tupleMap_comp (fun _ => f) fun _ => g).symm

/-- The positions of the tuples of objects of a symmetric monoidal category. -/
abbrev positions : SymmetricOperators C ⥤ FinPtd.{u + 1} :=
  forget C ⋙ FinPtd.ofFinPointed.{u + 1}

variable {C}

/-- The maps of tuples over an identity whose components lie in a class. -/
def tupleClass (W : MorphismProperty C) : MorphismProperty (SymmetricOperators C) :=
  fun X _ f => (positions C).IsHomLift (𝟙 ((positions C).obj X)) f ∧ ∀ j, W (f.comp j)

/-- Morphisms that are coCartesian over pointed maps are so over partial maps. -/
theorem isUniversalArrow_of_isCocartesianOver {x y : SymmetricOperators C} {f : x ⟶ y}
    (hf : IsCocartesianOver (forget C) f) : IsUniversalArrow (positions C) f := by
  intro z g ψ hψ
  have h0 : (forget C).map f ≫ FinPtd.toFinPointed.map ψ = (forget C).map g := by
    have h1 := congrArg FinPtd.toFinPointed.map hψ
    rwa [Functor.map_comp, Functor.comp_map, Functor.comp_map, FinPtd.toFinPointed_ofFinPointed_map,
      FinPtd.toFinPointed_ofFinPointed_map] at h1
  obtain ⟨h, ⟨h1, h2⟩, hu⟩ := hf g (FinPtd.toFinPointed.map ψ) h0
  refine ⟨h, ⟨congrArg FinPtd.ofFinPointed.{u + 1}.map h1, h2⟩, fun h' ⟨h1', h2'⟩ =>
    hu h' ⟨?_, h2'⟩⟩
  rw [← h1', Functor.comp_map, FinPtd.toFinPointed_ofFinPointed_map.{u + 1}]

/-- The projection of a tuple to a member lies over the map that keeps its position. -/
theorem positions_map_component (x : SymmetricOperators C) (i : Fin x.n) :
    (positions C).map (component x i) = FinPtd.rho.{u + 1} x.n i :=
  rfl

/-- It is coCartesian. -/
theorem isStronglyCocartesian_component (x : SymmetricOperators C) (i : Fin x.n) :
    (positions C).IsStronglyCocartesian (FinPtd.rho.{u + 1} x.n i) (component x i) :=
  (isUniversalArrow_of_isCocartesianOver (isCocartesianOver_component x i)).isStronglyCocartesian
    (positions_map_component x i ▸ IsHomLift.map (positions C) (component x i))

variable (C) in
/-- **The tuples form a category of operators.** -/
theorem isOperatorCategory_positions : IsOperatorCategory (positions C) where
  exists_lift x d φ := by
    let f : x ⟶ ⟨d.card, fibreTensor (FinPtd.toFinPointed.map φ) x.obj⟩ :=
      ⟨FinPtd.toFinPointed.map φ, fun _ => 𝟙 _⟩
    exact ⟨_, f, (isUniversalArrow_of_isCocartesianOver (isCocartesianOver_of_iso
      (fun _ => Iso.refl _) fun _ => rfl)).isStronglyCocartesian (IsHomLift.map (positions C) f)⟩
  exists_tuple {n} x hx := by
    choose Y hY using fun i => exists_eq_single (congrArg FinPtd.toFinPointed.obj (hx i))
    obtain rfl : x = fun i => ⟨1, fun _ => Y i⟩ := funext hY
    exact ⟨⟨n, Y⟩, component ⟨n, Y⟩, rfl, isStronglyCocartesian_component ⟨n, Y⟩⟩
  existsUnique_components {n} x y π hx hπ z φ f hf := by
    obtain ⟨m, Y⟩ := x
    obtain rfl : m = n := congrArg FinPtd.card hx
    let a : SymmetricOperators C := ⟨m, Y⟩
    have hc := isStronglyCocartesian_component a
    have hπ' : ∀ i, (positions C).IsStronglyCocartesian (FinPtd.rho.{u + 1} m i) (π i) := hπ
    let e i := Functor.IsCocartesian.codomainUniqueUpToIso (positions C) (FinPtd.rho.{u + 1} m i)
      (component a i) (π i)
    have he : ∀ i, component a i ≫ (e i).hom = π i := fun i =>
      Functor.IsCocartesian.fac (positions C) (FinPtd.rho.{u + 1} m i) (component a i) (π i)
    have he' : ∀ i, (positions C).IsHomLift (𝟙 (FinPtd.of 1)) (e i).inv := fun i =>
      Functor.IsCocartesian.map_isHomLift (positions C) (FinPtd.rho.{u + 1} m i) (π i)
        (component a i)
    have hfe : ∀ i, (positions C).map (f i ≫ (e i).inv) = φ ≫ FinPtd.rho.{u + 1} m i := fun i => by
      have := hf i
      have := he' i
      have : (positions C).IsHomLift ((φ ≫ FinPtd.rho.{u + 1} m i) ≫ 𝟙 _) (f i ≫ (e i).inv) :=
        inferInstance
      rw [Category.comp_id] at this
      exact (@IsHomLift.eq_of_isHomLift _ _ _ _ (positions C) _ ⟨1, fun _ => a.obj i⟩
        (φ ≫ FinPtd.rho.{u + 1} m i) (f i ≫ (e i).inv) this).symm
    obtain ⟨h, ⟨h1, h2⟩, hu⟩ := isProductOver_component a (FinPtd.toFinPointed.map φ)
      (fun i => f i ≫ (e i).inv) fun i => (FinPtd.toFinPointed.map_comp φ _).symm.trans
        ((congrArg FinPtd.toFinPointed.map (hfe i).symm).trans
          (FinPtd.toFinPointed_ofFinPointed_map.{u + 1} ((forget C).map (f i ≫ (e i).inv))))
    refine ⟨h, ⟨?_, fun i => ?_⟩, fun h' ⟨h1', h2'⟩ => hu h' ⟨?_, fun i => ?_⟩⟩
    · have h3 : (positions C).map h = φ := congrArg FinPtd.ofFinPointed.{u + 1}.map h1
      exact h3 ▸ IsHomLift.map (positions C) h
    · rw [← he, ← Category.assoc, h2, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    · exact (FinPtd.toFinPointed_ofFinPointed_map.{u + 1} _).symm.trans
        (congrArg FinPtd.toFinPointed.map
          (@IsHomLift.eq_of_isHomLift _ _ _ _ (positions C) z a φ h' h1').symm)
    · rw [← h2', ← he, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- A family of morphisms lies over the identity. -/
theorem isHomLift_tupleMap {n : ℕ} {X Y : Fin n → C} (h : ∀ i, X i ⟶ Y i) :
    (positions C).IsHomLift (𝟙 (FinPtd.of.{u + 1} n)) (tupleMap h) :=
  IsHomLift.map (positions C) (tupleMap h)

/-- The tensor product over a fibre of the identity is the member there. -/
instance isIso_fibreTensorIdHom {n : ℕ} (X : Fin n → C) (j : Fin n) :
    IsIso (fibreTensorIdHom X j) := by
  unfold fibreTensorIdHom listTensorSingletonHom
  infer_instance

/-- A map of tuples over an identity is a family of morphisms. -/
theorem exists_eq_tupleMap {n : ℕ} {X Y : Fin n → C} (f : (⟨n, X⟩ : SymmetricOperators C) ⟶ ⟨n, Y⟩)
    (hf : (positions C).map f = 𝟙 (FinPtd.of.{u + 1} n)) : ∃ h, f = tupleMap h := by
  obtain ⟨c, rfl⟩ := exists_comp_eq f (b := 𝟙 _) ((FinPtd.toFinPointed.{u + 1}.map_id _).symm.trans
    ((congrArg FinPtd.toFinPointed.map hf.symm).trans
      (FinPtd.toFinPointed_ofFinPointed_map.{u + 1} _)))
  exact ⟨fun i => inv (fibreTensorIdHom X i) ≫ c i,
    Hom.ext rfl (heq_of_eq (funext fun _ => (IsIso.hom_inv_id_assoc _ _).symm))⟩

/-- All maps of tuples over identities are families of morphisms. -/
theorem tupleMap_induction {motive : ∀ ⦃x y : SymmetricOperators C⦄, (x ⟶ y) → Prop}
    (h : ∀ {n : ℕ} {X Y : Fin n → C} (h : ∀ i, X i ⟶ Y i), motive (tupleMap h))
    {x y : SymmetricOperators C} (f : x ⟶ y) {d : FinPtd.{u + 1}}
    (hf : (positions C).IsHomLift (𝟙 d) f) : motive f := by
  obtain ⟨n, X⟩ := x
  obtain ⟨m, Y⟩ := y
  obtain rfl : n = m := congrArg FinPtd.card ((IsHomLift.domain_eq (positions C) (𝟙 d) f).trans
    (IsHomLift.codomain_eq (positions C) (𝟙 d) f).symm)
  obtain rfl : FinPtd.of n = d := IsHomLift.domain_eq (positions C) (𝟙 d) f
  obtain ⟨h', rfl⟩ := exists_eq_tupleMap f (@IsHomLift.eq_of_isHomLift _ _ _ _ (positions C)
    ⟨n, X⟩ ⟨n, Y⟩ (𝟙 _) f hf).symm
  exact h h'

/-- The composite of a family of morphisms with a map of tuples. -/
theorem tupleMap_comp_hom {n : ℕ} {X Y : Fin n → C} (h : ∀ i, X i ⟶ Y i)
    {z : SymmetricOperators C} (f : (⟨n, Y⟩ : SymmetricOperators C) ⟶ z) :
    tupleMap h ≫ f = ⟨f.base, fun j => listTensorMap h _ ≫ f.comp j⟩ := by
  refine Hom.ext rfl (heq_of_eq (funext fun k => ?_))
  refine (congrArg (fun t => (regroup (𝟙 _) f.base X k).hom ≫ t ≫ f.comp k)
    (listTensorMap_comp (fibreTensorIdHom X) h _)).trans ?_
  refine (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ((Category.assoc _ _ _).symm.trans ?_)
  exact (congrArg (· ≫ _) (SymmetricCoherence.regroup_id_left f.base X k)).trans
    (Category.id_comp _)

/-- A family of morphisms is invertible if and only if its members are. -/
theorem isIso_tupleMap_iff {n : ℕ} {X Y : Fin n → C} {h : ∀ i, X i ⟶ Y i} :
    IsIso (tupleMap h) ↔ ∀ i, IsIso (h i) := by
  have hinj : ∀ {X Y : Fin n → C} {h h' : ∀ i, X i ⟶ Y i}, tupleMap h = tupleMap h' → h = h' :=
    fun {X Y h h'} e => funext fun i => by
      have e' := congrFun (eq_of_heq (Hom.ext_iff.1 e).2) i
      exact (cancel_epi (fibreTensorIdHom X i)).1 e'
  constructor
  · intro H i
    obtain ⟨h', e⟩ := exists_eq_tupleMap (inv (tupleMap h)) (by
      rw [Functor.map_inv]
      exact IsIso.inv_id)
    have h1 := IsIso.hom_inv_id (tupleMap h)
    have h2 := IsIso.inv_hom_id (tupleMap h)
    rw [e, tupleMap_comp, ← tupleMap_id] at h1 h2
    exact ⟨h' i, congrFun (hinj h1) i, congrFun (hinj h2) i⟩
  · intro H
    refine ⟨tupleMap fun i => inv (h i), ?_, ?_⟩
    · rw [tupleMap_comp, ← tupleMap_id]
      exact congrArg tupleMap (funext fun i => IsIso.hom_inv_id _)
    · rw [tupleMap_comp, ← tupleMap_id]
      exact congrArg tupleMap (funext fun i => IsIso.inv_hom_id _)

/-- The components of a coCartesian map of tuples are invertible. -/
theorem isIso_comp_of_isUniversalArrow {x y : SymmetricOperators C} {f : x ⟶ y}
    (hf : IsUniversalArrow (positions C) f) (j : Fin y.n) : IsIso (f.comp j) := by
  let P := positions C
  let f₀ : x ⟶ ⟨y.n, fibreTensor f.base x.obj⟩ := ⟨f.base, fun _ => 𝟙 _⟩
  let t : (⟨y.n, fibreTensor f.base x.obj⟩ : SymmetricOperators C) ⟶ y := tupleMap f.comp
  have e : f₀ ≫ t = f := (comp_tupleMap f₀ f.comp).trans
    (Hom.ext rfl (heq_of_eq (funext fun _ => Category.id_comp _)))
  have h₀ : IsUniversalArrow P f₀ := isUniversalArrow_of_isCocartesianOver
    (isCocartesianOver_of_iso (fun _ => Iso.refl _) fun _ => rfl)
  have h1 := h₀.isStronglyCocartesian (IsHomLift.map P f₀)
  have h2 : P.IsStronglyCocartesian (P.map f₀ ≫ P.map t) (f₀ ≫ t) := by
    rw [← P.map_comp, e]
    exact hf.isStronglyCocartesian (IsHomLift.map P f)
  have h3 : P.IsStronglyCocartesian (P.map t) t :=
    Functor.IsStronglyCocartesian.of_comp P (f := P.map f₀) (φ := f₀)
  have h4 : IsIso (P.map t) := inferInstanceAs (IsIso (𝟙 (P.obj y)))
  have : IsIso t := Functor.IsStronglyCocartesian.isIso_of_base_isIso P (P.map t) t
  exact isIso_tupleMap_iff.1 this j

variable {W : MorphismProperty C}

/-- A family of morphisms is in the class if and only if its members are. -/
theorem tupleClass_tupleMap_iff [W.RespectsIso] {n : ℕ} {X Y : Fin n → C} {h : ∀ i, X i ⟶ Y i} :
    tupleClass W (tupleMap h) ↔ ∀ i, W (h i) :=
  (and_iff_right (isHomLift_tupleMap h)).trans
    (forall_congr' fun i => W.cancel_left_of_respectsIso (fibreTensorIdHom X i) (h i))

variable (W) in
/-- A map of tuples with one member is in the class if and only if this member is. -/
theorem tupleClass_singleTuple_map [W.RespectsIso] {X Y : C} (f : X ⟶ Y) :
    tupleClass W ((singleTuple C).map f) ↔ W f :=
  tupleClass_tupleMap_iff.trans (forall_const _)

omit [SymmetricCategory C] in
/-- Tensor products of morphisms of a monoidal class are in it. -/
theorem listTensorMap_mem [W.IsMonoidal] {ι : Type*} {X Y : ι → C} {h : ∀ i, X i ⟶ Y i}
    (hh : ∀ i, W (h i)) : ∀ l, W (listTensorMap h l)
  | [] => W.id_mem _
  | i :: l => W.tensorHom_mem _ _ (hh i) (listTensorMap_mem hh l)

variable (W) in
/-- **A monoidal class gives a stable class of maps of tuples.** -/
theorem isStableVertical_tupleClass [W.IsMonoidal] [W.RespectsIso] :
    IsStableVertical (positions C) (tupleClass W) where
  vertical _ _ _ hf := hf.1
  iso _ _ f hi hf := by
    refine tupleMap_induction (motive := fun _ _ f => IsIso f → tupleClass W f)
      (fun h hh => tupleClass_tupleMap_iff.2 fun i => ?_) f hf hi
    have := isIso_tupleMap_iff.1 hh i
    exact W.of_isIso (h i)
  comp x y z f g hf hg := by
    refine tupleMap_induction (motive := fun y z g => ∀ f : x ⟶ y, tupleClass W f →
      tupleClass W g → tupleClass W (f ≫ g)) (fun {n X Y} h f hf hg => ⟨?_, ?_⟩) g hg.1 f hf hg
    · have h1 := hf.1
      have h2 := IsHomLift.codomain_eq (positions C) (𝟙 ((positions C).obj x)) f
      have h3 : (positions C).IsHomLift (𝟙 ((positions C).obj x)) (tupleMap h) :=
        h2 ▸ isHomLift_tupleMap h
      infer_instance
    · rw [comp_tupleMap]
      exact fun j => W.comp_mem _ _ (hf.2 j) (tupleClass_tupleMap_iff.1 hg j)
  transport x x' y y' i j f φ φ' w w' hφ hφ' hw' e hw := by
    have key : ∀ {n m : ℕ} {X Y : Fin n → C} {X' Y' : Fin m → C} (h : ∀ i, X i ⟶ Y i)
        (h' : ∀ i, X' i ⟶ Y' i) (φ : (⟨n, X⟩ : SymmetricOperators C) ⟶ ⟨m, X'⟩)
        (φ' : (⟨n, Y⟩ : SymmetricOperators C) ⟶ ⟨m, Y'⟩), IsUniversalArrow (positions C) φ →
          IsUniversalArrow (positions C) φ' → φ ≫ tupleMap h' = tupleMap h ≫ φ' →
            tupleClass W (tupleMap h) → tupleClass W (tupleMap h') := by
      intro n m X Y X' Y' h h' φ φ' hφ hφ' e hw
      have hc := isIso_comp_of_isUniversalArrow hφ
      have hc' := isIso_comp_of_isUniversalArrow hφ'
      rw [comp_tupleMap, tupleMap_comp_hom] at e
      obtain ⟨α, c⟩ := φ
      obtain ⟨α', c'⟩ := φ'
      injection e with e1 e2
      subst e1
      refine tupleClass_tupleMap_iff.2 fun j => (W.cancel_left_of_respectsIso (c j) (h' j)).1 ?_
      rw [congrFun (eq_of_heq e2) j]
      exact (W.cancel_right_of_respectsIso _ (c' j)).2
        (listTensorMap_mem (tupleClass_tupleMap_iff.1 hw) _)
    exact tupleMap_induction (motive := fun x' y' w' => ∀ (φ : x ⟶ x') (φ' : y ⟶ y'),
      IsUniversalArrow (positions C) φ → IsUniversalArrow (positions C) φ' →
        φ ≫ w' = w ≫ φ' → tupleClass W w') (fun {m X' Y'} h' =>
        tupleMap_induction (motive := fun x y w => tupleClass W w → ∀ (φ : x ⟶ ⟨m, X'⟩)
          (φ' : y ⟶ ⟨m, Y'⟩), IsUniversalArrow (positions C) φ → IsUniversalArrow (positions C) φ' →
            φ ≫ tupleMap h' = w ≫ φ' → tupleClass W (tupleMap h'))
          (fun h hw φ φ' hφ hφ' e => key h h' φ φ' hφ hφ' e hw) w hw.1 hw) w' hw' φ φ'
            (isUniversalArrow_of_isStronglyCocartesian hφ)
            (isUniversalArrow_of_isStronglyCocartesian hφ') e

/-- The projections of tuples to a member are natural. -/
theorem tupleMap_comp_component {n : ℕ} {X Y : Fin n → C} (h : ∀ i, X i ⟶ Y i) (i : Fin n) :
    tupleMap h ≫ component ⟨n, Y⟩ i = component ⟨n, X⟩ i ≫ tupleMap fun _ => h i := by
  rw [tupleMap_comp_hom, comp_tupleMap]
  exact Hom.ext rfl (heq_of_eq (funext fun j =>
    listTensorMap_comp_singletonIso h (fibreList_proj i j)))

variable (W) in
/-- **The class is detected by the members** of the tuples. -/
theorem tupleClass_of_componentHom [W.IsMonoidal] [W.RespectsIso] {n : ℕ}
    {a b : (positions C).Fiber (FinPtd.of n)} (f : a ⟶ b)
    (hf : ∀ i, tupleClass W (componentHom (isOperatorCategory_positions C) f i).1) :
    tupleClass W f.1 := by
  obtain ⟨⟨m, X⟩, ha⟩ := a
  obtain ⟨⟨m', Y⟩, hb⟩ := b
  obtain rfl : m = n := congrArg FinPtd.card ha
  obtain rfl : m' = m := congrArg FinPtd.card hb
  obtain ⟨f, hf'⟩ := f
  obtain ⟨h, rfl⟩ := exists_eq_tupleMap f (@IsHomLift.eq_of_isHomLift _ _ _ _ (positions C)
    ⟨m', X⟩ ⟨m', Y⟩ (𝟙 _) f hf').symm
  refine tupleClass_tupleMap_iff.2 fun i => ?_
  let P := positions C
  let hP := isOperatorCategory_positions C
  have hμ := fun a => isStronglyCocartesian_memberHom hP a i
  have hκ := fun Z : Fin m' → C => isStronglyCocartesian_component ⟨m', Z⟩ i
  let e (Z : Fin m' → C) (hZ : P.obj ⟨m', Z⟩ = FinPtd.of m') :=
    have := hμ ⟨⟨m', Z⟩, hZ⟩
    have := hκ Z
    Functor.IsCocartesian.codomainUniqueUpToIso P (FinPtd.rho.{u + 1} m' i)
      (memberHom hP ⟨⟨m', Z⟩, hZ⟩ i) (component ⟨m', Z⟩ i)
  have he (Z : Fin m' → C) (hZ : P.obj ⟨m', Z⟩ = FinPtd.of m') :
      memberHom hP ⟨⟨m', Z⟩, hZ⟩ i ≫ (e Z hZ).hom = component ⟨m', Z⟩ i :=
    have := hμ ⟨⟨m', Z⟩, hZ⟩
    have := hκ Z
    Functor.IsCocartesian.fac P (FinPtd.rho.{u + 1} m' i)
      (memberHom hP ⟨⟨m', Z⟩, hZ⟩ i) (component ⟨m', Z⟩ i)
  have he' (Z : Fin m' → C) (hZ : P.obj ⟨m', Z⟩ = FinPtd.of m') :
      P.IsStronglyCocartesian (𝟙 (FinPtd.of 1)) (e Z hZ).hom :=
    have := hμ ⟨⟨m', Z⟩, hZ⟩
    have := hκ Z
    have : P.IsHomLift (𝟙 (FinPtd.of 1)) (e Z hZ).hom :=
      Functor.IsCocartesian.map_isHomLift P (FinPtd.rho.{u + 1} m' i)
        (memberHom hP ⟨⟨m', Z⟩, hZ⟩ i) (component ⟨m', Z⟩ i)
    inferInstance
  have h1 := isHomLift_tupleMap fun _ : Fin 1 => h i
  refine tupleClass_tupleMap_iff.1 ((isStableVertical_tupleClass W).transport (𝟙 _) (e X ha).hom
    (e Y hb).hom _ (tupleMap fun _ : Fin 1 => h i) (he' X ha) (he' Y hb) h1 ?_ (hf i)) 0
  have := (he' X ha).toIsHomLift
  have := (he' Y hb).toIsHomLift
  let a : P.Fiber (FinPtd.of m') := ⟨⟨m', X⟩, ha⟩
  let b : P.Fiber (FinPtd.of m') := ⟨⟨m', Y⟩, hb⟩
  let g : a ⟶ b := ⟨tupleMap h, hf'⟩
  have := (componentHom hP g i).2
  exact congrArg Subtype.val (member_hom_ext hP (a := a)
    (y := ⟨⟨1, fun _ => Y i⟩, rfl⟩) (g := ⟨_, inferInstance⟩) (g' := ⟨_, inferInstance⟩)
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ tupleMap fun _ => h i) (he X ha)).trans
      ((tupleMap_comp_component h i).symm.trans ((congrArg (tupleMap h ≫ ·) (he Y hb).symm).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (e Y hb).hom)
          (memberHom_componentHom hP g i).symm).trans
            (Category.assoc _ _ _))))))))

end RefinedNotions.ConstantModules

end
