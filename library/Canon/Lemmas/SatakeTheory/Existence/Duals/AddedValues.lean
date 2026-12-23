import Canon.Lemmas.SatakeTheory.Existence.Duals.AddedSteps
import Canon.Lemmas.SatakeTheory.Existence.Exchange.CommonJoin

/-!
# Values added to an object

An object over a tuple of colours is the tuple of its members, so that one more member may be added
to it.  With a value of a functor of one label as the new member this is a functor of the object and
of the argument of the value.

## Main definitions and results

* `SatakeTheory.HasTuples.isStronglyCocartesian_of_members`: universal arrows from their parts.
* `SatakeTheory.OneLabelFunctor.add`, `SatakeTheory.OneLabelFunctor.addMap`: added values.
* `SatakeTheory.epi_of_isStronglyCocartesian`: universal arrows to objects over tuples of Hecke
  colours are epimorphisms.
-/

universe w v₁ u₁ v₂ u₂

open CategoryTheory MonoidalCategory InfinityCat LanglandsStatement FactorisationOperad
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory

variable {𝒳 : Type u₂} [Category.{v₂} 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{w}}

namespace HasTuples

variable (hP : HasTuples P)
include hP

/-- **An arrow to an object over several positions is universal** when its parts are. -/
theorem isStronglyCocartesian_of_members {X Y : FactorisationOperad.{w}} {f : X ⟶ Y} {x y : 𝒳}
    {z : Fin Y.index.card → 𝒳} {π : ∀ b, y ⟶ z b}
    (hπ : ∀ b, P.IsStronglyCocartesian (positionMap Y b) (π b)) {φ : x ⟶ y}
    (hφ : P.IsHomLift f φ)
    (h : ∀ b, P.IsStronglyCocartesian (f ≫ positionMap Y b) (φ ≫ π b)) :
    P.IsStronglyCocartesian f φ := by
  have hx : P.obj x = X := IsHomLift.domain_eq P f φ
  have hy : P.obj y = Y := IsHomLift.codomain_eq P f φ
  obtain ⟨y', ψ, hψ⟩ := hP.hasImages f x hx
  have hy' : P.obj y' = Y := IsHomLift.codomain_eq P f ψ
  obtain ⟨i, hi, rfl⟩ := exists_fac hψ hφ (Category.comp_id f).symm
  have hi' : ∀ b, P.IsStronglyCocartesian (positionMap Y b) (i ≫ π b) := fun b =>
    isStronglyCocartesian_of_fac hψ inferInstance (Category.assoc ψ i (π b) ▸ h b) rfl
  obtain ⟨j, ⟨hj, e⟩, -⟩ := hP.hasMembers (𝟙 Y) hy hy' (fun b => i ≫ π b) hi' π fun b =>
    isHomLift_congr (hπ b).toIsHomLift (Category.id_comp _).symm
  have hid : ∀ {a : 𝒳} {k : a ⟶ a} (_ : P.obj a = Y) {ρ : ∀ b, a ⟶ z b}
      (_ : ∀ b, P.IsStronglyCocartesian (positionMap Y b) (ρ b)) (_ : P.IsHomLift (𝟙 Y) k)
      (_ : ∀ b, k ≫ ρ b = ρ b), k = 𝟙 a := fun {a k} ha {ρ} hρ hk e =>
    (hP.hasMembers (𝟙 Y) ha ha ρ hρ ρ fun b => isHomLift_congr (hρ b).toIsHomLift
      (Category.id_comp _).symm).unique ⟨hk, e⟩ ⟨IsHomLift.id ha, fun b => Category.id_comp _⟩
  have : IsIso i := ⟨j, hid hy' hi' inferInstance fun b => by rw [Category.assoc, e],
    hid hy hπ inferInstance fun b => by rw [Category.assoc, e]⟩
  exact isStronglyCocartesian_comp (g := 𝟙 _) hψ inferInstance (Category.comp_id f).symm

variable {X : FactorisationOperad.{w}} {Z A B : 𝒳} {p : Z ⟶ A} {q : Z ⟶ B}

/-- **An arrow to an object with an added step** is a pair of arrows. -/
theorem existsUnique_added (hp : P.IsStronglyCocartesian (forgetStep X) p)
    (hq : P.IsStronglyCocartesian (addedStep X) q) {R : FactorisationOperad.{w}}
    {h : R ⟶ addStep X} {D : 𝒳} {φ : D ⟶ A} {ψ : D ⟶ B} (hφ : P.IsHomLift (h ≫ forgetStep X) φ)
    (hψ : P.IsHomLift (h ≫ addedStep X) ψ) :
    ∃! θ : D ⟶ Z, P.IsHomLift h θ ∧ θ ≫ p = φ ∧ θ ≫ q = ψ := by
  have hA : P.obj A = X := IsHomLift.codomain_eq P (forgetStep X) p
  have hD : P.obj D = R := IsHomLift.domain_eq P (h ≫ forgetStep X) φ
  choose E m hm using fun b => hP.hasImages (positionMap X b) A hA
  have hφm : ∀ b, P.IsHomLift ((h ≫ forgetStep X) ≫ positionMap X b) (φ ≫ m b) := fun b =>
    isHomLift_comp hφ (hm b).toIsHomLift rfl
  obtain ⟨θ, ⟨hθ, e⟩, hu⟩ := hP.hasMembers h hD (IsHomLift.domain_eq P (forgetStep X) p)
    (E := (Fin.cons B E : Fin (X.index.card + 1) → 𝒳)) (Fin.cases q fun b => p ≫ m b)
    (Fin.cases hq fun b => isStronglyCocartesian_comp hp (hm b) (forgetStep_positionMap X b).symm)
    (Fin.cases ψ fun b => φ ≫ m b) (Fin.cases hψ fun b => isHomLift_congr (hφm b)
      ((Category.assoc _ _ _).trans (congrArg (h ≫ ·) (forgetStep_positionMap X b))))
  refine ⟨θ, ⟨hθ, ?_, e (newStep X)⟩, fun θ' ⟨hθ', e₁, e₂⟩ => hu θ' ⟨hθ', Fin.cases e₂ fun b => ?_⟩⟩
  · exact (hP.hasMembers (h ≫ forgetStep X) hD hA m hm (fun b => φ ≫ m b) hφm).unique
      ⟨isHomLift_comp hθ hp.toIsHomLift rfl, fun b =>
        (Category.assoc _ _ _).trans (e (keptStep X b))⟩ ⟨hφ, fun _ => rfl⟩
  · exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ m b) e₁)

/-- Arrows to an object with an added step are equal when their parts are. -/
theorem added_ext (hp : P.IsStronglyCocartesian (forgetStep X) p)
    (hq : P.IsStronglyCocartesian (addedStep X) q) {D : 𝒳} {θ θ' : D ⟶ Z} (h : θ ≫ p = θ' ≫ p)
    (h' : θ ≫ q = θ' ≫ q) : θ = θ' := by
  have e : P.obj Z = addStep X := IsHomLift.domain_eq P (forgetStep X) p
  have key : ∀ {S : FactorisationOperad.{w}} {f : addStep X ⟶ S} {E : 𝒳} {m : Z ⟶ E}
      (_ : P.IsHomLift f m) (_ : θ ≫ m = θ' ≫ m),
      (P.map θ ≫ eqToHom e) ≫ f = (P.map θ' ≫ eqToHom e) ≫ f := by
    intro S f E m hm hθ
    have : P.IsHomLift ((P.map θ' ≫ eqToHom e) ≫ f) (θ ≫ m) := hθ ▸ inferInstance
    exact (IsHomLift.fac P ((P.map θ ≫ eqToHom e) ≫ f) (θ ≫ m)).trans
      (IsHomLift.fac P ((P.map θ' ≫ eqToHom e) ≫ f) (θ ≫ m)).symm
  have hf : P.map θ ≫ eqToHom e = P.map θ' ≫ eqToHom e :=
    addStep_ext (key hp.toIsHomLift h) (key hq.toIsHomLift h')
  exact (hP.existsUnique_added hp hq (h := P.map θ ≫ eqToHom e) (φ := θ ≫ p) (ψ := θ ≫ q)
    inferInstance inferInstance).unique ⟨inferInstance, rfl, rfl⟩
      ⟨hf ▸ inferInstance, h.symm, h'.symm⟩

/-- **An arrow to an object with an added step is universal** when its parts are. -/
theorem isStronglyCocartesian_added (hp : P.IsStronglyCocartesian (forgetStep X) p)
    (hq : P.IsStronglyCocartesian (addedStep X) q) {R : FactorisationOperad.{w}}
    {h : R ⟶ addStep X} {D : 𝒳} {θ : D ⟶ Z} (hθ : P.IsHomLift h θ)
    (h₁ : P.IsStronglyCocartesian (h ≫ forgetStep X) (θ ≫ p))
    (h₂ : P.IsStronglyCocartesian (h ≫ addedStep X) (θ ≫ q)) : P.IsStronglyCocartesian h θ := by
  choose E m hm using fun b =>
    hP.hasImages (positionMap X b) A (IsHomLift.codomain_eq P (forgetStep X) p)
  refine hP.isStronglyCocartesian_of_members (Y := addStep X) (y := Z)
    (z := (Fin.cons B E : Fin (X.index.card + 1) → 𝒳)) (π := Fin.cases q fun b => p ≫ m b)
    (Fin.cases hq fun b => isStronglyCocartesian_comp hp (hm b) (forgetStep_positionMap X b).symm)
    hθ (Fin.cases h₂ fun b => ?_)
  exact Category.assoc θ p (m b) ▸ isStronglyCocartesian_comp h₁ (hm b)
    ((congrArg (h ≫ ·) (forgetStep_positionMap X b)).symm.trans (Category.assoc _ _ _).symm)

/-- **An object with an added step** exists for each object and each object over one step. -/
theorem exists_added (hA : P.obj A = X) (hB : P.obj B = steps 1) :
    ∃ (Z : 𝒳) (p : Z ⟶ A) (q : Z ⟶ B), P.IsStronglyCocartesian (forgetStep X) p ∧
      P.IsStronglyCocartesian (addedStep X) q := by
  choose E m hm using fun b => hP.hasImages (positionMap X b) A hA
  obtain ⟨Z, π, hZ, hπ⟩ := hP.exists_tuple (addStep X)
    (Fin.cons B E : Fin (X.index.card + 1) → 𝒳)
    (Fin.cases hB fun b => @IsHomLift.codomain_eq _ _ _ _ P _ _ _ _ _ (m b) (hm b).toIsHomLift)
  have hπ' : ∀ b, P.IsStronglyCocartesian (forgetStep X ≫ positionMap X b) (π (keptStep X b)) :=
    fun b => (forgetStep_positionMap X b).symm ▸ hπ (keptStep X b)
  obtain ⟨p, ⟨hp, e⟩, -⟩ := hP.hasMembers (forgetStep X) hZ hA m hm (fun b => π (keptStep X b))
    fun b => (hπ' b).toIsHomLift
  exact ⟨Z, p, π (newStep X), hP.isStronglyCocartesian_of_members hm hp fun b => (e b).symm ▸ hπ' b,
    hπ (newStep X)⟩

end HasTuples

/-- Universal arrows to objects over tuples of Hecke colours are epimorphisms. -/
theorem epi_of_isStronglyCocartesian {X Y : FactorisationOperad.{w}} {f : X ⟶ Y}
    (hY : ∀ b, (Y.colour b).isHecke = true) {x y : 𝒳} {φ : x ⟶ y}
    (hφ : P.IsStronglyCocartesian f φ) : Epi φ where
  left_cancellation {z} g h e := by
    have hy : P.obj y = Y := IsHomLift.codomain_eq P f φ
    subst hy
    have := epi_of_isHecke f hY
    have e' : P.map g = P.map h := by
      have : P.IsHomLift (f ≫ P.map h) (φ ≫ g) := e ▸ inferInstance
      exact (cancel_epi f).1 ((IsHomLift.fac P (f ≫ P.map g) (φ ≫ g)).trans
        (IsHomLift.fac P (f ≫ P.map h) (φ ≫ g)).symm)
    have : P.IsHomLift (P.map g) h := e' ▸ inferInstance
    exact eq_of_fac hφ (g := P.map g) inferInstance this e

namespace OneLabelFunctor

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] (F : OneLabelFunctor C P)
  (hP : HasTuples P)

/-- An object with an added value. -/
def add (A : 𝒳) (V : C) : 𝒳 :=
  (hP.exists_added (A := A) rfl (F.obj_toFunctor V)).choose

/-- The object without the added value. -/
def base (A : 𝒳) (V : C) : F.add hP A V ⟶ A :=
  (hP.exists_added (A := A) rfl (F.obj_toFunctor V)).choose_spec.choose

/-- The added value. -/
def added (A : 𝒳) (V : C) : F.add hP A V ⟶ F.toFunctor.obj V :=
  (hP.exists_added (A := A) rfl (F.obj_toFunctor V)).choose_spec.choose_spec.choose

variable {X Y : FactorisationOperad.{w}} {A B : 𝒳} {V W : C}

theorem isStronglyCocartesian_base (hA : P.obj A = X) :
    P.IsStronglyCocartesian (forgetStep X) (F.base hP A V) :=
  hA ▸ (hP.exists_added (A := A) rfl (F.obj_toFunctor V)).choose_spec.choose_spec.choose_spec.1

theorem isStronglyCocartesian_added (hA : P.obj A = X) :
    P.IsStronglyCocartesian (addedStep X) (F.added hP A V) :=
  hA ▸ (hP.exists_added (A := A) rfl (F.obj_toFunctor V)).choose_spec.choose_spec.choose_spec.2

variable {F hP}

/-- Arrows to an object with an added value are equal when their parts are. -/
theorem add_ext {D : 𝒳} {θ θ' : D ⟶ F.add hP A V} (h : θ ≫ F.base hP A V = θ' ≫ F.base hP A V)
    (h' : θ ≫ F.added hP A V = θ' ≫ F.added hP A V) : θ = θ' :=
  hP.added_ext (F.isStronglyCocartesian_base hP rfl) (F.isStronglyCocartesian_added hP rfl) h h'

variable (F hP)

theorem exists_addMap (a : A ⟶ B) (f : V ⟶ W) : ∃ θ : F.add hP A V ⟶ F.add hP B W,
    P.IsHomLift (mapStep (P.map a)) θ ∧ θ ≫ F.base hP B W = F.base hP A V ≫ a ∧
      θ ≫ F.added hP B W = F.added hP A V ≫ F.toFunctor.map f :=
  (hP.existsUnique_added (F.isStronglyCocartesian_base hP rfl)
    (F.isStronglyCocartesian_added hP rfl)
    (isHomLift_comp (F.isStronglyCocartesian_base hP rfl).toIsHomLift inferInstance
      (mapStep_forgetStep _))
    (isHomLift_comp (g := 𝟙 _) (F.isStronglyCocartesian_added hP rfl).toIsHomLift
      (F.isHomLift_map f) (by rw [mapStep_addedStep, Category.comp_id]))).exists

/-- Maps of objects with added values. -/
def addMap (a : A ⟶ B) (f : V ⟶ W) : F.add hP A V ⟶ F.add hP B W :=
  (F.exists_addMap hP a f).choose

@[reassoc (attr := simp)]
theorem addMap_base (a : A ⟶ B) (f : V ⟶ W) :
    F.addMap hP a f ≫ F.base hP B W = F.base hP A V ≫ a :=
  (F.exists_addMap hP a f).choose_spec.2.1

@[reassoc (attr := simp)]
theorem addMap_added (a : A ⟶ B) (f : V ⟶ W) :
    F.addMap hP a f ≫ F.added hP B W = F.added hP A V ≫ F.toFunctor.map f :=
  (F.exists_addMap hP a f).choose_spec.2.2

theorem isHomLift_addMap {k : X ⟶ Y} {a : A ⟶ B} (ha : P.IsHomLift k a) (f : V ⟶ W) :
    P.IsHomLift (mapStep k) (F.addMap hP a f) := by
  subst_hom_lift P k a
  exact (F.exists_addMap hP _ f).choose_spec.1

@[reassoc]
theorem addMap_comp {D : 𝒳} {U : C} (a : A ⟶ B) (b : B ⟶ D) (f : V ⟶ W) (g : W ⟶ U) :
    F.addMap hP a f ≫ F.addMap hP b g = F.addMap hP (a ≫ b) (f ≫ g) :=
  add_ext (by simp) (by simp)

theorem addMap_id (A : 𝒳) (V : C) : F.addMap hP (𝟙 A) (𝟙 V) = 𝟙 _ :=
  add_ext (by simp) (by simp)

@[reassoc]
theorem addMap_comp_left {D : 𝒳} (a : A ⟶ B) (b : B ⟶ D) (V : C) :
    F.addMap hP (a ≫ b) (𝟙 V) = F.addMap hP a (𝟙 V) ≫ F.addMap hP b (𝟙 V) := by
  simp [addMap_comp]

@[reassoc]
theorem addMap_comp_right (A : 𝒳) {U V W : C} (f : U ⟶ V) (g : V ⟶ W) :
    F.addMap hP (𝟙 A) (f ≫ g) = F.addMap hP (𝟙 A) f ≫ F.addMap hP (𝟙 A) g := by
  simp [addMap_comp]

@[reassoc]
theorem addMap_exchange (a : A ⟶ B) (f : V ⟶ W) :
    F.addMap hP (𝟙 A) f ≫ F.addMap hP a (𝟙 W) = F.addMap hP a (𝟙 V) ≫ F.addMap hP (𝟙 B) f := by
  simp [addMap_comp]

/-- Maps of values are over the identity. -/
theorem isHomLift_addMap_id (hA : P.obj A = X) (f : V ⟶ W) :
    P.IsHomLift (𝟙 (addStep X)) (F.addMap hP (𝟙 A) f) :=
  mapStep_id X ▸ F.isHomLift_addMap hP (IsHomLift.id hA) f

/-- Isomorphisms of values are universal. -/
theorem isStronglyCocartesian_addMap_iso (hA : P.obj A = X) (f : V ≅ W) :
    P.IsStronglyCocartesian (𝟙 (addStep X)) (F.addMap hP (𝟙 A) f.hom) := by
  have := F.isHomLift_addMap_id hP hA f.hom
  have : IsIso (F.addMap hP (𝟙 A) f.hom) := ⟨F.addMap hP (𝟙 A) f.inv,
    by simp [addMap_comp, addMap_id], by simp [addMap_comp, addMap_id]⟩
  infer_instance

theorem isStronglyCocartesian_addMap {k : X ⟶ Y} {a : A ⟶ B} (ha : P.IsStronglyCocartesian k a)
    (V : C) : P.IsStronglyCocartesian (mapStep k) (F.addMap hP a (𝟙 V)) := by
  have hA : P.obj A = X := IsHomLift.domain_eq P k a
  have hB : P.obj B = Y := IsHomLift.codomain_eq P k a
  refine hP.isStronglyCocartesian_added (F.isStronglyCocartesian_base hP hB)
    (F.isStronglyCocartesian_added hP hB) (F.isHomLift_addMap hP ha.toIsHomLift _) ?_ ?_
  · rw [addMap_base]
    exact isStronglyCocartesian_comp (F.isStronglyCocartesian_base hP hA) ha (mapStep_forgetStep k)
  · rw [addMap_added, CategoryTheory.Functor.map_id, Category.comp_id, mapStep_addedStep]
    exact F.isStronglyCocartesian_added hP hA

end OneLabelFunctor

end SatakeTheory
