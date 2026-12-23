/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.DerivedSystems
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.ProductsOfClasses

/-!
# Products of crystals from classes

Let the derived categories of some modules on spaces be equivalent to monoidal categories with
pullbacks.  If inverse images of modules along maps to other spaces have dual product classes, then
the pullbacks of the values of these modules have products.

## Main definitions and results

* `SatakeTheory.HasRigidProducts`: natural endomorphisms of products of modules are constants.
* `SatakeTheory.DerivedSystem.single`, `SatakeTheory.DerivedSystem.IsValue`: the values of modules in
  one degree.
* `SatakeTheory.DerivedSystem.nonempty_products`: the products.
-/

noncomputable section

universe t t' w v v' u u' v₂ u₂

open CategoryTheory Limits Abelian LanglandsSatake MonoidalCategory

namespace SatakeTheory

/-- A product of objects with properties, as a functor of pairs. -/
def restrictPairs {A₁ A₂ B : Type*} [Category* A₁] [Category* A₂] [Category* B]
    {P₁ : ObjectProperty A₁} {P₂ : ObjectProperty A₂} {R : ObjectProperty B} {F : A₁ ⥤ A₂ ⥤ B}
    (hF : ∀ M N, P₁ M → P₂ N → R ((F.obj M).obj N)) :
    P₁.FullSubcategory × P₂.FullSubcategory ⥤ R.FullSubcategory :=
  Functor.uncurry.obj (restrictBifunctor P₁ P₂ hF)

/-- On threefold products of spaces that compose, inverse images and products of modules with a
property have only constants as natural endomorphisms. -/
structure HasRigidProducts (k : Type t') [Field k] {V : Type u'} [Category.{v'} V] {M : V → Type u}
    [∀ P, Category.{v} (M P)] [∀ P, Abelian (M P)] [∀ P, Linear k (M P)] {Φ : PullbackSystem M}
    {E : ExternalSystem Φ} (Q : ∀ P, ObjectProperty (M P))
    (hf : ∀ {P W : V} (f : P ⟶ W) (A : M W), Q W A → Q P ((Φ.pull f).obj A))
    (hE : ∀ {P R : V} (A : M P) (B : M R), Q P A → Q R B → Q _ (((E.ext P R).obj A).obj B))
    {Y : ℕ → ℕ → V} (μ : ∀ {a b c}, a ≤ b → b ≤ c → ((E.tensor.obj (Y b c)).obj (Y a b) ⟶ Y a c)) :
    Prop where
  whole {a b c e : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (hce : c ≤ e) : HasScalarEndomorphisms k
    (restrictFunctor (hf (E.tmap (μ hbc hce) (𝟙 (Y a b)) ≫ μ hab (hbc.trans hce))))
  first {a b c e : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (hce : c ≤ e) : HasScalarEndomorphisms k
    (restrictPairs (hE (P := Y b e) (R := Y a b)) ⋙
      restrictFunctor (hf (E.tmap (μ hbc hce) (𝟙 (Y a b)))))
  last {a b c e : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (hce : c ≤ e) : HasScalarEndomorphisms k
    (restrictPairs (hE (P := Y c e) (R := Y a c)) ⋙
      restrictFunctor (hf (E.tmap (𝟙 (Y c e)) (μ hab hbc))))
  triple {a b c e : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (hce : c ≤ e) : HasScalarEndomorphisms k
    ((restrictPairs (hE (P := Y c e) (R := Y b c))).prod (𝟭 (Q (Y a b)).FullSubcategory) ⋙
      restrictPairs hE)

namespace DerivedSystem

variable {V : Type u'} [Category.{v'} V] {M : V → Type u} [∀ P, Category.{v} (M P)]
  [∀ P, Abelian (M P)] [∀ P, HasExt.{w} (M P)] {Φ : PullbackSystem M} {E : ExternalSystem Φ}
  {𝒞 : V → Type u₂} [∀ P, Category.{v₂} (𝒞 P)] [∀ P, MonoidalCategory (𝒞 P)]
  {pull : ∀ {P Q : V}, (P ⟶ Q) → 𝒞 Q ⥤ 𝒞 P} (S : DerivedSystem.{w, t} E @pull)

section

attribute [local instance 0] Preadditive.fullSubcategory
  ObjectProperty.instHasZeroMorphismsFullSubcategory

attribute [local instance] abelian additive limits colimits

/-- The values of modules in one degree. -/
def single {P : V} (hP : S.good P) (d : ℤ) : (S.prop P).FullSubcategory ⥤ 𝒞 P :=
  letI := S.derived hP
  DerivedCategory.singleFunctor _ d ⋙ S.crystals hP

variable [∀ P, Preadditive (𝒞 P)]

/-- The values of modules in one degree are those of the system. -/
def valueIso {P : V} (hP : S.good P) {r d : ℤ} (h : r + d = 0) :
    (S.value hP).obj r ≅ S.single hP d :=
  letI := S.derived hP
  Functor.isoWhiskerRight ((DerivedCategory.singleFunctors _).shiftIso r d 0 h) (S.crystals hP)

/-- The values of inverse images of modules are the pullbacks of the values in one degree. -/
theorem nonempty_pullIso {P W : V} (hP : S.good P) (hW : S.good W) (f : P ⟶ W) {r d : ℤ}
    (h : r + d = 0) :
    Nonempty (restrictFunctor (S.prop_pull f) ⋙ (S.value hP).obj r ≅ S.single hW d ⋙ pull f) :=
  (S.nonempty_lift hP hW f).map fun l =>
    l.iso r ≪≫ Functor.isoWhiskerRight (S.valueIso hW h) (pull f)

end

section

variable {k : Type t'} [Field k] [∀ P, Linear k (M P)] {P : V} (hP : S.good P) (d : ℤ)

/-- An object with multiplications by constants is the value of a module in a degree. -/
def IsValue {A : M P} (hA : S.prop P A) (v : 𝒞 P) (z : k → (v ⟶ v)) : Prop :=
  ∃ e : (S.single hP d).obj ⟨A, hA⟩ ≅ v, ∀ c : k,
    (S.single hP d).map (c • 𝟙 (⟨A, hA⟩ : (S.prop P).FullSubcategory)) ≫ e.hom = e.hom ≫ z c

/-- The values of modules that depend on an object of a linear category. -/
theorem isValue_of_eq {𝒟 𝒜 ℬ : Type*} [Category* 𝒟] [Category* 𝒜] [Category* ℬ] [Preadditive 𝒟]
    [Linear k 𝒟] {L : 𝒟 ⥤ (S.prop P).FullSubcategory} {T : (S.prop P).FullSubcategory ⥤ 𝒜}
    {F : 𝒜 ⥤ ℬ} {U : ℬ ⥤ 𝒞 P} {G : 𝒟 ⥤ ℬ} (hS : S.single hP d = T ⋙ F ⋙ U) (hG : G = L ⋙ T ⋙ F)
    (x : 𝒟) (hL : ∀ c : k, L.map (c • 𝟙 x) = c • 𝟙 (L.obj x)) :
    S.IsValue hP d (L.obj x).property (U.obj (G.obj x)) fun c : k => U.map (G.map (c • 𝟙 x)) := by
  subst hG
  have key : ∃ e : (T ⋙ F ⋙ U).obj (L.obj x) ≅ U.obj ((L ⋙ T ⋙ F).obj x), ∀ c : k,
      (T ⋙ F ⋙ U).map (c • 𝟙 (L.obj x)) ≫ e.hom =
        e.hom ≫ U.map ((L ⋙ T ⋙ F).map (c • 𝟙 x)) := by
    refine ⟨Iso.refl _, fun c => ?_⟩
    rw [← hL]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  rw [← hS] at key
  exact key

end

variable [∀ P, Preadditive (𝒞 P)] [∀ {P Q : V} (f : P ⟶ Q), (pull f).Monoidal]
  (κ : PullbackComp pull) (N : AssociatorSystem E) {k : Type t'} [Field k] [∀ P, Linear k (M P)]
  [∀ {P Q : V} (f : P ⟶ Q), (Φ.pull f).Linear k]
  [∀ (P : V) (K : M P), IsIso ((Φ.idMap P).app K)]
  [∀ {P U Q W : V} (f : P ⟶ U) (g : Q ⟶ W) (A : M U) (B : M W), IsIso (E.theta f g A B)]
  [∀ {Q P W : V} (g : Q ⟶ P) (f : P ⟶ W) (h : Q ⟶ W) (e : g ≫ f = h) (K : M W),
    IsIso ((Φ.compMap g f h e).app K)]
  [∀ {P Q R : V} (A : M P) (B : M Q) (C : M R), IsIso (N.assocM A B C)] {Y W : ℕ → ℕ → V}
  {μ : ∀ {a b c}, a ≤ b → b ≤ c → ((E.tensor.obj (Y b c)).obj (Y a b) ⟶ Y a c)}
  {𝒮 : Type*} [Category* 𝒮] [MonoidalCategory 𝒮] [Preadditive 𝒮] [Linear k 𝒮] {I : Type*}
  {s : I → 𝒮} {n : I → ℕ}
  {hμ : ∀ {a b c e} (hab : a ≤ b) (hbc : b ≤ c) (hce : c ≤ e),
    N.assocV (Y c e) (Y b c) (Y a b) ≫ E.tmap (𝟙 _) (μ hab hbc) ≫ μ (hab.trans hbc) hce =
      E.tmap (μ hbc hce) (𝟙 _) ≫ μ hab (hbc.trans hce)}
  {d : ℕ → ℕ → ℕ → ℕ} (ι : ∀ a b, Y a b ⟶ W a b) {B : I → ∀ a b, M (W a b)}
  (Ψ : DualProductClasses k N hμ d s fun i a b => (Φ.pull (ι a b)).obj (B i a b))
  (hY : ∀ {a b}, a ≤ b → S.good (Y a b)) (hW : ∀ {a b}, a ≤ b → S.good (W a b))
  (hB : ∀ i {a b}, a + n i ≤ b → S.prop (W a b) (B i a b)) (D : ℕ → ℕ → ℤ)
  (hD : ∀ {a b c}, a ≤ b → b ≤ c → D b c + D a b = D a c + d a b c)
  {v : ∀ (i : I) {a b : ℕ}, a + n i ≤ b → 𝒞 (W a b)}
  {z : ∀ (i : I) {a b : ℕ} (h : a + n i ≤ b), k → (v i h ⟶ v i h)}
  (hv : ∀ (i : I) {a b : ℕ} (h : a + n i ≤ b),
    S.IsValue (hW (by omega)) (D a b) (hB i h) (v i h) (z i h))

include Ψ hY hD hv in
/-- **Products of pullbacks of values** from dual product classes. -/
theorem nonempty_products
    (a₁ : ∀ P Q R, N.assocV P Q R ≫ S.fst P ((E.tensor.obj Q).obj R) =
      S.fst ((E.tensor.obj P).obj Q) R ≫ S.fst P Q)
    (a₂ : ∀ P Q R, N.assocV P Q R ≫ S.snd P ((E.tensor.obj Q).obj R) ≫ S.fst Q R =
      S.fst ((E.tensor.obj P).obj Q) R ≫ S.snd P Q)
    (a₃ : ∀ P Q R, N.assocV P Q R ≫ S.snd P ((E.tensor.obj Q).obj R) ≫ S.snd Q R =
      S.snd ((E.tensor.obj P).obj Q) R)
    (h : HasRigidProducts k S.prop S.prop_pull S.prop_ext μ) :
    Nonempty (SystemProducts κ N S.fst S.snd μ s (K := fun i {a b} h => (pull (ι a b)).obj (v i h))
      fun i {a b} h c => (pull (ι a b)).map (z i h c)) := by
  obtain ⟨P⟩ := S.toValues.nonempty_products κ N Ψ (n := n) hY
    (fun i {a b} h => S.prop_pull (ι a b) _ (hB i h)) (fun a b => - D a b)
    (fun {a b c} hab hbc => by have := hD hab hbc; omega) a₁ a₂ a₃ h.first h.last h.triple
    h.whole
  let e {a b} (h : a ≤ b) :=
    (S.nonempty_pullIso (hY h) (hW h) (ι a b) (neg_add_cancel (D a b))).some
  choose e' he' using @hv
  refine ⟨P.ofIso (fun i {a b} h => (e (by omega)).app ⟨B i a b, hB i h⟩ ≪≫
    (pull (ι a b)).mapIso (e' i h)) fun i {a b} h c => ?_⟩
  have hab : a ≤ b := by omega
  have h₁ : c • 𝟙 ((restrictFunctor (S.prop_pull (ι a b))).obj ⟨B i a b, hB i h⟩) =
      (restrictFunctor (S.prop_pull (ι a b))).map (c • 𝟙 ⟨B i a b, hB i h⟩) :=
    ObjectProperty.hom_ext _ ((congrArg (c • ·) ((Φ.pull (ι a b)).map_id _).symm).trans
      ((Φ.pull (ι a b)).map_smul c (𝟙 (B i a b))).symm)
  have h₂ := (e hab).hom.naturality (c • 𝟙 ⟨B i a b, hB i h⟩)
  have h₃ := congrArg (pull (ι a b)).map (he' i h c)
  rw [Functor.map_comp, Functor.map_comp] at h₃
  refine Eq.trans (congrArg (fun x => ((S.value (hY hab)).obj _).map x ≫ _) h₁) ?_
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₂).trans ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) h₃).trans (Category.assoc _ _ _).symm)))

end DerivedSystem

end SatakeTheory

end
