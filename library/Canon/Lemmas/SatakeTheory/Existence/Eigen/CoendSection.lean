import Canon.Lemmas.SatakeTheory.Existence.CoendAlgebra
import Canon.Lemmas.SatakeTheory.Existence.Eigen.CoendImage
import Canon.Lemmas.SatakeTheory.Existence.Pairs.PairFunctor

/-!
# Products with a coend

Let a category over the operators of the factorisation operad be the pullback of two others, and let
a section `k` of the second one have the coend of a monoidal functor `E` of two variables as its
value over one label.  For a monoidal functor `r` to the first one the pairs of `r A` and this value
receive the pairs of `r A` and the values of `E`, with their products.  A functor that keeps
universal arrows, and the sums of these pairs, carries them to coends.

Original citation: Mac Lane, Categories for the Working Mathematician.
See more: Loregian, Coend calculus, arXiv:1501.02503, Definitions 1.1.4, 1.1.6 (arXiv v5).

## Main definitions and results

* `SatakeTheory.IsCoendSection E k κ`: the value of `k` over one label is the coend of `E`.
* `SatakeTheory.OneLabelFunctor.IsCoendAlgebra.exists_isCoendSection`: the sections of coend algebras.
* `SatakeTheory.withSection`: the pair of an object and the value of a section.
* `SatakeTheory.IsCoendSection.isCoendImage`: products with the coend are coends.
-/

universe w v₁ u₁ v₂ u₂ v₃ u₃ v₄ u₄ v u

open CategoryTheory Functor Opposite MonoidalCategory InfinityCat LanglandsStatement
  FactorisationOperad
open scoped CategoryTheory.Prod
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory

namespace PairOver

variable {𝒮 : Type u₁} [Category.{v₁} 𝒮] {𝒳 : Type u₂} [Category.{v₂} 𝒳] {𝒜 : Type u₃}
  [Category.{v₃} 𝒜] {ℬ : Type u₄} [Category.{v₄} ℬ] {Φ : 𝒳 ⥤ 𝒜} {Ψ : 𝒳 ⥤ ℬ} {A : 𝒜 ⥤ 𝒮} {B : ℬ ⥤ 𝒮}
  {R S T : 𝒮} {a a' a'' : 𝒜} {b b' b'' : ℬ} {x : PairOver Φ Ψ A B R a b}
  {y : PairOver Φ Ψ A B S a' b'} {z : PairOver Φ Ψ A B T a'' b''} {u u' : x.obj ⟶ y.obj}
  {v : y.obj ⟶ z.obj} {φ φ' : a ⟶ a'} {χ : a' ⟶ a''} {ψ ψ' : b ⟶ b'} {ω : b' ⟶ b''}

variable (x y u φ ψ) in
/-- An arrow of pairs has given members. -/
def HasMaps : Prop :=
  x.fstMap y u = φ ∧ x.sndMap y u = ψ

/-- Composites have the composites of the members. -/
theorem HasMaps.comp (hu : x.HasMaps y u φ ψ) (hv : y.HasMaps z v χ ω) :
    x.HasMaps z (u ≫ v) (φ ≫ χ) (ψ ≫ ω) :=
  ⟨by rw [fstMap_comp x y z, hu.1, hv.1], by rw [sndMap_comp x y z, hu.2, hv.2]⟩

/-- Arrows with equal members are equal. -/
theorem HasMaps.eq (hu : x.HasMaps y u φ ψ) (hu' : x.HasMaps y u' φ' ψ')
    (h : IsPullbackFunctor Φ Ψ B A) (h₁ : φ = φ') (h₂ : ψ = ψ') : u = u' :=
  hom_ext h (hu.1.trans (h₁.trans hu'.1.symm)) (hu.2.trans (h₂.trans hu'.2.symm))

/-- The arrow with given members has them. -/
theorem hasMaps_map (h : IsPullbackFunctor Φ Ψ B A) (f : R ⟶ S) (h₁ : A.IsHomLift f φ)
    (h₂ : B.IsHomLift f ψ) : x.HasMaps y (map h x y f h₁ h₂) φ ψ :=
  ⟨fstMap_map h f h₁ h₂, sndMap_map h f h₁ h₂⟩

end PairOver

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {ℬ : Type u₂} [Category.{v₂} ℬ] {B : ℬ ⥤ FactorisationOperad.{w}}

/-- **A section with a coend over one label**: the values on the diagonal of a monoidal functor of
two variables map to the value of the section over one label, naturally and with their products. -/
structure IsCoendSection (E : OneLabelFunctor (Cᵒᵖ × C) B) (k : FactorisationOperad.{w} ⥤ ℬ)
    (κ : ∀ U, E.toFunctor.obj (op U, U) ⟶ k.obj (steps 1)) : Prop where
  isHomLift_map {X Y : FactorisationOperad.{w}} (f : X ⟶ Y) : B.IsHomLift f (k.map f)
  isStronglyCocartesian_map {p : ℕ} (i : Fin p) :
    B.IsStronglyCocartesian (singleStep i) (k.map (singleStep i))
  isHomLift (U : C) : B.IsHomLift (𝟙 (steps 1)) (κ U)
  isDinatural : E.IsDinatural κ
  isMulAt (V W : C) :
    E.IsMulAt κ (k.map (firstSteps 1)) (k.map (lastSteps 1)) (k.map (convolveSteps 1)) V W

/-- **A section of a coend algebra** has the coend as its value over one label. -/
theorem OneLabelFunctor.IsCoendAlgebra.exists_isCoendSection {E : OneLabelFunctor (Cᵒᵖ × C) B}
    {Λ : Type*} {V : Λ → C} {A : StepAlgebra B} {ι : ∀ W, E.toFunctor.obj (op W, W) ⟶ A.obj}
    (h : E.IsCoendAlgebra V A ι) {k : FactorisationOperad.{w} ⥤ ℬ}
    (hk : ∀ {X Y : FactorisationOperad.{w}} (f : X ⟶ Y), B.IsHomLift f (k.map f))
    (t : ∀ p, A.tuple p ≅ k.obj (steps p)) (ht : ∀ p, B.IsHomLift (𝟙 (steps p)) (t p).hom)
    (hn : ∀ {p q : ℕ} (g : steps.{w} p ⟶ steps q),
      (t p).hom ≫ k.map g = A.map g ≫ (t q).hom) :
    ∃ s : A.obj ≅ k.obj (steps 1), B.IsHomLift (𝟙 (steps 1)) s.hom ∧
      IsCoendSection E k fun U => ι U ≫ s.hom := by
  have e₀ : singleStep (0 : Fin 1) = 𝟙 (steps.{w} 1) :=
    (Category.id_comp _).symm.trans (comp_singleStep_zero (𝟙 _))
  have hm := h.isStronglyCocartesian_member (0 : Fin 1)
  rw [e₀] at hm
  have : IsIso (A.member (0 : Fin 1)) :=
    IsStronglyCocartesian.isIso_of_base_isIso B (𝟙 (steps 1)) _
  let s : A.obj ≅ k.obj (steps 1) := (asIso (A.member (0 : Fin 1))).symm ≪≫ t 1
  have hid : ∀ {x y z : ℬ} {R : FactorisationOperad.{w}} {f : steps.{w} 1 ⟶ R} (a : x ⟶ y)
      (b : y ⟶ z), B.IsHomLift (𝟙 (steps 1)) a → B.IsHomLift f b → B.IsHomLift f (a ≫ b) :=
    fun {x y z R f} a b _ _ =>
      Category.id_comp f ▸ (inferInstance : B.IsHomLift (𝟙 (steps 1) ≫ f) (a ≫ b))
  have hm₀ : B.IsHomLift (𝟙 (steps 1)) (asIso (A.member (0 : Fin 1))).hom := hm.toIsHomLift
  have hs : B.IsHomLift (𝟙 (steps 1)) s.hom :=
    hid _ _ (IsHomLift.lift_id_inv B (steps 1) (asIso (A.member (0 : Fin 1)))) (ht 1)
  have key : ∀ {p : ℕ} (g : steps.{w} p ⟶ steps 1),
      k.map g = (t p).inv ≫ (A.map g ≫ A.member 0) ≫ s.hom := fun g => by
    rw [Iso.eq_inv_comp, hn]
    simp [s]
  have hi : ∀ {p : ℕ} (i : Fin p), k.map (singleStep i) = (t p).inv ≫ A.member i ≫ s.hom :=
    fun i => by rw [key, A.map_singleStep_comp]
  have hc : k.map (convolveSteps 1) = (t 2).inv ≫ A.mul ≫ s.hom :=
    (key _).trans (congrArg (fun m => (t 2).inv ≫ m ≫ s.hom) A.map_convolvePair_comp)
  have hti : ∀ p, B.IsHomLift (𝟙 (steps p)) (t p).inv := fun p =>
    have := ht p
    IsHomLift.lift_id_inv B (steps p) (t p)
  refine ⟨s, hs, hk, fun {p} i => ?_, fun U => hid _ _ (h.isHomLift U) hs, fun U W f => ?_,
    fun U W g hg g₁ g₂ => ?_⟩
  · have := h.isStronglyCocartesian_member i
    have := hti p
    rw [hi]
    exact isStronglyCocartesian_comp (IsStronglyCocartesian.of_isIso B (𝟙 (steps p)) _)
      (isStronglyCocartesian_comp_isIso (singleStep i) (A.member i) s.hom) (Category.id_comp _).symm
  · rw [← Category.assoc, h.isDinatural f, Category.assoc]
  · have h₂ := hti 2
    have hg' : B.IsHomLift (𝟙 (steps 2)) (g ≫ (t 2).inv) :=
      Category.id_comp (𝟙 (steps.{w} 2)) ▸
        (inferInstance : B.IsHomLift (𝟙 (steps 2) ≫ 𝟙 (steps 2)) (g ≫ (t 2).inv))
    have e := h.isMulAt U W (g ≫ (t 2).inv) hg'
      ((cancel_mono s.hom).1 (by simpa [firstSteps_one, hi] using g₁))
      ((cancel_mono s.hom).1 (by simpa [lastSteps_one, hi] using g₂))
    rw [hc, ← Category.assoc, ← Category.assoc, e, Category.assoc]

section WithSection

variable {k : FactorisationOperad.{w} ⥤ ℬ} {𝒳 : Type u₃} [Category.{v₃} 𝒳] {𝒜 : Type u₄}
  [Category.{v₄} 𝒜] {Φ : 𝒳 ⥤ 𝒜} {Ψ : 𝒳 ⥤ ℬ} {A : 𝒜 ⥤ FactorisationOperad.{w}} {J : 𝒜 ⥤ 𝒳}
  (j₁ : J ⋙ Φ ≅ 𝟭 𝒜) (j₂ : J ⋙ Ψ ≅ A ⋙ k)
  (hj₁ : ∀ a, A.IsHomLift (𝟙 (A.obj a)) (j₁.hom.app a))
  (hj₂ : ∀ a, B.IsHomLift (𝟙 (A.obj a)) (j₂.hom.app a))

/-- **The pair of an object and the value of a section.** -/
def withSection {a : 𝒜} {R : FactorisationOperad.{w}} (ha : A.obj a = R) :
    PairOver Φ Ψ A B R a (k.obj R) where
  obj := J.obj a
  fst := j₁.app a
  snd := j₂.app a ≪≫ eqToIso (congrArg k.obj ha)
  isHomLift_fst := ha ▸ hj₁ a
  isHomLift_snd := by
    subst ha
    simpa using hj₂ a

/-- The members of the arrows between such pairs. -/
theorem hasMaps_withSection {a a' : 𝒜} {R S : FactorisationOperad.{w}} (ha : A.obj a = R)
    (ha' : A.obj a' = S) (f : R ⟶ S) (φ : a ⟶ a') (hφ : A.IsHomLift f φ) :
    (withSection (B := B) j₁ j₂ hj₁ hj₂ ha).HasMaps (withSection j₁ j₂ hj₁ hj₂ ha') (J.map φ) φ
      (k.map f) := by
  refine ⟨(Iso.inv_comp_eq _).2 (j₁.hom.naturality φ), ?_⟩
  subst_hom_lift A f φ
  refine (Iso.inv_comp_eq _).2 ?_
  simpa [withSection] using j₂.hom.naturality φ

include j₁ j₂ hj₁ hj₂ in
/-- The pairs keep the universal arrows that the section has. -/
theorem keepsAt_withSection (h : IsPullbackFunctor Φ Ψ B A) {R S : FactorisationOperad.{w}}
    {f : R ⟶ S} (hf : B.IsStronglyCocartesian f (k.map f)) (a : 𝒜) :
    KeepsAt A (Ψ ⋙ B) J f a := by
  intro a' φ hφ
  have e := hasMaps_withSection (B := B) j₁ j₂ hj₁ hj₂ (IsHomLift.domain_eq A f φ)
    (IsHomLift.codomain_eq A f φ) f φ inferInstance
  exact PairOver.isStronglyCocartesian h (e.1 ▸ hφ) (e.2 ▸ hf)

end WithSection

namespace IsCoendSection

variable {E : OneLabelFunctor (Cᵒᵖ × C) B} {k : FactorisationOperad.{w} ⥤ ℬ}
  {κ : ∀ U, E.toFunctor.obj (op U, U) ⟶ k.obj (steps 1)} (hκ : IsCoendSection E k κ)
  {𝒳 : Type u₃} [Category.{v₃} 𝒳] {𝒜 : Type u₄} [Category.{v₄} 𝒜] {Φ : 𝒳 ⥤ 𝒜} {Ψ : 𝒳 ⥤ ℬ}
  {A : 𝒜 ⥤ FactorisationOperad.{w}} {P : 𝒳 ⥤ FactorisationOperad.{w}}
  (h : IsPullbackFunctor Φ Ψ B A) (hP : Ψ ⋙ B = P) (r : OneLabelFunctor C A)
  {J : 𝒜 ⥤ 𝒳} (j₁ : J ⋙ Φ ≅ 𝟭 𝒜) (j₂ : J ⋙ Ψ ≅ A ⋙ k)
  (hj₁ : ∀ a, A.IsHomLift (𝟙 (A.obj a)) (j₁.hom.app a))
  (hj₂ : ∀ a, B.IsHomLift (𝟙 (A.obj a)) (j₂.hom.app a))

/-- The pair of a value and the coend. -/
@[reducible]
def coendPair (V : C) : PairOver Φ Ψ A B (steps 1) (r.toFunctor.obj V) (k.obj (steps 1)) :=
  withSection j₁ j₂ hj₁ hj₂ (OneLabelFunctor.obj_toFunctor r V)

/-- **The arrow to the pair of a value and the coend.** -/
def pairArrow (V U : C) :
    (OneLabelFunctor.prod h hP r E).toFunctor.obj (V, (op U, U)) ⟶ J.obj (r.toFunctor.obj V) :=
  PairOver.map h (OneLabelFunctor.prodObj h r E (V, (op U, U)))
    (coendPair r j₁ j₂ hj₁ hj₂ V) (𝟙 (steps 1)) (u₁ := 𝟙 _)
      (IsHomLift.id (OneLabelFunctor.obj_toFunctor r V)) (hκ.isHomLift U)

/-- It lies over the identity. -/
theorem isHomLift_pairArrow (V U : C) :
    P.IsHomLift (𝟙 (steps 1)) (hκ.pairArrow h hP r j₁ j₂ hj₁ hj₂ V U) :=
  hP ▸ PairOver.isHomLift_map h (x := OneLabelFunctor.prodObj h r E (V, (op U, U)))
    (y := coendPair r j₁ j₂ hj₁ hj₂ V) _ _ _

/-- Its members. -/
theorem hasMaps_pairArrow (V U : C) : (OneLabelFunctor.prodObj h r E (V, (op U, U))).HasMaps
    (coendPair r j₁ j₂ hj₁ hj₂ V) (hκ.pairArrow h hP r j₁ j₂ hj₁ hj₂ V U) (𝟙 _) (κ U) :=
  PairOver.hasMaps_map h _ _ _

/-- It is natural in the value. -/
theorem pairArrow_natural {V W : C} (f : V ⟶ W) (U : C) :
    (OneLabelFunctor.prod h hP r E).toFunctor.map (f ×ₘ 𝟙 (op U, U)) ≫
        hκ.pairArrow h hP r j₁ j₂ hj₁ hj₂ W U =
      hκ.pairArrow h hP r j₁ j₂ hj₁ hj₂ V U ≫ J.map (r.toFunctor.map f) := by
  have e₁ := PairOver.hasMaps_map h (x := OneLabelFunctor.prodObj h r E (V, (op U, U)))
    (y := OneLabelFunctor.prodObj h r E (W, (op U, U))) (𝟙 _) (r.isHomLift_map f)
    (E.isHomLift_map (𝟙 (op U, U)))
  have e₂ := hasMaps_withSection j₁ j₂ hj₁ hj₂ (OneLabelFunctor.obj_toFunctor r V)
    (OneLabelFunctor.obj_toFunctor r W) (𝟙 (steps 1)) _ (r.isHomLift_map f)
  exact (e₁.comp (hκ.hasMaps_pairArrow h hP r j₁ j₂ hj₁ hj₂ W U)).eq
    ((hκ.hasMaps_pairArrow h hP r j₁ j₂ hj₁ hj₂ V U).comp e₂) h (by simp) (by simp)

/-- It is natural in the variables of the coend. -/
theorem pairArrow_dinatural (V : C) ⦃U W : C⦄ (f : U ⟶ W) :
    (OneLabelFunctor.prod h hP r E).toFunctor.map (𝟙 V ×ₘ (f.op ×ₘ 𝟙 U)) ≫
        hκ.pairArrow h hP r j₁ j₂ hj₁ hj₂ V U =
      (OneLabelFunctor.prod h hP r E).toFunctor.map (𝟙 V ×ₘ (𝟙 (op W) ×ₘ f)) ≫
        hκ.pairArrow h hP r j₁ j₂ hj₁ hj₂ V W := by
  have e := fun {x y : Cᵒᵖ × C} (g : x ⟶ y) => PairOver.hasMaps_map h
    (x := OneLabelFunctor.prodObj h r E (V, x)) (y := OneLabelFunctor.prodObj h r E (V, y)) (𝟙 _)
    (r.isHomLift_map (𝟙 V)) (E.isHomLift_map g)
  exact ((e (f.op ×ₘ 𝟙 U)).comp (hκ.hasMaps_pairArrow h hP r j₁ j₂ hj₁ hj₂ V U)).eq
    ((e (𝟙 (op W) ×ₘ f)).comp (hκ.hasMaps_pairArrow h hP r j₁ j₂ hj₁ hj₂ V W)) h rfl
      (hκ.isDinatural f)

attribute [local instance] OneLabelFunctor.isStronglyCocartesian_fst
  OneLabelFunctor.isStronglyCocartesian_snd OneLabelFunctor.isStronglyCocartesian_mul

/-- It has the products of the values and of the coend. -/
theorem exists_pairArrow_mul (hB : HasStepTuples B) (V W U U' : C) :
    ∃ t : (OneLabelFunctor.prod h hP r E).pair (V, (op U, U)) (W, (op U', U')) ⟶
        J.obj (r.pair V W), P.IsHomLift (𝟙 (steps 2)) t ∧
      t ≫ J.map (r.fst V W) = (OneLabelFunctor.prod h hP r E).fst _ _ ≫
        hκ.pairArrow h hP r j₁ j₂ hj₁ hj₂ V U ∧
      t ≫ J.map (r.snd V W) = (OneLabelFunctor.prod h hP r E).snd _ _ ≫
        hκ.pairArrow h hP r j₁ j₂ hj₁ hj₂ W U' ∧
      t ≫ J.map (r.mul V W) = (OneLabelFunctor.prod h hP r E).mul _ _ ≫
        hκ.pairArrow h hP r j₁ j₂ hj₁ hj₂ (V ⊗ W) (U ⊗ U') := by
  have k₁ : B.IsStronglyCocartesian (firstSteps 1) (k.map (firstSteps 1)) :=
    firstSteps_one ▸ hκ.isStronglyCocartesian_map 0
  have k₂ : B.IsStronglyCocartesian (lastSteps 1) (k.map (lastSteps 1)) :=
    lastSteps_one ▸ hκ.isStronglyCocartesian_map 1
  have := hκ.isHomLift
  obtain ⟨t, ⟨ht, t₁, t₂⟩, -⟩ := hB.existsUnique_pair (k.map (firstSteps 1)) (k.map (lastSteps 1))
    (𝟙 (steps 2)) (E.fst (op U, U) (op U', U') ≫ κ U) (E.snd _ _ ≫ κ U')
  let x := OneLabelFunctor.prodPair h r E (V, (op U, U)) (W, (op U', U'))
  let y := withSection (B := B) j₁ j₂ hj₁ hj₂ (OneLabelFunctor.obj_pair (F := r) V W)
  have hid : A.IsHomLift (𝟙 (steps 2)) (𝟙 (r.pair V W)) :=
    IsHomLift.id (OneLabelFunctor.obj_pair (F := r) V W)
  have e := PairOver.hasMaps_map (x := x) (y := y) h (𝟙 (steps 2)) hid ht
  have e' := fun {Z : C} (f : steps.{w} 2 ⟶ steps 1) (g : r.pair V W ⟶ r.toFunctor.obj Z)
    (hg : A.IsHomLift f g) => hasMaps_withSection (B := B) j₁ j₂ hj₁ hj₂
      (OneLabelFunctor.obj_pair (F := r) V W) (OneLabelFunctor.obj_toFunctor r Z) f g hg
  have e'' := fun (z : C × (Cᵒᵖ × C)) (f : steps.{w} 2 ⟶ steps 1)
    (g₁ : r.pair V W ⟶ r.toFunctor.obj z.1)
    (g₂ : E.pair (op U, U) (op U', U') ⟶ E.toFunctor.obj z.2) (hg₁ : A.IsHomLift f g₁)
    (hg₂ : B.IsHomLift f g₂) => PairOver.hasMaps_map (x := x)
      (y := OneLabelFunctor.prodObj h r E z) h f hg₁ hg₂
  refine ⟨PairOver.map h x y (𝟙 (steps 2)) hid ht, hP ▸ PairOver.isHomLift_map h _ _ _, ?_, ?_, ?_⟩
  · exact (e.comp (e' (firstSteps 1) (r.fst V W) inferInstance)).eq
      ((e'' (V, (op U, U)) (firstSteps 1) (r.fst V W) (E.fst _ _) inferInstance inferInstance).comp
        (hκ.hasMaps_pairArrow h hP r j₁ j₂ hj₁ hj₂ V U)) h (by simp) t₁
  · exact (e.comp (e' (lastSteps 1) (r.snd V W) inferInstance)).eq
      ((e'' (W, (op U', U')) (lastSteps 1) (r.snd V W) (E.snd _ _) inferInstance inferInstance).comp
        (hκ.hasMaps_pairArrow h hP r j₁ j₂ hj₁ hj₂ W U')) h (by simp) t₂
  · exact (e.comp (e' (convolveSteps 1) (r.mul V W) inferInstance)).eq
      ((e'' (V ⊗ W, (op (U ⊗ U'), U ⊗ U')) (convolveSteps 1) (r.mul V W) (E.mul _ _) inferInstance
        inferInstance).comp (hκ.hasMaps_pairArrow h hP r j₁ j₂ hj₁ hj₂ (V ⊗ W) (U ⊗ U'))) h
          (by simp) (hκ.isMulAt U U' t ht t₁ t₂)

variable {ℳ : Type u} [Category.{v} ℳ] {M : ℳ ⥤ FactorisationOperad.{w}} {Θ : 𝒳 ⥤ ℳ}
  (hΘ : Θ ⋙ M = P)
  (hk : ∀ ⦃R S : FactorisationOperad.{w}⦄ (f : R ⟶ S) (x : 𝒳), KeepsAt P M Θ f x)
  (hP' : HasTuples P) (hM : HasTuples M)

include hκ h hP j₁ j₂ hj₁ hj₂ hk in
/-- The images of the pairs with the coend keep the members of tuples. -/
theorem keepsMembers {p : ℕ} (i : Fin p) (x : 𝒜) : KeepsAt A M (J ⋙ Θ) (singleStep i) x := by
  subst hP
  exact fun y φ hφ => hk _ _ _
    (keepsAt_withSection j₁ j₂ hj₁ hj₂ h (hκ.isStronglyCocartesian_map i) x φ hφ)

/-- **Products with the coend are coends**, and so are their images under a functor that keeps
universal arrows and the sums of the products. -/
theorem isCoendImage (hB : HasStepTuples B) {Λ : Type*} {V : Λ → C}
    (hs : ∀ W, KeepsSums M fun l => Θ.map (hκ.pairArrow h hP r j₁ j₂ hj₁ hj₂ W (V l))) :
    IsCoendImage (M := M) r (J ⋙ Θ) ((OneLabelFunctor.prod h hP r E).map hΘ hk hP' hM) V
      fun W U => Θ.map (hκ.pairArrow h hP r j₁ j₂ hj₁ hj₂ W U) where
  isHomLift W U := by
    subst hΘ
    have := hκ.isHomLift_pairArrow h hP r j₁ j₂ hj₁ hj₂ W U
    exact isHomLift_map_of_comp Θ M _ _
  keepsMembers := hκ.keepsMembers h hP j₁ j₂ hj₁ hj₂ hk
  natural f U := (Θ.map_comp _ _).symm.trans
    ((congrArg Θ.map (hκ.pairArrow_natural h hP r j₁ j₂ hj₁ hj₂ f U)).trans (Θ.map_comp _ _))
  isDinatural W U U' f := (Θ.map_comp _ _).symm.trans
    ((congrArg Θ.map (hκ.pairArrow_dinatural h hP r j₁ j₂ hj₁ hj₂ W f)).trans (Θ.map_comp _ _))
  keepsSums := hs
  mul W W' U U' g hg g₁ g₂ := by
    obtain ⟨t, ht, t₁, t₂, t₃⟩ := hκ.exists_pairArrow_mul h hP r j₁ j₂ hj₁ hj₂ hB W W' U U'
    have := r.isStronglyCocartesian_map_fst (hκ.keepsMembers h hP j₁ j₂ hj₁ hj₂ hk) W W'
    have := r.isStronglyCocartesian_map_snd (hκ.keepsMembers h hP j₁ j₂ hj₁ hj₂ hk) W W'
    have hc := fun {Z Y : 𝒳} {Z' : 𝒳} (a : Z ⟶ Y) (b : Y ⟶ Z') => Θ.map_comp a b
    let t' : ((OneLabelFunctor.prod h hP r E).map hΘ hk hP' hM).pair (W, (op U, U))
      (W', (op U', U')) ⟶ (J ⋙ Θ).obj (r.pair W W') := Θ.map t
    have ht' : M.IsHomLift (𝟙 (steps 2)) t' := by
      subst hΘ
      exact isHomLift_map_of_comp Θ M _ t
    obtain rfl : g = t' := hM.hasStepTuples.pair_ext ((J ⋙ Θ).map (r.fst W W'))
      ((J ⋙ Θ).map (r.snd W W')) (𝟙 (steps 2))
      (g₁.trans ((hc _ _).symm.trans ((congrArg Θ.map t₁).symm.trans (hc _ _))))
      (g₂.trans ((hc _ _).symm.trans ((congrArg Θ.map t₂).symm.trans (hc _ _))))
    exact (hc _ _).symm.trans ((congrArg Θ.map t₃).trans (hc _ _))

end IsCoendSection

end SatakeTheory
